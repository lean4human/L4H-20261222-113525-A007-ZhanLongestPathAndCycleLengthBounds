import Target
import Mathlib

open SimpleGraph

private theorem neighbor_card_ge_connectivity {V : Type} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hk : ZhanLongest.IsKConnected G k) (a : V)
    [Fintype (G.neighborSet a)] : k ≤ (G.neighborFinset a).card := by
  classical
  by_contra! hlt
  let S := G.neighborFinset a
  have ha : a ∉ S := by simp [S]
  have hcard : (insert a S).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_insert_of_notMem ha, Finset.card_univ]
    change S.card < k at hlt
    have := hk.1
    omega
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hba : b ≠ a := fun e => hb (e ▸ Finset.mem_insert_self a S)
  have hbS : b ∉ S := fun h => hb (Finset.mem_insert_of_mem h)
  let va : ↥((S : Set V)ᶜ) := ⟨a, ha⟩
  let vb : ↥((S : Set V)ᶜ) := ⟨b, hbS⟩
  obtain ⟨w⟩ := hk.2 S hlt va vb
  have hw : ¬ w.Nil := by
    intro hn
    exact hba (congrArg Subtype.val hn.eq.symm)
  have hAdj : G.Adj a (w.snd : V) := w.adj_snd hw
  exact w.snd.property ((G.mem_neighborFinset a _).2 hAdj)

private theorem detour_neighbor_mem_support {V : Type} {G : SimpleGraph V}
    {a b : V} {P : G.Walk a b} (hP : ZhanLongest.IsDetour P) {u : V}
    (hu : G.Adj a u) : u ∈ P.support := by
  by_contra hnew
  have hl := hP.2 u b (P.cons hu.symm) (hP.1.cons hnew)
  rw [Walk.length_cons] at hl
  omega

private theorem detour_late_neighbor {V : Type} [Fintype V] (G : SimpleGraph V)
    {a b : V} {P : G.Walk a b} (hP : ZhanLongest.IsDetour P)
    [Fintype (G.neighborSet a)] {k : ℕ} (hkpos : 1 ≤ k) (hk : k ≤ (G.neighborFinset a).card) :
    ∃ j, k ≤ j ∧ j ≤ P.length ∧ G.Adj a (P.getVert j) := by
  classical
  by_contra! hnone
  have hs : G.neighborFinset a ⊆ (Finset.Ico 1 k).image P.getVert := by
    intro v hv
    have hadj := (G.mem_neighborFinset a v).mp hv
    obtain ⟨j, hj, hjlen⟩ := Walk.mem_support_iff_exists_getVert.mp
      (detour_neighbor_mem_support hP hadj)
    have hjpos : 1 ≤ j := by
      by_contra! h
      have hjzero : j = 0 := by omega
      rw [hjzero, Walk.getVert_zero] at hj
      exact hadj.ne hj
    have hjk : j < k := by
      by_contra! h
      exact hnone j h hjlen (hj ▸ hadj)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨hjpos, hjk⟩, hj⟩
  have hb := (Finset.card_le_card hs).trans Finset.card_image_le
  rw [Nat.card_Ico] at hb
  omega

theorem wishpool_solution : wishpool_target_prop := by
  intro V hV G k hk hconn a b v P C hP hC
  classical
  let neighborFintype : Fintype (G.neighborSet a) := Fintype.ofFinite _
  have hCpath := hP.2 _ _ C.tail hC.1.isPath_tail
  have hCpos := hC.1.three_le_length
  rw [Walk.length_tail] at hCpath
  refine ⟨by omega, ?_⟩
  obtain ⟨j, hjk, hjlen, hadj⟩ := detour_late_neighbor G hP (by omega) (neighbor_card_ge_connectivity G k hconn a)
  let Q := P.take j
  let D := Q.concat hadj.symm
  have hQlen : Q.length = j := by simp [Q, Walk.take_length, min_eq_left hjlen]
  have hDlen : D.length = j + 1 := by rw [Walk.length_concat, hQlen]
  have hDpath : D.dropLast.IsPath := by
    dsimp only [D]
    rw [Walk.dropLast_concat, Walk.isPath_copy]
    exact hP.1.take _
  have hDcycle := Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨hDpath, by omega⟩
  have hDC := hC.2 a D hDcycle
  omega
