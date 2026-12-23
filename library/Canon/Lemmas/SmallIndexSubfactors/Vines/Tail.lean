/-
The vine test on truncations as the generator stores them.
-/
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Piece
import Canon.Lemmas.SmallIndexSubfactors.Vines.Certificate

/-!
# Vine tests on generated levels

The generator stores the levels above the end of a chain as lists of rows to the level below, as
in `SmallIndexSubfactors.Enumeration.pieceMatrix` with the end of the chain as the only vertex at
position `0`. If no vertex lies above the last stored level, a certificate confines the length of
the chain.

* `SmallIndexSubfactors.Vines.exists_tail_embedding`: stored levels give the vertices above the
  chain.
* `SmallIndexSubfactors.Vines.length_mem_of_isVineTail`: soundness on stored levels.
-/

open Subfactor.Gap SmallIndexSubfactors.Enumeration

namespace SmallIndexSubfactors.Vines

/-- The (level, position) pairs of the vertices above the end of the chain. -/
def tailLabels (T : List (List (List ℕ))) : List (ℕ × ℕ) :=
  labelsFrom 1 (T.map List.length)

/-- The vine test on the stored levels `T` above the end of a chain. -/
def isVineTail (T : List (List (List ℕ))) (y : List (Zsqrtd ((5 : ℕ) : ℤ)))
    (σ : Zsqrtd ((5 : ℕ) : ℤ)) (N : ℕ) (allowed : List ℕ) : Bool :=
  isVine ((tailLabels T).map fun a => pieceEntry T (0, 0) a)
    ((tailLabels T).map fun a => (tailLabels T).map fun b => pieceEntry T a b) y σ N allowed

variable {V : Type*} {G : WGraph V}

/-- **The stored levels are all the vertices above the chain.** Stored levels that no vertex
exceeds give the vertices above the end of the chain with their edges. -/
theorem exists_tail_embedding {d : ℝ} (hG : G.IsGraded d) {n : ℕ} {c : ℕ → V}
    (hc : G.IsChainOf (n + 1) c) {T : List (List (List ℕ))} (lv : ℕ → List V) (h0 : lv 0 = [c n])
    (hlv : ∀ i, i < T.length → IsLevelList G (n + i + 1) (lv (i + 1)))
    (hrows : ∀ i, i < T.length → T.getD i [] = (lv (i + 1)).map (levelRow G (lv i)))
    (hfin : ∀ v, G.depth v ≤ n + T.length) :
    ∃ f : Fin ((tailLabels T).map fun a => (tailLabels T).map fun b => pieceEntry T a b).length ↪ V,
      (∀ v, n < G.depth v ↔ v ∈ Set.range f) ∧
      (∀ i, nearAdj G (c n) (f i) =
        ((tailLabels T).map fun a => pieceEntry T (0, 0) a).getD i 0) ∧
      ∀ i j, nearAdj G (f i) (f j) =
        entry ((tailLabels T).map fun a => (tailLabels T).map fun b => pieceEntry T a b) i j := by
  have hsize : ∀ i, i < T.length → (T.map List.length).getD i 0 = (lv (i + 1)).length := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map,
      ← List.getD_eq_getElem T [] hi, hrows i hi, List.length_map]
  let P : ℕ × ℕ → Prop := fun a => a.1 ≤ T.length ∧ a.2 < (lv a.1).length
  have hP0 : P (0, 0) := ⟨Nat.zero_le _, by simp [h0]⟩
  have hP : ∀ a ∈ tailLabels T, P a ∧ 1 ≤ a.1 := by
    intro a ha
    obtain ⟨h1, h2⟩ := mem_labelsFrom ha
    obtain ⟨i, hi⟩ : ∃ i, a.1 = i + 1 := ⟨a.1 - 1, by omega⟩
    rw [hi, Nat.add_sub_cancel] at h2
    have hiT : i < T.length := by
      by_contra hge
      rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega)] at h2
      omega
    exact ⟨⟨by omega, by rw [hi, ← hsize i hiT]; exact h2⟩, h1⟩
  let vert : ℕ × ℕ → V := fun a => (lv a.1).getD a.2 (c n)
  have hdepth : ∀ a, P a → G.depth (vert a) = n + a.1 := by
    rintro ⟨i, j⟩ ⟨hi, hj⟩
    change G.depth ((lv i).getD j (c n)) = n + i
    rw [List.getD_eq_getElem _ _ hj]
    rcases i with _ | i
    · simpa [h0] using (hc.1 n n.lt_succ_self).1
    · exact ((hlv i (by simp at hi; omega)).2 _).1 (List.getElem_mem hj)
  have hup : ∀ a b, P a → P b → b.1 = a.1 + 1 →
      pieceEntry T a b = nearAdj G (vert a) (vert b) := by
    intro a b ha hb hab
    have hb2 : b.2 < (lv (a.1 + 1)).length := hab ▸ hb.2
    rw [pieceEntry, if_pos hab, hrows a.1 (by have := hb.1; omega),
      nearAdj_of_succ (by rw [hdepth a ha, hdepth b hb, hab, Nat.add_assoc]),
      List.getD_eq_getElem ((lv (a.1 + 1)).map _) [] (n := b.2)
        (by rw [List.length_map]; exact hb2), List.getElem_map]
    simp only [vert, hab]
    rw [levelRow, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact ha.2),
      List.getElem_map, List.getD_eq_getElem _ _ ha.2, List.getD_eq_getElem _ _ hb2]
  have hentry : ∀ a b, P a → P b → nearAdj G (vert a) (vert b) = pieceEntry T a b := by
    intro a b ha hb
    by_cases h1 : b.1 = a.1 + 1
    · exact (hup a b ha hb h1).symm
    by_cases h2 : a.1 = b.1 + 1
    · rw [nearAdj_comm hG, ← hup b a hb ha h2, pieceEntry, pieceEntry, if_pos h2, if_neg h1,
        if_pos h2]
    · rw [pieceEntry, if_neg h1, if_neg h2, nearAdj, if_neg]
      rw [hdepth a ha, hdepth b hb]
      omega
  set M := (tailLabels T).map fun a => (tailLabels T).map fun b => pieceEntry T a b
  have hlen : M.length = (tailLabels T).length := List.length_map _
  have hmem : ∀ i : Fin M.length, (tailLabels T)[(i : ℕ)]'(hlen ▸ i.isLt) ∈ tailLabels T :=
    fun i => List.getElem_mem _
  have hinj : ∀ a ∈ tailLabels T, ∀ b ∈ tailLabels T, vert a = vert b → a = b := by
    intro a ha b hb hab
    obtain ⟨⟨ha1, ha2⟩, ha0⟩ := hP a ha
    obtain ⟨⟨hb1, hb2⟩, hb0⟩ := hP b hb
    have h1 : a.1 = b.1 := by
      have := congrArg G.depth hab
      rw [hdepth a ⟨ha1, ha2⟩, hdepth b ⟨hb1, hb2⟩] at this
      omega
    have hb2' : b.2 < (lv a.1).length := h1 ▸ hb2
    simp only [vert, ← h1] at hab
    rw [List.getD_eq_getElem _ _ ha2, List.getD_eq_getElem _ _ hb2'] at hab
    have hnd : (lv a.1).Nodup := by
      obtain ⟨i, hi⟩ : ∃ i, a.1 = i + 1 := ⟨a.1 - 1, by omega⟩
      rw [hi]
      exact (hlv i (by omega)).1
    exact Prod.ext h1 ((List.Nodup.getElem_inj_iff hnd).1 hab)
  refine ⟨⟨fun i => vert ((tailLabels T)[(i : ℕ)]'(hlen ▸ i.isLt)), fun i j hij => Fin.ext
      ((List.Nodup.getElem_inj_iff (nodup_labelsFrom _ _)).1
        (hinj _ (hmem i) _ (hmem j) hij))⟩, fun v => ⟨fun hv' => ?_, ?_⟩, fun i => ?_,
    fun i j => ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k, G.depth v = n + k + 1 := ⟨G.depth v - n - 1, by omega⟩
    have hkT : k < T.length := by have := hfin v; omega
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (((hlv k hkT).2 v).2 hk)
    have ha : (k + 1, j) ∈ tailLabels T :=
      mem_labelsFrom_of_lt (by omega) (by rw [Nat.add_sub_cancel, hsize k hkT]; exact hj)
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 ha
    refine ⟨⟨i, hlen.symm ▸ hi⟩, ?_⟩
    change vert ((tailLabels T)[i]) = _
    rw [hie]
    exact List.getD_eq_getElem _ _ hj
  · rintro ⟨i, rfl⟩
    obtain ⟨hPi, h1⟩ := hP _ (hmem i)
    change n < G.depth (vert _)
    rw [hdepth _ hPi]
    omega
  · have hi' : (i : ℕ) < (tailLabels T).length := hlen ▸ i.isLt
    rw [List.getD_eq_getElem _ _ (hi'.trans_eq (List.length_map _).symm), List.getElem_map,
      ← hentry _ _ hP0 (hP _ (hmem i)).1]
    simp [vert, h0]
  · change nearAdj G (vert _) (vert _) = _
    rw [hentry _ _ (hP _ (hmem i)).1 (hP _ (hmem j)).1]
    have hi' : (i : ℕ) < (tailLabels T).length := hlen ▸ i.isLt
    have hj' : (j : ℕ) < (tailLabels T).length := hlen ▸ j.isLt
    simp [entry, M, hi', hj']

/-- **A finished generated state at index five fixes the length of its chain.** -/
theorem length_mem_of_isVineTail (hG : G.IsGraded (√5)) {n : ℕ} {c : ℕ → V}
    (hc : G.IsChainOf (n + 1) c) {T : List (List (List ℕ))}
    {y : List (Zsqrtd ((5 : ℕ) : ℤ))} {σ : Zsqrtd ((5 : ℕ) : ℤ)} {N : ℕ} {allowed : List ℕ}
    (hv : isVineTail T y σ N allowed = true) (lv : ℕ → List V) (h0 : lv 0 = [c n])
    (hlv : ∀ i, i < T.length → IsLevelList G (n + i + 1) (lv (i + 1)))
    (hrows : ∀ i, i < T.length → T.getD i [] = (lv (i + 1)).map (levelRow G (lv i)))
    (hfin : ∀ v, G.depth v ≤ n + T.length) : n ∈ allowed := by
  obtain ⟨f, hrange, ha, hM⟩ := exists_tail_embedding hG hc lv h0 hlv hrows hfin
  exact mem_of_isVine hG hc hv f hrange ha hM

end SmallIndexSubfactors.Vines
