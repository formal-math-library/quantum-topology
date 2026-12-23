import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.CubeEdge
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.ChiRows
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.KoszulCohomology
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkedDiagram
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Cube

/-!
# The resolutions of a marked diagram as factorizations

The maps `χ₀`, `χ₁` at a crossing commute with the differentials of the two resolutions and have
degree one, and a power of each internal mark lies in the ideal of the entries of a resolution
modulo the boundary variables.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

/-- In a ring where the first column of a wide edge vanishes and the two sums and products agree,
`(n + 1)` times the `n`-th power of each of the four quantities is zero. -/
lemma powerSumDiff_diagonal {R : Type*} [CommRing R] (x y : R) : ∀ m,
    powerSumDiffSum (x + y) (x + y) (x * y) m + x * powerSumDiffProd (x + y) (x * y) (x * y) m =
      m * y ^ (m - 1)
  | 0 => by simp [powerSumDiffSum, powerSumDiffProd]
  | 1 => by simp [powerSumDiffSum, powerSumDiffProd]
  | 2 => by simp [powerSumDiffSum, powerSumDiffProd, powerSum]; ring
  | m + 3 => by
    have h2 := powerSumDiff_diagonal x y (m + 2)
    have h1 := powerSumDiff_diagonal x y (m + 1)
    have hp := powerSum_add_mul x y (m + 2)
    have hq := powerSum_add_mul x y (m + 1)
    simp only [powerSumDiffSum, powerSumDiffProd, Nat.add_sub_cancel, Nat.cast_add,
      show m + 2 - 1 = m + 1 from rfl, show m + 3 - 1 = m + 2 from rfl] at h1 h2 hp hq ⊢
    linear_combination (x + y) * h2 - x * y * h1 + hp - x * hq

lemma natCast_mul_pow_eq_zero {R : Type*} [CommRing R] (n : ℕ) {x₁ x₂ x₃ x₄ : R}
    (hs : x₁ + x₂ - x₃ - x₄ = 0) (hp : x₁ * x₂ - x₃ * x₄ = 0)
    (h₁ : wideEdgeFirst n x₁ x₂ x₃ x₄ = 0) (h₂ : wideEdgeSecond n x₁ x₂ x₃ x₄ = 0) :
    ((n : R) + 1) * x₁ ^ n = 0 ∧ ((n : R) + 1) * x₂ ^ n = 0 ∧ ((n : R) + 1) * x₃ ^ n = 0 ∧
      ((n : R) + 1) * x₄ ^ n = 0 := by
  have hs' : x₃ + x₄ = x₁ + x₂ := by linear_combination -hs
  have hp' : x₃ * x₄ = x₁ * x₂ := by linear_combination -hp
  have key : ∀ a b : R, a + b = x₁ + x₂ → a * b = x₁ * x₂ → ((n : R) + 1) * b ^ n = 0 := by
    intro a b ha hb
    have h := powerSumDiff_diagonal a b (n + 1)
    rw [wideEdgeFirst, hs'] at h₁
    rw [wideEdgeSecond, hs', hp'] at h₂
    rw [ha, hb, h₁, h₂] at h
    simpa using h.symm
  exact ⟨key x₂ x₁ (add_comm _ _) (mul_comm _ _), key x₁ x₂ rfl rfl,
    key x₄ x₃ ((add_comm _ _).trans hs') ((mul_comm _ _).trans hp'), key x₃ x₄ hs' hp'⟩

lemma arcPolynomial_self {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    arcPolynomial n x x = ((n : R) + 1) * x ^ n := by
  rw [arcPolynomial, Finset.sum_congr rfl fun k hk => (pow_add x k (n - k)).symm.trans
    (congrArg (x ^ ·) (Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))))]
  simp

lemma exists_zip_of_mem {α : Type*} : ∀ (l : List α) (p : α), p ∈ l → 2 ≤ l.length →
    ∃ q ∈ l.tail.zip l, p = q.1 ∨ p = q.2
  | [], p, h, _ => by simp at h
  | [a], p, _, h => by simp at h
  | [a, b], p, h, _ => by
    refine ⟨(b, a), by simp, ?_⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inr rfl
    · exact Or.inl (List.mem_singleton.1 h)
  | a :: b :: c :: l, p, h, _ => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨(b, p), by simp, Or.inr rfl⟩
    · obtain ⟨q, hq, hp⟩ := exists_zip_of_mem (b :: c :: l) p h (by simp)
      exact ⟨q, List.mem_cons_of_mem _ hq, hp⟩

namespace Marking

variable {b : ℕ} {D : VirtualTangleDiagram b} (μ : Marking D) (n : ℕ)

lemma first_row (s : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) (t : Fin 2) :
    μ.first n s (PairMap.row c t) = (if c ∈ s then
        ![wideEdgeFirst n (μ.cornerVariable c 0) (μ.cornerVariable c 1) (μ.cornerVariable c 2)
            (μ.cornerVariable c 3),
          wideEdgeSecond n (μ.cornerVariable c 0) (μ.cornerVariable c 1) (μ.cornerVariable c 2)
            (μ.cornerVariable c 3)]
      else ![arcPolynomial n (μ.cornerVariable c 0) (μ.cornerVariable c 3),
        arcPolynomial n (μ.cornerVariable c 1) (μ.cornerVariable c 2)]) t := by
  simp only [first, PairMap.row, Fin.append_left, Equiv.symm_apply_apply]

lemma second_row (s : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) (t : Fin 2) :
    μ.second s (PairMap.row c t) = (if c ∈ s then
        ![μ.cornerVariable c 0 + μ.cornerVariable c 1 - μ.cornerVariable c 2 -
            μ.cornerVariable c 3,
          μ.cornerVariable c 0 * μ.cornerVariable c 1 - μ.cornerVariable c 2 * μ.cornerVariable c 3]
      else ![μ.cornerVariable c 0 - μ.cornerVariable c 3,
        μ.cornerVariable c 1 - μ.cornerVariable c 2]) t := by
  simp only [second, PairMap.row, Fin.append_left, Equiv.symm_apply_apply]

lemma rowDegree_row (s : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) (t : Fin 2) :
    μ.rowDegree n s (PairMap.row c t) = if c ∈ s ∧ t = 1 then 3 - (n : ℤ) else 1 - n := by
  simp only [rowDegree, PairMap.row, Fin.append_left, Equiv.symm_apply_apply]

/-! ### A power of each mark lies in the ideal of the entries -/

/-- The ideal of the entries of a resolution, modulo the boundary variables. -/
def entryIdeal (s : Finset (Fin D.numCrossings)) : Ideal (MvPolynomial μ.InternalMark ℚ) :=
  Ideal.span (Set.range (MvPolynomial.map constantCoeff ∘ μ.first n s) ∪
    Set.range (MvPolynomial.map constantCoeff ∘ μ.second s))

lemma map_pow_mem_entryIdeal (s : Finset (Fin D.numCrossings)) (p : μ.Ring)
    (hp : (∃ c k, p = μ.cornerVariable c k) ∨ ∃ q ∈ μ.arcs, p = q.1 ∨ p = q.2) :
    MvPolynomial.map constantCoeff p ^ n ∈ μ.entryIdeal n s := by
  let J := μ.entryIdeal n s
  let ψ : μ.Ring →+* MvPolynomial μ.InternalMark ℚ ⧸ J :=
    (Ideal.Quotient.mk J).comp (MvPolynomial.map constantCoeff)
  have hfirst : ∀ r, ψ (μ.first n s r) = 0 := fun r =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Or.inl ⟨r, rfl⟩))
  have hsecond : ∀ r, ψ (μ.second s r) = 0 := fun r =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Or.inr ⟨r, rfl⟩))
  have hunit : IsUnit (((n : ℕ) : MvPolynomial μ.InternalMark ℚ ⧸ J) + 1) := by
    have h : IsUnit (((n : ℚ) + 1)) := isUnit_iff_ne_zero.2 (by positivity)
    simpa using h.map (algebraMap ℚ (MvPolynomial μ.InternalMark ℚ ⧸ J))
  have arc : ∀ x y : μ.Ring, ψ (arcPolynomial n x y) = 0 → ψ (x - y) = 0 →
      ψ x ^ n = 0 ∧ ψ y ^ n = 0 := by
    intro x y h₁ h₂
    rw [map_sub, sub_eq_zero] at h₂
    rw [map_arcPolynomial, h₂, arcPolynomial_self, hunit.mul_right_eq_zero] at h₁
    exact ⟨h₂ ▸ h₁, h₁⟩
  suffices h : ψ p ^ n = 0 by
    rw [← map_pow] at h
    exact (map_pow (MvPolynomial.map constantCoeff) p n) ▸ Ideal.Quotient.eq_zero_iff_mem.1 h
  rcases hp with ⟨c, k, rfl⟩ | ⟨q, hq, hp⟩
  · have a0 := hfirst (PairMap.row c 0)
    have a1 := hfirst (PairMap.row c 1)
    have b0 := hsecond (PairMap.row c 0)
    have b1 := hsecond (PairMap.row c 1)
    rw [first_row] at a0 a1
    rw [second_row] at b0 b1
    by_cases hc : c ∈ s
    · rw [if_pos hc] at a0 a1 b0 b1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_sub,
        map_add, map_mul, wideEdgeFirst, wideEdgeSecond, map_powerSumDiffSum,
        map_powerSumDiffProd] at a0 a1 b0 b1
      obtain ⟨h0, h1, h2, h3⟩ := natCast_mul_pow_eq_zero n b0 b1 a0 a1
      fin_cases k
      exacts [hunit.mul_right_eq_zero.1 h0, hunit.mul_right_eq_zero.1 h1,
        hunit.mul_right_eq_zero.1 h2, hunit.mul_right_eq_zero.1 h3]
    · rw [if_neg hc] at a0 a1 b0 b1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at a0 a1 b0 b1
      obtain ⟨h0, h3⟩ := arc _ _ a0 b0
      obtain ⟨h1, h2⟩ := arc _ _ a1 b1
      fin_cases k <;> assumption
  · obtain ⟨r, rfl⟩ := List.get_of_mem hq
    have a := hfirst (Fin.natAdd _ r)
    have b := hsecond (Fin.natAdd _ r)
    simp only [first, second, Fin.append_right] at a b
    obtain ⟨h₁, h₂⟩ := arc _ _ a b
    rcases hp with rfl | rfl
    exacts [h₁, h₂]

lemma mem_corners_or_arcs (i : μ.InternalMark) :
    (∃ c k, (X i : μ.Ring) = μ.cornerVariable c k) ∨
      ∃ q ∈ μ.arcs, (X i : μ.Ring) = q.1 ∨ (X i : μ.Ring) = q.2 := by
  rcases i with ⟨x, k⟩ | ⟨f, k⟩
  · have hmem : (X (Sum.inl ⟨x, k⟩) : μ.Ring) ∈ μ.edgePoints x := by simp [edgePoints]
    by_cases hlen : 2 ≤ (μ.edgePoints x).length
    · obtain ⟨q, hq, h⟩ := exists_zip_of_mem _ _ hmem hlen
      exact Or.inr ⟨q, List.mem_append_left _ (List.mem_flatMap.2 ⟨x, mem_edgeList x, hq⟩), h⟩
    · left
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.1
        (le_antisymm (by omega) (List.length_pos_of_mem hmem))
      have hX : (X (Sum.inl ⟨x, k⟩) : μ.Ring) = a := by simpa [ha] using hmem
      obtain ⟨x, hx⟩ := x
      rcases x with ⟨c, t⟩ | i
      · have hv : μ.slotVariable (c, t) = X (Sum.inl ⟨⟨Sum.inl (c, t), hx⟩, k⟩) := by
          rw [slotVariable, dif_pos hx]
          simp only [ha, List.head_cons, hX]
        obtain ⟨j, hj⟩ : ∃ j : Fin 4,
            (if D.isPositive c then ![2, 1, 0, 3] else ![3, 2, 1, 0]) j = t :=
          (show ∀ (p : Bool) (t : Fin 4), ∃ j : Fin 4,
            (if p then ![2, 1, 0, 3] else ![3, 2, 1, 0] : Fin 4 → Fin 4) j = t by decide)
            (D.isPositive c) t
        exact ⟨c, j, by rw [cornerVariable, hj, hv]⟩
      · exfalso
        have h := congrArg List.length ha
        have hk := k.pos
        simp [edgePoints, endPoint] at h
        omega
  · right
    have hmem : (X (Sum.inr ⟨f, k⟩) : μ.Ring) ∈ μ.circlePoints f := by simp [circlePoints]
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hmem
    have hlen : j < ((μ.circlePoints f).rotate 1).length := by rw [List.length_rotate]; exact hj
    refine ⟨(((μ.circlePoints f).rotate 1)[j], (μ.circlePoints f)[j]),
      List.mem_append_right _ (List.mem_flatMap.2 ⟨f, List.mem_finRange f, ?_⟩), Or.inr hje.symm⟩
    rw [circleArcs, List.mem_iff_getElem]
    exact ⟨j, by rw [List.length_zip, List.length_rotate, min_self]; exact hj, by simp⟩

lemma X_pow_mem_entryIdeal (s : Finset (Fin D.numCrossings)) (i : μ.InternalMark) :
    (X i : MvPolynomial μ.InternalMark ℚ) ^ n ∈ μ.entryIdeal n s := by
  simpa using μ.map_pow_mem_entryIdeal n s (X i) (μ.mem_corners_or_arcs i)

/-! ### The maps at a crossing -/

lemma neighbourMap_koszulDifferential (s : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings)
    (f : Finset (Fin μ.numRows) → μ.Ring) :
    koszulDifferential (μ.first n s) (μ.second s) (μ.neighbourMap n s c f) =
      μ.neighbourMap n s c
        (koszulDifferential (μ.first n (symmDiff s {c})) (μ.second (symmDiff s {c})) f) := by
  refine PairMap.koszulDifferential_map_chi n c (μ.cornerVariable c) (fun t => ?_) (fun t => ?_)
    (μ.first_row n s c) (μ.second_row s c) (fun i hi => ?_) f
  · rw [first_row]
    by_cases hcs : c ∈ s <;> simp [Finset.mem_symmDiff, hcs]
  · rw [second_row]
    by_cases hcs : c ∈ s <;> simp [Finset.mem_symmDiff, hcs]
  · induction i using Fin.addCases with
    | left r =>
      have hr : r.divNat ≠ c := fun h => hi (finProdFinEquiv.symm r).2 (by
        rw [PairMap.row, ← h, finProdFinEquiv_symm_apply, ← finProdFinEquiv_symm_apply,
          Equiv.apply_symm_apply])
      simp [first, second, Finset.mem_symmDiff, hr]
    | right r => simp [first, second]

lemma neighbourMap_comm {s s' t t' : Finset (Fin D.numCrossings)} {b c : Fin D.numCrossings}
    (h : b ≠ c) (hb : b ∈ s ↔ b ∈ t') (hc : c ∈ s' ↔ c ∈ t)
    (f : Finset (Fin μ.numRows) → μ.Ring) :
    μ.neighbourMap n s b (μ.neighbourMap n s' c f) =
      μ.neighbourMap n t c (μ.neighbourMap n t' b f) := by
  simp only [neighbourMap, hb, hc]
  exact PairMap.map_comm h _ _ f

lemma hasTotalDegree_localEntry (c : Fin D.numCrossings) (s : Finset (Fin D.numCrossings))
    (L T : Finset (Fin 2)) :
    HasTotalDegree (localEntry (if c ∈ s then
        chiZero n (μ.cornerVariable c 0) (μ.cornerVariable c 1) (μ.cornerVariable c 2)
          (μ.cornerVariable c 3)
      else
        chiOne n (μ.cornerVariable c 0) (μ.cornerVariable c 1) (μ.cornerVariable c 2)
          (μ.cornerVariable c 3)) L T)
      (1 + ((∑ t ∈ T, μ.rowDegree n (symmDiff s {c}) (PairMap.row c t)) -
          (symmDiff s {c}).card) -
        ((∑ t ∈ L, μ.rowDegree n s (PairMap.row c t)) - s.card)) := by
  have h₀ := μ.hasTotalDegree_cornerVariable c 0
  have h₂ := μ.hasTotalDegree_cornerVariable c 2
  have hG := hasTotalDegree_crossCoeff (μ.hasTotalDegree_cornerVariable c) n
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have cases4 : ∀ X : Finset (Fin 2), X = ∅ ∨ X = {0} ∨ X = {1} ∨ X = Finset.univ := by decide
  by_cases hcs : c ∈ s
  swap
  · have hcs' : c ∈ symmDiff s {c} := by simp [Finset.mem_symmDiff, hcs]
    have hcard : ((symmDiff s {c}).card : ℤ) = s.card + 1 := by
      have : symmDiff s {c} = insert c s := by
        ext r
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        by_cases hr : r = c <;> simp [hr, hcs]
      rw [this, Finset.card_insert_of_notMem hcs]
      push_cast
      rfl
    rw [if_neg hcs, hcard]
    rcases cases4 L with rfl | rfl | rfl | rfl <;> rcases cases4 T with rfl | rfl | rfl | rfl <;>
      simp [localEntry, localIndex, chiOne, rowDegree_row, hu, hcs, hcs'] <;>
      first
      | exact hasTotalDegree_zero _
      | exact hasTotalDegree_one.congr (by ring)
      | exact h₀.congr (by ring)
      | exact h₂.congr (by ring)
      | exact (h₀.sub h₂).congr (by ring)
      | exact hG.neg.congr (by ring)
  · have hcs' : c ∉ symmDiff s {c} := by simp [Finset.mem_symmDiff, hcs]
    have hcard : ((symmDiff s {c}).card : ℤ) = s.card - 1 := by
      have : symmDiff s {c} = s.erase c := by
        ext r
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        by_cases hr : r = c <;> simp [hr, hcs]
      rw [this, Finset.card_erase_of_mem hcs]
      have := Finset.card_pos.2 ⟨c, hcs⟩
      omega
    rw [if_pos hcs, hcard]
    rcases cases4 L with rfl | rfl | rfl | rfl <;> rcases cases4 T with rfl | rfl | rfl | rfl <;>
      simp [localEntry, localIndex, chiZero, rowDegree_row, hu, hcs, hcs'] <;>
      first
      | exact hasTotalDegree_zero _
      | exact hasTotalDegree_one.congr (by ring)
      | exact hasTotalDegree_one.neg.congr (by ring)
      | exact h₀.congr (by ring)
      | exact h₂.neg.congr (by ring)
      | exact (h₀.sub h₂).congr (by ring)
      | exact hG.congr (by ring)

lemma neighbourMap_isHomogeneousMap (s : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) :
    GradedFreeModule.IsHomogeneousMap
      (M := koszulModule μ.InternalMark (Fin b) fun S : Finset (Fin μ.numRows) =>
        -((symmDiff s {c}).card : ℤ) + ∑ r ∈ S, μ.rowDegree n (symmDiff s {c}) r)
      (N := koszulModule μ.InternalMark (Fin b) fun S : Finset (Fin μ.numRows) =>
        -(s.card : ℤ) + ∑ r ∈ S, μ.rowDegree n s r)
      ((μ.neighbourMap n s c).restrictScalars (MvPolynomial (Fin b) ℚ)) 1 0 := by
  classical
  have happ : ∀ S T, μ.neighbourMap n s c (Pi.single S 1) T = ∑ T₀, localEntry (if c ∈ s then
        chiZero n (μ.cornerVariable c 0) (μ.cornerVariable c 1) (μ.cornerVariable c 2)
          (μ.cornerVariable c 3)
      else
        chiOne n (μ.cornerVariable c 0) (μ.cornerVariable c 1) (μ.cornerVariable c 2)
          (μ.cornerVariable c 3)) (PairMap.localSet c T) T₀ *
      (Pi.single S 1 : Finset (Fin μ.numRows) → μ.Ring) (PairMap.replaceSet c T T₀) :=
    fun S T => rfl
  refine isHomogeneousMap_restrictScalars _ (fun S T h => ?_) fun S T => ?_
  · rw [happ] at h
    obtain ⟨T₀, -, hT₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hS : PairMap.replaceSet c T T₀ = S := by
      by_contra hne
      exact right_ne_zero_of_mul hT₀ (Pi.single_eq_of_ne hne _)
    by_cases he : (localIndex (PairMap.localSet c T)).1 = (localIndex T₀).1
    · rw [← hS]
      conv_lhs => rw [← PairMap.replaceSet_localSet c T]
      rw [PairMap.card_replaceSet, PairMap.card_replaceSet, Nat.cast_add, Nat.cast_add, add_zero]
      exact congrArg _ ((ZMod.natCast_eq_natCast_iff' _ _ _).2 (congrArg Fin.val he))
    · exact absurd (if_neg he) (left_ne_zero_of_mul hT₀)
  · rw [happ]
    refine HasTotalDegree.sum _ fun T₀ _ => ?_
    by_cases hS : PairMap.replaceSet c T T₀ = S
    swap
    · rw [Pi.single_eq_of_ne hS, mul_zero]
      exact hasTotalDegree_zero _
    rw [hS, Pi.single_eq_same, mul_one]
    subst hS
    refine (μ.hasTotalDegree_localEntry n c s _ T₀).congr ?_
    have hout : ∑ r ∈ PairMap.outerSet c T, μ.rowDegree n (symmDiff s {c}) r =
        ∑ r ∈ PairMap.outerSet c T, μ.rowDegree n s r := by
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [PairMap.outerSet, PairMap.mem_replaceSet, Finset.notMem_empty, false_and,
        exists_false, or_false] at hr
      induction r using Fin.addCases with
      | right f => simp [rowDegree]
      | left q =>
        have hq : q.divNat ≠ c := fun h => hr.2 (finProdFinEquiv.symm q).2 (by
          rw [PairMap.row, ← h, finProdFinEquiv_symm_apply, ← finProdFinEquiv_symm_apply,
            Equiv.apply_symm_apply])
        simp [rowDegree, Finset.mem_symmDiff, hq]
    have hT : ∑ r ∈ T, μ.rowDegree n s r = ∑ r ∈ PairMap.outerSet c T, μ.rowDegree n s r +
        ∑ t ∈ PairMap.localSet c T, μ.rowDegree n s (PairMap.row c t) := by
      conv_lhs => rw [← PairMap.replaceSet_localSet c T]
      exact PairMap.sum_replaceSet c T _ _
    rw [PairMap.sum_replaceSet, hout, hT]
    ring

/-- The signed paths of two edges into a resolution cancel in pairs. -/
lemma sum_edge_edge (s : Finset (Fin D.numCrossings))
    (val : Finset (Fin D.numCrossings) → Finset (Fin μ.numRows) → μ.Ring) :
    (∑ c, if EndsAt D s c then edgeSign D s c • μ.neighbourMap n s c
      (∑ d, if EndsAt D (symmDiff s {c}) d then edgeSign D (symmDiff s {c}) d •
        μ.neighbourMap n (symmDiff s {c}) d (val (symmDiff (symmDiff s {c}) {d})) else 0)
      else 0) = 0 := by
  classical
  let T : Fin D.numCrossings × Fin D.numCrossings → Finset (Fin μ.numRows) → μ.Ring := fun p =>
    if EndsAt D s p.1 ∧ EndsAt D (symmDiff s {p.1}) p.2 then
      (edgeSign D s p.1 * edgeSign D (symmDiff s {p.1}) p.2) • μ.neighbourMap n s p.1
        (μ.neighbourMap n (symmDiff s {p.1}) p.2 (val (symmDiff (symmDiff s {p.1}) {p.2})))
    else 0
  have hsum : (∑ c, if EndsAt D s c then edgeSign D s c • μ.neighbourMap n s c
      (∑ d, if EndsAt D (symmDiff s {c}) d then edgeSign D (symmDiff s {c}) d •
        μ.neighbourMap n (symmDiff s {c}) d (val (symmDiff (symmDiff s {c}) {d})) else 0)
      else 0) = ∑ p, T p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : EndsAt D s c
    · rw [if_pos h, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd : EndsAt D (symmDiff s {c}) d
      · simp only [T, if_pos hd, if_pos (And.intro h hd), map_zsmul, smul_smul]
      · simp only [T, if_neg hd, if_neg fun h' : EndsAt D s c ∧ _ => hd h'.2, map_zero, smul_zero]
    · rw [if_neg h, Finset.sum_eq_zero]
      exact fun d _ => if_neg fun h' => h h'.1
  have hne : ∀ c, ¬ (EndsAt D s c ∧ EndsAt D (symmDiff s {c}) c) := fun c ⟨h, h'⟩ => by
    by_cases hc : c ∈ s
    · exact (show c ∉ symmDiff s {c} by simp [Finset.mem_symmDiff, hc]) (h'.2 (h.1 hc))
    · exact hc (h.2 (h'.1 (by simp [Finset.mem_symmDiff, hc])))
  have hmem : ∀ c d, d ≠ c → (d ∈ symmDiff s {c} ↔ d ∈ s) := fun c d hdc => by
    simp [Finset.mem_symmDiff, hdc]
  have hends : ∀ c d, d ≠ c → (EndsAt D (symmDiff s {c}) d ↔ EndsAt D s d) := fun c d hdc => by
    simp [EndsAt, hmem c d hdc]
  have hflip : ∀ c d, c < d → edgeSign D (symmDiff s {d}) c = -edgeSign D s c := fun c d h => by
    by_cases hd : d ∈ s
    · have : s.filter (c < ·) = insert d ((symmDiff s {d}).filter (c < ·)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
        by_cases ha : a = d <;> simp [ha, hd, h]
      simp only [edgeSign]
      rw [this, Finset.card_insert_of_notMem (by simp [Finset.mem_symmDiff, hd]), pow_succ]
      simp
    · have : (symmDiff s {d}).filter (c < ·) = insert d (s.filter (c < ·)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
        by_cases ha : a = d <;> simp [ha, hd, h]
      simp only [edgeSign]
      rw [this, Finset.card_insert_of_notMem (by simp [hd]), pow_succ]
      simp
  have hsame : ∀ c d, ¬ c < d → edgeSign D (symmDiff s {d}) c = edgeSign D s c := fun c d h => by
    have : (symmDiff s {d}).filter (c < ·) = s.filter (c < ·) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton]
      by_cases ha : a = d <;> simp [ha, h]
    simp only [edgeSign, this]
  refine hsum.trans (Finset.sum_involution (fun p _ => (p.2, p.1)) (fun ⟨c, d⟩ _ => ?_)
    (fun ⟨c, d⟩ _ hp e => ?_) (fun p _ => Finset.mem_univ _) fun p _ => rfl)
  · by_cases hcd : d = c
    · simp [T, hcd, if_neg (hne c)]
    by_cases h : EndsAt D s c ∧ EndsAt D s d
    · simp only [T, hends c d hcd, hends d c (Ne.symm hcd)]
      rw [if_pos h, if_pos h.symm, symmDiff_right_comm s {d} {c},
        μ.neighbourMap_comm n hcd (t := s) (t' := symmDiff s {c}) (hmem c d hcd).symm
          (hmem d c (Ne.symm hcd)), ← add_smul]
      rcases lt_or_gt_of_ne hcd with hlt | hlt
      · rw [hflip d c hlt, hsame c d (asymm hlt)]
        convert zero_smul ℤ _
        ring
      · rw [hflip c d hlt, hsame d c (asymm hlt)]
        convert zero_smul ℤ _
        ring
    · have h' : ¬ (EndsAt D s d ∧ EndsAt D s c) := fun h' => h h'.symm
      simp only [T, hends c d hcd, hends d c (Ne.symm hcd), if_neg h, if_neg h', add_zero]
  · have hcd : c = d := (congrArg Prod.fst e).symm
    exact hp (if_neg (hcd ▸ hne c))

end Marking

end Canon.LinkHomology.KhovanovRozansky
