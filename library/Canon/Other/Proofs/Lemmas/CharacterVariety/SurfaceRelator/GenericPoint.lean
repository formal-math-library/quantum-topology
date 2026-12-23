import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.FullPoint
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

/-!
# All points with the full number of parameters are the same generic point

At a solution of a handle word with the full number of parameters the parameters `w`, `t`, `p` and
those of the rest are independent, the lower left entry `q` of `x` is a root of an irreducible
quadratic over the field they generate, and all entries are the parametrising formulas. So the
kernel of evaluation at the solution depends on nothing but the word.
-/

open Matrix Set Polynomial
open scoped MatrixGroups

namespace Canon.CharacterVariety.Relator

universe u v w

variable {k : Type w} [Field k] {K : Type v} [Field K] [Algebra k K] {τ : Type u}

/-- A root of a nonzero quadratic with coefficients in the hull of a set is in it. -/
theorem mem_algebraicHull_of_quadratic {S : Set K} {A B D x : K} (hA : A ∈ algebraicHull k S)
    (hB : B ∈ algebraicHull k S) (hD : D ∈ algebraicHull k S) (h0 : A ≠ 0 ∨ B ≠ 0)
    (h : A * x ^ 2 + B * x + D = 0) : x ∈ algebraicHull k S := by
  refine mem_algebraicHull_of_isRoot (p := C A * X ^ 2 + C B * X + C D) ?_ (fun n => ?_)
    (by simpa [Polynomial.IsRoot] using h)
  · intro e
    have h2 := congrArg (fun r : K[X] => r.coeff 2) e
    have h1 := congrArg (fun r : K[X] => r.coeff 1) e
    simp [Polynomial.coeff_C] at h1 h2
    exact h0.elim (absurd h2) (absurd h1)
  · match n with
    | 0 => simpa [Polynomial.coeff_C] using hD
    | 1 => simpa [Polynomial.coeff_C] using hB
    | 2 => simpa [Polynomial.coeff_C] using hA
    | n + 3 => simp

section Membership

variable (s : FreeGroup τ) (F : IntermediateField k K) {a : τ × Fin 3 → K} {w t : K}

/-- The quantities of the parametrisation lie in any field containing the parameters. -/
theorem formula_mem (ha : ∀ x, a x ∈ F) (hw : w ∈ F) (ht : t ∈ F) (i j : Fin 2) :
    restInv s a i j ∈ F ∧ restDet s a ∈ F ∧ middle s a w t i j ∈ F ∧
      middleConj s a w t i j ∈ F := by
  let a' : τ × Fin 3 → F := fun x => ⟨a x, ha x⟩
  let f : F →+* K := F.val
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show a = f ∘ a' from rfl, ← map_restInv s a' f]
    exact (restInv s a' i j).2
  · rw [show a = f ∘ a' from rfl, ← map_restDet s a' f]
    exact (restDet s a').2
  · rw [show a = f ∘ a' from rfl, show w = f ⟨w, hw⟩ from rfl, show t = f ⟨t, ht⟩ from rfl,
      ← map_middle s a' _ _ f]
    exact (middle s a' ⟨w, hw⟩ ⟨t, ht⟩ i j).2
  · rw [show a = f ∘ a' from rfl, show w = f ⟨w, hw⟩ from rfl, show t = f ⟨t, ht⟩ from rfl,
      ← map_middleConj s a' _ _ f]
    exact (middleConj s a' ⟨w, hw⟩ ⟨t, ht⟩ i j).2

variable {v : (τ × Fin 3) ⊕ Fin 3 → K}

/-- The coefficients of the quadric and of the entry formulas lie in any field containing the
parameters. -/
theorem coeff_mem (hv : ∀ x, v x ∈ F) (n : ℕ) (x : (Fin 2 ⊕ τ) × Fin 2 × Fin 2) :
    (quadric s v).coeff n ∈ F ∧ (genericEntry s v x).coeff n ∈ F := by
  let v' : (τ × Fin 3) ⊕ Fin 3 → F := fun x => ⟨v x, hv x⟩
  let f : F →+* K := F.val
  refine ⟨?_, ?_⟩
  · rw [show v = f ∘ v' from rfl, ← map_quadric s v' f, coeff_map]
    exact ((quadric s v').coeff n).2
  · rw [show v = f ∘ v' from rfl, ← map_genericEntry s v' f, coeff_map]
    exact ((genericEntry s v' x).coeff n).2

end Membership

namespace IsFullPoint

variable [Fintype τ] {s : FreeGroup τ} {ρ : Fin 2 ⊕ τ → SL(2, K)} (h : IsFullPoint k s ρ)
  (hD : restDet s (restParams ρ) ≠ 0)

include h

omit hD in
/-- `s⁻¹` at the point is the parametrised one. -/
theorem restInv_restParams :
    restInv s (restParams ρ) =
      (((FreeGroup.lift fun i => ρ (Sum.inr i)) s)⁻¹ : SL(2, K)) := by
  rw [restInv, h.paramTuple_restParams]

omit hD in
/-- `y` needs two parameters more than the rest. -/
theorem not_entriesIn_middle [DecidableEq K] (x : K) :
    ¬ EntriesIn k ((insert x (Finset.univ.image (restParams ρ)) : Finset K) : Set K)
      (ρ (Sum.inl 1) : Matrix (Fin 2) (Fin 2) K) := fun hY => by
  have h1 := h.le_card_succ (fun i => (h.tupleIn_restParams i).mono
    ((Finset.coe_subset.2 (Finset.subset_insert x _)).trans (subset_algebraicHull _))) hY
  have h2 := card_image_restParams (ρ := ρ)
  have h3 := Finset.card_insert_le x (Finset.univ.image (restParams ρ))
  omega

omit hD in
/-- The shift `(s⁻¹ - 1) y` has determinant that of `s⁻¹ - 1` and vanishing trace. -/
theorem pointShift_eq :
    pointShift s ρ 1 1 = -pointShift s ρ 0 0 ∧
      -pointShift s ρ 0 0 ^ 2 - pointShift s ρ 0 1 * pointShift s ρ 1 0 =
        restDet s (restParams ρ) := by
  have htr := h.trace_pointShift
  rw [Matrix.trace_fin_two] at htr
  have hdet : (pointShift s ρ).det = restDet s (restParams ρ) := by
    rw [pointShift, Matrix.det_mul, (ρ (Sum.inl 1)).2, mul_one, restDet, h.restInv_restParams]
  rw [Matrix.det_fin_two] at hdet
  refine ⟨by linear_combination htr, ?_⟩
  linear_combination hdet - pointShift s ρ 0 0 * htr

include hD

/-- `y` is determined by its shift. -/
theorem middle_eq_adjugate_mul :
    (ρ (Sum.inl 1) : Matrix (Fin 2) (Fin 2) K) = (restDet s (restParams ρ))⁻¹ •
      ((restInv s (restParams ρ) - 1).adjugate * pointShift s ρ) := by
  rw [pointShift, ← h.restInv_restParams, ← Matrix.mul_assoc, Matrix.adjugate_mul, smul_mul,
    Matrix.one_mul, smul_smul]
  exact (by rw [show (restInv s (restParams ρ) - 1).det = restDet s (restParams ρ) from rfl,
    inv_mul_cancel₀ hD, one_smul])

/-- A field containing the parameters of the rest and the entries of the shift contains `y`. -/
theorem middle_mem (F : IntermediateField k K) (ha : ∀ x, restParams ρ x ∈ F)
    (hU : ∀ i j, pointShift s ρ i j ∈ F) (i j : Fin 2) :
    (ρ (Sum.inl 1) : Matrix (Fin 2) (Fin 2) K) i j ∈ F := by
  have hR := fun i j => formula_mem s F ha (zero_mem F) (zero_mem F) i j
  have hT : ∀ i j, (restInv s (restParams ρ) - 1) i j ∈ F := fun i j =>
    sub_mem (hR i j).1 (by by_cases hij : i = j <;> simp [Matrix.one_apply, hij])
  rw [h.middle_eq_adjugate_mul hD, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  refine mul_mem (inv_mem (hR 0 0).2.1) (sum_mem fun k _ => mul_mem ?_ (hU k j))
  rw [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases k
  exacts [hT 1 1, neg_mem (hT 0 1), neg_mem (hT 1 0), hT 0 0]

/-- The entry `t` of the shift is nonzero. -/
theorem shift_ne_zero : pointShift s ρ 0 1 ≠ 0 := by
  classical
  intro ht
  set S := insert (pointShift s ρ 1 0) (Finset.univ.image (restParams ρ))
  have ha : ∀ x, restParams ρ x ∈ algebraicHull k (S : Set K) := fun x =>
    subset_algebraicHull _ (by simp [S])
  have hw : pointShift s ρ 0 0 ∈ algebraicHull k (S : Set K) := by
    have hδ := (formula_mem s _ ha (zero_mem _) (zero_mem _) 0 0).2.1
    refine mem_algebraicHull_of_quadratic (one_mem _) (zero_mem _) hδ (Or.inl one_ne_zero) ?_
    have h2 := h.pointShift_eq.2
    rw [ht] at h2
    linear_combination -h2
  refine h.not_entriesIn_middle (pointShift s ρ 1 0) (h.middle_mem hD _ ha ?_)
  intro i j
  fin_cases i <;> fin_cases j
  exacts [hw, by simp [ht], subset_algebraicHull _ (by simp),
    h.pointShift_eq.1 ▸ neg_mem hw]

/-- The shift is the parametrised one. -/
theorem conjugatorShift_eq :
    conjugatorShift s (restParams ρ) (pointShift s ρ 0 0) (pointShift s ρ 0 1) =
      pointShift s ρ := by
  have h10 : -(restDet s (restParams ρ) + pointShift s ρ 0 0 ^ 2) / pointShift s ρ 0 1 =
      pointShift s ρ 1 0 := by
    rw [div_eq_iff (h.shift_ne_zero hD)]
    linear_combination h.pointShift_eq.2
  ext i j
  fin_cases i <;> fin_cases j
  exacts [rfl, rfl, h10, h.pointShift_eq.1.symm]

/-- The middle matrix is the parametrised one. -/
theorem middle_eq : (ρ (Sum.inl 1) : Matrix (Fin 2) (Fin 2) K) =
    middle s (restParams ρ) (pointShift s ρ 0 0) (pointShift s ρ 0 1) := by
  rw [middle, h.conjugatorShift_eq hD]
  exact h.middle_eq_adjugate_mul hD

/-- The two entries of the shift cannot be cut down to one parameter. -/
theorem shift_notMem [DecidableEq K] :
    pointShift s ρ 0 0 ∉ algebraicHull k
        ((insert (pointShift s ρ 0 1) (Finset.univ.image (restParams ρ)) : Finset K) : Set K) ∧
      pointShift s ρ 0 1 ∉ algebraicHull k
        ((insert (pointShift s ρ 0 0) (Finset.univ.image (restParams ρ)) : Finset K) : Set K) := by
  constructor <;> intro hmem
  · refine h.not_entriesIn_middle (pointShift s ρ 0 1) fun i j => ?_
    rw [h.middle_eq hD]
    exact (formula_mem s _ (fun x => subset_algebraicHull _ (by simp)) hmem
      (subset_algebraicHull _ (by simp)) i j).2.2.1
  · refine h.not_entriesIn_middle (pointShift s ρ 0 0) fun i j => ?_
    rw [h.middle_eq hD]
    exact (formula_mem s _ (fun x => subset_algebraicHull _ (by simp))
      (subset_algebraicHull _ (by simp)) hmem i j).2.2.1

/-- No denominator of the formulas for `x` vanishes and the discriminant is nonzero. -/
theorem denominators_ne_zero :
    middle s (restParams ρ) (pointShift s ρ 0 0) (pointShift s ρ 0 1) 1 0 ≠ 0 ∧
      middleConj s (restParams ρ) (pointShift s ρ 0 0) (pointShift s ρ 0 1) 0 1 ≠ 0 ∧
      (middleConj s (restParams ρ) (pointShift s ρ 0 0) (pointShift s ρ 0 1) 1 1 -
          middleConj s (restParams ρ) (pointShift s ρ 0 0) (pointShift s ρ 0 1) 0 0) ^ 2 +
        4 * middleConj s (restParams ρ) (pointShift s ρ 0 0) (pointShift s ρ 0 1) 1 0 *
          middleConj s (restParams ρ) (pointShift s ρ 0 0) (pointShift s ρ 0 1) 0 1 ≠ 0 := by
  classical
  set a := restParams ρ
  set w := pointShift s ρ 0 0 with hw
  set t := pointShift s ρ 0 1 with ht'
  set u := pointShift s ρ 1 0
  have ht := h.shift_ne_zero hD
  have hu : u * t = -(restDet s a) - w ^ 2 := by linear_combination -h.pointShift_eq.2
  set T00 := restInv s a 0 0 - 1 with hT00
  set T01 := restInv s a 0 1 with hT01
  set T10 := restInv s a 1 0 with hT10
  set T11 := restInv s a 1 1 - 1 with hT11
  have hδ : restDet s a = T00 * T11 - T01 * T10 := by
    rw [restDet, Matrix.det_fin_two, hT00, hT01, hT10, hT11]
    simp
  have hC : (T00 + 1) * (T11 + 1) - T01 * T10 = 1 := by
    have := ((FreeGroup.lift (paramTuple a) s)⁻¹ : SL(2, K)).2
    rw [Matrix.det_fin_two] at this
    rw [hT00, hT01, hT10, hT11, sub_add_cancel, sub_add_cancel]
    exact this
  set Y := middle s a w t with hY
  set Y' := middleConj s a w t with hY'
  have hYeq : Y = (restDet s a)⁻¹ • !![T11 * w + -T01 * u, T11 * t + -T01 * -w;
      -T10 * w + T00 * u, -T10 * t + T00 * -w] := by
    rw [hY, middle, h.conjugatorShift_eq hD, Matrix.adjugate_fin_two]
    congr 1
    ext i j
    have h11 := h.pointShift_eq.1
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, hT00, hT01, hT10, hT11, hw, ht', h11, u]
  have hY'eq : Y' = Y + pointShift s ρ := by
    have e : pointShift s ρ = (restInv s a - 1) * Y := by
      rw [hY, ← h.middle_eq hD, pointShift, h.restInv_restParams]
    rw [e, hY', middleConj, Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
  have hd := mul_inv_cancel₀ hD
  have hS₀ : ∀ S : Set K, (∀ x, a x ∈ algebraicHull k S) →
      T00 ∈ algebraicHull k S ∧ T01 ∈ algebraicHull k S ∧ T10 ∈ algebraicHull k S ∧
        T11 ∈ algebraicHull k S ∧ restDet s a ∈ algebraicHull k S := fun S ha => by
    have hR := fun i j => formula_mem s _ ha (zero_mem _) (zero_mem _) i j
    exact ⟨sub_mem (hR 0 0).1 (one_mem _), (hR 0 1).1, (hR 1 0).1,
      sub_mem (hR 1 1).1 (one_mem _), (hR 0 0).2.1⟩
  set St : Set K := ((insert t (Finset.univ.image a) : Finset K) : Set K) with hSt
  obtain ⟨m00, m01, m10, m11, mδ⟩ := hS₀ St fun x => subset_algebraicHull _ (by simp [hSt])
  have mt : t ∈ algebraicHull k St := subset_algebraicHull _ (by simp [hSt])
  have nw := (h.shift_notMem hD).1
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have e' : -T00 * w ^ 2 + -T10 * t * w + -T00 * restDet s a = 0 := by
      rw [hYeq] at e
      simp only [Matrix.smul_apply, smul_eq_mul, mul_eq_zero, inv_eq_zero] at e
      have e2 : -T10 * w + T00 * u = 0 := by simpa using e.resolve_left hD
      linear_combination t * e2 - T00 * hu
    refine nw (mem_algebraicHull_of_quadratic (neg_mem m00) (mul_mem (neg_mem m10) mt)
      (mul_mem (neg_mem m00) mδ) ?_ e')
    by_contra! hzero
    refine hD ?_
    rw [hδ, neg_eq_zero.1 hzero.1,
      (mul_eq_zero.1 hzero.2).resolve_right ht |> neg_eq_zero.1]
    ring
  · have e' : (0 : K) * w ^ 2 + T01 * w + (restDet s a + T11) * t = 0 := by
      rw [hY'eq, hYeq] at e
      have e2 : (restDet s a)⁻¹ * (T11 * t + -T01 * -w) + t = 0 := by simpa using e
      linear_combination restDet s a * e2 - (T11 * t + T01 * w) * hd
    by_cases h01 : T01 = 0
    · have e3 : (restDet s a + T11) * t = 0 := by simpa [h01] using e'
      have e4 := (mul_eq_zero.1 e3).resolve_right ht
      refine hD ?_
      have e5 : T00 = 0 := by linear_combination hC - e4 + hδ
      rw [hδ, e5, h01]
      ring
    · exact nw (mem_algebraicHull_of_quadratic (zero_mem _) m01 (mul_mem (add_mem mδ m11) mt)
        (Or.inr h01) e')
  · have htrU : pointShift s ρ 1 1 = -w := h.pointShift_eq.1
    have hdetY : Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0 = 1 := by
      rw [← Matrix.det_fin_two, hY, ← h.middle_eq hD]
      exact (ρ (Sum.inl 1)).2
    have hdetY' : Y' 0 0 * Y' 1 1 - Y' 0 1 * Y' 1 0 = 1 := by
      rw [← Matrix.det_fin_two, hY', middleConj, Matrix.det_mul,
        show (restInv s a).det = 1 from ((FreeGroup.lift (paramTuple a) s)⁻¹ : SL(2, K)).2,
        one_mul, ← h.middle_eq hD]
      exact (ρ (Sum.inl 1)).2
    have htr : Y' 0 0 + Y' 1 1 = Y 0 0 + Y 1 1 := by
      rw [hY'eq, Matrix.add_apply, Matrix.add_apply, htrU]
      ring
    set c := Y 0 0 + Y 1 1 with hc
    have hc4 : c ^ 2 = 4 := by
      linear_combination e - (Y' 0 0 + Y' 1 1 + c) * htr + 4 * hdetY'
    have hcmem : ∀ S : Set K, c ∈ algebraicHull k S := fun S =>
      mem_algebraicHull_of_quadratic (one_mem _) (zero_mem _)
        (show (-4 : K) ∈ algebraicHull k S from neg_mem (natCast_mem _ 4)) (Or.inl one_ne_zero)
        (by linear_combination hc4)
    have e' : T01 * w ^ 2 + (T11 - T00) * t * w +
        (T01 * restDet s a - T10 * t ^ 2 - c * restDet s a * t) = 0 := by
      have e2 : c = (restDet s a)⁻¹ * (T11 * w + -T01 * u) +
          (restDet s a)⁻¹ * (-T10 * t + T00 * -w) := by
        rw [hc, hYeq]; simp
      linear_combination (-(restDet s a) * t) * e2 + T01 * hu
        - (t * (T11 * w + -T01 * u + (-T10 * t + T00 * -w))) * hd
    by_cases hz : T01 = 0 ∧ T11 - T00 = 0
    · have e3 : T10 * t = -(c * restDet s a) := by
        have : (T10 * t + c * restDet s a) * t = 0 := by
          linear_combination -e' + (w ^ 2 + restDet s a) * hz.1 + t * w * hz.2
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_right ht)
      rcases eq_or_ne (2 : K) 0 with h2 | h2
      · have hc0 : c = 0 := by
          refine pow_eq_zero_iff two_ne_zero |>.1 ?_
          linear_combination hc4 + 2 * h2
        have h10 : T10 = 0 := (mul_eq_zero.1 (by simpa [hc0] using e3)).resolve_right ht
        refine hD ?_
        linear_combination hδ - T01 * h10 + hC - T00 * h2 - hz.2 + T10 * hz.1
      have hc0 : c ≠ 0 := fun h0 => mul_ne_zero h2 h2 (by linear_combination -hc4 + c * h0)
      have h10 : T10 ≠ 0 := fun h0 => mul_ne_zero hc0 hD (by linear_combination e3 - t * h0)
      obtain ⟨n00, n01, n10, n11, nδ⟩ := hS₀
        ((insert w (Finset.univ.image a) : Finset K) : Set K)
        fun x => subset_algebraicHull _ (by simp)
      refine (h.shift_notMem hD).2 ?_
      change t ∈ _
      rw [eq_div_of_mul_eq h10 ((mul_comm t T10).trans e3)]
      exact div_mem (neg_mem (mul_mem (hcmem _) nδ)) n10
    · refine nw (mem_algebraicHull_of_quadratic m01 (mul_mem (sub_mem m11 m00) mt) ?_ ?_ e')
      · exact sub_mem (sub_mem (mul_mem m01 mδ) (mul_mem m10 (pow_mem mt 2)))
          (mul_mem (mul_mem (hcmem _) mδ) mt)
      · by_contra! h0
        exact hz ⟨h0.1, (mul_eq_zero.1 h0.2).resolve_right ht⟩

/-- The point is the evaluation of the formulas at a root of the quadric. -/
theorem eval_genericEntry :
    (quadric s (pointParams s ρ)).eval ((ρ (Sum.inl 0) : Matrix (Fin 2) (Fin 2) K) 1 0) = 0 ∧
      ∀ x : (Fin 2 ⊕ τ) × Fin 2 × Fin 2, (genericEntry s (pointParams s ρ) x).eval
        ((ρ (Sum.inl 0) : Matrix (Fin 2) (Fin 2) K) 1 0) =
          (ρ x.1 : Matrix (Fin 2) (Fin 2) K) x.2.1 x.2.2 := by
  obtain ⟨h10, h01, -⟩ := h.denominators_ne_zero hD
  set X₀ := (ρ (Sum.inl 0) : Matrix (Fin 2) (Fin 2) K)
  set Y := middle s (restParams ρ) (pointShift s ρ 0 0) (pointShift s ρ 0 1) with hY
  set Y' := middleConj s (restParams ρ) (pointShift s ρ 0 0) (pointShift s ρ 0 1) with hY'
  have hrel : X₀ * Y = Y' * X₀ := by
    rw [hY', middleConj, ← hY, hY, ← h.middle_eq hD, h.restInv_restParams,
      ← SpecialLinearGroup.coe_mul, h.left_mul_middle, SpecialLinearGroup.coe_mul,
      SpecialLinearGroup.coe_mul]
  have r00 := congrFun (congrFun hrel 0) 0
  have r10 := congrFun (congrFun hrel 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at r00 r10
  have hdet : X₀ 0 0 * X₀ 1 1 - X₀ 0 1 * X₀ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact (ρ (Sum.inl 0)).2
  have e01 : (Y 1 0)⁻¹ * (Y' 0 0 * X₀ 0 0 - X₀ 0 0 * Y 0 0 + Y' 0 1 * X₀ 1 0) = X₀ 0 1 := by
    rw [inv_mul_eq_iff_eq_mul₀ h10]; linear_combination -r00
  have e11 : (Y 1 0)⁻¹ * (Y' 1 0 * X₀ 0 0 + (Y' 1 1 - Y 0 0) * X₀ 1 0) = X₀ 1 1 := by
    rw [inv_mul_eq_iff_eq_mul₀ h10]; linear_combination -r10
  constructor
  · have e : quadricLinear s (restParams ρ) (pointShift s ρ 0 0) (pointShift s ρ 0 1) (X₀ 0 0) *
        Y' 0 1 = (Y' 1 1 - Y' 0 0) * X₀ 0 0 := div_mul_cancel₀ _ h01
    have e' : quadricConst s (restParams ρ) (pointShift s ρ 0 0) (pointShift s ρ 0 1) (X₀ 0 0) *
        Y' 0 1 = Y' 1 0 * X₀ 0 0 ^ 2 - Y 1 0 := div_mul_cancel₀ _ h01
    simp only [quadric, pointParams, Sum.elim_inr, Sum.elim_comp_inl, Matrix.cons_val,
      eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    refine (mul_eq_zero.1 ?_).resolve_right h01
    linear_combination -X₀ 1 0 * e - e' - X₀ 1 0 * r00 + X₀ 0 0 * r10 - Y 1 0 * hdet
  · rintro ⟨i | i, j, k⟩
    · fin_cases i
      · simp only [genericEntry, pointParams, Sum.elim_inr, Sum.elim_comp_inl, Matrix.cons_val,
          leftMatrix]
        fin_cases j <;> fin_cases k
        exacts [by simp [X₀], by simpa using e01, by simp [X₀], by simpa using e11]
      · simp only [genericEntry, pointParams, Sum.elim_inr, Sum.elim_comp_inl, Matrix.cons_val,
          eval_C]
        exact (congrFun (congrFun (h.middle_eq hD) j) k).symm
    · simp only [genericEntry, pointParams, Sum.elim_comp_inl, eval_C, h.paramTuple_restParams]

omit h hD [Algebra k K] in
/-- The parameters of a point are no more than `3 m + 3`. -/
theorem card_image_pointParams [DecidableEq K] :
    (Finset.univ.image (pointParams s ρ)).card ≤ 3 * Fintype.card τ + 3 :=
  Finset.card_image_le.trans (by simp [mul_comm])

/-- A field in which the parameters are algebraic has all entries algebraic. -/
theorem tupleIn_of_params {S : Set K} (hS : ∀ x, pointParams s ρ x ∈ algebraicHull k S) :
    TupleIn k S ρ := by
  obtain ⟨hq, hent⟩ := h.eval_genericEntry hD
  have hqmem : (ρ (Sum.inl 0) : Matrix (Fin 2) (Fin 2) K) 1 0 ∈ algebraicHull k S := by
    refine mem_algebraicHull_of_isRoot (p := quadric s (pointParams s ρ)) ?_
      (fun n => (coeff_mem s _ hS n (Sum.inl 0, 0, 0)).1) hq
    intro e
    have := congrArg (fun r : K[X] => r.coeff 2) e
    simp [quadric] at this
  intro i a b
  rw [← hent (i, a, b), Polynomial.eval_eq_sum]
  exact sum_mem fun n _ => mul_mem (coeff_mem s _ hS n (i, a, b)).2 (pow_mem hqmem n)

/-- The parameters of a point are algebraically independent. -/
theorem algebraicIndependent_pointParams : AlgebraicIndependent k (pointParams s ρ) := by
  classical
  set S := Finset.univ.image (pointParams s ρ)
  have hS : TupleIn k (S : Set K) ρ := h.tupleIn_of_params hD fun x =>
    subset_algebraicHull _ (by simp [S])
  have hle := h.le_card hS
  have hind := algebraicIndependent_of_algebraicHull_eq_top (h.hull_eq_top _ hS)
    ((Nat.cast_le.2 card_image_pointParams).trans h.le_trdeg)
  have hinj : Function.Injective (pointParams s ρ) := by
    have h1 : (Finset.univ.image (pointParams s ρ)).card = Finset.univ.card :=
      le_antisymm Finset.card_image_le (by simpa [mul_comm] using hle)
    exact fun x y hxy => (Finset.card_image_iff.1 h1) (by simp) (by simp) hxy
  exact hind.comp (fun x => (⟨pointParams s ρ x, by simp [S]⟩ : S)) fun x y hxy =>
    hinj (congrArg Subtype.val hxy)

/-- The quadric has no root in the field of the parameters. -/
theorem eval_quadric_ne_zero {r : K}
    (hr : r ∈ IntermediateField.adjoin k (Set.range (pointParams s ρ))) :
    (quadric s (pointParams s ρ)).eval r ≠ 0 := by
  classical
  obtain ⟨h10, h01, hdisc⟩ := h.denominators_ne_zero hD
  set a := restParams ρ
  set w := pointShift s ρ 0 0
  set t := pointShift s ρ 0 1
  set p := (ρ (Sum.inl 0) : Matrix (Fin 2) (Fin 2) K) 0 0
  set S : Finset K := insert w (insert t (Finset.univ.image a)) with hS
  set F : IntermediateField k K := IntermediateField.adjoin k (S : Set K)
  have hF : ∀ {x}, x ∈ S → x ∈ F := fun hx => IntermediateField.subset_adjoin k _ hx
  have hmem := fun i j => formula_mem s F (a := a) (w := w) (t := t)
    (fun x => hF (by simp [hS])) (hF (by simp [hS])) (hF (by simp [hS])) i j
  set Y := middle s a w t
  set Y' := middleConj s a w t
  have hp : Transcendental F p := by
    intro halg
    have hpm : p ∈ algebraicHull k (S : Set K) := mem_algebraicHull.2 halg
    have hT : TupleIn k (S : Set K) ρ := h.tupleIn_of_params hD fun x => by
      rcases x with x | x
      · exact subset_algebraicHull _ (by simp [pointParams, hS, a])
      · fin_cases x
        exacts [subset_algebraicHull _ (by simp [pointParams, hS, w]),
          subset_algebraicHull _ (by simp [pointParams, hS, t]), hpm]
    have h1 := h.le_card hT
    rw [hS] at h1
    have h2 : (Finset.univ.image a).card ≤ 3 * Fintype.card τ := card_image_restParams
    have h3 := Finset.card_insert_le w (insert t (Finset.univ.image a))
    have h4 := Finset.card_insert_le t (Finset.univ.image a)
    omega
  intro he
  let L : F := ⟨(Y' 1 1 - Y' 0 0) / Y' 0 1,
    div_mem (sub_mem (hmem 1 1).2.2.2 (hmem 0 0).2.2.2) (hmem 0 1).2.2.2⟩
  let M : F := ⟨Y' 1 0 / Y' 0 1, div_mem (hmem 1 0).2.2.2 (hmem 0 1).2.2.2⟩
  let N : F := ⟨-(Y 1 0 / Y' 0 1), neg_mem (div_mem (hmem 1 0).2.2.1 (hmem 0 1).2.2.2)⟩
  have hpv : p ∈ IntermediateField.adjoin F {p} := IntermediateField.mem_adjoin_simple_self F p
  have hrF : r ∈ IntermediateField.adjoin F {p} := by
    refine (show IntermediateField.adjoin k (Set.range (pointParams s ρ)) ≤
      (IntermediateField.adjoin F {p}).restrictScalars k from ?_) hr
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    change pointParams s ρ x ∈ IntermediateField.adjoin F {p}
    have hFle : ∀ {y}, y ∈ F → y ∈ IntermediateField.adjoin F {p} := fun {y} hy =>
      IntermediateField.algebraMap_mem (IntermediateField.adjoin F {p}) ⟨y, hy⟩
    rcases x with x | x
    · exact hFle (hF (by simp [pointParams, hS, a]))
    · fin_cases x
      exacts [hFle (hF (by simp [pointParams, hS, w])), hFle (hF (by simp [pointParams, hS, t])),
        hpv]
  have hdisc' : L ^ 2 + 4 * M ≠ 0 := fun e => by
    refine hdisc ?_
    have e0 : ((Y' 1 1 - Y' 0 0) / Y' 0 1) ^ 2 + 4 * (Y' 1 0 / Y' 0 1) = 0 :=
      congrArg Subtype.val e
    field_simp at e0
    linear_combination e0
  have hN : N ≠ 0 := fun e =>
    div_ne_zero h10 h01 (neg_eq_zero.1 (congrArg Subtype.val e : -(Y 1 0 / Y' 0 1) = 0))
  refine mul_self_ne_of_transcendental hp hdisc' hN hrF ?_
  simp only [quadric, pointParams, Sum.elim_inr, Sum.elim_comp_inl, Matrix.cons_val,
    eval_sub, eval_pow, eval_X, eval_mul, eval_C, quadricLinear, quadricConst] at he
  simp only [L, M, N]
  linear_combination he

end IsFullPoint

end Canon.CharacterVariety.Relator
