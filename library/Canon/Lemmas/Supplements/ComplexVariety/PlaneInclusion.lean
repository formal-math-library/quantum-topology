/-
The punctured plane as an open part of the projective plane.
-/
import Canon.Lemmas.Supplements.ComplexVariety.HomogeneousCoord
import Canon.Lemmas.Supplements.ComplexVariety.PuncturedPlane
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.PuncturedLine
import Canon.Lemmas.FurtherNotions.WeightFiltration.ProjectiveIrreducible

/-!
# The punctured plane in the projective plane

The punctured plane is the projective plane without a line and a point outside of the line.  Its
regular functions are those of the projective plane there.

## Main definitions

* `Supplements.planeInclusion`: the point `(1 : x : y)` of the projective plane.

## Main results

* `Supplements.injective_planeInclusion`, `Supplements.range_planeInclusion`: it is injective,
  and the points that it takes.
* `Supplements.isRegularAt_comp_planeInclusion`: the regular functions.
-/

open FurtherTheory Module Module.Grassmannian MvPolynomial FurtherNotions Set
  FurtherNotions.ComplexVariety FurtherNotions.WeightFiltration

namespace Supplements

attribute [local instance] Grassmannian.classicalTopology

/-- The point `(1 : x : y)` of the projective plane. -/
noncomputable def planeInclusion (v : PuncturedPlane) : Points 3 :=
  ⟨(exists_homogeneousCoord_eq (x := ![1, v.1 0, v.1 1]) fun h =>
    one_ne_zero (congrFun h 0)).choose, mem_univ _⟩

theorem isCoframe_planeInclusion (v : PuncturedPlane) :
    (planeInclusion v).1.1.IsCoframe (rowForm fun _ => ![1, v.1 0, v.1 1]) :=
  (exists_homogeneousCoord_eq (x := ![1, v.1 0, v.1 1]) fun h =>
    one_ne_zero (congrFun h 0)).choose_spec

/-- The homogeneous coordinates of a point `(1 : x : y)`. -/
theorem homogeneousCoord_planeInclusion {v : PuncturedPlane} {φ}
    (hφ : (planeInclusion v).1.1.IsCoframe φ) : homogeneousCoord φ 0 ≠ 0 ∧
      ∀ i : Fin 2, homogeneousCoord φ 0 * v.1 i = homogeneousCoord φ i.succ := by
  obtain ⟨c, hc⟩ := exists_homogeneousCoord_eq_smul (isCoframe_planeInclusion v) hφ
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact homogeneousCoord_ne_zero hφ (by rw [hc, zero_smul])
  rw [hc, homogeneousCoord_rowForm]
  exact ⟨by simpa using hc0, by simp [Fin.forall_fin_two]⟩

/-- A point is `(1 : x : y)` when its homogeneous coordinates are proportional to these. -/
theorem eq_planeInclusion {W : Points 3} {φ} (hφ : W.1.1.IsCoframe φ) {v : PuncturedPlane}
    (h : ∀ i : Fin 2, homogeneousCoord φ 0 * v.1 i = homogeneousCoord φ i.succ) :
    planeInclusion v = W := by
  refine Subtype.ext (eq_of_homogeneousCoord_eq_smul hφ (isCoframe_planeInclusion v)
    (c := homogeneousCoord φ 0) ?_).symm
  rw [homogeneousCoord_rowForm]
  ext i
  fin_cases i
  · simp
  · simpa using (h 0).symm
  · simpa using (h 1).symm

/-- Different points of the plane have different points `(1 : x : y)`. -/
theorem injective_planeInclusion : Function.Injective planeInclusion := fun v w h => by
  obtain ⟨c, hc⟩ := exists_homogeneousCoord_eq_smul (isCoframe_planeInclusion v)
    (h ▸ isCoframe_planeInclusion w)
  simp only [homogeneousCoord_rowForm] at hc
  have h0 : c = 1 := by simpa using (congrFun hc 0).symm
  subst h0
  ext i
  fin_cases i
  · simpa using (congrFun hc 1).symm
  · simpa using (congrFun hc 2).symm

/-- **The punctured plane is the projective plane without the line `x₀ = 0` and the point
`x₁ = x₂ = 0`.** -/
theorem range_planeInclusion : range planeInclusion = {W | W.1 ∉ hypersurface (X 0) ∧
    ¬ (W.1 ∈ hypersurface (X 1) ∧ W.1 ∈ hypersurface (X 2))} := by
  ext W
  obtain ⟨φ, hφ⟩ := exists_isCoframe W.1.1
  simp only [mem_ofPred_eq, mem_hypersurface_iff (isHomogeneous_X _ _) hφ, eval_X]
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨h0, hv⟩ := homogeneousCoord_planeInclusion hφ
    refine ⟨h0, fun h => v.2 (funext fun i => mul_left_cancel₀ h0 ((hv i).trans ?_))⟩
    fin_cases i
    · simpa using h.1
    · simpa using h.2
  · rintro ⟨h0, h⟩
    refine ⟨⟨fun i => homogeneousCoord φ i.succ / homogeneousCoord φ 0, fun hv => h ?_⟩,
      eq_planeInclusion hφ fun i => mul_div_cancel₀ _ h0⟩
    simpa [funext_iff, Fin.forall_fin_two, h0] using hv

/-- A polynomial in the coordinates of the plane, made homogeneous. -/
theorem exists_eval_eq_pow_mul (R : MvPolynomial (Fin 2) ℂ) :
    ∃ (N : ℕ) (R' : MvPolynomial (Fin 3) ℂ), ∀ (x : Fin 3 → ℂ) (v : Fin 2 → ℂ),
      (∀ i : Fin 2, x 0 * v i = x i.succ) → eval x R' = x 0 ^ N * eval v R := by
  induction R using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨N, P', hP⟩ := hP
    obtain ⟨N', Q', hQ⟩ := hQ
    refine ⟨N + N', X 0 ^ N' * P' + X 0 ^ N * Q', fun x v h => ?_⟩
    simp only [map_add, map_mul, map_pow, eval_X, hP x v h, hQ x v h]
    ring
  | mul_X P i hP =>
    obtain ⟨N, P', hP⟩ := hP
    refine ⟨N + 1, P' * X i.succ, fun x v h => ?_⟩
    simp only [map_mul, eval_X, hP x v h, ← h i]
    ring

/-- **The regular functions of the punctured plane are those of the projective plane there.** -/
theorem isRegularAt_comp_planeInclusion (h : IsZariskiClosedPair (Points 3)) {z : Points 3 → ℂ}
    {v : PuncturedPlane} : puncturedPlane.IsRegularAt (z ∘ planeInclusion) v ↔
      (ComplexVariety.ofPair h).IsRegularAt z (planeInclusion v) := by
  rw [isRegularAt_puncturedPlane, isRegularAt_ofPair]
  constructor
  · rintro ⟨P, Q, hQ, hz⟩
    obtain ⟨N, P', hP'⟩ := exists_eval_eq_pow_mul P
    obtain ⟨N', Q', hQ'⟩ := exists_eval_eq_pow_mul Q
    obtain ⟨i, hi⟩ := Function.ne_iff.1 v.2
    let k (j : Fin 3) : (Fin 1 → Fin 3 → ℂ) ⊕ (Fin 0 → Fin 3 → ℂ) := .inl fun _ => Pi.single j 1
    have key (φ ψ) (R : MvPolynomial (Fin 3) ℂ) :
        eval (pairCoord φ ψ) (rename k R) = eval (homogeneousCoord φ) R := by
      rw [eval_rename]
      exact congrArg (eval · R) (funext fun j => (homogeneousCoord_eq_pluckerCoord φ j).symm)
    refine ⟨rename k (X 0 * X i.succ * (X 0 ^ N' * P')), rename k (X 0 * X i.succ * (X 0 ^ N * Q')),
      fun φ ψ hφ _ => ?_, fun W φ ψ hφ _ => ?_⟩
    · obtain ⟨h0, hv⟩ := homogeneousCoord_planeInclusion hφ
      simp only [key, map_mul, map_pow, eval_X, hQ' _ _ hv, ← hv i]
      exact mul_ne_zero (mul_ne_zero h0 (mul_ne_zero h0 hi))
        (mul_ne_zero (pow_ne_zero _ h0) (mul_ne_zero (pow_ne_zero _ h0) hQ))
    · simp only [key, map_mul, map_pow, eval_X]
      by_cases h0 : homogeneousCoord φ 0 = 0
      · simp [h0]
      by_cases h1 : homogeneousCoord φ i.succ = 0
      · simp [h1]
      let y : PuncturedPlane := ⟨fun i => homogeneousCoord φ i.succ / homogeneousCoord φ 0,
        fun hy => div_ne_zero h1 h0 (congrFun hy i)⟩
      have hy (i : Fin 2) : homogeneousCoord φ 0 * y.1 i = homogeneousCoord φ i.succ :=
        mul_div_cancel₀ _ h0
      rw [hP' _ _ hy, hQ' _ _ hy, ← hz y, Function.comp_apply, eq_planeInclusion hφ hy]
      ring
  · rintro ⟨P, Q, hQ, hz⟩
    obtain ⟨P', hP'⟩ := exists_eval_homogeneousCoord P
    obtain ⟨Q', hQ'⟩ := exists_eval_homogeneousCoord Q
    have key (R : MvPolynomial (Fin 3) ℂ) (v : PuncturedPlane) :
        eval v.1 (bind₁ ![1, X 0, X 1] R) =
          eval (homogeneousCoord (rowForm fun _ => ![1, v.1 0, v.1 1])) R := by
      rw [homogeneousCoord_rowForm]
      refine (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (eval · R) (funext fun i => ?_))
      fin_cases i <;> simp
    refine ⟨bind₁ ![1, X 0, X 1] P', bind₁ ![1, X 0, X 1] Q', ?_, fun y => ?_⟩
    · rw [key, hQ' _ 0]
      exact hQ _ _ (isCoframe_planeInclusion v) (isCoframe_fin_zero _ 0)
    · rw [key, key, hP' _ 0, hQ' _ 0]
      exact hz _ _ _ (isCoframe_planeInclusion y) (isCoframe_fin_zero _ 0)

end Supplements
