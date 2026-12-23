/-
The Hodge star between functions and three-forms, and on two-forms, in dimension three.
-/
import Canon.Lemmas.Manifold.HodgeStarTopForms
import Mathlib.LinearAlgebra.Orientation

/-!
# Inverting the Hodge star in dimension three

On an oriented Riemannian three-manifold the stars of functions and of three-forms are inverse to
each other, and the star of two-forms is injective.

## Main results

* `Manifold.hodgeStar_hodgeStar_function`, `Manifold.hodgeStar_hodgeStar_volume`.
* `Manifold.eq_zero_of_hodgeStar_two_form_eq_zero`.
-/

open Module
open scoped RealInnerProductSpace Manifold ContDiff Bundle

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
  (o : Orientation I M) (h3 : finrank ℝ E = 3)

/-- Every tangent space of an oriented Riemannian three-manifold has a positively oriented
orthonormal basis. -/
theorem exists_orthonormal_oriented_basis (x : M) :
    ∃ B : Basis (Fin 3) ℝ (TangentSpace I x),
      (∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0) ∧
        (B.reindex (finCongr h3.symm)).orientation = o.toFun x := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : NeZero (finrank ℝ E) := ⟨by omega⟩
  let e : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) :=
    ((stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
      (finCongr (show finrank ℝ (TangentSpace I x) = finrank ℝ E from rfl))).adjustToOrientation
        (o.toFun x)
  refine ⟨(e.reindex (finCongr h3)).toBasis, fun i j => ?_, ?_⟩
  · change ⟪(e.reindex (finCongr h3)).toBasis i, (e.reindex (finCongr h3)).toBasis j⟫ = _
    rw [OrthonormalBasis.coe_toBasis, OrthonormalBasis.inner_eq_ite]
  · have h : (e.reindex (finCongr h3)).toBasis.reindex (finCongr h3.symm) = e.toBasis :=
      Basis.eq_of_apply_eq fun i => by simp
    rw [h]
    exact OrthonormalBasis.orientation_adjustToOrientation _ _

/-- The star of a function is the function times the volume form. -/
theorem hodgeStar_function_apply (f : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] V) (x : M)
    (B : Basis (Fin 3) ℝ (TangentSpace I x))
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0)
    (ho : (B.reindex (finCongr h3.symm)).orientation = o.toFun x) :
    hodgeStar g o 3 f x ![B 0, B 1, B 2] = f x ![] := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have h : 3 + 0 = finrank ℝ E := h3.symm
  have hvol := volumeFormL_orthonormalBasis_eq_one g o h3 B hB ho (m := 3 + 0) h rfl
  change (o.toFun x).hodgeStar 3 (f x) ![B 0, B 1, B 2] = f x ![]
  have h1 : (o.toFun x).hodgeStar 3 (f x) = ((0 : ℕ).factorial : ℝ)⁻¹ •
      ∑ t : Fin 0 → Fin (finrank ℝ (TangentSpace I x)),
        (((o.toFun x).volumeFormL h).iteratedCurryLeft
          (stdOrthonormalBasis ℝ (TangentSpace I x) ∘ t)).smulRight
          (f x (stdOrthonormalBasis ℝ (TangentSpace I x) ∘ t)) := dif_pos h
  rw [h1, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
    Fintype.sum_unique, ContinuousAlternatingMap.smulRight_apply, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul]
  have hB' : (B ∘ Fin.cast rfl : Fin (3 + 0) → TangentSpace I x) = ![B 0, B 1, B 2] := by
    funext t
    fin_cases t <;> rfl
  rw [hB'] at hvol
  change (o.toFun x).volumeFormL h ![B 0, B 1, B 2] • f x _ = f x ![]
  rw [hvol, one_smul]
  congr 1
  exact Subsingleton.elim _ _

include h3 in
/-- The star of the star of a function is the function. -/
theorem hodgeStar_hodgeStar_function (f : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] V) :
    hodgeStar g o 0 (hodgeStar g o (k := 0) 3 f) = f := by
  funext x
  ext v
  obtain ⟨B, hB, ho⟩ := exists_orthonormal_oriented_basis g o h3 x
  rw [Subsingleton.elim v ![], hodgeStar_three_form_apply_orthonormal_basis g o h3 B hB ho,
    hodgeStar_function_apply g o h3 f x B hB ho]

include h3 in
/-- A three-form with star zero is zero. -/
theorem eq_zero_of_hodgeStar_volume_eq_zero {b : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] V}
    (hb : hodgeStar g o 0 b = 0) : b = 0 := by
  funext x
  obtain ⟨B, hB, ho⟩ := exists_orthonormal_oriented_basis g o h3 x
  have h0 : b x ![B 0, B 1, B 2] = 0 := by
    rw [← hodgeStar_three_form_apply_orthonormal_basis g o h3 B hB ho b, hb]
    rfl
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    (Basis.ext_alternating B fun v hv => ?_)
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv)
  have h1 := (b x).toAlternatingMap.map_perm ![B 0, B 1, B 2] σ
  have h2 : (![B 0, B 1, B 2] ∘ σ : Fin 3 → TangentSpace I x) = fun i => B (v i) := by
    funext i
    have hk : ∀ k : Fin 3, ![B 0, B 1, B 2] k = B k := fun k => by fin_cases k <;> rfl
    exact hk (v i)
  rw [h2] at h1
  refine h1.trans ?_
  rw [show (b x).toAlternatingMap ![B 0, B 1, B 2] = 0 from h0, smul_zero]
  rfl

include h3 in
/-- The star of the star of a three-form is the form. -/
theorem hodgeStar_hodgeStar_volume (b : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] V) :
    hodgeStar g o 3 (hodgeStar g o (k := 3) 0 b) = b :=
  sub_eq_zero.mp (eq_zero_of_hodgeStar_volume_eq_zero g o h3
    (by rw [map_sub, hodgeStar_hodgeStar_function g o h3, sub_self]))

include h3 in
/-- A two-form with star zero is zero. -/
theorem eq_zero_of_hodgeStar_two_form_eq_zero {a : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] V}
    (ha : hodgeStar g o 1 a = 0) : a = 0 := by
  funext x
  obtain ⟨B, hB, ho⟩ := exists_orthonormal_oriented_basis g o h3 x
  have h0 : ∀ i : Fin 3, a x ![B (i + 1), B (i + 2)] = 0 := fun i => by
    rw [← hodgeStar_two_form_apply_orthonormal_basis g o h3 B hB ho a i, ha]
    rfl
  have hsw : ∀ p q, a x ![q, p] = -a x ![p, q] := fun p q => by
    have h5 := (a x).toAlternatingMap.map_swap ![p, q] (show (0 : Fin 2) ≠ 1 by decide)
    rw [show ![p, q] ∘ Equiv.swap (0 : Fin 2) 1 = ![q, p] from
      funext fun t => by fin_cases t <;> rfl] at h5
    exact h5
  have e1 : ∀ i : Fin 3, i + 2 + 1 = i := by decide
  have e2 : ∀ i : Fin 3, i + 2 + 2 = i + 1 := by decide
  have e3 : ∀ i j : Fin 3, i ≠ j → j = i + 1 ∨ i = j + 1 := by decide
  have h1 : ∀ i j : Fin 3, i ≠ j → a x ![B i, B j] = 0 := fun i j hij => by
    rcases e3 i j hij with rfl | rfl
    · have h := h0 (i + 2)
      rwa [e1, e2] at h
    · have h := h0 (j + 2)
      rw [e1, e2] at h
      rw [hsw (B j) (B (j + 1)), h, neg_zero]
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    (Basis.ext_alternating B fun v hv => ?_)
  have h2 : (fun i => B (v i)) = ![B (v 0), B (v 1)] := funext fun t => by fin_cases t <;> rfl
  rw [h2]
  exact h1 _ _ fun h => absurd (hv h) (by decide)

end Manifold

end
