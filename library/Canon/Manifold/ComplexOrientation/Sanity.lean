import Canon.Manifold.ComplexOrientation
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Tests for the complex orientation

On `ℂ^m` the constant orientation of the basis `e₁, i e₁, …, e_m, i e_m` is the complex one and
its opposite is not; there is at most one.  In dimension two that basis is
`e₁, i e₁, e₂, i e₂`, and the orientation of a basis is that of the complex structure exactly when
its determinant in this basis is positive.  Every complex basis gives the same orientation, the
coordinate changes of a complex manifold preserve it, and so every complex manifold has one.  The
lists `e₁, -i e₁` and `e₁, e₂, i e₁, i e₂` are negative.
-/

namespace Manifold.ComplexOrientationSanity

open scoped Manifold ContDiff
open Complex (I)

noncomputable section

/-- The constant orientation of the real basis is complex and its opposite is not. -/
theorem isComplexOrientation_ofModel (m : ℕ) :
    IsComplexOrientation m (X := EuclideanSpace ℂ (Fin m))
        (Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) (complexRealBasis m).orientation) ∧
      ¬ IsComplexOrientation m (X := EuclideanSpace ℂ (Fin m))
        (-Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℂ (Fin m))
          (complexRealBasis m).orientation) :=
  ⟨fun _ => rfl, fun h => Module.Ray.ne_neg_self _ (h 0).symm⟩

/-- A complex manifold has at most one complex orientation. -/
theorem isComplexOrientation_unique {m : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℂ (Fin m)) X]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) ω X]
    {o o' : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) X}
    (h : IsComplexOrientation m o) (h' : IsComplexOrientation m o') (x : X) :
    o.toFun x = o'.toFun x :=
  (h x).trans (h' x).symm

/-- In dimension two the basis is `e₁, i e₁, e₂, i e₂`. -/
theorem complexRealBasis_two (i : Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)))) :
    complexRealBasis 2 i =
      ![EuclideanSpace.single (0 : Fin 2) (1 : ℂ), EuclideanSpace.single (0 : Fin 2) I,
        EuclideanSpace.single (1 : Fin 2) (1 : ℂ), EuclideanSpace.single (1 : Fin 2) I]
        (Fin.cast (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin]) i) := by
  have e : Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 4 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  have hi : (i : ℕ) < 4 := e ▸ i.isLt
  rcases i with ⟨k, hk⟩
  interval_cases k <;>
  · simp [complexRealBasis, finProdFinEquiv, Fin.divNat, Fin.modNat]
    try ext j; fin_cases j <;> simp

/-- In dimension one the basis is `1, i`. -/
theorem complexRealBasis_one (i : Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin 1)))) :
    complexRealBasis 1 i = EuclideanSpace.single (0 : Fin 1) (![1, I]
      (Fin.cast (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin]) i)) := by
  have e : Module.finrank ℝ (EuclideanSpace ℂ (Fin 1)) = 2 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  rcases i with ⟨k, hk⟩
  have : k < 2 := e ▸ hk
  interval_cases k <;>
  · simp [complexRealBasis, finProdFinEquiv, Fin.divNat, Fin.modNat]
    try ext j; fin_cases j; simp

/-- A basis has the orientation of the complex structure exactly when its determinant in
`e₁, i e₁, …` is positive. -/
theorem orientation_eq_iff {m : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℂ (Fin m)) X]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) ω X]
    {o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) X}
    (h : IsComplexOrientation m o) (x : X)
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin m)))) ℝ
      (EuclideanSpace ℂ (Fin m))) :
    o.toFun x = b.orientation ↔ 0 < (complexRealBasis m).det b := by
  rw [h x]
  exact Module.Basis.orientation_eq_iff_det_pos (complexRealBasis m) b

/-- A complex linear automorphism carries the orientation of `e₁, i e₁, …` to itself, its real
determinant being the square of the absolute value of the complex one. -/
theorem orientation_map_restrictScalars {m : ℕ}
    (L : EuclideanSpace ℂ (Fin m) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m)) :
    _root_.Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin m))))
        (L.restrictScalars ℝ) (complexRealBasis m).orientation =
      (complexRealBasis m).orientation := by
  rw [← Module.Basis.orientation_map]
  refine ((complexRealBasis m).orientation_eq_iff_det_pos _).2 ?_ |>.symm
  rw [Module.Basis.coe_map, ← LinearEquiv.coe_coe, Module.Basis.det_comp, Module.Basis.det_self,
    mul_one]
  show 0 < LinearMap.det (L.toLinearMap.restrictScalars ℝ)
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, Complex.normSq_pos]
  exact (LinearEquiv.isUnit_det' L).ne_zero

/-- The choice of the standard basis is harmless: for every complex basis `b` the real basis
`b₁, i b₁, …, b_m, i b_m` gives the same orientation. -/
theorem orientation_of_complexBasis {m : ℕ}
    (b : Module.Basis (Fin m) ℂ (EuclideanSpace ℂ (Fin m))) :
    ((complexRealBasis m).map
        (((EuclideanSpace.basisFun (Fin m) ℂ).toBasis.equiv b (Equiv.refl _)).restrictScalars
          ℝ)).orientation = (complexRealBasis m).orientation ∧
      ∀ i : Fin m, (EuclideanSpace.basisFun (Fin m) ℂ).toBasis.equiv b (Equiv.refl _)
          (I • EuclideanSpace.single i (1 : ℂ)) = I • b i := by
  refine ⟨(Module.Basis.orientation_map _ _).trans (orientation_map_restrictScalars _),
    fun i => ?_⟩
  rw [map_smul, show EuclideanSpace.single i (1 : ℂ) =
    (EuclideanSpace.basisFun (Fin m) ℂ).toBasis i by simp, Module.Basis.equiv_apply]
  rfl

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℂ (Fin m)) X]
  [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) ω X]

/-- The real derivative of a change of holomorphic coordinates is the complex one. -/
theorem tangentCoordChange_eq_complex {x y z : X}
    (h : z ∈ (extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) x).source ∩
      (extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) y).source)
    (v : EuclideanSpace ℂ (Fin m)) :
    tangentCoordChange 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) x y z v =
      tangentCoordChange 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) x y z v := by
  have hℝ := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, EuclideanSpace ℂ (Fin m))) h
  have hℂ := (hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ, EuclideanSpace ℂ (Fin m)))
    (x := x) (y := y) (z := z) (by simpa using h)).restrictScalars ℝ
  simp only [modelWithCornersSelf_coe, Set.range_id, hasFDerivWithinAt_univ] at hℝ hℂ
  exact DFunLike.congr_fun (hℝ.unique hℂ) v

/-- The change of coordinates between the charts at two nearby points carries the complex
orientation to itself, so every complex manifold has a complex orientation. -/
theorem exists_isComplexOrientation :
    ∃ o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) X, IsComplexOrientation m o := by
  refine ⟨⟨fun _ => (complexRealBasis m).orientation, fun x₀ => ?_⟩, fun _ => rfl⟩
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℂ, EuclideanSpace ℂ (Fin m))) x₀] with x hx
  have hx' := mem_extChartAt_source (I := 𝓘(ℂ, EuclideanSpace ℂ (Fin m))) x
  let L : EuclideanSpace ℂ (Fin m) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m) :=
    LinearEquiv.ofLinearMap (tangentCoordChange 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) x x₀ x).toLinearMap
      (tangentCoordChange 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) x₀ x x).toLinearMap
      (LinearMap.ext fun v =>
        (tangentCoordChange_comp ⟨⟨hx, hx'⟩, hx⟩).trans (tangentCoordChange_self hx))
      (LinearMap.ext fun v =>
        (tangentCoordChange_comp ⟨⟨hx', hx⟩, hx'⟩).trans (tangentCoordChange_self hx'))
  refine ⟨L.restrictScalars ℝ, fun v => ?_, orientation_map_restrictScalars L⟩
  exact (tangentCoordChange_eq_complex
    ⟨mem_extChartAt_source x, by simpa using hx⟩ v).symm

/-- In dimension one the conjugate basis `e₁, -i e₁` is not positive. -/
theorem det_conjugate_one :
    (complexRealBasis 1).det (fun i : Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin 1))) =>
      if (i : ℕ) = 0 then EuclideanSpace.single (0 : Fin 1) (1 : ℂ)
      else -EuclideanSpace.single (0 : Fin 1) I) = -1 := by
  have e : Module.finrank ℝ (EuclideanSpace ℂ (Fin 1)) = 2 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  have hb : (fun i : Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin 1))) =>
      if (i : ℕ) = 0 then EuclideanSpace.single (0 : Fin 1) (1 : ℂ)
      else -EuclideanSpace.single (0 : Fin 1) I) =
      fun i : Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin 1))) =>
        (if (i : ℕ) = 0 then (1 : ℝ) else -1) • complexRealBasis 1 i := by
    funext i
    rcases i with ⟨k, hk⟩
    have : k < 2 := e ▸ hk
    interval_cases k <;>
      · simp [complexRealBasis, finProdFinEquiv, Fin.divNat, Fin.modNat]
        try ext j; fin_cases j; simp
  rw [hb, AlternatingMap.map_smul_univ, Module.Basis.det_self, smul_eq_mul, mul_one]
  refine (Fintype.prod_equiv (finCongr e) _ (fun k : Fin 2 => if (k : ℕ) = 0 then (1 : ℝ) else -1)
    fun _ => rfl).trans ?_
  simp [Fin.prod_univ_two]

/-- In dimension two the list `e₁, e₂, i e₁, i e₂` is not positive. -/
theorem det_grouped_two :
    (complexRealBasis 2).det (fun i => ![EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
      EuclideanSpace.single (1 : Fin 2) (1 : ℂ), EuclideanSpace.single (0 : Fin 2) I,
      EuclideanSpace.single (1 : Fin 2) I]
        (Fin.cast (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin]) i)) = -1 := by
  have e : Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 4 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  have hb : (fun i => ![EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
      EuclideanSpace.single (1 : Fin 2) (1 : ℂ), EuclideanSpace.single (0 : Fin 2) I,
      EuclideanSpace.single (1 : Fin 2) I]
        (Fin.cast (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin]) i)) =
      complexRealBasis 2 ∘ Equiv.swap (Fin.cast e.symm 1) (Fin.cast e.symm 2) := by
    funext i
    rw [Function.comp_apply, complexRealBasis_two]
    obtain ⟨j, rfl⟩ : ∃ j : Fin 4, i = Fin.cast e.symm j := ⟨Fin.cast e i, by simp⟩
    fin_cases j <;> simp [Equiv.swap_apply_def, Fin.ext_iff]
  rw [hb, AlternatingMap.map_perm, Equiv.Perm.sign_swap (by simp [Fin.ext_iff]),
    Module.Basis.det_self]
  simp

/-- So neither a list differing from a complex one by conjugation nor one with all real axes
first is positive for a complex orientation. -/
theorem orientation_ne_grouped {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℂ (Fin 2)) X]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) ω X]
    {o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) X}
    (h : IsComplexOrientation 2 o) (x : X)
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)))) ℝ
      (EuclideanSpace ℂ (Fin 2)))
    (hb : ∀ i, b i = ![EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
      EuclideanSpace.single (1 : Fin 2) (1 : ℂ), EuclideanSpace.single (0 : Fin 2) I,
      EuclideanSpace.single (1 : Fin 2) I]
        (Fin.cast (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin]) i)) :
    o.toFun x ≠ b.orientation := by
  intro heq
  have := (orientation_eq_iff h x b).1 heq
  rw [funext hb, det_grouped_two] at this
  norm_num at this

end

end Manifold.ComplexOrientationSanity
