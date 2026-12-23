/-
The self-dual part of the derivative of a one-form in the inner product of forms.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Decomposition
import Canon.Lemmas.Manifold.HodgeDecomposition.SelfDualCoefficients
import Canon.Manifold.SelfDual

/-!
# The self-dual part in the inner product of forms

On a closed oriented Riemannian four-manifold the star of two-forms is an isometry, the
codifferential kills the star of an exact two-form, and so `2 ‖d⁺a‖² = ‖da‖²`.  A self-dual
two-form orthogonal to every `d⁺a` is closed, hence harmonic.

## Main results

* `Manifold.formInner_hodgeStar_two`: the star is an isometry on two-forms.
* `Manifold.formInner_selfDualPart_extDeriv`: `2 ‖d⁺a‖² = ‖da‖²`.
* `Manifold.isSelfDual_selfDualPart`, `Manifold.selfDualPart_hodgeStar`: the projection onto
  self-dual forms.
* `Manifold.mem_harmonicForms_of_forall_formInner`: self-dual forms orthogonal to the range of
  `d⁺` are harmonic.
-/

open Module Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle RealInnerProductSpace

noncomputable section

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Manifold.Orientation (𝓡 4) M}

/-- The star of the family of a two-form is the family of its star. -/
theorem pointStar_formSingle_two (η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) :
    pointStar g o x (formSingle 2 η x) = formSingle 2 (hodgeStar g o 2 η) x := by
  funext q
  rcases eq_or_ne q 2 with rfl | h
  · unfold pointStar
    rw [congrFun (formSingle_same 2 _) x]
    simp only [Nat.reduceSub]
    rfl
  · rw [congrFun (formSingle_of_ne h _) x]
    unfold pointStar
    by_cases hq : 4 - q = 2
    · exact absurd (show q = 2 by omega) h
    · rw [congrFun (formSingle_of_ne hq η) x]
      exact map_zero _

omit [IsManifold (𝓡 4) ∞ M] in
/-- The coefficients of a two-form are of degree two. -/
theorem degree_two_pointCoeff {x : M}
    (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] TangentSpace (𝓡 4) x)
    (η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    FormCoeff.degree 2 (pointCoeff L (formSingle 2 η x)) = pointCoeff L (formSingle 2 η x) := by
  refine PiLp.ext fun S => ?_
  rw [FormCoeff.degree_apply]
  split_ifs with hS
  · rfl
  · rw [pointCoeff_apply, FormCoeff.formCoeff_apply (k := S.card) rfl,
      congrFun (formSingle_of_ne hS η) x]
    simp

variable [T2Space M] [CompactSpace M]

/-- **The star is an isometry on two-forms.** -/
theorem formInner_hodgeStar_two (η ζ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    formInner g o (hodgeStar g o 2 η) (hodgeStar g o 2 ζ) = formInner g o η ζ := by
  have h : (formCharts g o).innerDensity (formSingle 2 (hodgeStar g o 2 η))
      (formSingle 2 (hodgeStar g o 2 ζ)) =
        (formCharts g o).innerDensity (formSingle 2 η) (formSingle 2 ζ) := funext fun x => by
    have hL := isPosOrthoFrame_positiveFrameMap (g := g) (o := o)
      (mem_extChartAt_source (I := 𝓡 4) x)
    show volumeDensity g o x * ⟪pointCoeff _ _, pointCoeff _ _⟫ =
      volumeDensity g o x * ⟪pointCoeff _ _, pointCoeff _ _⟫
    rw [← pointStar_formSingle_two, ← pointStar_formSingle_two, pointCoeff_apply,
      pointCoeff_apply, hL.formCoeff_pointStar, hL.formCoeff_pointStar, FormCoeff.inner_star,
      ← pointCoeff_apply, ← pointCoeff_apply]
  simp only [formInner, DiracSystem.SectionCharts.sectionInner, h]

/-- The star is symmetric on two-forms. -/
theorem formInner_hodgeStar_two_left (η ζ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    formInner g o (hodgeStar g o 2 η) ζ = formInner g o η (hodgeStar g o 2 ζ) := by
  rw [← formInner_hodgeStar_two η (hodgeStar g o 2 ζ),
    hodgeStar_hodgeStar (g := g) (o := o) (k := 2) (l := 2) rfl ζ]
  norm_num

omit [T2Space M] [CompactSpace M] in
/-- The codifferential kills the star of an exact two-form. -/
theorem codiff_hodgeStar_extDeriv {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡 4) a) :
    codiff g o 1 (hodgeStar g o 2 (extDeriv (𝓡 4) a)) = 0 := by
  rw [codiff, show (4 : ℕ) - (1 + 1) = 2 from rfl,
    hodgeStar_hodgeStar (g := g) (o := o) (k := 2) (l := 2) rfl, extDeriv_smul,
    extDeriv_extDeriv ha]
  simp

omit [T2Space M] [CompactSpace M] in
/-- The self-dual part of a smooth two-form is smooth. -/
theorem IsSmoothForm.selfDualPart {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 4) η) : IsSmoothForm (𝓡 4) (Manifold.selfDualPart g o η) :=
  (hη.add (hη.hodgeStar 2)).const_smul _

omit [T2Space M] [CompactSpace M] in
/-- The self-dual part of a two-form is self-dual. -/
theorem isSelfDual_selfDualPart (η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    IsSelfDual g o (Manifold.selfDualPart g o η) := by
  show hodgeStar g o 2 ((2 : ℝ)⁻¹ • (η + hodgeStar g o 2 η)) =
    (2 : ℝ)⁻¹ • (η + hodgeStar g o 2 η)
  rw [map_smul, map_add, hodgeStar_hodgeStar (g := g) (o := o) (k := 2) (l := 2) rfl η]
  norm_num
  rw [add_comm]

omit [T2Space M] [CompactSpace M] in
/-- A two-form and its star have the same self-dual part. -/
theorem selfDualPart_hodgeStar (η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    Manifold.selfDualPart g o (hodgeStar g o 2 η) = Manifold.selfDualPart g o η := by
  show (2 : ℝ)⁻¹ • (hodgeStar g o 2 η + hodgeStar g o 2 (hodgeStar g o 2 η)) =
    (2 : ℝ)⁻¹ • (η + hodgeStar g o 2 η)
  rw [hodgeStar_hodgeStar (g := g) (o := o) (k := 2) (l := 2) rfl]
  norm_num
  rw [add_comm]

/-- The inner product with a multiple. -/
theorem formInner_smul_right {k : ℕ} (r : ℝ)
    {η ζ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin k]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 4) η) (hζ : IsSmoothForm (𝓡 4) ζ) :
    formInner g o η (r • ζ) = r * formInner g o η ζ := by
  let _ := (formCharts g o).normedAddCommGroup volume
  let _ := (formCharts g o).innerProductSpace volume
  have h : formSection g o (r • ζ) (hζ.const_smul r) = r • formSection g o ζ hζ :=
    Subtype.ext (funext fun x => Pi.single_smul (f := fun q => TangentSpace (𝓡 4) x
      [⋀^Fin q]→L[ℝ] ℝ) k r (ζ x))
  show ⟪formSection g o η hη, formSection g o (r • ζ) (hζ.const_smul r)⟫ =
    r * ⟪formSection g o η hη, formSection g o ζ hζ⟫
  rw [h, real_inner_smul_right]

/-- The inner product with a self-dual part. -/
theorem formInner_selfDualPart_right {η ζ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 4) η) (hζ : IsSmoothForm (𝓡 4) ζ) :
    formInner g o η (selfDualPart g o ζ) =
      (formInner g o η ζ + formInner g o (hodgeStar g o 2 η) ζ) / 2 := by
  show formInner g o η ((2 : ℝ)⁻¹ • (ζ + hodgeStar g o 2 ζ)) = _
  rw [formInner_smul_right _ hη (hζ.add (hζ.hodgeStar 2)),
    formInner_add_right hη hζ (hζ.hodgeStar 2), formInner_hodgeStar_two_left]
  ring

/-- An exact two-form is orthogonal to the stars of exact two-forms. -/
theorem formInner_extDeriv_hodgeStar_extDeriv
    {a b : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡 4) a)
    (hb : IsSmoothForm (𝓡 4) b) :
    formInner g o (extDeriv (𝓡 4) a) (hodgeStar g o 2 (extDeriv (𝓡 4) b)) = 0 := by
  rw [formInner_extDeriv_left ha (hb.extDeriv.hodgeStar 2), codiff_hodgeStar_extDeriv hb,
    formInner_comm ha isSmoothForm_zero, formInner_zero_left]

/-- **`2 ‖d⁺a‖² = ‖da‖²`.** -/
theorem formInner_selfDualPart_extDeriv
    {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡 4) a) :
    2 * formInner g o (selfDualPart g o (extDeriv (𝓡 4) a))
        (selfDualPart g o (extDeriv (𝓡 4) a)) =
      formInner g o (extDeriv (𝓡 4) a) (extDeriv (𝓡 4) a) := by
  have hd := ha.extDeriv
  have hp := hd.selfDualPart (g := g) (o := o)
  have hs : hodgeStar g o 2 (selfDualPart g o (extDeriv (𝓡 4) a)) =
      selfDualPart g o (extDeriv (𝓡 4) a) := by
    show hodgeStar g o 2 ((2 : ℝ)⁻¹ • (extDeriv (𝓡 4) a + hodgeStar g o 2 (extDeriv (𝓡 4) a))) =
      (2 : ℝ)⁻¹ • (extDeriv (𝓡 4) a + hodgeStar g o 2 (extDeriv (𝓡 4) a))
    rw [map_smul, map_add, hodgeStar_hodgeStar (g := g) (o := o) (k := 2) (l := 2) rfl]
    norm_num
    abel
  rw [formInner_selfDualPart_right hp hd, hs, formInner_comm hp hd,
    formInner_selfDualPart_right hd hd, formInner_hodgeStar_two_left,
    formInner_extDeriv_hodgeStar_extDeriv ha ha]
  ring

/-- **A self-dual form orthogonal to every `d⁺a` is harmonic.** -/
theorem mem_harmonicForms_of_forall_formInner
    {β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hβ : IsSmoothForm (𝓡 4) β)
    (hs : IsSelfDual g o β)
    (h : ∀ a, IsSmoothForm (𝓡 4) a →
      formInner g o β (selfDualPart g o (extDeriv (𝓡 4) a)) = 0) :
    β ∈ harmonicForms g o 2 := by
  have hs' : hodgeStar g o 2 β = β := hs
  have hc : codiff g o 1 β = 0 := by
    refine eq_zero_of_formInner_self (g := g) (o := o) hβ.codiff ?_
    have h0 := h (codiff g o 1 β) hβ.codiff
    rw [formInner_selfDualPart_right hβ hβ.codiff.extDeriv, hs',
      formInner_comm hβ hβ.codiff.extDeriv, formInner_extDeriv_left hβ.codiff hβ] at h0
    linarith
  have hd : extDeriv (𝓡 4) β = 0 := by
    have := extDeriv_hodgeStar_eq_zero (g := g) (o := o) hc
    rwa [show (4 : ℕ) - (1 + 1) = 2 from rfl, hs'] at this
  exact mem_harmonicForms_of_hodgeStar_eq rfl hβ hd hs'

end Manifold

end
