/-
A path of complex structures between two given ones.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Paths.DilationPath
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Interpolation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Structure

/-!
# The interpolated path of complex structures

Between two complex structures of a surface, the Beltrami coefficient of the second against the
first, scaled by a smooth step in time, is at each time the coefficient of a complex structure.
These have holomorphic coordinates which are smooth in time and point together, and at a point
their lines of differentials are the interpolations of any two coordinates of the given structures.

## Main definitions and results

* `FarTopology.ConformalBlocks.structurePath`: the path of complex structures.
* `FarTopology.ConformalBlocks.exists_structureCoordinate`: its coordinates.
* `FarTopology.ConformalBlocks.exists_lineCoefficient`: its lines at a point.
-/

noncomputable section

open BordismB Set Filter Manifold Function
open FarTopology.Beltrami (coefficientOf norm_coefficientOf_lt)
open StableMappingClass.Moduli (wirtinger wirtingerBar fderiv_apply_eq)
open scoped Manifold ContDiff Topology ComplexConjugate

namespace FarTopology.ConformalBlocks

variable {S : BordismB.ClosedOrientedManifold 2} (C₀ C₁ : ComplexStructure S)

/-- The coefficient of `C₁` against `C₀`, scaled by the step at time `s`. -/
def interpolatedField (s : ℝ) : atlas ℂ C₀.Curve → ℂ → ℂ :=
  interpolationStep s • coefficientOf (C₀.change C₁)

/-- The scaled coefficient is a Beltrami field. -/
theorem isBeltramiField_interpolatedField (s : ℝ) :
    IsBeltramiField (interpolatedField C₀ C₁ s) := by
  have hμ := ComplexStructure.isBeltramiField_coefficientOf C₀ C₁
  have h0 : IsBeltramiField (0 : atlas ℂ C₀.Curve → ℂ → ℂ) :=
    ⟨fun _ _ => ⟨contDiffOn_const, fun z _ => (zero_mul _).trans (zero_mul _).symm⟩,
      fun _ _ _ => show ‖(0 : ℂ)‖ < 1 by simp⟩
  have h := h0.convexComb hμ (r := interpolationStep s)
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  rwa [smul_zero, zero_add] at h

/-- The scaled coefficients are a smooth family. -/
theorem isSmoothFamilyOn_interpolatedField :
    Beltrami.IsSmoothFamilyOn (interpolatedField C₀ C₁) univ := fun e =>
  ((contDiff_interpolationStep.comp contDiff_fst).contDiffOn).smul
    ((((ComplexStructure.isBeltramiField_coefficientOf C₀ C₁).isCoefficient e e).1).comp
      contDiffOn_snd fun _ hq => hq.2)

/-- **The path of complex structures** from `C₀`, up to time `1 / 4`, to `C₁`, from time `3 / 4`. -/
def structurePath (s : ℝ) : ComplexStructure S :=
  (isBeltramiField_interpolatedField C₀ C₁ s).toComplexStructure

/-- Holomorphy on the path is the Beltrami equation of the scaled coefficient. -/
theorem mdifferentiableAt_structurePath_iff {s : ℝ} {g : S.carrier → ℂ} {y : S.carrier}
    (hg : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) g y) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (structurePath C₀ C₁ s).Curve) g y ↔
      SolvesBeltrami (interpolatedField C₀ C₁ s) g y :=
  ComplexStructure.mdifferentiableAt_iff_of_eqOn
    (fun e => (isBeltramiField_interpolatedField C₀ C₁ s).coefficient_toComplexStructure e) hg

/-- Up to time `1 / 4` the coefficient of the path is that of the first structure. -/
theorem coefficient_structurePath_zero {s : ℝ} (hs : s ≤ 1 / 4) (e : atlas ℂ C₀.Curve) :
    EqOn (coefficientOf (C₀.change (structurePath C₀ C₁ s)) e)
      (coefficientOf (C₀.change C₀) e)
      (C₀.carrierChart e).target := fun z hz => by
  refine ((isBeltramiField_interpolatedField C₀ C₁ s).coefficient_toComplexStructure e hz).trans ?_
  simp [interpolatedField, interpolationStep_eq_zero hs, C₀.coefficientOf_change_self e hz]

/-- From time `3 / 4` the coefficient of the path is that of the second structure. -/
theorem coefficient_structurePath_one {s : ℝ} (hs : 3 / 4 ≤ s) (e : atlas ℂ C₀.Curve) :
    EqOn (coefficientOf (C₀.change (structurePath C₀ C₁ s)) e)
      (coefficientOf (C₀.change C₁) e)
      (C₀.carrierChart e).target := fun z hz => by
  refine ((isBeltramiField_interpolatedField C₀ C₁ s).coefficient_toComplexStructure e hz).trans ?_
  simp [interpolatedField, interpolationStep_eq_one hs]

/-- **Coordinates of the path**, smooth in time and point together. -/
theorem exists_structureCoordinate (s₀ : ℝ) (x : S.carrier) :
    ∃ (U : Set (ℝ × S.carrier)) (z : ℝ → S.carrier → ℂ), IsOpen U ∧ (s₀, x) ∈ U ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × S.carrier => z q.1 q.2) U ∧
      ∀ q ∈ U,
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (structurePath C₀ C₁ q.1).Curve) (z q.1) q.2 ∧
        S.orientation.PreservesAt planeOrientation (z q.1) q.2 := by
  obtain ⟨z, U, hU, hmem, hz, hzd⟩ := exists_solvesBeltrami_family
    (isBeltramiField_interpolatedField C₀ C₁) (isSmoothFamilyOn_interpolatedField C₀ C₁) s₀ x
  refine ⟨U, z, hU, hmem, hz, fun q hq => ⟨?_, (hzd q hq).2.1⟩⟩
  exact (mdifferentiableAt_structurePath_iff C₀ C₁ (((hz.contMDiffAt (hU.mem_nhds hq)).comp q.2
    ((contMDiff_const.prodMk contMDiff_id).contMDiffAt (x := q.2))).mdifferentiableAt
      (by simp))).2 (hzd q hq).1

/-- The differential of a solution of a Beltrami equation is a multiple of the shear of the
differential of a chart. -/
theorem SolvesBeltrami.coordinateDifferential_eq {μ : atlas ℂ C₀.Curve → ℂ → ℂ}
    {g : S.carrier → ℂ} {y : S.carrier} (h : SolvesBeltrami μ g y)
    (hg : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) g y) (e : atlas ℂ C₀.Curve)
    (hy : y ∈ (C₀.carrierChart e).source) (v : TangentSpace (𝓡 2) y) :
    coordinateDifferential g y v =
      wirtinger (g ∘ (C₀.carrierChart e).symm) (C₀.carrierChart e y) *
        (coordinateDifferential (C₀.carrierChart e) y v +
          μ e (C₀.carrierChart e y) * conj (coordinateDifferential (C₀.carrierChart e) y v)) := by
  set ψ := C₀.carrierChart e
  have hd : DifferentiableAt ℝ (g ∘ ψ.symm) (ψ y) :=
    C₀.differentiableAt_comp_chart_symm e (ψ.map_source hy) (by rwa [ψ.left_inv hy])
  have hev : g =ᶠ[𝓝 y] (g ∘ ψ.symm) ∘ ψ := by
    filter_upwards [ψ.open_source.mem_nhds hy] with x hx
    exact congrArg g (ψ.left_inv hx).symm
  conv_lhs => rw [coordinateDifferential, hev.mfderiv_eq]
  refine (DFunLike.congr_fun (hd.hasFDerivAt.hasMFDerivAt.comp y
    ((C₀.contMDiffAt_chart e hy).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv v).trans ?_
  refine (fderiv_apply_eq (g ∘ ψ.symm) (ψ y) (coordinateDifferential ψ y v)).trans ?_
  rw [h e hy]
  ring

/-- The differential of a coordinate of a structure is a nonzero multiple of that of a chart. -/
theorem exists_ne_zero_eq_mul_chart (C : ComplexStructure S)
    {κ : OpenPartialHomeomorph C.Curve ℂ} (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve)
    {x : S.carrier} (hx : x ∈ κ.source) :
    ∃ β : ℂ, β ≠ 0 ∧ ∀ v,
      coordinateDifferential (X := S.carrier) (κ : S.carrier → ℂ) x v =
        β * coordinateDifferential (C.preferredChart x) x v := by
  have hhol : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) κ x :=
    ((contMDiffOn_of_mem_maximalAtlas hκ).contMDiffAt
      (κ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt (M := S.carrier) (𝓡 2) 𝓘(ℝ, ℂ) κ x :=
    C.mdifferentiableAt_of_mdifferentiableAt_curve hhol
  obtain ⟨β, hβ⟩ := C.exists_eq_mul_of_mdifferentiableAt (IsManifold.chart_mem_maximalAtlas
    (M := C.Curve) x) (C.mem_preferredChart_source x) ((C.contMDiffAt_chart ⟨_, chart_mem_atlas ℂ
      (M := C.Curve) x⟩ (C.mem_preferredChart_source x)).mdifferentiableAt (by simp)) hhol
  refine ⟨β, fun h0 => ?_, hβ⟩
  obtain ⟨v, hv⟩ := (bijective_coordinateDifferential_of_preservesAt
    (C.preservesAt_of_mem_maximalAtlas hκ hx hs)).2 1
  exact one_ne_zero (hv.symm.trans ((hβ v).trans (by rw [h0, zero_mul])))

/-- **The lines of the path at a point**: the coefficient of two coordinates of the given
structures is in the disc, and a function holomorphic at a time has differential on their
interpolation. -/
theorem exists_lineCoefficient {κ : OpenPartialHomeomorph S.carrier ℂ}
    (hκ : (κ : OpenPartialHomeomorph C₀.Curve ℂ) ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C₀.Curve)
    {χ : OpenPartialHomeomorph S.carrier ℂ}
    (hχ : (χ : OpenPartialHomeomorph C₁.Curve ℂ) ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C₁.Curve)
    {x : S.carrier} (hx : x ∈ κ.source) (hx' : x ∈ χ.source) :
    ∃ μ : ℂ, ‖μ‖ < 1 ∧
      HasCoefficient (coordinateDifferential κ x) (coordinateDifferential χ x) μ ∧
      ∀ (s : ℝ) (g : S.carrier → ℂ),
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (structurePath C₀ C₁ s).Curve) g x →
          ∃ b : ℂ, ∀ v, coordinateDifferential g x v =
            b * interpolated (interpolationStep s) μ (coordinateDifferential κ x) v := by
  let e : atlas ℂ C₀.Curve := ⟨_, chart_mem_atlas ℂ (M := C₀.Curve) x⟩
  set ψ := C₀.carrierChart e
  have hxψ : x ∈ ψ.source := C₀.mem_preferredChart_source x
  set ν := coefficientOf (C₀.change C₁) e (ψ x)
  obtain ⟨β, hβ, hκd⟩ := exists_ne_zero_eq_mul_chart C₀ (κ := κ) hκ hx
  have hβ' : conj β ≠ 0 := (map_ne_zero _).2 hβ
  refine ⟨ν * β / conj β, ?_, ?_, fun s g hg => ?_⟩
  · rw [norm_div, norm_mul, Complex.norm_conj,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hβ)]
    exact norm_coefficientOf_lt (C₀.isPositiveChange_change C₁) e (ψ.map_source hxψ)
  · have hχhol : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C₁.Curve) χ x :=
      ((contMDiffOn_of_mem_maximalAtlas hχ).contMDiffAt
        (χ.open_source.mem_nhds hx')).mdifferentiableAt (by simp)
    have hχd := C₁.mdifferentiableAt_of_mdifferentiableAt_curve hχhol
    have hkey :=
      ((C₀.mdifferentiableAt_iff_solvesBeltrami C₁ hχd).1 hχhol).coordinateDifferential_eq
        C₀ hχd e hxψ
    refine ⟨wirtinger (χ ∘ ψ.symm) (ψ x) / β, div_ne_zero (fun h0 => ?_) hβ, fun v => ?_⟩
    · obtain ⟨v, hv⟩ := (bijective_coordinateDifferential_of_preservesAt
        (C₁.preservesAt_of_mem_maximalAtlas hχ hx' hχd)).2 1
      exact one_ne_zero (hv.symm.trans ((hkey v).trans (by rw [h0, zero_mul])))
    · rw [hkey v, show coordinateDifferential κ x v = β * coordinateDifferential ψ x v from hκd v,
        map_mul]
      field_simp
      rfl
  · have hgd := (structurePath C₀ C₁ s).mdifferentiableAt_of_mdifferentiableAt_curve hg
    refine ⟨wirtinger (g ∘ ψ.symm) (ψ x) / β, fun v => ?_⟩
    rw [((mdifferentiableAt_structurePath_iff C₀ C₁ hgd).1 hg).coordinateDifferential_eq C₀ hgd e
      hxψ v, interpolated,
      show coordinateDifferential κ x v = β * coordinateDifferential ψ x v from hκd v, map_mul]
    simp only [interpolatedField, Pi.smul_apply, Complex.real_smul]
    field_simp
    rfl

end FarTopology.ConformalBlocks

end
