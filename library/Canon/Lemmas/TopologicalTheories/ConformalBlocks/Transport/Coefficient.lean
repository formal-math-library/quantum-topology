/-
Complex structures of a surface as Beltrami coefficients relative to one of them.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Families.Charts
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.Chart

/-!
# Beltrami fields

Relative to one complex structure, every complex structure of an oriented surface has a Beltrami
coefficient of modulus less than one, and a smooth function is holomorphic for the structure at a
point exactly when it solves the Beltrami equation there, in one chart or in all.

## Main definitions

* `FarTopology.ConformalBlocks.IsBeltramiField`: smooth coefficients of modulus less than one.
* `FarTopology.ConformalBlocks.SolvesBeltrami`: the equation at a point.

## Main results

* `FarTopology.ConformalBlocks.ComplexStructure.mdifferentiableAt_iff_solvesBeltrami`.
* `FarTopology.ConformalBlocks.ComplexStructure.isBeltramiField_coefficientOf`.
-/

open BordismB Complex Set Filter Topology Function
open StableMappingClass.Moduli FarTopology.Beltrami
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

namespace ComplexStructure

variable {S : BordismB.ClosedOrientedManifold 2} (C : ComplexStructure S)

/-- A chart of the complex structure, on the surface. -/
abbrev carrierChart (e : atlas ℂ C.Curve) : OpenPartialHomeomorph S.carrier ℂ := e.1

/-- The preferred chart at a point, on the surface. -/
abbrev preferredChart (x : S.carrier) : OpenPartialHomeomorph S.carrier ℂ :=
  chartAt ℂ (M := C.Curve) x

/-- The point lies in the preferred chart there. -/
theorem mem_preferredChart_source (x : S.carrier) : x ∈ (C.preferredChart x).source :=
  mem_chart_source ℂ (M := C.Curve) x

/-- A differentiable function read in a chart is differentiable. -/
theorem differentiableAt_comp_chart_symm {g : S.carrier → ℂ} (e : atlas ℂ C.Curve) {z : ℂ}
    (hz : z ∈ (C.carrierChart e).target)
    (hg : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) g ((C.carrierChart e).symm z)) :
    DifferentiableAt ℝ (g ∘ (C.carrierChart e).symm) z :=
  mdifferentiableAt_iff_differentiableAt.1 (hg.comp z
    (((C.contMDiffOn_symm e).contMDiffAt (e.1.open_target.mem_nhds hz)).mdifferentiableAt
      (by simp)))

/-- A change of charts is holomorphic with non-vanishing derivative. -/
theorem deriv_changeOfChart_ne_zero {e e' : OpenPartialHomeomorph S.carrier ℂ}
    (he : e ∈ C.chartedSpace.atlas) (he' : e' ∈ C.chartedSpace.atlas) {y : S.carrier}
    (hy : y ∈ e.source) (hy' : y ∈ e'.source) :
    DifferentiableAt ℂ (e' ∘ e.symm) (e y) ∧ deriv (e' ∘ e.symm) (e y) ≠ 0 :=
  letI := C.chartedSpace
  haveI := C.isRiemannSurface
  exists_deriv_ne_zero_transition (Y := S.carrier) (IsManifold.subset_maximalAtlas he)
    (IsManifold.subset_maximalAtlas he') hy hy'

end ComplexStructure

variable {S : BordismB.ClosedOrientedManifold 2} {C₀ : ComplexStructure S}

/-- A **Beltrami field**: a smooth coefficient of modulus less than one. -/
structure IsBeltramiField (μ : atlas ℂ C₀.Curve → ℂ → ℂ) : Prop where
  /-- It is a smooth coefficient. -/
  isCoefficient : Beltrami.IsCoefficient μ
  /-- It has modulus less than one. -/
  norm_lt : ∀ e : atlas ℂ C₀.Curve, ∀ z ∈ (C₀.carrierChart e).target, ‖μ e z‖ < 1

/-- The function solves the Beltrami equation of `μ` at the point. -/
def SolvesBeltrami (μ : atlas ℂ C₀.Curve → ℂ → ℂ) (g : S.carrier → ℂ) (x : S.carrier) : Prop :=
  ∀ e : atlas ℂ C₀.Curve, x ∈ (C₀.carrierChart e).source →
    wirtingerBar (g ∘ (C₀.carrierChart e).symm) (C₀.carrierChart e x) =
      μ e (C₀.carrierChart e x) *
        wirtinger (g ∘ (C₀.carrierChart e).symm) (C₀.carrierChart e x)

/-- The Wirtinger derivatives of a function in two charts. -/
theorem wirtinger_change_chart {g : S.carrier → ℂ} {x : S.carrier}
    (hg : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) g x) (e e' : atlas ℂ C₀.Curve)
    (hx : x ∈ (C₀.carrierChart e).source) (hx' : x ∈ (C₀.carrierChart e').source) :
    let d := deriv ((C₀.carrierChart e).symm.trans (C₀.carrierChart e')) (C₀.carrierChart e x)
    d ≠ 0 ∧
      wirtinger (g ∘ (C₀.carrierChart e).symm) (C₀.carrierChart e x) =
        wirtinger (g ∘ (C₀.carrierChart e').symm) (C₀.carrierChart e' x) * d ∧
      wirtingerBar (g ∘ (C₀.carrierChart e).symm) (C₀.carrierChart e x) =
        wirtingerBar (g ∘ (C₀.carrierChart e').symm) (C₀.carrierChart e' x) * conj d := by
  intro d
  set ψ := C₀.carrierChart e with hψ
  set ψ' := C₀.carrierChart e' with hψ'
  obtain ⟨hd, hd0⟩ := C₀.deriv_changeOfChart_ne_zero e.2 e'.2 hx hx'
  have hev : g ∘ ψ.symm =ᶠ[𝓝 (ψ x)] (g ∘ ψ'.symm) ∘ (ψ' ∘ ψ.symm) := by
    filter_upwards [(ψ.continuousAt_symm (ψ.map_source hx)).preimage_mem_nhds
      (ψ'.open_source.mem_nhds (by rwa [ψ.left_inv hx]))] with w hw
    exact congrArg g (ψ'.left_inv hw).symm
  have hval : (ψ' ∘ ψ.symm) (ψ x) = ψ' x := congrArg ψ' (ψ.left_inv hx)
  have hG : DifferentiableAt ℝ (g ∘ ψ'.symm) ((ψ' ∘ ψ.symm) (ψ x)) := by
    rw [hval]
    exact C₀.differentiableAt_comp_chart_symm e' (ψ'.map_source hx')
      (by rw [ψ'.left_inv hx']; exact hg)
  have hc := wirtinger_comp hG (hd.restrictScalars ℝ)
  obtain ⟨h1, h2⟩ := wirtinger_of_differentiableAt hd
  refine ⟨hd0, ?_, ?_⟩
  · rw [wirtinger, hev.fderiv_eq, ← wirtinger, hc.1, hval, h1, h2, map_zero, mul_zero, add_zero]
    rfl
  · rw [wirtingerBar, hev.fderiv_eq, ← wirtingerBar, hc.2, hval, h1, h2, mul_zero, zero_add]
    rfl

/-- One chart suffices for the equation. -/
theorem solvesBeltrami_of_chart {μ : atlas ℂ C₀.Curve → ℂ → ℂ} (hμ : IsBeltramiField μ)
    {g : S.carrier → ℂ} {x : S.carrier} (hg : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) g x)
    (e' : atlas ℂ C₀.Curve) (hx' : x ∈ (C₀.carrierChart e').source)
    (h : wirtingerBar (g ∘ (C₀.carrierChart e').symm) (C₀.carrierChart e' x) =
      μ e' (C₀.carrierChart e' x) *
        wirtinger (g ∘ (C₀.carrierChart e').symm) (C₀.carrierChart e' x)) :
    SolvesBeltrami μ g x := fun e hx => by
  obtain ⟨-, hz, hb⟩ := wirtinger_change_chart hg e e' hx hx'
  have hmem : C₀.carrierChart e x ∈ ((e.1.symm.trans e'.1)).source :=
    ⟨(C₀.carrierChart e).map_source hx, by
      show (C₀.carrierChart e).symm (C₀.carrierChart e x) ∈ (C₀.carrierChart e').source
      rwa [(C₀.carrierChart e).left_inv hx]⟩
  have htr := (hμ.isCoefficient e' e).2 _ hmem
  have hval : (e.1.symm.trans e'.1) (C₀.carrierChart e x) = C₀.carrierChart e' x :=
    congrArg (C₀.carrierChart e') ((C₀.carrierChart e).left_inv hx)
  rw [hval] at htr
  rw [hb, hz, h]
  change _ * deriv ((C₀.carrierChart e).symm.trans (C₀.carrierChart e')) _ =
    _ * conj (deriv ((C₀.carrierChart e).symm.trans (C₀.carrierChart e')) _) at htr
  linear_combination -(wirtinger (g ∘ (C₀.carrierChart e').symm) (C₀.carrierChart e' x)) * htr

namespace ComplexStructure

variable (C₀ : ComplexStructure S) (C : ComplexStructure S)

/-- A function holomorphic for a complex structure is differentiable on the surface. -/
theorem mdifferentiableAt_of_mdifferentiableAt_curve {g : S.carrier → ℂ} {x : S.carrier}
    (h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) g x) :
    MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) g x := by
  let χ := chartAt ℂ (M := C.Curve) x
  have hx : (x : C.Curve) ∈ χ.source := mem_chart_source ℂ (M := C.Curve) x
  have hG : DifferentiableAt ℂ (g ∘ χ.symm) (χ x) := by
    refine mdifferentiableAt_iff_differentiableAt.1
      (MDifferentiableAt.comp (I' := 𝓘(ℂ)) (M' := C.Curve) _ ?_
        (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ (M := C.Curve) x) (χ.map_source hx)))
    rwa [χ.left_inv hx]
  refine ((hG.restrictScalars ℝ).mdifferentiableAt.comp x
    ((C.contMDiffAt_chart ⟨χ, chart_mem_atlas ℂ (M := C.Curve) x⟩ hx).mdifferentiableAt
      (by simp))).congr_of_eventuallyEq ?_
  filter_upwards [(C.preferredChart x).open_source.mem_nhds (C.mem_preferredChart_source x)]
    with y hy
  exact congrArg g ((C.preferredChart x).left_inv hy).symm

/-- **Holomorphy is the Beltrami equation of the coefficient**, in one chart. -/
theorem mdifferentiableAt_iff_beltrami {g : S.carrier → ℂ} {x : S.carrier}
    (hg : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) g x) (e : atlas ℂ C₀.Curve)
    (hx : x ∈ (C₀.carrierChart e).source) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) g x ↔
      wirtingerBar (g ∘ (C₀.carrierChart e).symm) (C₀.carrierChart e x) =
        coefficientOf (C₀.change C) e (C₀.carrierChart e x) *
          wirtinger (g ∘ (C₀.carrierChart e).symm) (C₀.carrierChart e x) := by
  have hsx : (C₀.carrierChart e).symm (C₀.carrierChart e x) = x :=
    (C₀.carrierChart e).left_inv hx
  have hz := (C₀.carrierChart e).map_source hx
  refine ⟨fun h => C₀.wirtingerBar_eq_of_mdifferentiableAt C e hz (hsx.symm ▸ h), fun h => ?_⟩
  have hd := C₀.differentiableAt_comp_chart_symm e hz (hsx.symm ▸ hg)
  exact hsx ▸ C₀.mdifferentiableAt_of_wirtingerBar_eq C e hz hd h

/-- **The coefficient is a Beltrami field.** -/
theorem isBeltramiField_coefficientOf : IsBeltramiField (coefficientOf (C₀.change C)) :=
  ⟨isCoefficient_coefficientOf (C₀.isPositiveChange_change C),
    fun e _ hz => norm_coefficientOf_lt (C₀.isPositiveChange_change C) e hz⟩

/-- **Holomorphy is the Beltrami equation.** -/
theorem mdifferentiableAt_iff_solvesBeltrami {g : S.carrier → ℂ} {x : S.carrier}
    (hg : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) g x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) g x ↔
      SolvesBeltrami (coefficientOf (C₀.change C)) g x :=
  ⟨fun h e hx => (C₀.mdifferentiableAt_iff_beltrami C hg e hx).1 h,
    fun h => (C₀.mdifferentiableAt_iff_beltrami C hg ⟨_, chart_mem_atlas ℂ (M := C₀.Curve) x⟩
      (C₀.mem_preferredChart_source x)).2
        (h ⟨_, chart_mem_atlas ℂ (M := C₀.Curve) x⟩ (C₀.mem_preferredChart_source x))⟩

end ComplexStructure

end FarTopology.ConformalBlocks

end
