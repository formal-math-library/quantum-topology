/-
Closed real forms of a complex curve and their coefficients.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.BilinearIntegral
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.Loops
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Hodge

/-!
# Real closed forms and their coefficients

A real closed one-form on the surface of a complex curve is read by a family of coefficients with
local real primitives.

## Main results

* `FarTopology.ConformalBlocks.exists_realClosedForm_of_isClosedField`.
-/

open Set Filter AlgebraicTopology BordismB StableMappingClass.Moduli
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S : BordismB.ClosedOrientedManifold 2}

/-- The differential of the real part of a function. -/
theorem coordinateDifferential_re {f : S.carrier → ℂ} {y : S.carrier}
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) f y) (v : TangentSpace (𝓡 2) y) :
    coordinateDifferential (fun x => ((f x).re : ℂ)) y v =
      ((coordinateDifferential f y v).re : ℂ) := by
  let L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
  have e := mfderiv_comp_apply y (g := L) (f := f) L.differentiableAt.mdifferentiableAt hf v
  rw [mfderiv_eq_fderiv, L.fderiv] at e
  exact e

/-- A function smooth on the surface is smooth for a complex structure of it. -/
theorem ComplexStructure.contMDiffOn_real (C : ComplexStructure S) {F : S.carrier → ℝ}
    {U : Set S.carrier} (hU : IsOpen U) (hF : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ F U) :
    ContMDiffOn (M := C.Curve) 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ F U := fun y hy => by
  let e : atlas ℂ C.Curve := ⟨chartAt ℂ (y : C.Curve), chart_mem_atlas ℂ _⟩
  have hye : y ∈ e.1.source := mem_chart_source ℂ (y : C.Curve)
  have h₁ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (F ∘ e.1.symm) (e.1 y) := by
    have hs := (C.contMDiffOn_symm e).contMDiffAt (e.1.open_target.mem_nhds (e.1.map_source hye))
    refine ContMDiffAt.comp (e.1 y) ?_ hs
    refine (congrArg (fun x => ContMDiffAt (M := S.carrier) (𝓡 2) 𝓘(ℝ, ℝ) ∞ F x)
      (e.1.left_inv hye)).mpr (hF.contMDiffAt (hU.mem_nhds hy))
  have h₂ : ContMDiffAt (M := C.Curve) 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.1 y :=
    _root_.contMDiffOn_chart.contMDiffAt (e.1.open_source.mem_nhds hye)
  refine ((h₁.comp _ h₂).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [e.1.open_source.mem_nhds hye] with x hx
  exact (congrArg F (e.1.left_inv hx)).symm

/-- **A real closed form has coefficients with real primitives.** -/
theorem exists_realClosedForm_of_isClosedField (C : ComplexStructure S)
    {θ : CovectorField S.carrier} (hθ : IsClosedField θ) (hreal : ∀ x v, (θ x v).im = 0) :
    ∃ a ∈ realClosedForms C.Curve, ∀ e : atlas ℂ C.Curve, ∀ x : S.carrier, x ∈ e.1.source → ∀ v,
      θ x v = (2 * (a e (e.1 x) * coordinateDifferential (X := S.carrier) e.1 x v).re : ℝ) := by
  choose U f hxU hf using hθ
  let F : S.carrier → S.carrier → ℝ := fun i y => (f i y).re
  have hF : ∀ i, ContMDiffOn (M := C.Curve) 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (F i) (U i) := fun i =>
    C.contMDiffOn_real (hf i).isOpen
      (Complex.reCLM.contMDiff.comp_contMDiffOn (hf i).smooth)
  have hcompat : ∀ i j : S.carrier, ∀ x : S.carrier, x ∈ U i → x ∈ U j →
      ∀ᶠ y in 𝓝 x, F i y - F j y = F i x - F j x := fun i j x hi hj => by
    filter_upwards [(hf j).eventually_sub (hf i) ⟨hj, hi⟩] with y hy
    have h : f i y - f j y = f i x - f j x := hy
    simp only [F, ← Complex.sub_re, h]
  have hUo : ∀ i, IsOpen (X := C.Curve) (U i) := fun i => (hf i).isOpen
  obtain ⟨a, ha, hprim⟩ := exists_realClosedForm_of_local (X := C.Curve) U F hUo
    (fun x => ⟨x, hxU x⟩) hF hcompat
  refine ⟨a, ha, fun e x hx v => ?_⟩
  let := C.chartedSpace
  have := C.isRiemannSurface
  have hfx := (hf x).mdifferentiableAt (hxU x)
  have hG : DifferentiableAt ℝ ((fun y => (F x y : ℂ)) ∘ e.1.symm) (e.1 x) :=
    (contDiffAt_chartReading (X := C.Curve) (hprim x).isOpen (hF x) e.2 (e.1.map_source hx)
      ((e.1.left_inv hx).symm ▸ hxU x)).2
  have hw := mfderiv_eq_wirtinger (X := S.carrier) C.hasRegularCharts
    (IsManifold.subset_maximalAtlas e.2) hx hG v
  rw [coordinateDifferential_re hfx v, ← (hf x).eq_differential x (hxU x)] at hw
  have hval : θ x v = ((θ x v).re : ℂ) := Complex.ext rfl (by simp [hreal])
  have hc := (congrArg (fun g => wirtingerBar g (e.1 x))
    (funext fun w => (Complex.conj_ofReal (F x (e.1.symm w))).symm)).trans (wirtinger_conj hG).2
  rw [hval, hw, (hprim x).eq_wirtinger e _ (e.1.map_source hx) ((e.1.left_inv hx).symm ▸ hxU x)]
  have key : ∀ w w' u : ℂ, w' = conj w →
      w * u + w' * conj u = ((2 * (w * u).re : ℝ) : ℂ) := fun w w' u h => by
    rw [h, ← map_mul, Complex.add_conj]
  exact key _ _ _ hc

end FarTopology.ConformalBlocks

end
