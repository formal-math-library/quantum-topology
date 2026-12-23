/-
Lemmas only: lifts to the cover of the solid torus of nearby maps, and their derivatives.
-/
import Canon.Lemmas.SkeinCount.Bands.SolidTorus
import Canon.Lemmas.SkeinCount.Stability.BoundaryHit
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Nearby lifts

A map to the solid torus near the image of one to the cover is lifted by turning its angle by the
least amount.  Derivatives of the inner maps converge when those of the outer ones and of the
compositions do and the limit of the outer ones is injective.

## Main definitions

* `SkeinsOnBranes.Hyperbolic.liftNear`: the lift near a given point.

## Main results

* `SkeinsOnBranes.Hyperbolic.tendsto_fderiv_of_comp`: derivatives of the inner maps.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Skein Manifold
open scoped Manifold ContDiff Real

noncomputable section

namespace SkeinsOnBranes.Hyperbolic

/-- The point over `m` whose angle differs from that of `p` by the argument of their quotient. -/
def liftNear (p : ℝ × ℂ) (m : Circle × ℂ) : ℝ × ℂ :=
  (p.1 + Complex.arg ((m.1 / Circle.exp p.1 : Circle) : ℂ), m.2)

/-- The pairs of a point and an image for which the lift near the point is smooth. -/
def nearPairs : Set ((ℝ × ℂ) × (Circle × ℂ)) :=
  {q | ((q.2.1 / Circle.exp q.1.1 : Circle) : ℂ) ∈ Complex.slitPlane}

/-- It is a lift. -/
theorem cover_liftNear (p : ℝ × ℂ) (m : Circle × ℂ) : SolidTorus.cover (liftNear p m) = m := by
  refine Prod.ext ?_ rfl
  show Circle.exp (p.1 + _) = m.1
  rw [Circle.exp_add, Circle.exp_arg, mul_div_cancel]

/-- A lift less than half a turn away is the nearby lift. -/
theorem liftNear_eq {p q : ℝ × ℂ} {m : Circle × ℂ} (h : SolidTorus.cover q = m)
    (hlt : |q.1 - p.1| < π) : liftNear p m = q := by
  subst h
  refine Prod.ext ?_ rfl
  show p.1 + Complex.arg ((Circle.exp q.1 / Circle.exp p.1 : Circle) : ℂ) = q.1
  rw [← Circle.exp_sub, Circle.arg_exp (by linarith [(abs_lt.1 hlt).1]) (by linarith [(abs_lt.1 hlt).2])]
  ring

/-- The lift near a point of its own image is the point. -/
theorem liftNear_cover (p : ℝ × ℂ) : liftNear p (SolidTorus.cover p) = p :=
  liftNear_eq rfl (by simpa using Real.pi_pos)

/-- The pairs for which the nearby lift is smooth form an open set. -/
theorem isOpen_nearPairs : IsOpen nearPairs := by
  have h : Continuous fun q : (ℝ × ℂ) × (Circle × ℂ) => q.2.1 / Circle.exp q.1.1 :=
    (continuous_fst.comp continuous_snd).div'
      (Circle.exp.continuous.comp (continuous_fst.comp continuous_fst))
  exact Complex.isOpen_slitPlane.preimage (continuous_subtype_val.comp h)

/-- A point and its image are such a pair. -/
theorem mem_nearPairs (p : ℝ × ℂ) : (p, SolidTorus.cover p) ∈ nearPairs := by
  simp [nearPairs, SolidTorus.cover, Complex.one_mem_slitPlane]

/-- The nearby lift is smooth on its pairs. -/
theorem contMDiffAt_liftNear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {A : Type*} [TopologicalSpace A]
    [ChartedSpace H A] {f : A → ℝ × ℂ} {g : A → Circle × ℂ} {x : A}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ × ℂ) ∞ f x) (hg : ContMDiffAt I ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ g x)
    (h : (f x, g x) ∈ nearPairs) :
    ContMDiffAt I 𝓘(ℝ, ℝ × ℂ) ∞ (fun a => liftNear (f a) (g a)) x := by
  have hf1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun a => (f a).1) x :=
    contDiff_fst.contMDiff.contMDiffAt.comp x hf
  have hg1 : ContMDiffAt I (𝓡 1) ∞ (fun a => (g a).1) x := contMDiffAt_fst.comp x hg
  have hg2 : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun a => (g a).2) x := contMDiffAt_snd.comp x hg
  have he : ContMDiffAt I (𝓡 1) ∞ (fun a => Circle.exp (f a).1) x :=
    contMDiff_circleExp.contMDiffAt.comp x hf1
  have hq : ContMDiffAt I 𝓘(ℝ, ℂ) ∞
      (fun a => (((g a).1 / Circle.exp (f a).1 : Circle) : ℂ)) x := by
    simp only [div_eq_mul_inv]
    exact SolidTorus.contMDiff_coe_circle.contMDiffAt.comp x (hg1.mul he.inv)
  have harg : ContDiffAt ℝ ∞ Complex.arg (((g x).1 / Circle.exp (f x).1 : Circle) : ℂ) := by
    have h1 := Complex.imCLM.contDiff.contDiffAt.comp _
      ((Complex.contDiffAt_log h (n := ∞)).restrict_scalars ℝ)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z => (Complex.log_im z).symm)
  exact (hf1.add (harg.contMDiffAt.comp x hq)).prodMk_space hg2

/-- The nearby lift is continuous at a point and its image. -/
theorem tendsto_liftNear (p : ℝ × ℂ) :
    Tendsto (fun q : (ℝ × ℂ) × (Circle × ℂ) => liftNear q.1 q.2)
      (𝓝 (p, SolidTorus.cover p)) (𝓝 p) := by
  have h : ContMDiffAt (𝓘(ℝ, ℝ × ℂ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q : (ℝ × ℂ) × (Circle × ℂ) => liftNear q.1 q.2) (p, SolidTorus.cover p) :=
    contMDiffAt_liftNear contMDiffAt_fst contMDiffAt_snd (mem_nearPairs p)
  simpa [liftNear_cover] using h.continuousAt.tendsto

/-- **Derivatives of inner maps.**  If the derivatives of the outer maps tend to an injective map
and those of the compositions to its composition with `L`, those of the inner maps tend to `L`. -/
theorem tendsto_fderiv_of_comp {α P W Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {l : Filter α} {g : α → P → W} {f : α → Q → P}
    {x : α → Q} {D : P →L[ℝ] W} {L : Q →L[ℝ] P} (hD : Function.Injective D)
    (hgd : ∀ᶠ a in l, DifferentiableAt ℝ (g a) (f a (x a)))
    (hfd : ∀ᶠ a in l, DifferentiableAt ℝ (f a) (x a))
    (hg : Tendsto (fun a => fderiv ℝ (g a) (f a (x a))) l (𝓝 D))
    (hgf : Tendsto (fun a => fderiv ℝ (g a ∘ f a) (x a)) l (𝓝 (D.comp L))) :
    Tendsto (fun a => fderiv ℝ (f a) (x a)) l (𝓝 L) := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective D.toLinearMap
    (LinearMap.ker_eq_bot.2 hD)
  let R : W →L[ℝ] P := r.toContinuousLinearMap
  have hRD : R.comp D = 1 := ContinuousLinearMap.ext fun p => LinearMap.congr_fun hr p
  have hA : Tendsto (fun a => R.comp (fderiv ℝ (g a) (f a (x a)))) l (𝓝 (1 : P →L[ℝ] P)) :=
    hRD ▸ ((ContinuousLinearMap.compL ℝ P W P R).continuous.tendsto D).comp hg
  have hinv : Tendsto (fun a => Ring.inverse (R.comp (fderiv ℝ (g a) (f a (x a))))) l
      (𝓝 (1 : P →L[ℝ] P)) := by
    have h1 := (NormedRing.inverse_continuousAt (1 : (P →L[ℝ] P)ˣ)).tendsto
    rw [Units.val_one, Ring.inverse_one] at h1
    exact h1.comp hA
  have hRL : R.comp (D.comp L) = L := by
    rw [← ContinuousLinearMap.comp_assoc, hRD]
    rfl
  have hRgf : Tendsto (fun a => R.comp (fderiv ℝ (g a ∘ f a) (x a))) l (𝓝 L) :=
    hRL ▸ ((ContinuousLinearMap.compL ℝ Q W P R).continuous.tendsto (D.comp L)).comp hgf
  have hcomp : Tendsto (fun a => (Ring.inverse (R.comp (fderiv ℝ (g a) (f a (x a))))).comp
      (R.comp (fderiv ℝ (g a ∘ f a) (x a)))) l (𝓝 L) :=
    (isBoundedBilinearMap_comp.continuous.tendsto ((1 : P →L[ℝ] P), L)).comp
      (hinv.prodMk_nhds hRgf)
  refine hcomp.congr' ?_
  filter_upwards [hgd, hfd, hA.eventually (Units.isOpen.mem_nhds isUnit_one)] with a hag haf hu
  rw [fderiv_comp (x a) hag haf, ← ContinuousLinearMap.comp_assoc R, ← ContinuousLinearMap.comp_assoc,
    show (Ring.inverse (R.comp (fderiv ℝ (g a) (f a (x a))))).comp
      (R.comp (fderiv ℝ (g a) (f a (x a)))) = 1 from Ring.inverse_mul_cancel _ hu]
  rfl

end SkeinsOnBranes.Hyperbolic
