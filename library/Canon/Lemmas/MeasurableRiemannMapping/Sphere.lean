/-
Homeomorphisms of the plane and of the Riemann sphere.
-/
import Canon.Analysis.Complex.BeltramiEquation
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# From the plane to the Riemann sphere

A homeomorphism of the sphere fixing `∞` is the extension of exactly one homeomorphism of the
plane, and it preserves orientation exactly when that one has local degree one everywhere.

## Main results

* `MeasurableRiemann.exists_onePointCongr_eq`: homeomorphisms fixing `∞` come from the plane.
* `MeasurableRiemann.isOrientationPreserving_onePointCongr_iff`: orientation of the extension.
* `MeasurableRiemann.isNormalisedBeltramiHomeomorph_iff`: normalised solutions in terms of the
  plane.
* `MeasurableRiemann.existsUnique_isNormalisedBeltramiHomeomorph`: existence and uniqueness on
  the sphere from those on the plane.
-/

open Function Topology
open scoped OnePoint

noncomputable section

namespace MeasurableRiemann

/-- The extension at a finite point. -/
theorem onePointCongr_coe {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (g : X ≃ₜ Y)
    (x : X) : g.onePointCongr (x : OnePoint X) = (g x : OnePoint Y) :=
  rfl

/-- A homeomorphism of one-point compactifications which sends `∞` to `∞` is the extension of a
homeomorphism of the spaces. -/
theorem exists_onePointCongr_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : OnePoint X ≃ₜ OnePoint Y) (hf : f ∞ = ∞) : ∃ g : X ≃ₜ Y, g.onePointCongr = f := by
  have hne : ∀ x : X, ∃ y : Y, f (x : OnePoint X) = (y : OnePoint Y) := fun x =>
    (OnePoint.ne_infty_iff_exists.1 fun h =>
      OnePoint.coe_ne_infty x (f.injective (h.trans hf.symm))).imp fun _ => Eq.symm
  have hne' : ∀ y : Y, ∃ x : X, f.symm (y : OnePoint Y) = (x : OnePoint X) := fun y =>
    (OnePoint.ne_infty_iff_exists.1 fun h =>
      OnePoint.coe_ne_infty y ((f.apply_symm_apply _).symm.trans ((congrArg f h).trans hf))).imp
      fun _ => Eq.symm
  choose g hg using hne
  choose g' hg' using hne'
  have hgc : Continuous g := OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.2 <|
    (f.continuous.comp OnePoint.continuous_coe).congr hg
  have hg'c : Continuous g' := OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.2 <|
    (f.symm.continuous.comp OnePoint.continuous_coe).congr hg'
  let e : X ≃ₜ Y :=
    { toFun := g
      invFun := g'
      left_inv := fun x => OnePoint.coe_injective <| by
        rw [← hg', ← hg, f.symm_apply_apply]
      right_inv := fun y => OnePoint.coe_injective <| by
        rw [← hg, ← hg', f.apply_symm_apply]
      continuous_toFun := hgc
      continuous_invFun := hg'c }
  refine ⟨e, Homeomorph.ext fun x => ?_⟩
  induction x using OnePoint.rec with
  | infty => exact hf.symm
  | coe x => exact (hg x).symm

/-- The extension of a homeomorphism of the plane preserves orientation exactly when the
homeomorphism has local degree one at every point. -/
theorem isOrientationPreserving_onePointCongr_iff (g : ℂ ≃ₜ ℂ) :
    RiemannSphere.IsOrientationPreserving g.onePointCongr ↔
      ∀ x, IsOrientationPreservingAt g x :=
  ⟨fun h x => h x (g x) rfl, fun h x _ _ => h x⟩

/-- Normalised solutions on the sphere are the extensions of homeomorphisms of the plane which
fix `0` and `1`, have local degree one and solve the equation. -/
theorem isNormalisedBeltramiHomeomorph_iff {μ : ℂ → ℂ} {f : OnePoint ℂ ≃ₜ OnePoint ℂ} :
    Complex.IsNormalisedBeltramiHomeomorph μ f ↔ ∃ g : ℂ ≃ₜ ℂ, g.onePointCongr = f ∧
      g 0 = 0 ∧ g 1 = 1 ∧ (∀ x, IsOrientationPreservingAt g x) ∧
      Complex.IsBeltramiSolution μ g := by
  constructor
  · rintro ⟨h0, h1, hi, ho, g₁, hg₁, hb⟩
    obtain ⟨g, rfl⟩ := exists_onePointCongr_eq f hi
    have hge : ⇑g = g₁ := funext fun z =>
      OnePoint.coe_injective ((onePointCongr_coe g z).symm.trans (hg₁ z))
    exact ⟨g, rfl, OnePoint.coe_injective h0, OnePoint.coe_injective h1,
      (isOrientationPreserving_onePointCongr_iff g).1 ho, hge ▸ hb⟩
  · rintro ⟨g, rfl, h0, h1, ho, hb⟩
    exact ⟨congrArg OnePoint.some h0, congrArg OnePoint.some h1, rfl,
      (isOrientationPreserving_onePointCongr_iff g).2 ho, g, fun _ => rfl, hb⟩

/-- Existence and uniqueness of normalised solutions on the sphere follow from those of
homeomorphisms of the plane. -/
theorem existsUnique_isNormalisedBeltramiHomeomorph {μ : ℂ → ℂ} (g : ℂ ≃ₜ ℂ)
    (h0 : g 0 = 0) (h1 : g 1 = 1) (ho : ∀ x, IsOrientationPreservingAt g x)
    (hb : Complex.IsBeltramiSolution μ g)
    (huniq : ∀ g' : ℂ ≃ₜ ℂ, g' 0 = 0 → g' 1 = 1 → Complex.IsBeltramiSolution μ g' → g' = g) :
    ∃! f : OnePoint ℂ ≃ₜ OnePoint ℂ, Complex.IsNormalisedBeltramiHomeomorph μ f := by
  refine ⟨g.onePointCongr,
    isNormalisedBeltramiHomeomorph_iff.2 ⟨g, rfl, h0, h1, ho, hb⟩, fun f hf => ?_⟩
  obtain ⟨g', rfl, h0', h1', -, hb'⟩ := isNormalisedBeltramiHomeomorph_iff.1 hf
  rw [huniq g' h0' h1' hb']

end MeasurableRiemann
