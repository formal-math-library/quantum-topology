/-
Gauge transformations between smooth connections are smooth.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.GaugeLimitFrame
import Canon.Lemmas.RefinedNotions.SobolevInstantons.Basic

/-!
# Gauge transformations between smooth connections

A gauge transformation `τ` from a connection `B` to `B'` solves `dτ = τ B - B' τ`.  So it has one
derivative more than it has, as long as the connections have as many, and is smooth where they are.

## Main results

* `RefinedNotions.contDiffOn_of_parallel`: the solutions of the equation are smooth.
* `RefinedNotions.IsGaugeBetween.isIso`: a transformation of class `C¹` between smooth connections is
  an isomorphism of marked connections.
-/

open scoped Manifold ContDiff
open Set InstantonWeb FarTopology.Excision GaugeAnalysis

noncomputable section

namespace RefinedNotions

/-- A differentiable solution of `∂_μ g = g b_μ - b'_μ g` is as smooth as its coefficients. -/
theorem contDiffOn_of_parallel {n : ℕ} {Ω : Set (Coord n)} {b b' : Coord n → Fin n → End3}
    {g : Coord n → End3} (hΩ : IsOpen Ω) (hb : ∀ μ, ContDiffOn ℝ ∞ (b · μ) Ω)
    (hb' : ∀ μ, ContDiffOn ℝ ∞ (b' · μ) Ω) (hg : DifferentiableOn ℝ g Ω)
    (h : ∀ x ∈ Ω, ∀ μ, b' x μ * g x = g x * b x μ - pderiv μ g x) : ContDiffOn ℝ ∞ g Ω := by
  have hd : ∀ x ∈ Ω, fderiv ℝ g x = ofCoordValues fun μ => g x * b x μ - b' x μ * g x :=
    fun x hx => sub_eq_zero.1 <| norm_le_zero_iff.1 <| (norm_sub_ofCoordValues_le _ _).trans_eq <|
      Finset.sum_eq_zero fun μ _ => by rw [h x hx, sub_sub_cancel, pderiv, sub_self, norm_zero]
  refine contDiffOn_infty.2 fun m => ?_
  induction m with
  | zero => exact contDiffOn_zero.2 hg.continuousOn
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨hg, by simp, ContDiffOn.congr ?_ hd⟩
    unfold ofCoordValues
    exact ContDiffOn.sum fun μ _ => contDiffOn_const.smulRight
      ((ih.mul ((hb μ).of_le (by exact_mod_cast le_top))).sub
        (((hb' μ).of_le (by exact_mod_cast le_top)).mul ih))

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {X : CobordismData a b left right S₄ w₄ φ₄} {c : MarkedConnection X.atlas univ w₄}

/-- **A gauge transformation of class `C¹` between smooth connections is smooth.** -/
theorem IsGaugeBetween.isIso {B C : {B // c.bundle.IsConnection B}} {τ : FrameZeroForm X.atlas}
    (h : IsGaugeBetween c B C τ) : (c.withForm B).IsIso (c.withForm C) τ :=
  ⟨⟨fun i => contDiffOn_of_parallel (X.atlas.isOpen_domain i) (B.2.1 i) (C.2.1 i)
    ((h.contDiffOn i).differentiableOn (by simp)) fun x hx => h.carries i x hx,
    h.isRotation, h.transition_mul⟩, h.carries, h.isCompatible⟩

end RefinedNotions

end
