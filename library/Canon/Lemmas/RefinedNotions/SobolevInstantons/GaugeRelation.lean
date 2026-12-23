/-
Connections on a marked bifold bundle up to gauge transformations of class `C¹`.
-/
import Canon.Lemmas.RefinedNotions.SobolevInstantons.Basic
import Canon.Lemmas.RefinedNotions.SobolevInstantons.SpinAutomorphism

/-!
# Gauge equivalence in class `C¹`

The gauge transformations of determinant one of class `C¹` make an equivalence relation on the
connection forms of a marked bundle.

## Main results

* `RefinedNotions.IsGaugeBetween.of_isIso`: isomorphisms of smooth connections.
* `RefinedNotions.IsGaugeBetween.covariantDeriv_eq`: the covariant derivative.
* `RefinedNotions.equivalence_isGaugeBetween`: the equivalence relation.
-/

open scoped Manifold ContDiff
open Set InstantonWeb FarTopology.Excision
open FarTopology.Excision.FrameHolonomy (isRotation_star mul_star_of_isRotation)
open GaugeAnalysis (pderiv_mul_end)

namespace RefinedNotions

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {X : CobordismData a b left right S₄ w₄ φ₄} {c : MarkedConnection X.atlas univ w₄}
  {B C C' : FrameOneForm X.atlas} {τ τ' : FrameZeroForm X.atlas}

/-- Isomorphisms of smooth connections on the bundle are gauge transformations of class `C¹`. -/
theorem IsGaugeBetween.of_isIso {B C : {B // c.bundle.IsConnection B}}
    (h : (c.withForm B).IsIso (c.withForm C) τ) : IsGaugeBetween c B C τ :=
  ⟨fun i => (h.1.1 i).of_le (by norm_cast), h.1.2.1, h.1.2.2, h.2.1, h.2.2⟩

/-- The covariant derivative of a gauge transformation from `A₀ + u` to `A₀ + u'`. -/
theorem IsGaugeBetween.covariantDeriv_eq (h : IsGaugeBetween c B C τ) {i : X.atlas.Index}
    {x : Coord 4} (hx : x ∈ X.atlas.domain i) (μ : Fin 4) :
    pderiv μ (τ i) x + ⁅c.form i x μ, τ i x⁆ =
      τ i x * (B - c.form) i x μ - (C - c.form) i x μ * τ i x := by
  have h1 := h.carries i x hx μ
  simp only [Pi.sub_apply, Ring.lie_def, mul_sub, sub_mul]
  rw [h1]
  abel

/-- The quotient of two gauge transformations of one connection. -/
theorem IsGaugeBetween.mul_star (h : IsGaugeBetween c B C τ) (h' : IsGaugeBetween c B C' τ') :
    IsGaugeBetween c C C' fun i x => τ' i x * star (τ i x) := by
  have hs : ContDiff ℝ 1 (star : End3 → End3) :=
    GaugeAnalysis.BifoldConnection.contDiff_star.of_le (by norm_cast)
  refine ⟨fun i => (h'.contDiffOn i).clm_comp (hs.comp_contDiffOn (h.contDiffOn i)),
    fun i x hx => GaugeAnalysis.isRotation_mul (h'.isRotation i x hx)
      (isRotation_star (h.isRotation i x hx)), fun i j x y hx hy hxy => ?_, fun i x hx μ => ?_,
    isCompatible_mul_star h.isRotation h.isCompatible h'.isCompatible⟩
  · have e : c.bundle.transition i j x y * star (τ i x) =
        star (τ j y) * c.bundle.transition i j x y := by
      calc c.bundle.transition i j x y * star (τ i x)
          = star (τ j y) * (τ j y * c.bundle.transition i j x y) * star (τ i x) := by
            rw [← mul_assoc, (h.isRotation j y hy.1).1, one_mul]
        _ = star (τ j y) * c.bundle.transition i j x y := by
            rw [← h.transition_mul i j x y hx hy hxy, mul_assoc, mul_assoc,
              mul_star_of_isRotation (h.isRotation i x hx.1), mul_one]
    rw [← mul_assoc, h'.transition_mul i j x y hx hy hxy, mul_assoc, e, mul_assoc]
  · have hn := (X.atlas.isOpen_domain i).mem_nhds hx
    have hd : DifferentiableAt ℝ (τ i) x :=
      ((h.contDiffOn i).contDiffAt hn).differentiableAt one_ne_zero
    have hd' : DifferentiableAt ℝ (τ' i) x :=
      ((h'.contDiffOn i).contDiffAt hn).differentiableAt one_ne_zero
    have hds : DifferentiableAt ℝ (fun y => star (τ i y)) x :=
      (hs.differentiable one_ne_zero).differentiableAt.comp x hd
    have e : pderiv μ (fun y => star (τ i y)) x * τ i x = -(star (τ i x) * pderiv μ (τ i) x) := by
      have h1 : (fun y => star (τ i y) * τ i y) =ᶠ[nhds x] fun _ => (1 : End3) :=
        Filter.eventually_of_mem hn fun y hy => (h.isRotation i y hy).1
      rw [eq_neg_iff_add_eq_zero, ← pderiv_mul_end hds hd]
      simp [pderiv, h1.fderiv_eq]
    have e' : B i x μ * star (τ i x) =
        star (τ i x) * C i x μ - pderiv μ (fun y => star (τ i y)) x := by
      have h1 : (star (τ i x) * C i x μ - pderiv μ (fun y => star (τ i y)) x) * τ i x =
          B i x μ := by
        rw [sub_mul, e, mul_assoc, h.carries i x hx μ, mul_sub, ← mul_assoc,
          (h.isRotation i x hx).1, one_mul, sub_neg_eq_add, sub_add_cancel]
      rw [← h1, mul_assoc, mul_star_of_isRotation (h.isRotation i x hx), mul_one]
    rw [pderiv_mul_end hd' hds, ← mul_assoc, h'.carries i x hx μ, sub_mul, mul_assoc, e', mul_sub,
      mul_assoc]
    abel

/-- **Gauge transformations of class `C¹`** make an equivalence relation. -/
theorem equivalence_isGaugeBetween : Equivalence fun B C => ∃ τ, IsGaugeBetween c B C τ := by
  have h (B : FrameOneForm X.atlas) : IsGaugeBetween c B B fun _ _ => 1 :=
    have h1 := GaugeAnalysis.BifoldConnection.isIso_refl c
    ⟨fun i => contDiffOn_const, h1.1.2.1, h1.1.2.2, GaugeAnalysis.BifoldConnection.carries_refl B,
      h1.2.2⟩
  exact ⟨fun B => ⟨_, h B⟩, fun ⟨_, h'⟩ => ⟨_, h'.mul_star (h _)⟩,
    fun ⟨_, h1⟩ ⟨_, h2⟩ => ⟨_, (h1.mul_star (h _)).mul_star h2⟩⟩

end RefinedNotions
