import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam
import Canon.Other.Proofs.Lemmas.Knot.IsotopyExtension
import Mathlib.Analysis.Normed.Module.Ray

/-!
# Knots with one image and one direction

Two knots that run through the same points and have the same direction at one of them differ by
a reparametrisation, and so have one type.
-/

noncomputable section

open scoped ContDiff
open Set Function

namespace Canon.Knot

/-- Knots with the same image and, at one common point, the same direction differ by a
reparametrisation of positive speed. -/
theorem exists_reparam_eq_of_range_eq {K K' : Knot} (h : range K.curve = range K'.curve)
    {s₀ t₀ : ℝ} (hst : K.curve s₀ = K'.curve t₀)
    (hray : SameRay ℝ (deriv K.curve s₀) (deriv K'.curve t₀)) :
    ∃ g : CircleReparam, ∀ t, K.curve t = K'.curve (g.toFun t) := by
  have int_of_eq : ∀ (L : Knot) (a b : ℝ), L.curve a = L.curve b → ∃ k : ℤ, b = a + k := by
    intro L a b e
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
      (QuotientAddGroup.eq.1 (L.coe_eq_of_curve_eq e))
    exact ⟨k, by simp at hk; linarith⟩
  obtain ⟨r, g, hg⟩ := exists_circleReparam K.contDiff_curve K'.contDiff_curve K.periodic_curve
    K'.periodic_curve K.deriv_curve_ne_zero K'.deriv_curve_ne_zero (int_of_eq K) (int_of_eq K')
    h.subset
  cases r
  · exact ⟨g, fun t => hg t⟩
  -- a reversed parameter would reverse the direction at the common point
  exfalso
  have he : ∀ t, K.curve t = K'.curve (g.toFun (-t)) := fun t => by simpa using hg (-t)
  obtain ⟨k, hk⟩ := int_of_eq K' _ _ (hst.symm.trans (he s₀))
  have hder : deriv K.curve s₀ = (-deriv g.toFun (-s₀)) • deriv K'.curve t₀ := by
    have hshift : deriv K'.curve (t₀ + k) = deriv K'.curve t₀ := by
      rw [← deriv_comp_add_const]
      exact congrArg (deriv · t₀) (funext fun x => by
        simpa using K'.periodic_curve.int_mul k x)
    have hin : HasDerivAt (fun t => g.toFun (-t)) (-deriv g.toFun (-s₀)) s₀ := by
      simpa [comp_def] using
        ((g.smooth.differentiable (by simp)) (-s₀)).hasDerivAt.comp s₀ (hasDerivAt_neg s₀)
    rw [show K.curve = K'.curve ∘ fun t => g.toFun (-t) from funext he,
      (((K'.contDiff_curve.differentiable (by simp)) _).hasDerivAt.scomp s₀ hin).deriv, hk, hshift]
  have hpos := g.deriv_pos (-s₀)
  rw [hder] at hray
  obtain ⟨r₁, r₂, hr₁, hr₂, e⟩ := hray.exists_pos
    (smul_ne_zero (neg_ne_zero.2 hpos.ne') (K'.deriv_curve_ne_zero t₀))
    (K'.deriv_curve_ne_zero t₀)
  rw [smul_smul] at e
  nlinarith [smul_left_injective ℝ (K'.deriv_curve_ne_zero t₀) e]

/-- Knots with the same image and, at one common point, the same direction have one type. -/
theorem type_eq_of_range_eq {K K' : Knot} (h : range K.curve = range K'.curve) {s₀ t₀ : ℝ}
    (hst : K.curve s₀ = K'.curve t₀) (hray : SameRay ℝ (deriv K.curve s₀) (deriv K'.curve t₀)) :
    K.type = K'.type :=
  let ⟨g, hg⟩ := exists_reparam_eq_of_range_eq h hst hray
  type_eq_of_ambientIsotopy .refl g hg

end Canon.Knot
