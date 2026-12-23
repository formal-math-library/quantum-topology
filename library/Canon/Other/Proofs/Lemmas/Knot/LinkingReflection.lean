import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Knot.LinkingNumber

/-!
# The Gauss integral of reflected curves

A reflection of space reverses the sign of the Gauss integral.
-/

noncomputable section

namespace Canon

/-- The reflection in a horizontal plane changes the sign of the Gauss integral. -/
theorem gaussLinkingIntegral_zReflection {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : Differentiable ℝ γ) (hδ : Differentiable ℝ δ) :
    gaussLinkingIntegral (fun t ↦ Link.zReflection (γ t)) (fun t ↦ Link.zReflection (δ t)) =
      -gaussLinkingIntegral γ δ := by
  obtain ⟨f, hf⟩ := Link.zReflection_eq_linear
  have hd : ∀ {η : ℝ → EuclideanSpace ℝ (Fin 3)}, Differentiable ℝ η → ∀ t,
      deriv (fun u ↦ Link.zReflection (η u)) t = Link.zReflection (deriv η t) := fun hη t ↦ by
    rw [← hf]
    exact (f.hasFDerivAt.comp_hasDerivAt t (hη t).hasDerivAt).deriv
  have hn : ∀ p q : EuclideanSpace ℝ (Fin 3),
      ‖Link.zReflection p - Link.zReflection q‖ = ‖p - q‖ := fun p q ↦ by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, Link.zReflection]
    congr 1
    ring
  unfold gaussLinkingIntegral
  simp only [hd hγ, hd hδ, hn]
  rw [← mul_neg, ← intervalIntegral.integral_neg]
  simp only [← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [Matrix.det_fin_three, Link.zReflection]
  simp
  ring

end Canon

end
