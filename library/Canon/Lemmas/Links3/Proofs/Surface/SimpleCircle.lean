import Canon.Lemmas.FloerLinks.Greene.Fibre.Plumbing
import Canon.Surface.Curve

/-!
# Simple circles on the standard surfaces

The simple circles in the proofs on fibred links are smooth curves in space that run once round a
closed curve on a standard surface: the parameters `t ↦ γ (exp (it))` of the smooth embeddings `γ`
of the circle with values in that surface.  So the sets of their points are the simple closed curves
with a smooth parameter.

## Main results

* `Published3.Links.isSimpleCircle_iff`: simple circles and smooth embeddings of the circle.
* `Published3.Links.exists_isSimpleCircle_iff`: their sets of points among the simple closed curves.
-/

open FloerLinks.Greene.Fibre Set Topology
open scoped Manifold ContDiff

namespace Published3.Links

variable {g : ℕ}

/-- **Simple circles** are the parameters of smoothly embedded circles on the surface. -/
theorem isSimpleCircle_iff {a : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsSimpleCircle g a ↔ ∃ γ : Circle → EuclideanSpace ℝ (Fin 3),
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ γ ∧ range γ ⊆ Surface.standard g ∧
        ∀ t, γ (Circle.exp t) = a t := by
  constructor
  · intro h
    refine ⟨_, Manifold.isSmoothEmbedding_circleDescent (by simp) h.contDiff.contMDiff h.periodic
      (fun t h0 => h.deriv_ne_zero t ?_) h.injective, ?_, Manifold.circleDescent_exp h.periodic⟩
    · rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, h0]
      rfl
    · rintro _ ⟨z, rfl⟩
      exact h.mem _
  · rintro ⟨γ, hγ, hr, e⟩
    obtain rfl : γ ∘ Circle.exp = a := funext e
    obtain ⟨h1, h2, h3, h4⟩ := hγ.comp_circleExp (by simp)
    refine ⟨h1.contDiff, h2, fun t => hr ⟨_, rfl⟩, fun t h0 => h3 t ?_, h4⟩
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext_ring (fderiv_apply_one_eq_deriv.trans h0)

/-- A set on the surface consists of the points of a simple circle exactly when it is a simple
closed curve in the official sense that is the image of a smooth embedding of the circle in
space. -/
theorem exists_isSimpleCircle_iff {C : Set (Surface.standard g)} :
    (∃ a, IsSimpleCircle g a ∧ range a = (↑) '' C) ↔ Surface.IsSimpleClosedCurve C ∧
      ∃ γ : Circle → EuclideanSpace ℝ (Fin 3),
        Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ γ ∧ range γ = (↑) '' C := by
  constructor
  · rintro ⟨a, ha, hC⟩
    obtain ⟨γ, hγ, hr, e⟩ := isSimpleCircle_iff.1 ha
    have h : range γ = (↑) '' C := by
      rw [← hC, ← funext e]
      exact (Circle.exp_surjective.range_comp γ).symm
    refine ⟨⟨fun z => ⟨γ z, hr ⟨z, rfl⟩⟩, hγ.isEmbedding.codRestrict _ _, ?_⟩, γ, hγ, h⟩
    rw [← Subtype.val_injective.image_injective.eq_iff, ← h, ← range_comp]
    rfl
  · rintro ⟨-, γ, hγ, h⟩
    refine ⟨γ ∘ Circle.exp, isSimpleCircle_iff.2 ⟨γ, hγ, ?_, fun t => rfl⟩,
      (Circle.exp_surjective.range_comp γ).trans h⟩
    rw [h]
    exact Subtype.coe_image_subset _ C

end Published3.Links
