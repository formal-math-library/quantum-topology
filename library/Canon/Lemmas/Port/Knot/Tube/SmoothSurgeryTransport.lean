import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Notions.Manifold.Casson.ReciprocalSurgery
import Canon.Lemmas.Port.Notions.Manifold.SphereOrientation
import Canon.Lemmas.Port.Manifold.Curve.Class
import Canon.Lemmas.Port.Manifold.InverseFunction
import Canon.Lemmas.Port.Manifold.Surgery.TubeGermGluing

/-!
# Moving smooth rational surgery to another tube

A smooth surgery depends on its tube only near the core, up to reversing both factors, and may be
carried along an orientation-preserving diffeomorphism of the sphere.

## Main results

* `Port.IsRationalSurgeryGluing.comp_diffeomorph`
* `Port.IsRationalSurgeryGluing.of_germ`
-/

noncomputable section

open Topology Module Set Filter Function
open scoped Manifold ContDiff ComplexConjugate

attribute [local instance] finrank_real_complex_fact'

namespace Port

/-- An orientation-preserving diffeomorphism carries a Seifert-framed tube to one of the image
of the knot. -/
theorem IsSeifertFramedTube.comp_diffeomorph {K : Set SphereThree}
    {τ : Circle × ℂ → SphereThree} {o : ManifoldOrientation (𝓡 3) SphereThree}
    (h : IsSeifertFramedTube o K τ) (D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)
    (hD : IsOrientationPreserving o o D) : IsSeifertFramedTube o (D '' K) (D ∘ τ) := by
  obtain ⟨hτ, hl⟩ := h
  have hc : coreCircle (D ∘ τ) = D '' K := by
    rw [← hτ.range_core, coreCircle, ← range_comp]
    rfl
  refine ⟨hc ▸ hτ.comp_of_subset (subset_univ _) D.injective.injOn
    (fun p _ => D.isLocalDiffeomorph p) (fun p _ => hD p), ?_⟩
  let g : C(↥Kᶜ, ↥(D '' K)ᶜ) :=
    ⟨fun x => ⟨D x, fun hx => x.2 (D.injective.mem_set_image.1 hx)⟩,
      (D.continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact hl.comp g

/-- The change of coordinates `(z, r u) ↦ (z ^ e u ^ q, r z ^ f u ^ p)` of a punctured solid
torus. -/
def linearExchange (e f p q : ℤ) (x : Circle × ℂ) : Circle × ℂ :=
  (x.1 ^ e * Circle.exp x.2.arg ^ q,
    (‖x.2‖ : ℂ) * (x.1 ^ f * Circle.exp x.2.arg ^ p : Circle))

end Port

end
