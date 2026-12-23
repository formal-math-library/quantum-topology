/-
The Schoenflies theorem on the 2-sphere.
-/
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Topology.NotHomeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Simple closed curves of the sphere bound discs

* `Surface.IsSimpleClosedCurve.ne_univ_sphere`: a simple closed curve of the 2-sphere is not the
  whole sphere.
* `Surface.IsSimpleClosedCurve.boundsDisk_sphere`: every simple closed curve of the 2-sphere
  bounds a disc.  The curve misses a point, the stereographic projection from that point carries
  the rest of the sphere onto the plane, and the Schoenflies theorem of the plane applies.
-/

open Metric Set Topology

namespace Surface

/-- A simple closed curve of the 2-sphere is not the whole sphere: the circle is not homeomorphic
to the sphere. -/
theorem IsSimpleClosedCurve.ne_univ_sphere {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (h : IsSimpleClosedCurve C) : C ≠ univ := by
  rintro rfl
  obtain ⟨γ, hγ, hr⟩ := h
  have e : Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    hγ.toHomeomorphOfSurjective (range_eq_univ.1 hr)
  exact (Circle.isEmpty_homeomorph_prod_sphere PUnit.{1}).false
    ((Homeomorph.punitProd Circle).trans e)

/-- **The Schoenflies theorem on the sphere.** Every simple closed curve of the 2-sphere bounds a
disc. -/
theorem IsSimpleClosedCurve.boundsDisk_sphere {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (h : IsSimpleClosedCurve C) : BoundsDisk C := by
  obtain ⟨p, hp⟩ : ∃ p, p ∉ C := by
    by_contra hall
    exact h.ne_univ_sphere (eq_univ_of_forall fun x => by_contra fun hx => hall ⟨x, hx⟩)
  have hCU : C ⊆ ({p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := fun x hx hxp =>
    hp (by rwa [mem_singleton_iff.1 hxp] at hx)
  -- the stereographic projection from `p`, as a homeomorphism onto the plane
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let s := stereographic' (E := EuclideanSpace ℝ (Fin 3)) 2 p
  have e₁ : ({p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≃ₜ s.source :=
    Homeomorph.setCongr (stereographic'_source p).symm
  have e₂ : s.target ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.setCongr (stereographic'_target p)).trans (Homeomorph.Set.univ _)
  let ψ : ({p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≃ₜ ℂ :=
    ((e₁.trans s.toHomeomorphSourceTarget).trans e₂).trans
      Complex.orthonormalBasisOneI.repr.toHomeomorph.symm
  -- the curve, as a simple closed curve of the punctured sphere
  have hC' : IsSimpleClosedCurve
      ((Subtype.val : ({p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) → _) ⁻¹' C) := by
    obtain ⟨γ, hγ, rfl⟩ := h
    refine ⟨codRestrict γ _ fun t => hCU (mem_range_self t), hγ.codRestrict _ _, ?_⟩
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact mem_range_self t
    · rintro ⟨t, ht⟩
      exact ⟨t, Subtype.ext ht⟩
  have hb := (boundsDisk_image_homeomorph ψ _).1
    ((isSimpleClosedCurve_image_homeomorph ψ _).2 hC').boundsDisk_complex
  have himg := hb.image IsEmbedding.subtypeVal
  rwa [Subtype.image_preimage_coe, inter_eq_right.2 hCU] at himg

end Surface
