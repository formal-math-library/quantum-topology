/-
The 3-manifolds fibred over the circle are the mapping tori of surfaces.
-/
import Canon.Lemmas.CircleFibration.MappingTorus
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.Topology.MappingTorus.Isotopy
import Canon.Manifold3.FibredOverCircle
import Canon.Manifold3.PuncturedSurfaceBundle

/-!
# Fibred 3-manifolds as mapping tori

A bundle over the circle is glued from the product of its fibre with an interval by a
homeomorphism of the fibre, the monodromy.  So a 3-manifold is fibred over the circle exactly when
it is the mapping torus of a compact connected surface, and it is a punctured surface bundle exactly
when it is the mapping torus of a punctured surface.

## Main results

* `MappingTorusB.exists_trivialization_iff`: bundles over the circle are mapping tori.
* `Manifold3.isFibredOverCircle_iff_exists_homeomorph`: 3-manifolds fibred over the circle.
* `Manifold3.isPuncturedSurfaceBundle_iff_exists_homeomorph`: punctured surface bundles.
-/

open Bundle TopManifold

universe u

/-- **Bundles over the circle are mapping tori.**  A space `N` has a locally trivial map to the
circle with fibre `F` if and only if it is homeomorphic to the mapping torus of a homeomorphism of
`F`. -/
theorem MappingTorusB.exists_trivialization_iff {N F : Type*} [TopologicalSpace N]
    [TopologicalSpace F] :
    (∃ f : C(N, Circle), ∀ b : Circle, ∃ e : Trivialization F f, b ∈ e.baseSet) ↔
      ∃ φ : F ≃ₜ F, Nonempty (N ≃ₜ MappingTorusB φ) := by
  refine ⟨fun ⟨f, hf⟩ => ?_, fun ⟨φ, ⟨g⟩⟩ => ⟨(proj φ).comp g,
    ((isPresentation_mk φ).homeomorph_comp g.symm).exists_trivialization
      fun a => by simpa using proj_mk φ a.1 a.2⟩⟩
  obtain _ | ⟨⟨x⟩⟩ := isEmpty_or_nonempty N
  · have : IsEmpty F := ⟨fun y => by
      obtain ⟨e, he⟩ := hf 1
      exact isEmptyElim ((e.preimageSingletonHomeomorph he).symm y : N)⟩
    have : IsEmpty (MappingTorusB (Homeomorph.refl F)) :=
      ⟨fun m => isEmptyElim ((isPresentation_mk (Homeomorph.refl F)).surjective m).choose.1⟩
    exact ⟨Homeomorph.refl F, ⟨Homeomorph.empty⟩⟩
  · have hfib (b : Circle) : ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet := by
      obtain ⟨e, he⟩ := hf b
      obtain ⟨e', h⟩ := e.exists_preimage_singleton he
      exact ⟨e', h ▸ he⟩
    obtain ⟨e, he⟩ := hf (f x)
    obtain ⟨Φ, h, hΦ⟩ := Topology.CircleBundle.exists_isUnwrapping f hfib x
    obtain ⟨g, -⟩ := exists_homeomorph_comp_mk
      (hΦ.isPresentation.conj_homeomorph (e.preimageSingletonHomeomorph he))
    exact ⟨_, ⟨g.symm⟩⟩

namespace Manifold3

variable {N : Type u} [TopologicalSpace N]

/-- The spaces **fibred over the circle** are the mapping tori of the homeomorphisms `φ` of compact
connected surfaces `F`, possibly with boundary: the products `F × [0, 1]` with `(x, 0)` glued to
`(φ x, 1)`, up to homeomorphism. -/
theorem isFibredOverCircle_iff_exists_homeomorph :
    IsFibredOverCircle N ↔ ∃ (F : Type u) (_ : TopologicalSpace F) (φ : F ≃ₜ F),
      CompactSpace F ∧ IsTopologicalManifold 2 F ∧ ConnectedSpace F ∧
        Nonempty (N ≃ₜ MappingTorusB φ) := by
  refine ⟨fun ⟨f, F, _, hK, hF, hc, hf⟩ => ?_, fun ⟨F, _, φ, hK, hF, hc, hg⟩ => ?_⟩
  · obtain ⟨φ, hg⟩ := MappingTorusB.exists_trivialization_iff.1 ⟨f, hf⟩
    exact ⟨F, inferInstance, φ, hK, hF, hc, hg⟩
  · obtain ⟨f, hf⟩ := MappingTorusB.exists_trivialization_iff.2 ⟨φ, hg⟩
    exact ⟨f, F, inferInstance, hK, hF, hc, hf⟩

/-- The **punctured surface bundles** over the circle are the mapping tori of the homeomorphisms of
punctured surfaces: closed connected surfaces without a finite, nonempty set of points. -/
theorem isPuncturedSurfaceBundle_iff_exists_homeomorph :
    IsPuncturedSurfaceBundle N ↔ ∃ (F : Type u) (_ : TopologicalSpace F) (P : Finset F)
      (φ : ↥(↑P : Set F)ᶜ ≃ₜ ↥(↑P : Set F)ᶜ), IsClosedManifold 2 F ∧ ConnectedSpace F ∧
        P.Nonempty ∧ Nonempty (N ≃ₜ MappingTorusB φ) := by
  refine ⟨fun ⟨f, F, _, P, hF, hc, hP, hf⟩ => ?_, fun ⟨F, _, P, φ, hF, hc, hP, hg⟩ => ?_⟩
  · obtain ⟨φ, hg⟩ := MappingTorusB.exists_trivialization_iff.1 ⟨f, hf⟩
    exact ⟨F, inferInstance, P, φ, hF, hc, hP, hg⟩
  · obtain ⟨f, hf⟩ := MappingTorusB.exists_trivialization_iff.2 ⟨φ, hg⟩
    exact ⟨f, F, inferInstance, P, hF, hc, hP, hf⟩

end Manifold3
