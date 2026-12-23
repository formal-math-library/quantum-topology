/-
A pointed Heegaard diagram depends on its circles through their images only.
-/
import Canon.Manifold3.PointedHeegaardDiagram
import Canon.Lemmas.Topology.RadialExtension

/-!
# Pointed Heegaard diagrams and the parametrisation of their circles

The circles of a pointed Heegaard diagram are parametrised closed curves, but the notion uses
them through their images only: two simple closed curves with the same image differ by a
homeomorphism of the circle, and the cone of this homeomorphism turns a disc bounded by the
first curve into a disc bounded by the second.

## Main results

* `Manifold3.exists_circle_reparametrisation`: two simple closed curves with the same image
  differ by a homeomorphism of the circle.
* `Manifold3.exists_disc_reparametrisation`: a homeomorphism of the circle extends to a
  homeomorphism of the closed unit disc that keeps the distance to the centre.
* `Manifold3.IsPointedHeegaardDiagram.congr`: families of simple closed curves with the same
  images as the circles of a pointed Heegaard diagram form a pointed Heegaard diagram.
-/

open Set Topology Metric

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- Two simple closed curves with the same image differ by a homeomorphism of the circle. -/
theorem exists_circle_reparametrisation {e e' : Circle → M} (he : IsEmbedding e)
    (he' : IsEmbedding e') (hr : range e = range e') :
    ∃ ρ : Circle ≃ₜ Circle, ∀ u, e' (ρ u) = e u := by
  refine ⟨(he.toHomeomorph.trans (Homeomorph.setCongr hr)).trans he'.toHomeomorph.symm,
    fun u => ?_⟩
  have h1 := he'.toHomeomorph.apply_symm_apply ⟨e u, hr ▸ mem_range_self u⟩
  have h2 := congrArg Subtype.val h1
  rw [IsEmbedding.toHomeomorph_apply_coe] at h2
  exact h2

/-- A homeomorphism of the circle extends, by coning, to a homeomorphism of the closed unit disc
that keeps the distance to the centre. -/
theorem exists_disc_reparametrisation (ρ : Circle ≃ₜ Circle) :
    ∃ C : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ z, ‖((C z : closedBall (0 : ℂ) 1) : ℂ)‖ = ‖(z : ℂ)‖) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        ((C z : closedBall (0 : ℂ) 1) : ℂ) = ρ u := by
  let e : Circle ≃ₜ sphere (0 : ℂ) 1 :=
    { toFun := fun u => ⟨(u : ℂ), mem_sphere_zero_iff_norm.2 u.norm_coe⟩
      invFun := fun z => ⟨(z : ℂ), z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let f : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 := (e.symm.trans ρ).trans e
  refine ⟨Homeomorph.radialExtensionClosedBall f, fun z => ?_, fun z u hz => ?_⟩
  · rw [Homeomorph.coe_radialExtensionClosedBall, Homeomorph.norm_radialExtension]
  · rw [Homeomorph.coe_radialExtensionClosedBall, hz]
    exact Homeomorph.radialExtension_of_mem_sphere f (e u)

/-- A disc bounded by a simple closed curve gives a disc bounded by any simple closed curve with
the same image: the two discs have the same points, and the points at distance `1` of the centre
are the same. -/
theorem exists_disc_of_range_eq {e e' : Circle → M} (he : IsEmbedding e) (he' : IsEmbedding e')
    (hr : range e' = range e) {F : closedBall (0 : ℂ) 1 → M} (hF : IsEmbedding F)
    (hFe : ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = e u) :
    ∃ F' : closedBall (0 : ℂ) 1 → M, IsEmbedding F' ∧ range F' = range F ∧
      (∀ z, ∃ z', F' z = F z' ∧ ‖(z' : ℂ)‖ = ‖(z : ℂ)‖) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F' z = e' u := by
  obtain ⟨ρ, hρ⟩ := exists_circle_reparametrisation he' he hr
  obtain ⟨C, hC, hCρ⟩ := exists_disc_reparametrisation ρ
  refine ⟨F ∘ C, hF.comp C.isEmbedding, C.surjective.range_comp F, fun z => ⟨C z, rfl, hC z⟩,
    fun z u hz => ?_⟩
  rw [Function.comp_apply, hFe (C z) (ρ u) (hCρ z u hz), hρ]

/-- Families of simple closed curves with the same images as the circles of a pointed Heegaard
diagram form a pointed Heegaard diagram with the same basepoints: the notion uses the circles
through their images only. -/
theorem IsPointedHeegaardDiagram.congr [T2Space M] {g k : ℕ} {H₁ H₂ : Set M}
    {α β α' β' : Fin (g + k - 1) → Circle → M} {w : Fin k → M}
    (h : IsPointedHeegaardDiagram g k H₁ H₂ α β w)
    (hα : ∀ i, IsEmbedding (α' i)) (hβ : ∀ i, IsEmbedding (β' i))
    (eα : ∀ i, range (α' i) = range (α i)) (eβ : ∀ i, range (β' i) = range (β i)) :
    IsPointedHeegaardDiagram g k H₁ H₂ α' β' w := by
  have cα : circleSet α' = circleSet α := by simp only [circleSet, eα]
  have cβ : circleSet β' = circleSet β := by simp only [circleSet, eβ]
  refine
    { isHeegaardSplitting := h.isHeegaardSplitting
      lower_isEmbedding := hα
      upper_isEmbedding := hβ
      lower_subset := fun i => ?_
      upper_subset := fun i => ?_
      lower_disjoint := fun i j hij => ?_
      upper_disjoint := fun i j hij => ?_
      lower_bounds := fun i => ?_
      upper_bounds := fun i => ?_
      transverse := ?_
      basepoint_pos := h.basepoint_pos
      basepoint_injective := h.basepoint_injective
      basepoint_mem := ?_
      lower_component := ?_
      upper_component := ?_ }
  · rw [eα]
    exact h.lower_subset i
  · rw [eβ]
    exact h.upper_subset i
  · change Disjoint (range (α' i)) (range (α' j))
    rw [eα, eα]
    exact h.lower_disjoint hij
  · change Disjoint (range (β' i)) (range (β' j))
    rw [eβ, eβ]
    exact h.upper_disjoint hij
  · obtain ⟨F, hF, hF1, hF2, hF3⟩ := h.lower_bounds i
    obtain ⟨F', hF', hr, hn, hF3'⟩ :=
      exists_disc_of_range_eq (h.lower_isEmbedding i) (hα i) (eα i) hF hF3
    refine ⟨F', hF', hr ▸ hF1, fun z => ?_, hF3'⟩
    obtain ⟨z', hz', hnz⟩ := hn z
    rw [hz', hF2, hnz]
  · obtain ⟨F, hF, hF1, hF2, hF3⟩ := h.upper_bounds i
    obtain ⟨F', hF', hr, hn, hF3'⟩ :=
      exists_disc_of_range_eq (h.upper_isEmbedding i) (hβ i) (eβ i) hF hF3
    refine ⟨F', hF', hr ▸ hF1, fun z => ?_, hF3'⟩
    obtain ⟨z', hz', hnz⟩ := hn z
    rw [hz', hF2, hnz]
  · rw [cα, cβ]
    exact h.transverse
  · rw [cα, cβ]
    exact h.basepoint_mem
  · rw [cα]
    exact h.lower_component
  · rw [cβ]
    exact h.upper_component

end Manifold3
