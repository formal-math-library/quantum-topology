/-
A glued cylinder is a mapping torus.
-/
import Canon.Lemmas.Topology.MappingTorus.Quotient

/-!
# A glued cylinder is a mapping torus

A map of the cylinder `X × [0, 1]` of a compact Hausdorff space onto a Hausdorff space whose only
identifications are those of the mapping torus of a homeomorphism `φ`, `(x, 0) ∼ (φ x, 1)`,
extends to a presentation of that space as the mapping torus of `φ`.

## Main results

* `MappingTorusB.exists_isPresentation_of_cylinder`
-/

open Set Topology
open scoped unitInterval

namespace MappingTorusB

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]

/-- **A glued cylinder is a mapping torus.**  A continuous map of the cylinder of a compact
Hausdorff space onto a Hausdorff space that identifies exactly the points of one orbit of the
shifts extends to a presentation of the mapping torus. -/
theorem exists_isPresentation_of_cylinder [CompactSpace X] [T2Space X] [T2Space M] {φ : X ≃ₜ X}
    (G : C(X × I, M)) (hs : Function.Surjective G)
    (hG : ∀ a b : X × I, G a = G b ↔ SameOrbit φ (a.1, (a.2 : ℝ)) (b.1, (b.2 : ℝ))) :
    ∃ q : X × ℝ → M, IsPresentation φ q ∧ ∀ a : X × I, q (a.1, (a.2 : ℝ)) = G a := by
  have h₀ := isPresentation_mk φ
  have hc : IsQuotientMap fun a : X × I => mk φ (a.1, (a.2 : ℝ)) := h₀.isQuotientMap_restrict_Icc
  let g : MappingTorusB φ → M := fun m => G (Function.surjInv hc.surjective m)
  have hg : ∀ a : X × I, g (mk φ (a.1, (a.2 : ℝ))) = G a := fun a =>
    (hG _ _).2 (h₀.apply_eq_iff.1 (Function.surjInv_eq hc.surjective (mk φ (a.1, (a.2 : ℝ)))))
  have hgc : Continuous g := hc.continuous_iff.2 (G.continuous.congr fun a => (hg a).symm)
  have hgi : Function.Injective g := fun m m' h => by
    obtain ⟨a, rfl⟩ := hc.surjective m
    obtain ⟨b, rfl⟩ := hc.surjective m'
    rw [hg, hg] at h
    exact h₀.apply_eq_iff.2 ((hG a b).1 h)
  have hgs : Function.Surjective g := fun m => by
    obtain ⟨a, rfl⟩ := hs m
    exact ⟨_, hg a⟩
  exact ⟨_, h₀.homeomorph_comp
    (isHomeomorph_iff_continuous_bijective.2 ⟨hgc, hgi, hgs⟩).homeomorph, hg⟩

end MappingTorusB
