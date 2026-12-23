import Canon.Lemmas.Topology.MappingTorus.Bundle
import Canon.Lemmas.Topology.MappingTorus.Quotient
import Canon.Published3.Topology.MappingTorusFibre

/-!
# The slices of a mapping torus are fibres

## Main results

* `MappingTorusB.IsPresentation.isFibre`: the slice at height zero is a fibre.
* `Published3.MappingTorus.isFibre_iff`: every fibre is such a slice.
-/

open Set

/-- Let `q` present `M` as the mapping torus of a homeomorphism of `X`.  The slice at height zero, a
copy of `X`, is a fibre of `M`. -/
theorem MappingTorusB.IsPresentation.isFibre {X M : Type*} [TopologicalSpace X]
    [TopologicalSpace M] {φ : X ≃ₜ X} {q : X × ℝ → M} (h : IsPresentation φ q) :
    Published3.MappingTorus.IsFibre (range fun x : X => q (x, 0)) := by
  let ψ := (h.isEmbedding_slice 0).toHomeomorph
  let c : (X ≃ₜ X) →* (range (fun x : X => q (x, 0)) ≃ₜ range (fun x : X => q (x, 0))) :=
    { toFun := fun f => ψ.symm.trans (f.trans ψ)
      map_one' := Homeomorph.ext ψ.apply_symm_apply
      map_mul' := fun f g => Homeomorph.ext fun x =>
        congrArg (fun y => ψ (f y)) (ψ.symm_apply_apply _).symm }
  have h' : IsPresentation (c φ) (q ∘ ψ.symm.prodCongr (.refl ℝ)) :=
    h.comp_homeomorph _ fun n a => Prod.ext (by
      rw [shift_apply, ← map_zpow]
      exact ψ.symm_apply_apply _) rfl
  refine ⟨_, (isPresentation_mk _).homeomorph h', fun x => ?_⟩
  rw [IsPresentation.homeomorph_apply]
  exact congrArg Subtype.val (ψ.apply_symm_apply x)

open MappingTorusB in
/-- The fibres are the slices at height zero of the presentations as a mapping torus. -/
theorem Published3.MappingTorus.isFibre_iff {M : Type*} [TopologicalSpace M] {S : Set M} :
    IsFibre S ↔ ∃ (φ : S ≃ₜ S) (q : S × ℝ → M), IsPresentation φ q ∧ ∀ x : S, q (x, 0) = x := by
  constructor
  · rintro ⟨φ, e, he⟩
    exact ⟨φ, e ∘ mk φ, (isPresentation_mk φ).homeomorph_comp e, he⟩
  · rintro ⟨φ, q, h, hq⟩
    exact ⟨φ, (isPresentation_mk φ).homeomorph h, fun x =>
      ((isPresentation_mk φ).homeomorph_apply h _).trans (hq x)⟩
