/-
The space of fibres of a restricted fibration.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Base

/-!
# The space of fibres of an open union of fibres

The space of fibres of the restriction of a fibration to an open union of fibres is the open image
of that union, and a regular point of it is regular in the whole space.

## Main results

* `Manifold3.SeifertIsotopy.exists_restrict_baseEmbedding`
-/

open Set Function Topology

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M]

/-- The space of fibres of a restriction is the image of its domain. -/
theorem exists_restrict_baseEmbedding (S : SeifertFibration M) {U : Set M} (hU : IsOpen U)
    (hsat : ∀ a ∈ U, ∀ b, S.fibres.r a b → b ∈ U) :
    ∃ ι : Quotient (S.restrict U hU hsat).fibres → Quotient S.fibres, IsOpenEmbedding ι ∧
      range ι = S.fibreMk '' U ∧ (∀ x : U, ι ((S.restrict U hU hsat).fibreMk x) = S.fibreMk x) ∧
      ∀ a, a ∈ (S.restrict U hU hsat).regularPart → ι a ∈ S.regularPart := by
  set S₀ := S.restrict U hU hsat
  have hcomm : ∀ x y : U, S₀.fibres x y → S.fibreMk x = S.fibreMk y := fun x y h =>
    S.fibreMk_eq_iff.2 h
  let ι : Quotient S₀.fibres → Quotient S.fibres :=
    Quotient.lift (fun x : U => S.fibreMk x) hcomm
  have hι : ∀ x : U, ι (S₀.fibreMk x) = S.fibreMk x := fun x => rfl
  have hιc : Continuous ι :=
    (S.continuous_fibreMk.comp continuous_subtype_val).quotient_lift hcomm
  have hinj : Injective ι := by
    intro a b h
    obtain ⟨x, rfl⟩ := S₀.fibreMk_surjective a
    obtain ⟨y, rfl⟩ := S₀.fibreMk_surjective b
    rw [hι, hι] at h
    exact S₀.fibreMk_eq_iff.2 (S.fibreMk_eq_iff.1 h :)
  have hopen : IsOpenMap ι := fun V hV => by
    have : ι '' V = S.fibreMk '' (Subtype.val '' (S₀.fibreMk ⁻¹' V)) := by
      rw [← image_comp]
      conv_lhs => rw [← image_preimage_eq V S₀.fibreMk_surjective, ← image_comp]
      rfl
    rw [this]
    exact S.isOpenMap_fibreMk _ (hU.isOpenMap_subtype_val _ (hV.preimage S₀.continuous_fibreMk))
  refine ⟨ι, .of_continuous_injective_isOpenMap hιc hinj hopen, ?_, hι, fun a ⟨φ, hφ, ha⟩ => ?_⟩
  · rw [← S₀.fibreMk_surjective.range_comp ι, show ι ∘ S₀.fibreMk = S.fibreMk ∘ Subtype.val
      from funext hι, range_comp, Subtype.range_coe]
  · refine ⟨fun z => (φ z : M), ⟨hU.isOpenEmbedding_subtypeVal.comp hφ.isOpenEmbedding,
      hφ.isCoprime, hφ.ne_zero, fun z x => ⟨fun h => ?_, ?_⟩⟩, ?_⟩
    · obtain ⟨θ, hθ⟩ := (hφ.rel_iff z ⟨x, hsat _ (φ z).2 x h⟩).1 h
      exact ⟨θ, congrArg Subtype.val hθ⟩
    · rintro ⟨θ, rfl⟩
      exact (hφ.rel_iff z _).2 ⟨θ, rfl⟩
    · obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := ha
      exact ⟨_, ⟨z, rfl⟩, (hι _).symm⟩

end Manifold3.SeifertIsotopy

end
