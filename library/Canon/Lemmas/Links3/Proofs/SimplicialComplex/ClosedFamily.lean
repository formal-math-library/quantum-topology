import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.FamilyGluing
import Canon.Lemmas.Links2.Pseudomanifold.Generated
import Mathlib.Data.Finset.Grade

/-!
# Closed families of tetrahedra

Some proofs use finite families of sets with four elements in which every triangle of a member lies
in exactly two members. These are the finite families of tetrahedra that generate pseudomanifolds.
-/

open Finset Published2.Pseudomanifold Published2.SimplicialComplex

namespace Published3.Links.ClosedFamily

/-- **Closed families of tetrahedra.** A finite family of sets is closed in the sense of the proofs
if and only if its members have four elements and generate a pseudomanifold of dimension three. -/
theorem isClosedFamily_iff {W : Type*} [DecidableEq W] {Q : Finset (Finset W)} :
    LowDimensionalTopology.Tower.IsClosedFamily Q ↔
      (∀ q ∈ Q, q.card = 4) ∧ IsPseudomanifold (generatedBy (Q : Set (Finset W))) 3 := by
  have hset (r : Finset W) :
      {t ∈ (Q : Set (Finset W)) | r ⊆ t}.encard = (Q.filter (r ⊆ ·)).card := by
    rw [← Set.encard_coe_eq_coe_finsetCard, coe_filter]
    rfl
  constructor
  · refine fun h => ⟨h.card_eq, (isPseudomanifold_generatedBy_iff h.card_eq).2 ?_⟩
    rintro r hr ⟨s, hs, hrs⟩
    have hcard := card_sdiff_add_card_eq_card hrs
    rw [h.card_eq s hs, hr] at hcard
    obtain ⟨w, hw, rfl⟩ := covBy_iff_exists_erase.1
      (covBy_iff_card_sdiff_eq_one.2 ⟨hrs, Nat.add_right_cancel hcard⟩)
    rw [hset, h.degree_eq s hs w hw]
    rfl
  · rintro ⟨h4, h⟩
    refine ⟨h4, fun q hq w hw => ?_⟩
    have := (isPseudomanifold_generatedBy_iff h4).1 h (q.erase w) (by rw [card_erase_of_mem hw, h4 q hq])
      ⟨q, hq, erase_subset w q⟩
    rw [hset] at this
    exact_mod_cast this

end Published3.Links.ClosedFamily
