import Canon.Lemmas.SatakeTheory.IndCompletion.Proofs.Cardinal.FullPart
import Canon.Lemmas.SatakeTheory.IndCompletion.Proofs.Cardinal.IndSlices

/-!
# The Ind-category for a regular cardinal is a completion under `κ`-filtered colimits

The Ind-category for `κ` is the full part of the presheaves on the least class that contains the
values of a Yoneda embedding and is closed under small `κ`-filtered colimits.  These values are
`κ`-compact, so a Yoneda embedding exhibits the Ind-category as the completion of its source under
small `κ`-filtered colimits.

See more: Lurie, *Higher topos theory*, Propositions 5.3.5.3 and 5.3.5.5.

## Main results

* `SatakeTheory.IndCompletion.exists_indCategory_eq_fullSubcomplex`
* `SatakeTheory.IndCompletion.isCardinalIndCompletion_indCategory`
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open InfinityCat hiding IsColimitCocone
open InfinityFoundations

namespace SatakeTheory.IndCompletion

variable {C : SSet.{w + 1}} {κ : Cardinal.{w}} (hκ : κ.IsRegular)

/-- The Ind-category is the full part on a class of presheaves that contains the representable ones
and is closed under small `κ`-filtered colimits. -/
theorem exists_indCategory_eq_fullSubcomplex :
    ∃ P : Set ((presheaves.{w} C) _⦋0⦌),
      indCategory C κ hκ = InfinityCat.fullSubcomplex (presheaves.{w} C) P ∧
        (∀ G, presheaves.IsRepresentable G → G ∈ P) ∧
        ∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ presheaves.{w} C)
          (c : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered.{w} κ K → SSet.IsColimitCocone c →
            (∀ k : K _⦋0⦌, p.app _ k ∈ P) → coconeApex c ∈ P :=
  ⟨{F | ∀ Q : (presheaves.{w} C) _⦋0⦌ → Prop, (∀ G, presheaves.IsRepresentable G → Q G) →
      (∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ presheaves.{w} C)
        (c : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered κ K → SSet.IsColimitCocone c →
          (∀ k : K _⦋0⦌, Q (p.app _ k)) → Q (coconeApex c)) → Q F}, rfl,
    fun G hG _ hrep _ ↦ hrep G hG,
    fun K hKs p c hK hc hk Q hrep hcl ↦ hcl K hKs p c hK hc fun k ↦ hk k Q hrep hcl⟩

/-- The inclusion of the Ind-category in the presheaves is full. -/
theorem isFullInclusion_indCategory_ι : SSet.IsFullInclusion (indCategory C κ hκ).ι := by
  obtain ⟨P, e, -⟩ := exists_indCategory_eq_fullSubcomplex (C := C) hκ
  rw [e]
  exact isFullInclusion_infinityCat_fullSubcomplex P

variable [Quasicategory C] [∀ n, Small.{w} (C.obj n)] {j : C ⟶ presheaves.{w} C}

/-- **A Yoneda embedding exhibits the Ind-category as a completion** under small `κ`-filtered
colimits. -/
theorem isCardinalIndCompletion_indCategory (hj : IsYonedaEmbedding j)
    {jI : C ⟶ (indCategory C κ hκ : SSet.{w + 1})} (hjI : jI ≫ (indCategory C κ hκ).ι = j) :
    IsCardinalIndCompletion κ jI := by
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  obtain ⟨P, e, -, hP⟩ := exists_indCategory_eq_fullSubcomplex (C := C) hκ
  have hmin : ∀ x ∈ P, x ∈ (indCategory C κ hκ).obj (op ⦋0⦌) := fun x hx ↦
    e ▸ (vertex_mem_fullSubcomplex_iff _).2 hx
  revert jI
  rw [e]
  intro jI hjI
  exact isCardinalIndCompletion_fullSubcomplex (fun K hK _ p ↦ hasSmallColimits_presheaves C K hK p)
    hP hjI (isFullyFaithful_of_isYonedaEmbedding_small hj)
    (isCardinalCompact_app_of_isYonedaEmbedding hj hκ.aleph0_le) fun x hx Q ↦
    (FurtherTheory.IndCompletion.mem_indCategory_iff_forall_of_isYonedaEmbedding hj hκ).1
      (hmin x hx) (· ∈ Q)

end SatakeTheory.IndCompletion
