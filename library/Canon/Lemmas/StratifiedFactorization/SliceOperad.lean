import Canon.Lemmas.StratifiedFactorization.FamiliesOfObjects
import Canon.Lemmas.Topology.Conical.FamilyMarkedChain

/-!
# The ∞-operad over a manifold is a pullback

An object of `Mfld(B)_{/X}` is a family of `B`-manifolds with a lift of every member to the slice
over `X`.  So `Mfld(B)_{/X}` is the pullback of the families of objects of this slice along the
functor that sends a family of `B`-manifolds to its members.

See more: Ayala, Francis, Tanaka, *Factorization homology of stratified spaces*, Corollary 1.20 and
Notation 1.21.

## Main results

* `BManifold.MfldOver.isPullback_toMfld`: the pullback.
-/

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat Topology SSet.coproductOperad

noncomputable section

namespace BManifold

section

variable {O M C E : SSet.{1}} (π : M ⟶ O) (mem : M ⟶ C) (f : E ⟶ C)

/-- The mark of a family with a marked member. -/
def marked.mark : marked π mem f ⟶ M where
  app _ := ↾fun z => z.1.2
  naturality _ _ _ := rfl

/-- A family of objects is marked as the family beneath it. -/
theorem marked.isPullback_mark :
    IsPullback (marked.mark π mem f) (marked.forget π mem f) π (alongMembers.toBase π mem f) :=
  IsPullback.of_forall_isPullback_app fun _ => (Types.isPullback_iff _ _ _ _).2
    ⟨ConcreteCategory.hom_ext _ _ fun z => z.2, fun _ _ h => Subtype.ext (Prod.ext h.2 h.1),
      fun m x h => ⟨⟨(x, m), h⟩, rfl, rfl⟩⟩

end

variable (B : CategoryOfBasics)

/-- The markings of a simplex of families of `B`-manifolds are those of its chain of pointed finite
sets. -/
theorem isPullback_mfldTensorMarked :
    IsPullback (marked.mark _ _ _ ≫ snglrMark) (marked.forget _ _ _ : mfldTensorMarked B ⟶ _)
      markedNerveProj (mfldTensor.proj B ⊤ ≫ nfinIso.hom) :=
  (marked.isPullback_mark _ _ _).paste_horiz isPullback_snglrMark

variable {B}

/-- **The ∞-operad `Mfld(B)_{/X}` is the pullback** of the families of objects of the slice over
`X` along the functor that sends a family of `B`-manifolds to its members. -/
theorem MfldOver.isPullback_toMfld (X : BManifold B) :
    IsPullback (liftFamily (isPullback_mfldTensorMarked B) (mfldTensorMarked.member B)
      (sliceForget X)) (MfldOver.toMfld X) (coproductOperad.map (sliceForget X))
      (memberFamily (isPullback_mfldTensorMarked B) (mfldTensorMarked.member B)) :=
  isPullback_liftFamily _ _ _

end BManifold

end
