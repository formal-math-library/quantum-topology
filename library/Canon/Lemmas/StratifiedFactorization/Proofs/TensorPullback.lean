import Canon.Bridge.Proofs.InfinityCat.Presheaves.LocallySmallYoneda
import Canon.Lemmas.FurtherNotions.SelfModule.EquivalentFunctors
import Canon.Lemmas.StratifiedFactorization.FamiliesOfObjects
import Canon.Lemmas.StratifiedFactorization.FamilyEquivalence
import Canon.Lemmas.StratifiedFactorization.Proofs.MfldPullback
import Canon.Lemmas.Topology.Conical.FamilyMarkedChain

/-!
# `Mfld(B)` under disjoint union is a pullback of symmetric monoidal ∞-categories

The tangent classifier sends a family of singular manifolds to the family of their presheaves on
basics, an object of the symmetric monoidal ∞-category of presheaves under coproducts.  The slice
over `B` of these presheaves, pulled back along it, is `Mfld(B)` under disjoint union.

See more: Ayala, Francis, Tanaka, *Factorization homology of stratified spaces*, Section 2, before
Definition 2.2.

## Main results

* `BManifold.exists_isEquivalenceOver_tensorPullback`
-/

open CategoryTheory MonoidalClosed Opposite Simplicial SSet Topology Limits InfinityCat
  InfinityFoundations

noncomputable section

namespace BManifold

/-- All singular manifolds with a structure are those without a condition on the space. -/
def mfldOnIso (B : CategoryOfBasics) : mfldOn B ⊤ ≅ mfld B where
  hom := (InfinityCat.fullSubcomplex _ _).ι
  inv := Subcomplex.lift (𝟙 _) (range_le_fullSubcomplex _ fun _ => trivial)
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- `Mfld(B)` under disjoint union: the families of singular manifolds with structures on their
members. -/
def mfldTensorIso (B : CategoryOfBasics) : mfldTensor B ⊤ ≅
    alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member (forget B) where
  hom := mapMembers (mfldOnIso B).hom rfl
  inv := mapMembers (mfldOnIso B).inv rfl
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- **`Mfld(B)` under disjoint union is the pullback of the symmetric monoidal ∞-categories**
`Snglr ⟶ PShv(Bsc) ⟵ PShv(Bsc)_{/B}`, for every category of basics `B` that a presheaf `F` on the
basics classifies.  Presheaves, and those over `F`, are taken under coproducts: their operads
consist of the families of their objects.  The tangent classifier, a Yoneda embedding followed by
restriction to the basics, is applied to each member of a family of singular manifolds. -/
theorem exists_isEquivalenceOver_tensorPullback (B : CategoryOfBasics)
    {F : (presheaves.{0} bscNerve) _⦋0⦌}
    (hF : IsClassifiedBySpaces (opFunctor.map B.toBsc) (homOfVertex F)) :
    ∃ y : snglrNerve ⟶ presheaves.{0} snglrNerve, IsYonedaEmbedding y ∧ ∃ χ, IsEquivalenceOver
      (pullback.snd (coproductOperad.map
        (altSliceOver.forget (SSet.yonedaEquiv.symm F : Δ[0] ⟶ presheaves.{0} bscNerve)))
        (memberFamily isPullback_snglrMark snglrMarkedNerve.member ≫ coproductOperad.map
          (y ≫ (pre (opFunctor.map bscNerveι)).app kanComplexNerve.{0})))
      (alongMembers.toBase _ _ _ : mfldTensor B ⊤ ⟶ snglrTensorNerve) χ := by
  obtain ⟨y, hy⟩ := exists_isYonedaEmbedding_of_hasSmallSimplices (C := snglrNerve)
    (hasSmallSimplices_simplicialNerve SnglrInfty)
  obtain ⟨χ, hχ⟩ := exists_isEquivalenceOver_smallPresheafSlice hy hF
  have : Quasicategory kanComplexNerve.{0} := quasicategory_kanComplexNerve
  have : Quasicategory (presheaves.{0} bscNerve) := inferInstance
  let τ := y ≫ (pre (opFunctor.map bscNerveι)).app kanComplexNerve.{0}
  let π := altSliceOver.forget (SSet.yonedaEquiv.symm F : Δ[0] ⟶ presheaves.{0} bscNerve)
  have hp : InfinityCat.IsRightFibration (pullback.snd π τ) :=
    ((LiftsHomotopiesFromOne.altSliceOver_forget F).of_isPullback
      (IsPullback.of_hasPullback π τ)).isRightFibration
  have h := isEquivalenceOver_mapMembers hp (forget_isRightFibration B) hχ
  have sq := (isPullback_liftFamily isPullback_snglrMark snglrMarkedNerve.member
    (pullback.snd π τ)).paste_horiz (coproductOperad.isPullback_map (IsPullback.of_hasPullback π τ))
  have := hp.innerFibration
  have := IsRightFibration.innerFibration (forget_isRightFibration B)
  have := innerFibration_toBase (pullback.snd π τ)
  have := innerFibration_toBase (forget B)
  have comp {X Y Z : SSet.{1}} (i : X ⟶ Y) [IsIso i] (q : Y ⟶ Z) [InnerFibration q] :
      InnerFibration (i ≫ q) := (innerFibration_iff _).2
    (MorphismProperty.comp_mem _ _ _ (mem_innerFibrations i) (mem_innerFibrations q))
  have : InnerFibration (pullback.snd (coproductOperad.map π)
      (memberFamily isPullback_snglrMark snglrMarkedNerve.member ≫ coproductOperad.map τ)) :=
    sq.isoPullback_inv_snd ▸ comp _ _
  have := comp (mfldTensorIso B).hom (alongMembers.toBase _ _ (forget B))
  have e := FurtherNotions.isEquivalenceOver_of_iso h sq.isoPullback.symm (mfldTensorIso B)
    sq.isoPullback_inv_snd rfl
  exact ⟨y, hy, _, e⟩

end BManifold
