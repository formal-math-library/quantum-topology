import Canon.Lemmas.StratifiedFactorization.Proofs.MfldPullback
import Canon.Lemmas.StratifiedFactorization.Proofs.TangentClassifier

/-!
# `Mfld(B)` is the pullback along the tangent classifier

The tangent classifier sends a singular manifold `X` to the right fibration `Bsc_{/X} → Bsc`, given
by the presheaf that classifies it.  The slice over `B` of these presheaves, pulled back along it, is
`Mfld(B)`.

See more: Ayala, Francis, Tanaka, *Factorization homology of stratified spaces*, Section 1.

## Main results

* `BManifold.exists_tangentClassifier_pullback`
-/

open CategoryTheory MonoidalClosed Opposite Simplicial SSet Topology Limits InfinityCat
  InfinityFoundations

noncomputable section

namespace BManifold

/-- **`Mfld(B)` is the homotopy pullback of the slice over `B` of the right fibrations over `Bsc`
along the tangent classifier `X ↦ (Bsc_{/X} → Bsc)`**, for every category of basics `B`.  Right
fibrations over `Bsc` are presheaves of spaces, by the presheaves that classify them.  The tangent
classifier `τ` is a Yoneda embedding of the singular manifolds followed by restriction to the basics,
and `τ X` classifies `Bsc_{/X} → Bsc`; the presheaf `F` classifies `B → Bsc`.  The slice over `F`,
pulled back along `τ`, is a right fibration over the singular manifolds, so this pullback is the
homotopy pullback, and it is equivalent to `Mfld(B)` over them. -/
theorem exists_tangentClassifier_pullback (B : CategoryOfBasics) :
    ∃ (τ : SSet.uliftFunctor.{2}.obj snglrNerve ⟶
        presheaves.{1} (SSet.uliftFunctor.{2}.obj bscNerve))
      (F : (presheaves.{1} (SSet.uliftFunctor.{2}.obj bscNerve)) _⦋0⦌),
      (∃ y, IsYonedaEmbedding y ∧ τ = y ≫
        (pre (opFunctor.map (SSet.uliftFunctor.{2}.map bscNerveι))).app kanComplexNerve.{1}) ∧
      (∀ X : SnglrInfty, IsClassifiedBySpaces
        (opFunctor.map (SSet.uliftFunctor.{2}.map (Entrance.toBsc X)))
        (homOfVertex (τ.app _ (ULift.up (snglrNerve.vertex X))))) ∧
      IsClassifiedBySpaces (opFunctor.map (SSet.uliftFunctor.{2}.map B.toBsc)) (homOfVertex F) ∧
      InfinityCat.IsRightFibration
        (pullback.snd (altSliceOver.forget (SSet.yonedaEquiv.symm F : Δ[0] ⟶ _)) τ) ∧
      ∃ χ : pullback (altSliceOver.forget (SSet.yonedaEquiv.symm F : Δ[0] ⟶ _)) τ ⟶
          SSet.uliftFunctor.{2}.obj (mfld B),
        IsEquivalenceOver
          (pullback.snd (altSliceOver.forget (SSet.yonedaEquiv.symm F : Δ[0] ⟶ _)) τ)
          (SSet.uliftFunctor.{2}.map (forget B)) χ := by
  have : Quasicategory (SSet.uliftFunctor.{2}.obj snglrNerve) :=
    (SSet.Ulift.quasicategory_iff _).2 inferInstance
  have : Quasicategory (SSet.uliftFunctor.{2}.obj bscNerve) :=
    (SSet.Ulift.quasicategory_iff _).2 inferInstance
  have : Quasicategory kanComplexNerve.{1} := quasicategory_kanComplexNerve
  have : Quasicategory (presheaves.{1} (SSet.uliftFunctor.{2}.obj bscNerve)) := inferInstance
  obtain ⟨y, hy⟩ := exists_isYonedaEmbedding_of_hasSmallSimplices
    (C := SSet.uliftFunctor.{2}.obj snglrNerve) fun n _ =>
      have : Small.{1} ((SSet.uliftFunctor.{2}.obj snglrNerve).obj n) :=
        inferInstanceAs (Small.{1} (ULift _))
      inferInstance
  obtain ⟨F, hF⟩ := exists_isClassifiedBySpaces_toBsc B
  exact ⟨_, F, ⟨y, hy, rfl⟩, fun X => Entrance.isClassifiedBySpaces_ulift_toBsc X hy, hF,
    ((LiftsHomotopiesFromOne.altSliceOver_forget F).of_isPullback
      (IsPullback.of_hasPullback _ _)).isRightFibration,
    exists_isEquivalenceOver_presheafSlice B hy hF⟩

end BManifold
