import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.Proofs.ClassifiedObject
import Canon.Lemmas.InfinityCat.Proofs.SliceTransport
import Canon.Lemmas.StratifiedFactorization.Proofs.MfldPullback
import Canon.Lemmas.StratifiedFactorization.Proofs.TangentClassifier

/-!
# `Mfld(B)` is a pullback of right fibrations

The tangent classifier is a functor from the singular manifolds to the right fibrations over the
basics, with `Entr(X) → Bsc` for its value at `X`.  The pullback along it of the slice of right
fibrations over `B` is `Mfld(B)`.

See more: Ayala, Francis, Tanaka, *Factorization homology of stratified spaces*, Section 1.

## Main results

* `BManifold.exists_pullback_rightFibrations`
-/

open CategoryTheory MonoidalClosed Opposite Simplicial SSet Topology Limits InfinityCat
  InfinityFoundations

noncomputable section

/-- Isofibrations that are equivalent to the same one are equivalent. -/
theorem InfinityCat.IsEquivalenceOver.exists_of_isIsofibration {X Y Z S : SSet} {p : X ⟶ S}
    {q : Y ⟶ S} {r : Z ⟶ S} {ψ : X ⟶ Y} {χ : X ⟶ Z} (hψ : IsEquivalenceOver p q ψ)
    (hχ : IsEquivalenceOver p r χ) (hp : InfinityCat.IsIsofibration p)
    (hq : InfinityCat.IsIsofibration q) (hr : InfinityCat.IsIsofibration r) :
    ∃ θ, IsEquivalenceOver q r θ := by
  obtain ⟨-, g, hg, h₁, h₂⟩ := hψ
  have := hp.1
  have := hq.1
  have := hr.1
  have hg' : InfinityCat.IsEquivalence g := ⟨inferInstance, inferInstance, ψ,
    h₂.areNaturallyEquivalent.symm, h₁.areNaturallyEquivalent.symm⟩
  exact ⟨g ≫ χ, (hg'.comp hχ.isEquivalence).isEquivalenceOver_of_isIsofibration hq hr
    (by rw [Category.assoc, hχ.1, hg])⟩

/-- A right fibration over `S`, as an object of the `∞`-category of left fibrations over the
opposite of `S`. -/
def InfinityCat.IsRightFibration.opFibration {E S : SSet} {p : E ⟶ S}
    (hp : InfinityCat.IsRightFibration p) : SSet.LFib S.op :=
  ⟨Over.mk (opFunctor.map p), hp.liftsHomotopiesFromOne.leftFibrations_op⟩

/-- The projection `Entr(X) ⟶ Bsc` is a right fibration. -/
theorem Entrance.isRightFibration_toBsc (X : SnglrInfty) :
    InfinityCat.IsRightFibration (Entrance.toBsc X) :=
  (Entrance.exists_isPullback_toBsc X).elim fun _ h =>
    ((LiftsHomotopiesFromOne.altSliceOver_forget _).of_isPullback h).isRightFibration

namespace BManifold

/-- **`Mfld(B)` is the pullback of the slice over `B` of the right fibrations over `Bsc` along the
tangent classifier.**  A right fibration over `Bsc` is an object of the `∞`-category of left
fibrations over the opposite of `Bsc`.  The tangent classifier `τ` is a Yoneda embedding of the
singular manifolds, then restriction to the basics, then an equivalence `Θ` from presheaves to right
fibrations that takes a presheaf to the right fibrations that it classifies.  Its value at a
singular manifold `X` is `Entr(X) → Bsc`.  For every category of basics `B`, the slice over
`B → Bsc`, pulled back along `τ`, is equivalent to `Mfld(B)` over the singular manifolds.  As the
projection of a slice is a right fibration, this pullback is the homotopy pullback. -/
theorem exists_pullback_rightFibrations :
    ∃ τ : SSet.uliftFunctor.{2}.obj snglrNerve ⟶ leftFibrationCategory bscNerve.op,
      (∃ (y : SSet.uliftFunctor.{2}.obj snglrNerve ⟶
          presheaves.{1} (SSet.uliftFunctor.{2}.obj snglrNerve))
        (Θ : presheaves.{1} (SSet.uliftFunctor.{2}.obj bscNerve) ⟶
          leftFibrationCategory bscNerve.op),
        IsYonedaEmbedding y ∧ InfinityCat.IsEquivalence Θ ∧
        (∀ F (R : SSet.LFib bscNerve.op),
          IsClassifiedBySpaces (SSet.uliftFunctor.{2}.map R.obj.hom) (homOfVertex F) →
            VertexIso _ (Θ.app _ F) (CoherentNerve.objVertex R)) ∧
        τ = (y ≫ (pre (opFunctor.map (SSet.uliftFunctor.{2}.map bscNerveι))).app
          kanComplexNerve.{1}) ≫ Θ) ∧
      (∀ X : SnglrInfty, VertexIso _ (τ.app _ (ULift.up (snglrNerve.vertex X)))
        (CoherentNerve.objVertex (Entrance.isRightFibration_toBsc X).opFibration)) ∧
      ∀ B : CategoryOfBasics,
        ∃ χ : pullback (altSliceOver.forget (SSet.yonedaEquiv.symm
            (CoherentNerve.objVertex B.isRightFibration.opFibration) : Δ[0] ⟶ _)) τ ⟶
              SSet.uliftFunctor.{2}.obj (mfld B),
          IsEquivalenceOver (pullback.snd _ τ) (SSet.uliftFunctor.{2}.map (forget B)) χ := by
  have : Quasicategory (SSet.uliftFunctor.{2}.obj snglrNerve) :=
    (SSet.Ulift.quasicategory_iff _).2 inferInstance
  have : Quasicategory kanComplexNerve.{1} := quasicategory_kanComplexNerve
  have : Quasicategory (presheaves.{1} (SSet.uliftFunctor.{2}.obj bscNerve)) := inferInstance
  have : Quasicategory (leftFibrationCategory bscNerve.op) := SSet.LFib.quasicategory_nerve _
  have : Quasicategory bscNerve.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨y, hy⟩ := exists_isYonedaEmbedding_of_hasSmallSimplices
    (C := SSet.uliftFunctor.{2}.obj snglrNerve) fun n _ =>
      have : Small.{1} ((SSet.uliftFunctor.{2}.obj snglrNerve).obj n) :=
        inferInstanceAs (Small.{1} (ULift _))
      inferInstance
  obtain ⟨Θ, hΘ, hΘ'⟩ := exists_isEquivalence_leftFibrations bscNerve.op
  have key (F : (presheaves.{1} (SSet.uliftFunctor.{2}.obj bscNerve)) _⦋0⦌)
      (R : SSet.LFib bscNerve.op)
      (h : IsClassifiedBySpaces (SSet.uliftFunctor.{2}.map R.obj.hom) (homOfVertex F)) :
      VertexIso (leftFibrationCategory bscNerve.op) (Θ.app _ F) (CoherentNerve.objVertex R) := by
    have h₁ : MapEdge.mapVertex (homOfVertex F) = F := diagramVertex_homOfVertex_eq F
    exact (congrArg (fun v => VertexIso (leftFibrationCategory bscNerve.op) (Θ.app _ v) _) h₁).mp
      (hΘ' (homOfVertex F) R h)
  let τ := y ≫ (pre (opFunctor.map (SSet.uliftFunctor.{2}.map bscNerveι))).app kanComplexNerve.{1}
  refine ⟨τ ≫ Θ, ⟨y, Θ, hy, hΘ, key, rfl⟩,
    fun X => key _ _ (Entrance.isClassifiedBySpaces_ulift_toBsc X hy), fun B => ?_⟩
  obtain ⟨F, hF⟩ := exists_isClassifiedBySpaces_toBsc B
  obtain ⟨i⟩ := key F B.isRightFibration.opFibration hF
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
  obtain ⟨ψ, hψ⟩ := hΘ.isFullyFaithful.exists_isEquivalenceOver_pullback_slice
    (areNaturallyEquivalent_refl (τ ≫ Θ)) he
  obtain ⟨χ, hχ⟩ := exists_isEquivalenceOver_presheafSlice B hy hF
  exact hψ.exists_of_isIsofibration hχ
    ((isIsofibration_altSliceOver_forget F).of_isPullback (IsPullback.of_hasPullback _ τ))
    ((isIsofibration_altSliceOver_forget (C := leftFibrationCategory bscNerve.op) _).of_isPullback
      (IsPullback.of_hasPullback _ (τ ≫ Θ)))
    (IsRightFibration.liftsHomotopiesFromOne
      (IsRightFibration.ulift (forget_isRightFibration B))).isIsofibration

end BManifold
