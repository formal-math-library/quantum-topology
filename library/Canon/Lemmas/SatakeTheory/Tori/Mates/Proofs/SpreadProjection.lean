import Canon.Lemmas.CategoryTheory.Triangulated.IsoLocus
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.PullbackColours
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.StratumInduction
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.StratumProducts
import Canon.Lemmas.SatakeTheory.Tori.Mates.ProjectionMaps

/-!
# Projection formulas from the strata

Let `p` be a map from a prestack over the powers of a curve.  All sheaves on it are extensions of
sheaves on the strata, so it is enough to know the projection formula for `p` for these.  If it
holds for the sheaves `V` such that `u ⊗ V` splits, for some morphism `u` of sheaves that splits on
the strata, then it holds for all sheaves.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.Tori.prop_of_strata`: induction over the strata for colours;
* `SatakeTheory.Tori.isIso_projectionMapRight_of_strata`: the projection formula.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory Opposite
  SSet AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.Operators LanglandsStatement
  LanglandsSpectral LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.Tori

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {J : Type u}

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

section Sheaves

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh
  hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh pretriangulated_hoQCoh
  preadditiveColours hasShiftColours hasZeroObjectColours additiveShiftColours
  pretriangulatedColours

/-- A triangulated property of colours passes to extensions of sheaves. -/
theorem prop_hoToColours_obj₂ {Y : Prestack k} {P : ObjectProperty (ColoursQCoh hm Y)}
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    {T : Triangle (hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y)))} (hT : T ∈ distTriang _)
    (h₁ : P ((hoToColours hm Y).obj T.obj₁)) (h₃ : P ((hoToColours hm Y).obj T.obj₃)) :
    P ((hoToColours hm Y).obj T.obj₂) := by
  let := (chosenColours hm Y).commShift
  have := (chosenColours hm Y).isTriangulated
  exact P.ext_of_isTriangulatedClosed₂ _ ((hoToColours hm Y).map_distinguished T hT) h₁ h₃

/-- Pullback of sheaves is exact for the chosen structures. -/
theorem exists_isTriangulated_hoQCoh {Y Z : Prestack k} (f : Y ⟶ Z) :
    ∃ _ : Functor.CommShift (C := hoFunctor.obj (underlyingSSet (qcohMonoidal hm Z)))
        (D := hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y)))
        (hoFunctor.map (underlyingPullback f)).toFunctor ℤ,
      Functor.IsTriangulated (C := hoFunctor.obj (underlyingSSet (qcohMonoidal hm Z)))
        (D := hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y)))
        (hoFunctor.map (underlyingPullback f)).toFunctor :=
  exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
    (C := underlyingSSet (qcohMonoidal hm Z)) (D := underlyingSSet (qcohMonoidal hm Y))
    (preservesSmallColimits_underlyingPullback_field f) (isStableCategory_qcoh Y).exists_zero
    (suspensionHoQCoh hm Z) (suspensionHoQCoh hm Y) (isStableCategory_qcoh Z).exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh Z) fun _ => inferInstance)
    (fun _ => Iff.rfl) fun _ => Iff.rfl

end Sheaves

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  commShiftLeftColours commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours

/-- **Induction over the strata** for triangulated properties of colours. -/
theorem prop_of_strata [Finite J] {U : Prestack k}
    (t : U ⟶ deRham (ofFunctor (powerPoints X J))) {P : ObjectProperty (ColoursQCoh hm U)}
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (hP : ∀ (r : Setoid J) (V : qcohHo.obj (op U)), AcyclicOver t (avoidingOn X J r) V →
      (∀ s : Setoid J, r < s → IsZero ((restrictTo t (cutOut_constantOn s)).obj V)) →
        P ((hoToColours hm U).obj V)) (V : ColoursQCoh hm U) : P V := by
  let K := hoToColours hm U
  have : K.IsEquivalence := isEquivalence_underlyingToColours _
  let : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ := fun T => hasShift_hoQCoh hm T
  let : ∀ T : Prestack k, Preadditive (qcohHo.obj (op T)) := fun T => preadditive_hoQCoh hm T
  have : ∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T)) := fun T => hasZeroObject_hoQCoh hm T
  have : ∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive :=
    fun T => additive_shift_hoQCoh hm T
  let : ∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T)) :=
    fun T => pretriangulated_hoQCoh hm T
  have h : ∀ {Y Z : Prestack k} (f : Y ⟶ Z), ∃ _ : (sheafPullback f).CommShift ℤ,
    (sheafPullback f).IsTriangulated := fun f => exists_isTriangulated_hoQCoh hm f
  choose _ _ using @h
  have : Finite (Setoid J) := Finite.of_injective (fun r : Setoid J => r.r)
    fun _ _ h => Setoid.ext fun i j => iff_of_eq (congrFun₂ h i j)
  exact P.prop_of_iso (K.objObjPreimageIso V) (induction_strata t
    (fun T => ⟨suspensionHoQCoh hm T, fun _ => Iff.rfl⟩) cutOut_constantOn constantOn_sup
    (Set.eq_univ_of_forall fun _ {_ _} hij => congrArg _ hij) (P := P.inverseImage K)
    (fun _ hT h₁ h₃ => prop_hoToColours_obj₂ hm hT h₁ h₃) hP (K.objPreimage V))

/-- **The projection formula from retracts on the strata.** -/
theorem isIso_projectionMapRight_of_strata [Finite J] {U Y : Prestack k}
    (t : U ⟶ deRham (ofFunctor (powerPoints X J))) (p : U ⟶ Y)
    {G : ColoursQCoh hm U ⥤ ColoursQCoh hm Y} (adj : pullbackColourMap hm p ⊣ G)
    (N : ColoursQCoh hm Y) {A W : ColoursQCoh hm U} (u : A ⟶ W)
    (hu : ∀ V [IsSplitMono (u ▷ V)], IsIso (adj.projectionMapRight V N))
    (h : ∀ (r : Setoid J) (V : qcohHo.obj (op U)), AcyclicOver t (avoidingOn X J r) V →
      (∀ s : Setoid J, r < s → IsZero ((restrictTo t (cutOut_constantOn s)).obj V)) →
        IsSplitMono (u ▷ (hoToColours hm U).obj V)) (V : ColoursQCoh hm U) :
    IsIso (adj.projectionMapRight V N) := by
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  refine (NatTrans.isIso_app_iff_of_iso (projectionAt adj N)
    ((CategoryTheory.shiftFunctorZero (ColoursQCoh hm U) ℤ).app V)).1 (prop_of_strata hm t
      (P := (projectionAt adj N).shiftInvertible) (fun r M hM hM' n => ?_) V 0)
  have := h r M hM hM'
  have := isSplitMono_whiskerRight_shift u ((hoToColours hm U).obj M) n
  exact hu _

end SatakeTheory.Tori
