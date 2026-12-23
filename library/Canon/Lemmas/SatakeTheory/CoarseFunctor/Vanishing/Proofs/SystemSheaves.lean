import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.LanglandsSpectral.SL.ConnectedGeometrically
import Canon.Lemmas.LanglandsSpectral.SL.CounitUniversal
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ClassifyingFibresAffine
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.GroundRestrictionEssential
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.KernelOfDictionary
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanOrthogonal
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanRoundTripIso
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.ColimitClosure
import Mathlib.CategoryTheory.Monad.Limits

/-!
# Sheaves near finite subsets that come from local systems

Let `X` be a smooth projective curve whose local systems for a smooth affine group form a perfect
Artin stack.  Evaluation near finite subsets gives a functor from sheaves on the local systems to
sheaves on the bundles with connection near finite subsets: pullback to local systems with a finite
subset, followed by the right adjoint of pullback along evaluation.  This functor is fully faithful,
has a left adjoint and preserves coproducts.  So its values are closed under triangles, direct
summands, products and coproducts.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.CoarseFunctor.exists_isTriangulated_systems`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial SSet InfinityCat DerivedGeometry
open DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Abstract

variable {B C D : Type*} [Category* B] [Category* C] [Category* D]

/-- The image of a reflective subcategory is closed under limits. -/
theorem isClosedUnderLimitsOfShape_essImage (E : B ⥤ C) [Reflective E] (J : Type*) [Category* J] :
    E.essImage.IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    let K := Functor.essImage.liftFunctor p.diag E p.prop_diag_obj
    let e : K ⋙ E ≅ p.diag := Functor.essImage.liftFunctorCompIso _ _ _
    have : HasLimit p.diag := ⟨⟨_, p.isLimit⟩⟩
    have : HasLimit (K ⋙ E) := hasLimit_of_iso e.symm
    have := hasLimit_of_reflective K E
    exact ⟨limit K, ⟨IsLimit.conePointsIsoOfNatIso (isLimitOfPreserves E (limit.isLimit K))
      p.isLimit e⟩⟩

variable {U : B ⥤ D} {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G)

include adj in
/-- The values of a functor followed by a right adjoint are the objects with couniversal arrows to
values of the functor. -/
theorem essImage_comp_iff (X : C) : (U ⋙ G).essImage X ↔
    ∃ (M : B) (θ : V.obj X ⟶ U.obj M), ∀ Z, Function.Bijective fun f : Z ⟶ X => V.map f ≫ θ := by
  constructor
  · rintro ⟨M, ⟨e⟩⟩
    refine ⟨M, V.map e.inv ≫ adj.counit.app (U.obj M), fun Z => ?_⟩
    refine (congrArg Function.Bijective (funext fun f => ?_)).mp
      ((adj.homEquiv Z (U.obj M)).symm.bijective.comp (e.symm.homToEquiv (Z := Z)).bijective)
    simp [Adjunction.homEquiv_counit]
  · rintro ⟨M, θ, hθ⟩
    have : IsIso (adj.homEquiv _ _ θ) := (isIso_iff_yoneda_map_bijective _).2 fun Z =>
      (congrArg Function.Bijective (funext fun f => (adj.homEquiv_naturality_left f θ))).mp
        ((adj.homEquiv Z (U.obj M)).bijective.comp (hθ Z))
    exact ⟨M, ⟨(asIso (adj.homEquiv _ _ θ)).symm⟩⟩

end Abstract

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}

/-- **Sheaves near finite subsets that come from local systems**, that is the push-forwards along
evaluation of sheaves pulled back from the local systems, are closed under triangles, direct
summands, products and coproducts, if the local systems form a perfect Artin stack. -/
theorem exists_isTriangulated_systems (hη : IsClassifyingStack k H η)
    (hL : IsPerfectArtinStack (localSystems X BG)) :
    ∃ P : ObjectProperty (StableHomotopy (isStableCategory_qcoh (ranSpread X BG))),
      P.IsTriangulated ∧ P.IsStableUnderRetracts ∧
      (∀ J : Type u, P.IsClosedUnderLimitsOfShape (Discrete J)) ∧
      (∀ J : Type u, P.IsClosedUnderColimitsOfShape (Discrete J)) ∧
      ∀ g : (QCoh (ranSpread X BG) : SSet.{u + 1}) _⦋0⦌, P (hoObj g) ↔
        ∃ (M : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌)
          (θ : Edge ((underlyingPullback (ranEvaluation X BG)).app _ g)
            ((underlyingPullback (prod.fst (localSystems X BG) (ranSpace X))).app _ M)),
          ∀ Z, Function.Bijective (pullbackThen (ranEvaluation X BG) (edgeHo θ) Z) := by
  have := quasicategory_dgAlgebra k
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := geometricallyConnected_of_isAlgClosed X.hom
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have haff := fun (I : SurjectionIndex.{u}) (U : Prestack k)
      (u₀ : U ⟶ spreadPrestack X BG (ULift.down I).carrier)
      (_ : ∃ y : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) =>
    isAffineMorphism_fibreToProd_classifyingStack X BG η hη (ULift.down I).carrier U u₀
  obtain ⟨G, a, push, b, ⟨i⟩⟩ := exists_roundTrip_ranEvaluation X BG hq hL
    (isUniversallyLeftAdjointable_prodFst_ranSpace X _) haff fun adjr _ adjb _ adjΔ =>
      nonempty_ranKernel_iso_of_dictionary X BG hq (hasAffineDiagonal_of_isClassifyingStack hη)
        hL.1.2.1 haff (fun _ hB => exists_affine_of_connective hB)
        (connectiveHo_of_isUniversalArrowTo_prodFst_ranSpace X) adjr adjb adjΔ
  let ev := ranEvaluation X BG
  let p := prod.fst (localSystems X BG) (ranSpace X)
  have hR := isStableCategory_qcoh (ranSpread X BG)
  have hY := isStableCategory_qcoh (prod (localSystems X BG) (ranSpace X))
  have hS := isStableCategory_qcoh (localSystems X BG)
  obtain ⟨G₀, ⟨a₀⟩, hG₀⟩ := exists_cocontinuous_pushforward_of_perfect_fibres ev
    (qcoh_perfect_fibres_of_affine p ev hL
      (isAffineMorphism_points_fibreToProd_ranEvaluation X BG haff))
    hY.quasicategory hR.quasicategory
  -- the sheaf that corresponds to a sheaf on the local systems
  let U : StableHomotopy hS ⥤ StableHomotopy hY := StableHomotopy.map hS hY (underlyingPullback p)
  let V : StableHomotopy hR ⥤ StableHomotopy hY := StableHomotopy.map hR hY (underlyingPullback ev)
  let G' : StableHomotopy hY ⥤ StableHomotopy hR := StableHomotopy.map hY hR G₀.hom
  let a' : V ⊣ G' := a₀.homotopyCategoryAdjunction
  let push' : StableHomotopy hY ⥤ StableHomotopy hS := push
  let b' : push' ⊣ U := b
  let j := a'.comp b'
  let i' : (U ⋙ G') ⋙ (V ⋙ push') ≅ 𝟭 _ :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft U (a'.rightAdjointUniq a)) (V ⋙ push') ≪≫ i
  have := j.isIso_counit_of_iso i'
  let hF := j.fullyFaithfulROfIsIsoCounit
  have := hF.full
  have := hF.faithful
  let : Reflective (U ⋙ G') := { L := V ⋙ push', adj := j }
  have hU := preservesSmallColimits_underlyingPullback_field p
  obtain ⟨_, _⟩ : ∃ _ : U.CommShift ℤ, U.IsTriangulated :=
    FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u} (hC := hS) (hD := hY) hU
  obtain ⟨_, _⟩ : ∃ _ : G'.CommShift ℤ, G'.IsTriangulated :=
    FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u} (hC := hY) (hD := hR) hG₀
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u} (hC := hS) (isCocomplete_qcoh _)
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u} (hC := hR) (isCocomplete_qcoh _)
  have : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) U :=
    FurtherTheory.StableHomotopy.preservesCoproducts.{u} (hC := hS) (hD := hY)
      (isCocomplete_qcoh _) hU
  have : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) G' :=
    FurtherTheory.StableHomotopy.preservesCoproducts.{u} (hC := hY) (hD := hR)
      (isCocomplete_qcoh _) hG₀
  have hP : ∀ J : Type u, (U ⋙ G').essImage.IsClosedUnderColimitsOfShape (Discrete J) :=
    inferInstance
  refine ⟨(U ⋙ G').essImage, inferInstance, isStableUnderRetracts_of_coproducts.{u} _,
    fun J => isClosedUnderLimitsOfShape_essImage _ _, hP, fun g => ?_⟩
  refine (essImage_comp_iff a' _).trans ⟨?_, ?_⟩
  · rintro ⟨M, θ, hθ⟩
    have := hY.quasicategory
    obtain ⟨M, rfl⟩ : ∃ M', hoObj M' = M := ⟨M.as.as, rfl⟩
    obtain ⟨θ, rfl⟩ := TwoCells.exists_homMk_eq
      (x := (underlyingPullback ev).app _ g) (y := (underlyingPullback p).app _ M) θ
    exact ⟨M, θ, hθ⟩
  · rintro ⟨M, θ, hθ⟩
    exact ⟨hoObj M, edgeHo θ, hθ⟩

end SatakeTheory.CoarseFunctor

end
