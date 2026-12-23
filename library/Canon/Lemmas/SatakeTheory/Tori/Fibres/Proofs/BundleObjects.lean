import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.Equivalence
import Canon.Lemmas.LanglandsStatement.HeckeTwist.TrivialFactor
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.DisjointTransport
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.ModuleObjectFibre
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ColourAction
import Canon.Lemmas.SatakeTheory.Tori.Localisation.PullbackObjects

/-!
# The module without labels in two ways

The fibre of the automorphic family over the module without labels consists of the half-twisted
crystals on bundles and also of those on bundles with the empty tuple of points.  The two
descriptions agree by pullback along the map that forgets the tuple.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.ModuleFibre.halfTwistedFst_crystalsToFibre`: the two descriptions agree.
* `SatakeTheory.ModuleFibre.isEquivalence_halfTwistedFst`: crystals on bundles are crystals on bundles
  with the empty tuple.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke InfinityCat.MarkedPair
open LanglandsTheory.Sections (positionPoints positionBase toParts)

namespace SatakeTheory.ModuleFibre

/-- Maps into a subobject agree if they do among sections. -/
theorem eq_of_sections {A B C D E F G K : SSet.{u}} {q : A ⟶ B} {c : B ⟶ C} {b : A ⟶ C} {j : C ⟶ D}
    [Mono j] {i : B ⟶ E} {t : E ⟶ F} {w : F ⟶ D} {a : A ⟶ G} {f : G ⟶ E} {v : F ⟶ K} {m : K ⟶ D}
    {s : G ⟶ K} (h₁ : q ≫ i = a ≫ f) (h₂ : c ≫ j = i ≫ t ≫ w) (h₃ : v ≫ m = w)
    (h₄ : f ≫ t ≫ v = s) (h₅ : b ≫ j = (a ≫ s) ≫ m) : q ≫ c = b := by
  rw [← cancel_mono j, Category.assoc, h₂, reassoc_of% h₁, h₅, ← h₄, ← h₃]
  simp only [Category.assoc]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- The identity of the module without labels. -/
abbrev bunOperation : ModuleOperation.{u + 1} :=
  identityOperation (HeckeActionOperad.moduleObject.{u + 1} 0)

/-- The chains over the identity of the module without labels. -/
theorem isBunLevel (z : (chainFibre hG bunOperation).obj) :
    HeckeChain.IsBunLevel χ hχ ((Functor.Fiber.fiberInclusion
      (p := HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _)
      (S := ModuleOperation.toOperation.obj bunOperation)).obj z) :=
  ⟨congrArg Operation.src z.2, congrArg Operation.tgt z.2⟩

/-- **Their bundles with roots** are those at the start. -/
theorem lift_bunRoots : (HeckeChain.IsBunLevel χ hχ).lift (Functor.Fiber.fiberInclusion
      (p := HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _)
      (S := ModuleOperation.toOperation.obj bunOperation)) (isBunLevel hG) ⋙
        HeckeChain.bunRoots χ hχ =
      (((chainProjection hG bunOperation).comp (startFunctor L bunOperation)).comp
        (ClassicalPrestack.fiberProductFst _ _)).toFunctor := by
  have key : ∀ {A B : RootedGlobalChain.{u, u + 1} L} (f : RootedGlobalChain.Hom A B)
      {D D' : GlobalCut A.chain.operation} {c c' : GlobalCut B.chain.operation} (_ : D = D')
      (_ : c = c') (h : D = c.lift f.chain.operation) (h' : D' = c'.lift f.chain.operation),
      HEq (f.root h) (f.root h') := by
    rintro A B f D _ c _ rfl rfl h h'
    rfl
  refine CategoryTheory.Functor.hext (fun z => ?_) fun z z' m => ?_
  · obtain ⟨A | B | s, h⟩ := z
    · exact congrArg A.rootPoint (GlobalCut.eq_of_isEmpty
        (HeckeChain.isEmpty_colours (congrArg Operation.src h)).1 _ _)
    · exact ((isEmpty_colour_to_module B.operation bunOperation).false (eqToHom h)).elim
    · exact ((isEmpty_scalar_to_module s.1 bunOperation).false (eqToHom h)).elim
  · obtain ⟨A | B | s, h⟩ := z
    · obtain ⟨A' | B | s, h'⟩ := z'
      · exact key _ (GlobalCut.eq_of_isEmpty
          (HeckeChain.isEmpty_colours (congrArg Operation.src h)).1 _ _) (GlobalCut.eq_of_isEmpty
            (HeckeChain.isEmpty_colours (congrArg Operation.src h')).1 _ _) _ _
      · exact ((isEmpty_colour_to_module B.operation bunOperation).false (eqToHom h')).elim
      · exact ((isEmpty_scalar_to_module s.1 bunOperation).false (eqToHom h')).elim
    · exact ((isEmpty_colour_to_module B.operation bunOperation).false (eqToHom h)).elim
    · exact ((isEmpty_scalar_to_module s.1 bunOperation).false (eqToHom h)).elim

/-- The bundles with roots of the points over the identity of the module without labels. -/
theorem chainSpaceIso_hom_bunIdentityRoots :
    (chainSpaceIso hG bunOperation).hom ≫ bunIdentityRoots χ hχ =
      ClassicalPrestack.classicalPoints (chainFibre hG bunOperation) ≫
        nerveMap ((HeckeChain.IsBunLevel χ hχ).lift (Functor.Fiber.fiberInclusion
          (p := HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _)
          (S := ModuleOperation.toOperation.obj bunOperation)) (isBunLevel hG) ⋙
            HeckeChain.bunRoots χ hχ) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  have key : ∀ {n : ℕ} {c c' : ComposableArrows (HeckeChain χ hχ) n} (_ : c = c')
      (h : ∀ i, HeckeChain.IsBunLevel χ hχ (c.obj i))
      (h' : ∀ i, HeckeChain.IsBunLevel χ hχ (c'.obj i)),
      (HeckeChain.IsBunLevel χ hχ).lift c h ⋙ HeckeChain.bunRoots χ hχ =
        (HeckeChain.IsBunLevel χ hχ).lift c' h' ⋙ HeckeChain.bunRoots χ hχ := by
    intro n c c' e h h'
    subst e
    rfl
  exact key (ConcreteCategory.congr_hom (NatTrans.congr_app (DisjointAction.fibreSpaceIso_hom_chains
    (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
    (isPullback_globalChains χ hχ) (leftFibrations_globalPoints hG)
    (ModuleOperation.toOperation.obj bunOperation)) d) x) _ fun i => isBunLevel hG _

/-- **The point of the gerbe of a chain** over the identity of the module without labels. -/
theorem operationMap_bundle : operationMap hG (startFunctor L bunOperation) ≫
      Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductFst _ _)) =
    bunIdentityPoint χ hχ := by
  refine (ClassicalPrestack.isPullback_classicalPoints (squareRootGerbe L)).hom_ext ?_ ?_
  · refine (cancel_epi (chainSpaceIso hG bunOperation).hom).1 ?_
    have h₁ : bunIdentityPoint χ hχ ≫ ClassicalPrestack.classicalPoints (squareRootGerbe L) =
        bunIdentityRoots χ hχ := rfl
    have h₂ := chainSpaceIso_hom_operationMap hG (startFunctor L bunOperation)
    refine Eq.trans ?_ ((congrArg (fun F => ClassicalPrestack.classicalPoints _ ≫ nerveMap F)
      (lift_bunRoots hG)).symm.trans ((chainSpaceIso_hom_bunIdentityRoots hG).symm.trans
        (congrArg (_ ≫ ·) h₁.symm)))
    rw [Category.assoc, reassoc_of% h₂, ClassicalPrestack.dgPointsMap_classicalPoints]
    exact ClassicalPrestack.dgPointsMap_classicalPoints _ =≫ nerveMap _
  · rw [Category.assoc, Prestack.dgPointsMap_algebra]
    exact (operationMap_algebra hG _).trans (bunIdentityPoint_algebra χ hχ).symm

variable [CharZero k]

/-- Crystals over the module are given by the points with a root and a tuple. -/
theorem tupleSections_toFibre (m : ℕ) :
    tupleSections hG m ≫ toFibre (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
        (moduleTuple m) =
      correspondenceFamily.sectionsToFibre (X := HeckeActionOperad.moduleObject.{u + 1} m)
        (fun s => (eq_tuplePosition s).symm) (globalOperations χ hχ) (globalAlgebras χ hχ)
        (moduleFamilyProj k) (Prestack.dgPoints.algebra (rootedTuples L m).deRham)
        (operationMap hG (startFunctor L (identityOperation (HeckeActionOperad.moduleObject m))))
        (operationMap_algebra hG _) := by
  let M := HeckeActionOperad.moduleObject.{u + 1} m
  obtain ⟨R, hR, hR'⟩ := exists_vertexSections_of_one (X := M) (fun s => (eq_tuplePosition s).symm)
    (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
    (Prestack.dgPoints.algebra (rootedTuples L m).deRham)
    (operationMap hG (startFunctor L (identityOperation M))) (operationMap_algebra hG _)
    (j' := operationMap hG (startFunctor L (identityOperation M))) (operationMap_algebra hG _)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (toParts_toIdentity _ _)).trans
      (Category.id_comp _)))
  have : tupleSections hG m = R := by
    refine (cancel_mono (moduleValue χ hχ m)).1 ?_
    rw [tupleSections_moduleValue]
    exact hR'.symm
  rw [this]
  exact hR

/-- Crystals on bundles with a root, with the empty tuple. -/
theorem underlyingPullback_tupleSections :
    Prestack.underlyingPullback (ClassicalPrestack.deRhamMap
        (ClassicalPrestack.fiberProductFst (squareRootGerbe L).toFinal
          (pointsStack X (ULift.{u} (Fin 0))).toFinal)) ≫ tupleSections hG 0 ≫
      toFibre (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k) (moduleTuple 0) =
        correspondenceFamily.sectionsToFibre eq_bunPosition.{u, u} (globalOperations χ hχ)
          (globalAlgebras χ hχ) (moduleFamilyProj k)
          (Prestack.dgPoints.algebra (squareRootGerbe L).deRham) (bunIdentityPoint χ hχ)
          (bunIdentityPoint_algebra χ hχ) := by
  rw [tupleSections_toFibre]
  have hm := operationMap_bundle hG
  have key : ∀ (j : bunIdentityPoints χ hχ ⟶ Prestack.dgPoints (squareRootGerbe L).deRham)
      (hj : j ≫ Prestack.dgPoints.algebra (squareRootGerbe L).deRham =
        pullback.snd _ _ ≫ globalAlgebras χ hχ) (_ : j = bunIdentityPoint χ hχ),
      correspondenceFamily.ofSections eq_bunPosition.{u, u} (globalOperations χ hχ)
          (globalAlgebras χ hχ) (moduleFamilyProj k)
          (Prestack.dgPoints.algebra (squareRootGerbe L).deRham) j hj =
        correspondenceFamily.ofSections eq_bunPosition.{u, u} (globalOperations χ hχ)
          (globalAlgebras χ hχ) (moduleFamilyProj k)
          (Prestack.dgPoints.algebra (squareRootGerbe L).deRham) (bunIdentityPoint χ hχ)
          (bunIdentityPoint_algebra χ hχ) := by
    rintro _ _ rfl
    rfl
  refine (cancel_mono (fibre _ _).ι).1 ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans (Eq.trans ?_ (Subcomplex.lift_ι _ _).symm)
  exact (underlyingPullback_ofSections eq_bunPosition.{u, u} _ _ _
    ((congrArg (· ≫ _) hm).trans (bunIdentityPoint_algebra χ hχ))).trans (key _ _ hm)

/-- **With the empty tuple they are the crystals on bundles in the fibre over the module without
labels.** -/
theorem halfTwistedFst_crystalsToFibre :
    halfTwistedFst L (pointsStack X (ULift.{u} (Fin 0))) ≫ crystalsToFibre hG 0 =
      globalAutomorphicFamily.fromBunSheaves χ hχ :=
  eq_of_sections (Subcomplex.lift_ι _ _) (crystalsToFibre_ι hG 0) (Subcomplex.lift_ι _ _)
    (underlyingPullback_tupleSections hG) (globalAutomorphicFamily.fromBunSheaves_ι χ hχ)

include hG in
/-- **Half-twisted crystals on bundles are those on bundles with the empty tuple.** -/
theorem isEquivalence_halfTwistedFst :
    IsEquivalence (halfTwistedFst L (pointsStack X (ULift.{u} (Fin 0)))) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (globalProjection χ hχ) :=
    innerFibration_proj_of_leftFibration _ _ (leftFibrations_globalOperations χ hχ hG)
      (isCoCartesianFibration_moduleFamilyProj k) (hasPartitionExtensions_moduleFamilyProj k)
  refine (isEquivalence_crystalsToFibre hG 0).of_comp_right ?_
  rw [halfTwistedFst_crystalsToFibre]
  exact isEquivalence_fromBunSheaves χ hχ

end SatakeTheory.ModuleFibre
