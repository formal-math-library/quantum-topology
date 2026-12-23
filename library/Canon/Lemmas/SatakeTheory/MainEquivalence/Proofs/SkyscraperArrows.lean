import Canon.Lemmas.CategoryTheory.UniversalArrowActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.PointValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.RationalPoints
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.PointActions

/-!
# Products with the skyscraper sheaf at a point

On a prestack over the tuples of points of a proper curve the product of a sheaf with the skyscraper
sheaf at a tuple is the direct image of the restriction of the sheaf to this tuple.  So it has a
universal arrow, for sheaves and for half-twisted crystals.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.

## Main definitions and results

* `SatakeTheory.MainEquivalence.constantTuplePoint`: a constant tuple, as a point of the tuples.
* `SatakeTheory.MainEquivalence.exists_skyscraperClass`: the skyscraper sheaf.
* `SatakeTheory.MainEquivalence.exists_isUniversalArrowTo_hoAtConstant`: half-twisted crystals.
* `SatakeTheory.MainEquivalence.exists_isUniversalArrowTo_section`: functors with a section.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat InfinityCat.Operators LanglandsStatement SSet
  ClassicalLanglands LanglandsTheory LanglandsSpectral SatakeTheory.Tori SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback)
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A universal arrow to a value of a functor `I` with a section `P` gives one to a value of `P`. -/
theorem exists_isUniversalArrowTo_section {C D : Type*} [Category* C] [Category* D] {I : D ⥤ C}
    {P : C ⥤ D} (e : P ⋙ I ≅ 𝟭 C) {M : C} {N : D} {η : M ⟶ I.obj N}
    (hη : I.IsUniversalArrowTo η) : ∃ ξ : N ⟶ P.obj M, P.IsUniversalArrowTo ξ := by
  obtain ⟨ξ, hξ : η ≫ I.map ξ = e.inv.app M⟩ := (hη (P.obj M)).2 (e.inv.app M)
  have h {W : C} (g : M ⟶ W) : η ≫ I.map (ξ ≫ P.map g) = g ≫ e.inv.app W := by
    rw [I.map_comp, reassoc_of% hξ]
    exact (e.inv.naturality g).symm
  refine ⟨ξ, fun W => ⟨fun g g' hg => ?_, fun f => ⟨η ≫ I.map f ≫ e.hom.app W, ?_⟩⟩⟩
  · exact (cancel_mono (e.inv.app W)).1
      ((h g).symm.trans ((congrArg (fun m => η ≫ I.map m) hg).trans (h g')))
  · refine (hη _).1 ((h _).trans ?_)
    simp

/-- Universal arrows between objects of full subcategories give universal arrows there. -/
theorem exists_isUniversalArrowTo_restricted {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    {P : Set (C _⦋0⦌)} {Q : Set (D _⦋0⦌)} {G : D ⟶ C}
    {g : (InfinityCat.fullSubcomplex D Q : SSet.{u}) ⟶ InfinityCat.fullSubcomplex C P}
    (hg : g ≫ (InfinityCat.fullSubcomplex C P).ι = (InfinityCat.fullSubcomplex D Q).ι ≫ G)
    (hP : IsStableCategory (InfinityCat.fullSubcomplex C P : SSet.{u}))
    (hQ : IsStableCategory (InfinityCat.fullSubcomplex D Q : SSet.{u})) {M : StableHomotopy hP}
    {N : StableHomotopy hQ}
    {u : (hoFunctor.map (InfinityCat.fullSubcomplex C P).ι).toFunctor.obj M ⟶
      (hoFunctor.map G).toFunctor.obj
        ((hoFunctor.map (InfinityCat.fullSubcomplex D Q).ι).toFunctor.obj N)}
    (hu : (hoFunctor.map G).toFunctor.IsUniversalArrowTo u) :
    ∃ v : M ⟶ (StableHomotopy.map hQ hP g).obj N,
      (StableHomotopy.map hQ hP g).IsUniversalArrowTo v := by
  obtain ⟨_, _⟩ := OneLabel.full_faithful_fullSubcomplex_ι P
  obtain ⟨_, _⟩ := OneLabel.full_faithful_fullSubcomplex_ι Q
  let iP := (hoFunctor.map (InfinityCat.fullSubcomplex C P).ι).toFunctor
  let iQ := (hoFunctor.map (InfinityCat.fullSubcomplex D Q).ι).toFunctor
  let d : StableHomotopy.map hQ hP g ⋙ iP ≅ iQ ⋙ (hoFunctor.map G).toFunctor :=
    eqToIso (congrArg Cat.Hom.toFunctor ((hoFunctor.map_comp _ _).symm.trans
      ((congrArg hoFunctor.map hg).trans (hoFunctor.map_comp _ _))))
  let v : M ⟶ (StableHomotopy.map hQ hP g).obj N := iP.preimage (u ≫ d.inv.app N)
  have hv : iP.map v ≫ d.hom.app N = u :=
    (congrArg (· ≫ d.hom.app N) (iP.map_preimage _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (u ≫ ·) (d.inv_hom_id_app N)).trans (Category.comp_id u)))
  exact ⟨v, isUniversalArrowTo_of_fullyFaithful (.ofFullyFaithful iQ) (.ofFullyFaithful iP) d
    (hv.symm ▸ hu)⟩

section Points

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {ι : Type u}
  (p : ι → (testScheme (CommAlgCat.of k k) ⟶ X))

/-- The functor that gives each algebra a constant tuple of points. -/
def constantElements : CommAlgCat.{u} k ⥤ (LanglandsStatement.tupleFunctor X ι).Elements where
  obj R := ⟨R, ⟨groundTuple p R⟩⟩
  map g := CategoryOfElements.homMk _ _ g (congrArg ULift.up (funext (testHom_groundTuple p g)))
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ rfl

/-- A constant tuple of points, as a point of the tuples. -/
def constantTuplePoint : point k ⟶ tuplesDeRham X ι :=
  ObjectProperty.homMk (Over.homMk
    (pullback.lift (𝟙 _) (animatedAlgebras.reducedPiZero k ≫ nerveMap (constantElements p)) rfl)
    (pullback.lift_fst _ _ _))

/-- **The points with a constant tuple** lie over a point of the tuples. -/
theorem withConstant_comp_tuplePart (B : ClassicalPrestack k) :
    deRhamMap (withConstant p B) ≫ Tori.tuplePart B ι = toPoint _ ≫ constantTuplePoint p := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · exact (Hom.points_proj (deRhamMap (withConstant p B) ≫ Tori.tuplePart B ι)).trans
      (Hom.points_proj (toPoint _ ≫ constantTuplePoint p)).symm
  · have h₁ : (constantTuplePoint p).hom.left ≫ pullback.snd _ _ =
        animatedAlgebras.reducedPiZero k ≫ nerveMap (constantElements p) := pullback.lift_snd _ _ _
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun v => ?_)
    refine ((ConcreteCategory.congr_hom (NatTrans.congr_app (stackTuples_chains X ι) d) _).trans
      ?_).trans (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) _).symm
    exact congrArg (fun c : ComposableArrows (CommAlgCat.{u} k) d.unop.len =>
      c ⋙ constantElements p) v.2

end Points

section Sheaves

variable {k : Type u} [Field k] [CharZero k]

/-- Universal arrows of monoidal homotopy categories of sheaves give universal arrows of sheaves. -/
theorem exists_isUniversalArrowTo_sheafPullback {Y T : Prestack k} (φ : Y ⟶ T)
    {M : qcohHo.obj (op Y)} {N : qcohHo.obj (op T)}
    {v : (toSheafColours Y).obj M ⟶ (colourPullback φ).obj ((toSheafColours T).obj N)}
    (hv : (colourPullback φ).IsUniversalArrowTo v) :
    ∃ u : M ⟶ (sheafPullback φ).obj N, (sheafPullback φ).IsUniversalArrowTo u := by
  let ν := underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ)
  have : (toSheafColours Y).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y)
  obtain ⟨u, hu⟩ := (toSheafColours Y).map_surjective (v ≫ ν.hom.app N)
  refine ⟨u, (isUniversalArrowTo_colourPullback_iff φ u).1 ?_⟩
  have h : (toSheafColours Y).map u ≫ ν.inv.app N = v :=
    (congrArg (· ≫ ν.inv.app N) hu).trans ((Category.assoc _ _ _).trans
      ((congrArg (v ≫ ·) (Iso.hom_inv_id_app ν N)).trans (Category.comp_id v)))
  exact (congrArg (Functor.IsUniversalArrowTo (colourPullback φ)) h).mpr hv

/-- **The skyscraper sheaf at a tuple of points**: on any prestack over the tuples, the product of a
sheaf with it is the direct image of the restriction to this tuple. -/
theorem exists_skyscraperClass (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] {J : Type u}
    [Finite J] (x : point k ⟶ tuplesDeRham X J) :
    ∃ d : SheafClasses (tuplesDeRham X J),
      ∀ {Y T : Prestack k} {y : Y ⟶ point k} {i : Y ⟶ T} {q : T ⟶ tuplesDeRham X J},
        IsPullback y.hom.left i.hom.left x.hom.left q.hom.left →
          ∀ {M : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {N N' : (QCoh T : SSet.{u + 1}) _⦋0⦌},
            sheafClass M = pullbackClass i (sheafClass N) →
              sheafClass N' = pullbackClass q d * sheafClass N →
                ∃ u : hoObj M ⟶ (sheafPullback i).obj (hoObj N'),
                  (sheafPullback i).IsUniversalArrowTo u := by
  have := quasicategory_dgAlgebra k
  have hp := isUniversallyLeftAdjointable_toTuples X x
  have : (colourPullback x).IsRightAdjoint :=
    isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k) hp
  let E := (colourPullback x).leftAdjoint.obj (𝟙_ (sheafColours (point k)))
  refine ⟨toSkeleton E, fun {Y T y i q} sq {M N N'} hM hN' => ?_⟩
  have w : y ≫ x = i ≫ q := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  obtain ⟨e, -, he⟩ := exists_colourPullback_square w
  have h := isUniversalArrowTo_pullback_tensor hp (leftFibrations_toTuples X x) sq
    (fun A => ⟨_, he A⟩) ((Adjunction.ofIsRightAdjoint (colourPullback x)).isUniversalArrowTo_unit
      (𝟙_ (sheafColours (point k)))) ((toSheafColours T).obj (hoObj N))
  have hN : toSkeleton ((toSheafColours T).obj (hoObj N)) = sheafClass N := rfl
  have hN₁ : toSkeleton ((toSheafColours T).obj (hoObj N')) = sheafClass N' := rfl
  have hM₁ : toSkeleton ((toSheafColours Y).obj (hoObj M)) = sheafClass M := rfl
  have h₁ : toSkeleton (𝟙_ (sheafColours (point k))) = 1 := rfl
  obtain ⟨j⟩ : Nonempty ((colourPullback q).obj E ⊗ (toSheafColours T).obj (hoObj N) ≅
      (toSheafColours T).obj (hoObj N')) := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (by
    rw [Skeleton.toSkeleton_tensorObj, toSkeleton_colourPullback, hN, hN₁, hN'])
  obtain ⟨j'⟩ : Nonempty ((toSheafColours Y).obj (hoObj M) ≅ (colourPullback y).obj (𝟙_ _) ⊗
      (colourPullback i).obj ((toSheafColours T).obj (hoObj N))) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (by
      rw [Skeleton.toSkeleton_tensorObj, toSkeleton_colourPullback, toSkeleton_colourPullback, hN,
        hM₁, hM, h₁, map_one, one_mul])
  exact exists_isUniversalArrowTo_sheafPullback i
    ((Functor.IsUniversalArrowTo.postcomp_iff j.hom _).2
      ((Functor.IsUniversalArrowTo.precomp_iff j'.hom _).2 h))

/-- Products with sheaves that have universal arrows from restrictions depend on restrictions. -/
theorem mul_pullbackClass_eq {Y T D : Prestack k} {i : Y ⟶ T} {q : T ⟶ D} {d : SheafClasses D}
    (h : ∀ {M : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {N N' : (QCoh T : SSet.{u + 1}) _⦋0⦌},
      sheafClass M = pullbackClass i (sheafClass N) →
        sheafClass N' = pullbackClass q d * sheafClass N →
          ∃ u : hoObj M ⟶ (sheafPullback i).obj (hoObj N'), (sheafPullback i).IsUniversalArrowTo u)
    {n n' : SheafClasses T} (e : pullbackClass i n = pullbackClass i n') :
    n * pullbackClass q d = n' * pullbackClass q d := by
  obtain ⟨N, rfl⟩ := exists_sheafClass_eq n
  obtain ⟨N', rfl⟩ := exists_sheafClass_eq n'
  obtain ⟨M, hM⟩ := exists_sheafClass_eq (pullbackClass i (sheafClass N))
  obtain ⟨R, hR⟩ := exists_sheafClass_eq (pullbackClass q d * sheafClass N)
  obtain ⟨R', hR'⟩ := exists_sheafClass_eq (pullbackClass q d * sheafClass N')
  obtain ⟨u, hu⟩ := h hM hR
  obtain ⟨u', hu'⟩ := h (hM.trans e) hR'
  rw [mul_comm, ← hR, mul_comm, ← hR']
  exact sheafClass_eq_iff.2 ⟨(hu.exists_iso hu').choose⟩

end Sheaves

section Crystals

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {W : ClassicalPrestack k} (L : StackLine W) {ι : Type u}
  (x : ι → (testScheme (CommAlgCat.of k k) ⟶ X))

/-- Universal arrows to restrictions of crystals to a constant tuple, between half-twisted crystals,
give universal arrows of these. -/
theorem exists_isUniversalArrowTo_hoAtConstant {M : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    {N : (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}) _⦋0⦌}
    {u : hoObj M.1 ⟶ (sheafPullback (deRhamMap (withConstant x (squareRootGerbe L)))).obj
      (hoObj N.1)}
    (hu : (sheafPullback (deRhamMap (withConstant x (squareRootGerbe L)))).IsUniversalArrowTo u) :
    ∃ v : hoObj M ⟶ (hoAtConstant L x).obj (hoObj N), (hoAtConstant L x).IsUniversalArrowTo v :=
  have := quasicategory_qcoh (squareRootGerbe L).deRham
  have := quasicategory_qcoh ((squareRootGerbe L).prod (pointsStack X ι)).deRham
  have hg : atConstant L x ≫ (halfTwisted L).ι = (halfTwistedProd L (pointsStack X ι)).ι ≫
      dmodPullback (withConstant x (squareRootGerbe L)) := negatedPullback_ι _ _
  exists_isUniversalArrowTo_restricted (g := atConstant L x) hg _ _ (M := hoObj M) (N := hoObj N) hu

end Crystals

end SatakeTheory.MainEquivalence

end
