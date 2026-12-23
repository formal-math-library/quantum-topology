import Canon.Lemmas.LanglandsTheory.Tori.Proofs.KernelLayout
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductBaseChange
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ExteriorGenerators
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TuplesPresentable
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.MarkedExterior
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.UniversalGenerators

/-!
# Full faithfulness on local systems with marked points

Let the round trip of evaluation over the Ran space be the identity.  Pullback from the local
systems with a tuple of points to those with a finite subset that contains the tuple, followed by
pushforward along evaluation, is then fully faithful: exterior products have universal counits and
generate.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.generatesUnderColimits_prod_of_iso`: exterior products generate.
* `SatakeTheory.hasUniversalCounit_withMarks`: exterior products have universal counits.
* `SatakeTheory.isUniversalArrow_withMarks`: **all counits are universal**.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat Simplicial Opposite SSet
open DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral InfinityCat.Operators
open InfinityCat.SymmetricMonoidalInfinityCategory MonoidalCategory
open scoped Cardinal

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

/-- **Exterior products generate** the sheaves on a product with a perfect Artin stack, also after
an isomorphism of the other factor. -/
theorem generatesUnderColimits_prod_of_iso {L T T' : Prestack k} (hL : IsPerfectArtinStack L)
    {hT₀ : SSet.Quasicategory (QCoh T : SSet.{u + 1})}
    (hT : InfinityCat.IsPresentable.{u} (QCoh T : SSet.{u + 1})) (e : T' ≅ T) :
    GeneratesUnderColimits (fun K : SSet.{u + 1} => ∀ n, Small.{u} (K.obj n))
      {M : (QCoh (prod L T') : SSet.{u + 1}) _⦋0⦌ | ∃ E N, sheafClass M =
        pullbackClass (prod.fst L T') (sheafClass E) *
          pullbackClass (prod.snd L T' ≫ e.hom) (sheafClass N)} := by
  have := quasicategory_dgAlgebra k
  have := (isStableCategory_qcoh (prod T L)).quasicategory
  have := (isStableCategory_qcoh (prod L T')).quasicategory
  let s : prod L T' ⟶ prod T L := prod.lift (prod.snd _ _ ≫ e.hom) (prod.fst _ _)
  have h₁ : s ≫ prod.fst _ _ = prod.snd _ _ ≫ e.hom := prod.lift_fst _ _
  have h₂ : s ≫ prod.snd _ _ = prod.fst _ _ := prod.lift_snd _ _
  have : IsIso s := ⟨prod.lift (prod.snd _ _) (prod.fst _ _ ≫ e.inv),
    prod.hom_ext (by rw [Category.assoc, prod.lift_fst, h₂, Category.id_comp])
      (by rw [Category.assoc, prod.lift_snd, reassoc_of% h₁, e.hom_inv_id, Category.comp_id,
        Category.id_comp]),
    prod.hom_ext (by rw [Category.assoc, h₁, ← Category.assoc, prod.lift_snd, Category.assoc,
        e.inv_hom_id, Category.comp_id, Category.id_comp])
      (by rw [Category.assoc, h₂, prod.lift_fst, Category.id_comp])⟩
  refine (Tori.generatesUnderColimits_image (LanglandsTheory.isEquivalence_underlyingPullback_of_isIso
    (isCoCartesianFamily_moduleFamilyProj k) s)
    (Tori.generatesUnderColimits_exteriorProducts hL hT)).mono ?_
  rintro _ ⟨M, ⟨E, N, hM⟩, rfl⟩
  refine ⟨N, E, ?_⟩
  rw [← pullbackClass_sheafClass, hM, map_mul, pullbackClass_pullbackClass,
    pullbackClass_pullbackClass, h₁, h₂, mul_comm]

/-- Classes of exterior products, along an isomorphism of one factor. -/
theorem pullbackClass_exterior_of_iso {L T T' : Prestack k} (e : T' ≅ T) (E : SheafClasses L)
    (N : SheafClasses T) : pullbackClass (prod.map (𝟙 L) e.inv)
        (pullbackClass (prod.fst L T') E * pullbackClass (prod.snd L T' ≫ e.hom) N) =
      pullbackClass (prod.fst L T) E * pullbackClass (prod.snd L T) N := by
  rw [map_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass, prod.map_fst,
    Category.comp_id, ← Category.assoc, prod.map_snd, Category.assoc, e.inv_hom_id,
    Category.comp_id]

/-- Universal counits in the monoidal homotopy categories, after an isomorphism of the base. -/
theorem hasUniversalCounit_of_colourPullback {U V S T Y : Prestack k} {ev : U ⟶ S} {i : U ⟶ V}
    {p : V ⟶ Y} (ψ : Y ⟶ T) [IsIso ψ] {w : U ⟶ T} (hw : w = i ≫ p ≫ ψ) {M : qcohHo.obj (op T)}
    (h : HasUniversalCounit (LanglandsSpectral.colourPullback ev)
      (LanglandsSpectral.colourPullback p ⋙ LanglandsSpectral.colourPullback i)
      ((toSheafColours Y).obj ((sheafPullback ψ).obj M))) :
    HasUniversalCounit (sheafPullback ev) (sheafPullback w) M := by
  have : (sheafPullback ψ).IsEquivalence := isEquivalence_sheafPullback_of_isIso ψ
  have hU (Y : Prestack k) : (toSheafColours Y).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor Y)
  let ν {U V : Prestack k} (φ : U ⟶ V) : sheafPullback φ ⋙ toSheafColours U ≅
      toSheafColours V ⋙ LanglandsSpectral.colourPullback φ :=
    (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ)).symm
  have e : sheafPullback w = (sheafPullback ψ ⋙ sheafPullback p) ⋙ sheafPullback i := by
    rw [hw, sheafPullback_comp, sheafPullback_comp]
  refine HasUniversalCounit.of_equivalence (UA := sheafPullback ψ ⋙ toSheafColours Y) (ν _) ?_ h
  exact Functor.isoWhiskerRight (eqToIso e) (toSheafColours _) ≪≫
    Functor.isoWhiskerLeft (sheafPullback ψ)
      (Functor.isoWhiskerLeft (sheafPullback p) (ν i) ≪≫
        Functor.isoWhiskerRight (ν p) (LanglandsSpectral.colourPullback i))

variable [SSet.Quasicategory (DGAlgebra k)] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  (hL : IsPerfectArtinStack (localSystems X W))
  (haff : ∀ (I : SurjectionIndex.{u}) (U : Prestack k)
    (u₀ : U ⟶ spreadPrestack X W (ULift.down I).carrier),
    (∃ y : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) →
      IsAffineMorphism (dgPointsMap (pathReplacement.proj
        (fibreToProd (forgetTuple X W (ULift.down I).carrier) u₀
          (restrictToTuple X W (ULift.down I).carrier)))))
  (hq : IsCoCartesianFamily (moduleFamilyProj k))
  (hK : ∀ {Γ} (_ : Prestack.colourPullback hq (evaluationPairMap (ranEvaluation X W)) ⊣ Γ) {push'}
    (_ : push' ⊣ Prestack.colourPullback hq
      (prod.fst (prod (localSystems X W) (localSystems X W)) (ranSpace X))) {Δ}
    (_ : Prestack.colourPullback hq (prod.lift (𝟙 (localSystems X W)) (𝟙 (localSystems X W))) ⊣ Δ),
    Nonempty (push'.obj (Γ.obj (𝟙_ _)) ≅ Δ.obj (𝟙_ _)))
  (ι : Type u) [Finite ι]

/-- Marks as a tuple of points. -/
abbrev marksToTuples : prod (localSystems X W) ((functorDeRham k).obj (marks (algebraPoints X) ι)) ⟶
    localSystemsWithTuples X W ι :=
  prod.map (𝟙 _) (tuplesMarks X ι).inv

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] [Finite ι] in
/-- The local system and the marks, through the pairs of a finite subset and marks. -/
theorem withMarks_eq : withMarks X W ι =
    markedInclusion X W ι ≫ pairMarks X W ι ≫ marksToTuples X W ι :=
  (prod.map_id_comp _ _).symm.trans ((congrArg (· ≫ marksToTuples X W ι)
    ((timesDeRham (localSystems X W)).map_comp _ _)).trans (Category.assoc _ _ _))

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] [Finite ι] in
/-- Marks are tuples of points. -/
theorem isIso_marksToTuples : IsIso (marksToTuples X W ι) :=
  ⟨prod.map (𝟙 _) (tuplesMarks X ι).hom,
    (prod.map_id_comp _ _).trans ((congrArg _ (tuplesMarks X ι).inv_hom_id).trans
      (prod.map_id_id _ _)),
    (prod.map_id_comp _ _).trans ((congrArg _ (tuplesMarks X ι).hom_inv_id).trans
      (prod.map_id_id _ _))⟩

include hL haff hK in
/-- **Exterior products on the local systems with tuples have universal counits.** -/
theorem hasUniversalCounit_withMarks [IsProper X.hom] [GeometricallyConnected X.hom]
    {M : (QCoh (localSystemsWithTuples X W ι) : SSet.{u + 1}) _⦋0⦌}
    {E : (QCoh (localSystems X W) : SSet.{u + 1}) _⦋0⦌}
    {N : (QCoh ((functorDeRham k).obj (marks (algebraPoints X) ι)) : SSet.{u + 1}) _⦋0⦌}
    (hM : sheafClass M =
      pullbackClass (prod.fst (localSystems X W) (tuplesDeRham X ι)) (sheafClass E) *
        pullbackClass (prod.snd (localSystems X W) (tuplesDeRham X ι) ≫ (tuplesMarks X ι).hom)
          (sheafClass N)) :
    HasUniversalCounit (sheafPullback (markedEvaluation X W ι)) (sheafPullback (withMarks X W ι))
      (hoObj M) := by
  have := isIso_marksToTuples X W ι
  have h := hasUniversalCounit_exterior X W hL haff hq hK ι ((toSheafColours _).obj (hoObj E))
    ((toSheafColours _).obj (hoObj N))
  have hi : Nonempty ((LanglandsSpectral.colourPullback (prod.fst (localSystems X W)
        ((functorDeRham k).obj (marks (algebraPoints X) ι)))).obj
          ((toSheafColours _).obj (hoObj E)) ⊗
        (LanglandsSpectral.colourPullback (prod.snd _ _)).obj ((toSheafColours _).obj (hoObj N)) ≅
      (toSheafColours _).obj ((sheafPullback (marksToTuples X W ι)).obj (hoObj M))) := by
    refine CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ?_
    rw [Skeleton.toSkeleton_tensorObj, Tori.toSkeleton_colourPullback,
      Tori.toSkeleton_colourPullback]
    exact (pullbackClass_exterior_of_iso (tuplesMarks X ι) _ _).symm.trans
      ((congrArg (pullbackClass (marksToTuples X W ι)) hM.symm).trans
        (pullbackClass_sheafClass (marksToTuples X W ι) M))
  exact hasUniversalCounit_of_colourPullback (marksToTuples X W ι) (withMarks_eq X W ι)
    (h.of_iso hi.some)

include hL haff hK in
/-- **Evaluation on finite subsets with marks is fully faithful on sheaves from the marks**: the
couniversal arrows to pullbacks from the local systems with tuples are universal. -/
theorem isUniversalArrow_withMarks [IsProper X.hom] [GeometricallyConnected X.hom]
    {M : (QCoh (localSystemsWithTuples X W ι) : SSet.{u + 1}) _⦋0⦌}
    {g : (QCoh (markedSpread X W ι) : SSet.{u + 1}) _⦋0⦌}
    {θ : Edge ((underlyingPullback (markedEvaluation X W ι)).app _ g)
      ((underlyingPullback (withMarks X W ι)).app _ M)}
    (hθ : ∀ Z, Function.Bijective (pullbackThen (markedEvaluation X W ι) (edgeHo θ) Z)) :
    IsUniversalArrow (underlyingPullback (withMarks X W ι)) θ := by
  have hs := fun Y : Prestack k => isStableCategory_qcoh Y
  have := (hs (prod (localSystems X W) (tuplesDeRham X ι))).quasicategory
  obtain ⟨hT₀, hT⟩ := exists_isPresentable_qcoh_deRham_pointsStack X ι
  obtain ⟨G, ⟨adj⟩, hG⟩ := exists_cocontinuous_pushforward_of_perfect_fibres
    (markedEvaluation X W ι) (qcoh_perfect_fibres_markedEvaluation X W hL haff ι)
    (hs _).quasicategory (hs _).quasicategory
  exact isUniversalArrow_of_generates adj hG (hs _) (hs _) (hs _)
    (preservesSmallColimits_underlyingPullback_field _) (small_horn_two 0)
    (generatesUnderColimits_prod_of_iso hL hT (tuplesMarks X ι))
    (fun M ⟨E, N, hM⟩ => hasUniversalCounit_withMarks X W hL haff hq hK ι hM) hθ

end SatakeTheory

end
