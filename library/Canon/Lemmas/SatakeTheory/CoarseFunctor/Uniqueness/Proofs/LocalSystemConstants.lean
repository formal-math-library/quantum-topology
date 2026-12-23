import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.LocalSystemArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.FamilyConstants
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.SheafValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ValueFunctors

/-!
# Constants of sheaves on local systems

In the spectral family crystals on the tuples of points, as colours, act on quasi-coherent sheaves
on local systems.  The arrows between the values at shifts of the unit that start at the structure
sheaf are given by arrows of sheaves on local systems.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.CoarseFunctor.exists_coefficient_of_perfect`: global sections.
* `SatakeTheory.CoarseFunctor.hasConstants_localSystems`: the constants.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory LanglandsSpectral
  LanglandsSpectral.RankOne LanglandsTheory SatakeTheory.Tori
open LanglandsTheory.ModuleLabels (isEquivalence_fromTupleSheaves)
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator

attribute [local instance] preadditiveColours hasShiftColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Sheaves on a perfect stack have global sections**: a couniversal arrow from a pullback from
the point. -/
theorem exists_coefficient_of_perfect {Y : Prestack k} (hY : IsPerfectArtinStack Y)
    {O : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1) (B : ColoursQCoh hq Y) :
    ∃ (c : ColoursQCoh hq (point k)) (θ : (pullbackColourMap hq (toPoint Y)).obj c ⊗
        (hoToColours hq Y).obj (hoObj O) ⟶ B),
      ∀ V, Function.Bijective fun φ : V ⟶ c =>
        (pullbackColourMap hq (toPoint Y)).map φ ▷ _ ≫ θ := by
  have hE (Z : Prestack k) : (hoToColours hq Z).IsEquivalence :=
    isEquivalence_underlyingToColours (qcohMonoidal hq Z)
  let Ψ : hoFunctor.obj (QCoh (point k) : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh Y : SSet.{u + 1}) :=
    sheafPullback (toPoint Y)
  have : Ψ.IsLeftAdjoint := isLeftAdjoint_sheafPullback_toPoint hY
  let I : hoFunctor.obj (QCoh Y : SSet.{u + 1}) ⥤ ColoursQCoh hq Y := hoToColours hq Y
  have : I.IsEquivalence := hE Y
  let G := pullbackColourMap hq (toPoint Y) ⋙ tensorRight (I.obj (hoObj O))
  obtain ⟨u⟩ : Nonempty (𝟙_ _ ≅ I.obj (hoObj O)) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hO.symm
  let i : Ψ ⋙ I ≅ hoToColours hq (point k) ⋙ G :=
    Tori.hoToColoursSquare hq (toPoint Y) ≪≫
      Functor.isoWhiskerLeft (hoToColours hq (point k) ⋙ pullbackColourMap hq (toPoint Y))
        ((rightUnitorNatIso _).symm ≪≫ (tensoringRight _).mapIso u)
  let adj := Adjunction.ofIsLeftAdjoint Ψ
  refine ⟨(hoToColours hq (point k)).obj (Ψ.rightAdjoint.obj (I.objPreimage B)),
    (i.inv.app _ ≫ I.map (adj.counit.app _)) ≫ (I.objObjPreimageIso B).hom, fun V => ?_⟩
  convert (I.objObjPreimageIso B).homToEquiv.bijective.comp
    (bijective_map_comp_counit adj i (I.objPreimage B) V) using 2 with φ
  exact (Category.assoc _ _ _).symm

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {BG : Prestack k}

/-- **Sheaves on local systems have constants**: the arrows between values at shifts of the unit
that start at the structure sheaf `O` are given by arrows of sheaves. -/
theorem hasConstants_localSystems (hY : IsPerfectArtinStack (localSystems X BG)) {m : ℕ}
    {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))} (hjE : InfinityCat.IsEquivalence j)
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)
    {O : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1)
    {V : newColours (representationFamily.proj X BG) ⊗ (fibre (plainProj (spectralFamily.proj X BG))
      (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1}) ⟶
        relabelled (plainProj (spectralFamily.proj X BG))}
    (h : ActsWithValues (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X BG) (fst _ _) (snd _ _ ≫ (fibre _ _).ι) V)
    {J : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG) (nerveMap colours))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    (hJ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
    {U : ColoursQCoh hq (tuplesDeRham X (Labels.{u} m)) ⥤
      ((truncation 2).obj (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1})).HomotopyCategory}
    (hU : U ⋙ hoToColours hq _ ≅ 𝟭 _) (n : ℤ)
    (y : ((truncation 2).obj (fibre (plainProj (spectralFamily.proj X BG))
      (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1})).HomotopyCategory) :
    HasConstants (pullbackColourMap hq (toPoint _))
      (U.prod (𝟭 _) ⋙ (mapHo (underlyingPullback (spreadProj X BG (Labels.{u} m)) ≫
        J)).prod (𝟭 _) ⋙ hoValues V h.comp_eq _) (HomotopyCategory.mk (j.app _ O))
          ((𝟙_ (ColoursQCoh hq (point k)))⟦n⟧) y := by
  have hQ := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have hQC (Z : Prestack k) : Quasicategory (QCoh Z : SSet.{u + 1}) := quasicategory_qcoh Z
  have hi (Z : Prestack k) : mapHo (𝟙 (QCoh Z : SSet.{u + 1})) = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)
  have h₁ (Z : Prestack k) : (mapHo (𝟙 (QCoh Z : SSet.{u + 1}))).Full := by
    rw [hi]
    infer_instance
  have h₂ (Z : Prestack k) : (mapHo (𝟙 (QCoh Z : SSet.{u + 1}))).Faithful := by
    rw [hi]
    infer_instance
  obtain ⟨T, hT⟩ :=
    Operators.exists_tensorProduct (qcohMonoidal hq (localSystemsWithTuples X BG (Labels.{u} m)))
  obtain ⟨M, hM, hMD⟩ := exists_relabelled (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)
    (isEquivalence_fromTupleSheaves X BG (m + 1))
  have : (mapHo j).IsEquivalence := isEquivalence_hoFunctor_map hjE
  have : (mapHo M).IsEquivalence := isEquivalence_hoFunctor_map hM
  obtain ⟨γ⟩ := nonempty_hoValues_iso (.of_isPullback (.of_hasPullback _ _) hQ)
    (isCoCartesianFibration_representationFamily X BG)
    (plainPart_colours (spectralFamily.keepColours_proj X BG))
    (isCoCartesianEdge_plainPart_colours hQ (isCoCartesianEdge_spectralFamily_keepColours X BG))
    (fun P => exists_value_spectralFamily X BG (PlainOperator.forgetColours.app P) (fun _ => rfl)
      Function.bijective_id _) h
    (C := underlyingPullback (spreadProj X BG (Labels.{u} m)) ≫ J) (i := j) (M := M)
    (actsWithValues_tupleSheaves hj hJ hMD hT (V := fst _ _) (N := snd _ _) rfl)
  have hZ : IsIso (prod.lift (forgetTuple X BG (Labels.{u} m))
      (prod.snd (localSystems X BG) (tuplesDeRham X (Labels.{u} m)))) := by
    have h : prod.lift (prod.fst (localSystems X BG) (tuplesDeRham X (Labels.{u} m)))
        (prod.snd _ _) = 𝟙 _ := Prestack.prod.hom_ext
      (by rw [Prestack.prod.lift_fst, Category.id_comp])
      (by rw [Prestack.prod.lift_snd, Category.id_comp])
    exact h.symm ▸ (inferInstance : IsIso (𝟙 (prod (localSystems X BG) (tuplesDeRham X _))))
  refine hasConstants_exteriorProducts (ιA := 𝟙 _) (ιN := 𝟙 _) hT
    (by rw [Category.comp_id, Category.id_comp]; rfl) hU γ
    (isUniversallyLeftAdjointable_toPoint_tuplesDeRham X isUniversallyLeftAdjointable_projectiveLine
      _) hZ (K := hoObj O) (fun B => ?_) n y
  rw [hi]
  exact exists_coefficient_of_perfect hY hO _

end SatakeTheory.CoarseFunctor

end
