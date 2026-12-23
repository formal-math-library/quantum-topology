import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.CrystalReading
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.PointTuples

/-!
# Colours of crystals

A crystal on a power of the curve has a colour among the sheaves on tuples of points, over the base
colour with one cluster.  Maps to it are given by their readings.

## Main results

* `SatakeTheory.MainEquivalence.crystalPoint_read`: crystals are read as themselves.
* `SatakeTheory.MainEquivalence.isStronglyCocartesian_crystalReading`: readings of cocartesian maps.
* `SatakeTheory.MainEquivalence.exists_crystalMap`: maps to the colour of a crystal.
-/

universe u w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement AlgebraicGeometry InfinityCat.Operators
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre
open DerivedGeometry.Prestack (qcohMonoidal)
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (n : ℕ) [CharZero k]

variable [SSet.Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- Crystals on tuples of points as sheaves on tuples over the base colour. -/
def tupleCrystal : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n)) ⥤
    (indexFunctor (tupleFamily.proj X)).Fiber (baseColour.{u + 1} n) :=
  (exists_fromColours (qcohMonoidal hm _)).choose ⋙ mapHo (crystalFibre X n false) ⋙
    fibreToFiber (tupleFamily.proj X) (nerveEquiv.symm (baseColour.{u + 1} n))

instance : (tupleCrystal X n hm).IsEquivalence := by
  have h := (exists_fromColours (qcohMonoidal hm (tuplesDeRham X (Labels.{u} n)))).choose_spec
  have h₁ : (exists_fromColours (qcohMonoidal hm
      (tuplesDeRham X (Labels.{u} n)))).choose.IsEquivalence :=
    (CategoryTheory.Equivalence.mk _ _ (eqToIso h.2.symm) (eqToIso h.1)).isEquivalence_functor
  have h₂ : (mapHo (crystalFibre X n false)).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_crystalFibre X n false)
  have := (isCoCartesianFibration_tupleFamily X).1
  have : Quasicategory (tupleFamily X) := quasicategory_of_innerFibration (tupleFamily.proj X)
  have h₃ := isEquivalence_fibreToFiber (tupleFamily.proj X)
    (nerveEquiv.symm (baseColour.{u + 1} n))
  have h₄ := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₂ h₃
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₁ h₄

/-- The colour of a crystal, for crystals in the homotopy category. -/
theorem toColours_comp_tupleCrystal :
    underlyingToColours (qcohMonoidal hm _) ⋙ tupleCrystal X n hm ⋙
        Functor.Fiber.fiberInclusion = mapHo (crystalFibre X n false ≫ (fibre _ _).ι) :=
  (congrArg (· ⋙ mapHo (crystalFibre X n false) ⋙ fibreToFiber (tupleFamily.proj X)
    (nerveEquiv.symm (baseColour.{u + 1} n)) ⋙ Functor.Fiber.fiberInclusion)
      (exists_fromColours (qcohMonoidal hm _)).choose_spec.1).trans (mapHo_comp _ _).symm

/-- A crystal over the base colour with its own labels. -/
abbrev crystalPoint : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n)) ⥤
    BaseChange (CommonLabels.forget.{u + 1} (Fin (n + 1))) (indexFunctor (tupleFamily.proj X)) :=
  BaseChange.lift (CommonLabels.forget _) (indexFunctor (tupleFamily.proj X))
    ((Functor.const _).obj (baseWhole n)) (tupleCrystal X n hm ⋙ Functor.Fiber.fiberInclusion)
      (fun f => ((tupleCrystal X n hm).map f).2)

/-- Sheaves on tuples over colours with labels, as tuples of crystals. -/
abbrev crystalReading : BaseChange (CommonLabels.forget.{u + 1} (Fin (n + 1)))
      (indexFunctor (tupleFamily.proj X)) ⥤
    hoFunctor.obj (constantFamily (Prestack.dgPoints.algebra (tuplesDeRham X (Labels.{u} n)))
      (moduleFamilyProj k)) :=
  baseChangeHo _ (isCoCartesianFibration_tupleFamily X) ⋙ mapHo (readCrystals X n)

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
/-- Functors out of the colours agree if they agree on the homotopy category. -/
theorem eq_of_toColours_comp {C : SymmetricMonoidalInfinityCategory.{w}} {𝒞 : Type*} [Category* 𝒞]
    {G G' : Colours (isOperatorCategory_homotopyIndex C) ⥤ 𝒞}
    (h : underlyingToColours C ⋙ G = underlyingToColours C ⋙ G') : G = G' := by
  obtain ⟨I, -, hI⟩ := exists_fromColours C
  rw [← Functor.id_comp G, ← hI, Functor.assoc, h, ← Functor.assoc, hI, Functor.id_comp]

/-- **Crystals over the base colour** are read as themselves. -/
theorem crystalPoint_read : crystalPoint X n hm ⋙ crystalReading X n =
    Functor.Fiber.fiberInclusion ⋙ (homotopyMap
      (C := qcohMonoidal hm (tuplesDeRham X (Labels.{u} n)))
      (D := valueTuples hm (tuplesDeRham X (Labels.{u} n)))
        (isSymMonFunctor_toPointwise hm _)).functor := by
  obtain ⟨s, h₁, h₂, h₃⟩ := exists_crystalSection X n
  let L := underlyingToColours (qcohMonoidal hm (tuplesDeRham X (Labels.{u} n)))
  let F := crystalPoint X n hm
  have hF : (L ⋙ F) ⋙ baseChangeHo _ (isCoCartesianFibration_tupleFamily X) = mapHo s := by
    refine comp_baseChangeHo _ _ ?_ ?_
    · exact ((SegalFibration.mapHo_comp_indexFunctor _ _).trans ((congrArg indexFunctor h₁).trans
        (indexFunctor_const _))).symm
    · exact (toColours_comp_tupleCrystal X n hm).trans ((congrArg mapHo h₂).symm.trans
        (mapHo_comp _ _))
  have key : L ⋙ F ⋙ crystalReading X n = L ⋙ Functor.Fiber.fiberInclusion ⋙ (homotopyMap
      (C := qcohMonoidal hm (tuplesDeRham X (Labels.{u} n)))
      (D := valueTuples hm (tuplesDeRham X (Labels.{u} n)))
        (isSymMonFunctor_toPointwise hm _)).functor := by
    refine (congrArg (· ⋙ mapHo (readCrystals X n)) hF).trans ((mapHo_comp _ _).symm.trans ?_)
    exact (congrArg mapHo (h₃.trans ((exists_constantTuples hm.1
      (hasPartitionExtensions_moduleFamilyProj k)).choose_spec.2.2.2 _).symm)).trans
        (mapHo_comp _ _)
  exact eq_of_toColours_comp key

/-- Readings keep the positions. -/
theorem crystalReading_comp : crystalReading X n ⋙
    homotopyIndex (valueTuples hm (tuplesDeRham X (Labels.{u} n))).proj =
      BaseChange.toBase _ _ ⋙ CommonLabels.forget _ ⋙ FactorisationOperad.toFinPtd := by
  refine (congrArg (baseChangeHo _ (isCoCartesianFibration_tupleFamily X) ⋙ ·)
    (SegalFibration.mapHo_comp_indexFunctor _ _)).trans ?_
  refine (congrArg (baseChangeHo _ (isCoCartesianFibration_tupleFamily X) ⋙ ·)
    (indexFunctor_comp_nerveMap (CommonLabels.forget _ ⋙ FactorisationOperad.toFinPtd)
      (pullback.fst _ _))).trans ?_
  exact congrArg (· ⋙ CommonLabels.forget _ ⋙ FactorisationOperad.toFinPtd)
    (baseChangeHo_comp_index _ _)

variable {X n} {x y : BaseChange (CommonLabels.forget.{u + 1} (Fin (n + 1)))
  (indexFunctor (tupleFamily.proj X))}

theorem isHomLift_crystalReading (f : x ⟶ y) :
    (homotopyIndex (valueTuples hm (tuplesDeRham X (Labels.{u} n))).proj).IsHomLift
      (FactorisationOperad.toFinPtd.map f.base.1) ((crystalReading X n).map f) :=
  IsHomLift.of_fac' _ _ _ (Functor.congr_obj (crystalReading_comp X n hm) x)
    (Functor.congr_obj (crystalReading_comp X n hm) y)
      (Functor.congr_hom (crystalReading_comp X n hm) f)

/-- Readings of cocartesian maps are cocartesian. -/
theorem isStronglyCocartesian_crystalReading {f : x ⟶ y}
    (hf : (indexFunctor (tupleFamily.proj X)).IsStronglyCocartesian f.base.1 f.total) :
    (homotopyIndex (valueTuples hm (tuplesDeRham X (Labels.{u} n))).proj).IsStronglyCocartesian
      (FactorisationOperad.toFinPtd.map f.base.1) ((crystalReading X n).map f) :=
  (isUniversalArrow_baseChangeHo (isCoCartesianFibration_tupleFamily X)
    (C := valueTuples hm (tuplesDeRham X (Labels.{u} n)))
      (fun _ => isCoCartesianEdge_readCrystals X n) hf).isStronglyCocartesian
        (isHomLift_crystalReading hm f)

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
/-- Lifts do not see identifications of their ends. -/
private theorem isHomLift_conj {𝒮 𝒯 : Type*} [Category* 𝒮] [Category* 𝒯] {p : 𝒯 ⥤ 𝒮} {S T : 𝒮}
    {f : S ⟶ T} {a b c d : 𝒯} (h : b = a) (h' : c = d) {g : a ⟶ c} (hg : p.IsHomLift f g) :
    p.IsHomLift f (eqToHom h ≫ g ≫ eqToHom h') :=
  inferInstance

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem conj_conj_eqToHom {𝒯 : Type*} [Category* 𝒯] {a b c d : 𝒯} (h : b = a) (h' : c = d)
    (g : a ⟶ c) : eqToHom h.symm ≫ (eqToHom h ≫ g ≫ eqToHom h') ≫ eqToHom h'.symm = g := by
  subst h h'
  simp

/-- **Maps to the colour of a crystal** with given readings. -/
theorem exists_crystalMap {B : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))}
    (f : x.base ⟶ baseWhole n)
    {g : (crystalReading X n).obj x ⟶ (crystalReading X n).obj ((crystalPoint X n hm).obj B)}
    (hg : (homotopyIndex (valueTuples hm (tuplesDeRham X (Labels.{u} n))).proj).IsHomLift
      (FactorisationOperad.toFinPtd.map f.1) g) :
    ∃ φ : x ⟶ (crystalPoint X n hm).obj B, φ.base = f ∧ (crystalReading X n).map φ = g := by
  have hr := isCoCartesianFibration_tupleFamily X
  have := hr.1
  have := quasicategory_of_innerFibration (tupleFamily.proj X)
  let P := indexFunctor (tupleFamily.proj X)
  have key {S T : FactorisationOperad.{u + 1}} (f : S ⟶ T) {a} (h : P.obj a = S) :
      ∃ (b : _) (φ : a ⟶ b), P.IsStronglyCocartesian f φ := by
    subst h
    exact hr.exists_isStronglyCocartesian a f
  obtain ⟨b, φ, hφ⟩ := key f.1 x.obj_total
  have hb : P.obj b = baseColour n :=
    @IsHomLift.codomain_eq _ _ _ _ P _ _ _ _ f.1 φ hφ.toIsHomLift
  let i := (tupleCrystal X n hm).objObjPreimageIso ⟨b, hb⟩
  let A := (tupleCrystal X n hm).objPreimage ⟨b, hb⟩
  let j := (Functor.Fiber.fiberInclusion.mapIso i).symm
  have hj : P.IsHomLift (𝟙 (baseColour.{u + 1} n)) j.hom := i.inv.2
  have hU := hφ.comp_right_id (Functor.IsStronglyCocartesian.of_isIso P (𝟙 (baseColour n)) j.hom)
  let U : x ⟶ (crystalPoint X n hm).obj A := ⟨f, φ ≫ j.hom, hU.toIsHomLift⟩
  obtain ⟨χ, ⟨hχ, e⟩, -⟩ := (isStronglyCocartesian_crystalReading hm (f := U) hU).existsUnique_comp
    (Category.comp_id (FactorisationOperad.toFinPtd.map U.base.1)) hg
  have e₁ := crystalPoint_read X n hm
  obtain ⟨a, ha⟩ := (pointReadings hm (tuplesDeRham X (Labels.{u} n))).map_surjective
    (⟨eqToHom (Functor.congr_obj e₁ A).symm ≫ χ ≫ eqToHom (Functor.congr_obj e₁ B),
      isHomLift_conj _ _ hχ⟩ : (pointReadings hm _).obj A ⟶ (pointReadings hm _).obj B)
  have ha' : (crystalReading X n).map ((crystalPoint X n hm).map a) = χ := by
    refine (Functor.congr_hom e₁ a).trans ?_
    exact (congrArg (fun u => eqToHom _ ≫ u ≫ eqToHom _) (congrArg Subtype.val ha)).trans
      (conj_conj_eqToHom _ _ χ)
  exact ⟨U ≫ (crystalPoint X n hm).map a, Category.comp_id _,
    ((crystalReading X n).map_comp _ _).trans ((congrArg (_ ≫ ·) ha').trans e)⟩

end SatakeTheory.MainEquivalence
