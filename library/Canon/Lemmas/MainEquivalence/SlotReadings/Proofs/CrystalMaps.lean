import Canon.Lemmas.MainEquivalence.Commutators.TensorOperations
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.CrystalColours

/-!
# Crystals at other labels

Sheaves on tuples of points of a curve, over colours with labels, are read as tuples of crystals.
The readings are natural in the labels.  A base colour may change its labels, and maps of crystals
over a map of labels are the readings of maps of their colours.

## Main definitions and results

* `SatakeTheory.MainEquivalence.CrystalOp`: the operations from the reading of an object to a crystal.
* `SatakeTheory.MainEquivalence.relabelObjects_crystalReading`: readings are natural in the labels.
* `SatakeTheory.MainEquivalence.relabelBase`: a base colour at other labels.
* `SatakeTheory.MainEquivalence.exists_relabelledCrystal`: maps of crystals over maps of labels.
-/

universe u w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement AlgebraicGeometry InfinityCat.Operators
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre
open DerivedGeometry.Prestack (pullbackColourMap)
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {m n : ℕ}

private theorem whiskerRight_tensorHom_eq {P Q R S Y Z : SSet.{w}} {a : P ⟶ Q} {b : Q ⟶ S}
    {a' : P ⟶ R} {b' : R ⟶ S} (h : a ≫ b = a' ≫ b') (p : Y ⟶ Z) :
    a ▷ Y ≫ (b ⊗ₘ p) = (a' ⊗ₘ p) ≫ b' ▷ Z := by
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
    Category.id_comp, Category.comp_id]

/-- The points over the operations are natural in the labels. -/
theorem relabel_crystalPoints (φ : Fin (m + 1) → Fin (n + 1)) :
    nerveMap (InfinityCat.Operation.along (CommonLabels.relabel φ)
        (CommonLabels.forget.{u + 1} (Fin (n + 1)) ⋙ FactorisationOperad.toFinPtd)) ▷ _ ≫
        crystalPoints X n =
      _ ◁ Prestack.dgPointsMap (tuplesDiagonal X fun i : Labels m => ULift.up (φ i.down)) ≫
        crystalPoints X m := by
  let A := nerveMap (CommonLabels.toOperation.{u} m)
  let δ := tuplesDiagonal X fun i : Labels.{u} m => (ULift.up (φ i.down) : Labels.{u} n)
  refine pullback.hom_ext ?_ ?_
  · have h : nerveMap (InfinityCat.Operation.along (CommonLabels.relabel φ)
        (CommonLabels.forget.{u + 1} (Fin (n + 1)) ⋙ FactorisationOperad.toFinPtd)) ≫
        nerveMap (CommonLabels.toOperation n) = A ≫ nerveMap (LabelledOperation.relabel φ) := rfl
    have h₁ : nerveMap (InfinityCat.Operation.along (CommonLabels.relabel φ)
        (CommonLabels.forget.{u + 1} (Fin (n + 1)) ⋙ FactorisationOperad.toFinPtd)) ▷ _ ≫
          (nerveMap (CommonLabels.toOperation n) ⊗ₘ
            Prestack.dgPoints.point (tuplesDeRham X (Labels.{u} n))) =
        (A ⊗ₘ Prestack.dgPoints.point _) ≫ nerveMap (LabelledOperation.relabel φ) ▷ _ :=
      whiskerRight_tensorHom_eq h _
    have h₂ : (A ⊗ₘ Prestack.dgPoints.point (tuplesDeRham X (Labels.{u} n))) ≫
          _ ◁ Prestack.Hom.points δ =
        _ ◁ Prestack.dgPointsMap δ ≫ (A ⊗ₘ Prestack.dgPoints.point _) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp
      · simp [Prestack.dgPointsMap_point]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ LabelledOperation.tuples n X)
      h₁).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (LabelledOperation.tuples_relabel n φ X)).trans ?_)))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ LabelledOperation.tuples m X)
      h₂).trans (Category.assoc _ _ _))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (crystalPoints_algebra X n)).trans
      (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (crystalPoints_algebra X m))).symm))
    exact (whiskerRight_snd_assoc _ _ _).trans ((whiskerLeft_snd_assoc _ _ _).trans
      (congrArg (snd _ _ ≫ ·) (Prestack.dgPointsMap_algebra _))).symm

variable [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- **Readings as crystals are natural in the labels.** -/
theorem relabelObjects_crystalReading (φ : Fin (m + 1) → Fin (n + 1)) :
    relabelObjects (P := indexFunctor (tupleFamily.proj X)) φ ⋙ crystalReading X n =
      crystalReading X m ⋙ (pullPointTuples hm
        (tuplesDiagonal X fun i : Labels m => ULift.up (φ i.down))).functor := by
  have hr := isCoCartesianFibration_tupleFamily X
  let L : pullback (nerveMap (CommonLabels.forget.{u + 1} (Fin (m + 1)))) (tupleFamily.proj X) ⟶
      pullback (nerveMap (CommonLabels.forget.{u + 1} (Fin (n + 1)))) (tupleFamily.proj X) :=
    pullback.lift (pullback.fst _ _ ≫ nerveMap (CommonLabels.relabel φ)) (pullback.snd _ _)
      ((Category.assoc _ _ _).trans pullback.condition)
  have h : relabelObjects φ ⋙ baseChangeHo _ hr = baseChangeHo _ hr ⋙ mapHo L := by
    refine comp_baseChangeHo _ hr ?_ ?_
    · refine Eq.trans ?_ (congrArg (baseChangeHo _ hr ⋙ ·)
        ((SegalFibration.mapHo_comp_indexFunctor _ _).trans ((congrArg indexFunctor
          (pullback.lift_fst _ _ _)).trans (indexFunctor_comp_nerveMap _ _)))).symm
      exact congrArg (· ⋙ CommonLabels.relabel φ) (baseChangeHo_comp_index _ hr).symm
    · refine Eq.trans ?_ (congrArg (baseChangeHo _ hr ⋙ ·) ((mapHo_comp _ _).symm.trans
        (congrArg mapHo (pullback.lift_snd _ _ _)))).symm
      exact (baseChangeHo_comp_mapHo _ hr).symm
  have e : L ≫ readCrystals X n = readCrystals X m ≫ constantFamily.pullback
      (Prestack.dgPoints.algebra (tuplesDeRham X (Labels.{u} m))) (moduleFamilyProj k)
        (Prestack.dgPointsMap (tuplesDiagonal X fun i : Labels m => ULift.up (φ i.down)))
          (Prestack.dgPointsMap_algebra _) :=
    familyReading_square _ _ (CommonLabels.relabel φ) _ _ _ _ (relabel_crystalPoints X φ)
  refine (congrArg (· ⋙ mapHo (readCrystals X n)) h).trans ?_
  exact congrArg (baseChangeHo _ hr ⋙ ·)
    ((mapHo_comp _ _).symm.trans ((congrArg mapHo e).trans (mapHo_comp _ _)))


/-- Pullback of crystals along a map of labels. -/
abbrev crystalRelabel (φ : Fin (m + 1) → Fin (n + 1)) :
    ColoursQCoh hm (tuplesDeRham X (Labels.{u} m)) ⥤
      ColoursQCoh hm (tuplesDeRham X (Labels.{u} n)) :=
  pullbackColourMap hm (tuplesDiagonal X fun i : Labels m => ULift.up (φ i.down))

variable (n) in
/-- Readings as crystals, with their tensor products. -/
abbrev crystalRead : BaseChange (CommonLabels.forget.{u + 1} (Fin (n + 1)))
      (indexFunctor (tupleFamily.proj X)) ⥤
    ((truncation 2).obj (valueTuples hm (tuplesDeRham X (Labels.{u} n))).total).HomotopyCategory :=
  crystalReading X n

/-- The operations from the reading of an object to a crystal. -/
abbrev CrystalOp (x : BaseChange (CommonLabels.forget.{u + 1} (Fin (n + 1)))
    (indexFunctor (tupleFamily.proj X))) (A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))) :=
  OpTo (pointReadings hm (tuplesDeRham X (Labels.{u} n))) ((crystalRead X n hm).obj x) A

variable {X}

/-- A crystal is its own reading. -/
def crystalOp (A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))) :
    CrystalOp X hm ((crystalPoint X n hm).obj A) A :=
  eqToHom (Functor.congr_obj (crystalPoint_read X n hm) A)

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem eqToHom_comp_of_congr_hom {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] {F G : 𝒞 ⥤ 𝒟}
    (h : F = G) {a b : 𝒞} (f : a ⟶ b) (ha : F.obj a = G.obj a) (hb : F.obj b = G.obj b) :
    eqToHom ha ≫ G.map f = F.map f ≫ eqToHom hb := by
  subst h
  simp

theorem crystalOp_map {A B : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))} (s : A ⟶ B) :
    (crystalOp hm A).map s =
      (crystalOp hm B).comp ((crystalRead X n hm).map ((crystalPoint X n hm).map s)) :=
  eqToHom_comp_of_congr_hom (crystalPoint_read X n hm) s _ _

variable {x : BaseChange (CommonLabels.forget.{u + 1} (Fin (m + 1)))
  (indexFunctor (tupleFamily.proj X))} {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} m))}
  (φ : Fin (m + 1) → Fin (n + 1))

variable {hm} in
/-- An operation to a crystal, at other labels. -/
def CrystalOp.relabel (v : CrystalOp X hm x A) :
    CrystalOp X hm ((relabelObjects φ).obj x) ((crystalRelabel X hm φ).obj A) :=
  (OpTo.push (pullPointTuples hm _) (pullPoints hm _) v).comp
    (eqToHom (Functor.congr_obj (relabelObjects_crystalReading X hm φ) x))

/-- A base colour at other labels. -/
@[simps]
def relabelBase : baseColour.{w} m ⟶ baseColour n where
  index := 𝟙 _
  label _ _ _ := φ
  reflects _ _ _ _ _ _ := trivial
  isHecke_eq_false _ _ _ _ := rfl
  exists_eq_label _ h := nomatch h
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
  before_trans _ _ _ _ _ h := h.elim
  before_total _ _ (a a' : Fin 1) _ _ hne := absurd (Subsingleton.elim a a') hne

/-- It keeps the labels. -/
abbrev baseRelabel : (CommonLabels.relabel φ).obj (baseWhole.{u} m) ⟶ baseWhole n :=
  ⟨relabelBase φ, fun _ _ _ _ => rfl⟩

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem comp_eqToHom_symm {𝒞 : Type*} [Category* 𝒞] {a b c : 𝒞} (f : a ⟶ b) (h : c = b) :
    (f ≫ eqToHom h.symm) ≫ eqToHom h = f := by
  subst h
  simp

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem isHomLift_comp_eqToHom {C D : Type*} [Category* C] [Category* D] {p : C ⥤ D}
    {r s : D} {f : r ⟶ s} {a b c : C} {g : a ⟶ b} (h : p.IsHomLift f g) (e : b = c) :
    p.IsHomLift f (g ≫ eqToHom e) := by
  subst e
  simpa using h

theorem crystalRead_comp : crystalRead X n hm ⋙
    homotopyIndex (valueTuples hm (tuplesDeRham X (Labels.{u} n))).proj =
      BaseChange.toBase _ _ ⋙ CommonLabels.forget _ ⋙ FactorisationOperad.toFinPtd :=
  crystalReading_comp X n hm

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem selection_eqToHom {E : Type*} [Category* E] {P : E ⥤ FinPtd.{w}} {a : E}
    {x : Colour P} (h : a = x.1) : selection (P := P) (x := x) (eqToHom h) =
      eqToHom ((congrArg P.obj h).trans x.2) := by
  unfold selection
  rw [eqToHom_map, eqToHom_trans]

theorem positions_crystalOp : (crystalOp hm A).positions =
    eqToHom (Functor.congr_obj (crystalRead_comp hm) ((crystalPoint X m hm).obj A)) :=
  selection_eqToHom _

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem positions_push_comp {A A' E E' : Type*} [Category* A] [Category* A'] [Category* E]
    [Category* E'] {P : E ⥤ FinPtd.{w}} {P' : E' ⥤ FinPtd.{w}} {hP : IsOperatorCategory P}
    {hP' : IsOperatorCategory P'} {Q : OperatorMap P P'} {G : A ⥤ Colours hP}
    {G' : A' ⥤ Colours hP'} {F : A ⥤ A'} (e : G ⋙ colourFunctor hP hP' Q ⟶ F ⋙ G') {a : E}
    {x : A} (f : OpTo G a x) {b : E'}
    (h : b = Q.functor.obj a) (h' : P'.obj b = P.obj a) :
    ((OpTo.push Q e f).comp (eqToHom h)).positions = eqToHom h' ≫ f.positions := by
  subst h
  rw [OpTo.positions_comp, OpTo.positions_push, eqToHom_map, ← Category.assoc, eqToHom_trans]

variable {hm} in
theorem CrystalOp.positions_relabel (v : CrystalOp X hm x A) :
    (CrystalOp.relabel φ v).positions = eqToHom ((Functor.congr_obj (crystalRead_comp hm)
      ((relabelObjects φ).obj x)).trans (Functor.congr_obj (crystalRead_comp hm) x).symm) ≫
        v.positions :=
  positions_push_comp (pullPoints hm _) v _ _

/-- **Maps of crystals over maps of labels** are the readings of maps of colours. -/
theorem exists_relabelledCrystal {B : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))}
    (f : (crystalRelabel X hm φ).obj A ⟶ B) :
    ∃ ψ : (relabelObjects φ).obj ((crystalPoint X m hm).obj A) ⟶ (crystalPoint X n hm).obj B,
      ψ.base = baseRelabel φ ∧ (crystalOp hm B).comp ((crystalRead X n hm).map ψ) =
        (CrystalOp.relabel φ (crystalOp hm A)).map f := by
  let v := (CrystalOp.relabel φ (crystalOp hm A)).map f
  have e := Functor.congr_obj (crystalPoint_read X n hm) B
  have hv : v.positions = eqToHom (Functor.congr_obj (crystalRead_comp hm)
        ((relabelObjects φ).obj ((crystalPoint X m hm).obj A))) ≫
      FactorisationOperad.toFinPtd.map (baseRelabel.{u} φ).1 := by
    refine (OpTo.positions_map _ _).trans ((CrystalOp.positions_relabel φ _).trans
      ((congrArg (eqToHom _ ≫ ·) (positions_crystalOp hm)).trans ?_))
    exact (eqToHom_trans _ _).trans (Category.comp_id _).symm
  obtain ⟨ψ, h, h'⟩ := exists_crystalMap hm (baseRelabel φ) (g := v ≫ eqToHom e.symm)
    (isHomLift_comp_eqToHom (isHomLift_of_selection (x := (pointReadings hm _).obj B) v _ hv) _)
  exact ⟨ψ, h, (congrArg (· ≫ eqToHom e) h').trans (comp_eqToHom_symm v e)⟩

end SatakeTheory.MainEquivalence
