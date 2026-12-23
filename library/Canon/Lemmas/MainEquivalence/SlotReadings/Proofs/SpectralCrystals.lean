import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.ColourRead
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SpectralReading
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SystemComparisons
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EvaluationFibres

/-!
# Base colours on local systems read as crystals

The colours of the spectral family are read on the local systems with points, as the restrictions of
their readings.  So its base colours are read as crystals.

## Main definitions

* `SatakeTheory.MainEquivalence.spectralColours`: the readings of the colours.
* `SatakeTheory.MainEquivalence.spectralCrystals`: base colours are read as crystals.
-/

universe u

open CategoryTheory SSet DerivedGeometry InfinityCat LanglandsStatement AlgebraicGeometry
  InfinityCat.Operators LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {X : Over (Spec (CommRingCat.of k))}

/-- Pullback of tuples of values along a composite. -/
theorem pullPointTuples_comp_functor {hm : IsCoCartesianFamily (moduleFamilyProj k)}
    {Y Y' Y'' : Prestack k} {f : Y' ⟶ Y} {g : Y'' ⟶ Y'} {h : Y'' ⟶ Y} (e : g ≫ f = h) :
    (pullPointTuples hm f).functor ⋙ (pullPointTuples hm g).functor =
      (pullPointTuples hm h).functor :=
  (mapHo_comp _ _).symm.trans (congrArg mapHo (constantPullback_comp _ _ _ _
    ((Prestack.dgPointsMap_comp g f).symm.trans (congrArg Prestack.dgPointsMap e))))

variable {W : Prestack k} {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {P' : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*} [∀ n, Category* (𝒞 n)]
  {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P' O} {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}}
  {c : 𝒴 ⥤ 𝒳} {ℰ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}}
  (T : SystemReading R P c Z)

/-- The colours are read on local systems with points. -/
abbrev SystemReading.colourRead (n : ℕ) :
    BaseChange (CommonLabels.forget.{u + 1} (Fin (n + 1))) P' ⥤ ℰ (n + 1) :=
  R.read n ⋙ (T.restrict n).functor

theorem SystemReading.colourRead_comp (n : ℕ) : T.colourRead n ⋙ Z (n + 1) =
    BaseChange.toBase _ _ ⋙ CommonLabels.forget _ ⋙ FactorisationOperad.toFinPtd :=
  (congrArg (R.read n ⋙ ·) (T.restrict n).over_eq).trans (R.read_comp n)

theorem SystemReading.relabel_colourRead {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) :
    relabelObjects φ ⋙ T.colourRead n = T.colourRead m ⋙ (T.pull φ).functor :=
  (congrArg (· ⋙ (T.restrict n).functor) (R.relabel_read φ)).trans
    (congrArg (R.read m ⋙ ·) (T.restrict_pull φ))

/-- The readings of the colours are parts of those of the objects. -/
def SystemReading.selectColours (n : ℕ) : BaseSlots.toSlots P (n + 1) ⋙ T.slots (n + 1) ⟶
    BaseSlots.toSlots P (n + 1) ⋙ colourObjects T.keepsLifts (n + 1) ⋙ T.colourRead n where
  app x := SystemOp.readColours T ((BaseSlots.toSlots P (n + 1)).obj x)
  naturality _ _ f := (SystemOp.readColours_naturality T ((BaseSlots.toSlots P (n + 1)).map f)).symm

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem comp_eqToHom_of_conj {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {a b b' : C} {f : a ⟶ b} (h : b = b') {c d e : D} {g : c ⟶ d}
    (hf : ∃ p q, g = eqToHom p ≫ F.map f ≫ eqToHom q) (h₀ : d = e) (h₁ : c = F.obj a)
    (h₂ : F.obj b' = e) :
    g ≫ eqToHom h₀ = eqToHom h₁ ≫ F.map (f ≫ eqToHom h) ≫ eqToHom h₂ := by
  obtain ⟨_, _, hf⟩ := hf
  subst h h₀
  simp [hf]

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem map_comp_eqToHom {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {a b b' : C}
    {f : a ⟶ b} (h : b = b') {c d : D} {g : c ⟶ d}
    (hf : ∃ p q, F.map f = eqToHom p ≫ g ≫ eqToHom q) (h₁ : F.obj a = c) (h₂ : d = F.obj b') :
    F.map (f ≫ eqToHom h) = eqToHom h₁ ≫ g ≫ eqToHom h₂ := by
  obtain ⟨_, _, hf⟩ := hf
  subst h
  simp [hf]

theorem SystemReading.map_selectColours {n : ℕ}
    (x : BaseChange (BaseSlots.forget.{u} (Fin (n + 1))) P) :
    (Z (n + 1)).map ((T.selectColours n).app x) =
    eqToHom (Functor.congr_obj (T.slots_comp (n + 1)) ((BaseSlots.toSlots P (n + 1)).obj x)) ≫
      (CommonSlots.colourPositions.{u} (Fin (n + 1))).forgetOthers.app x.base.obj ≫
        eqToHom (Functor.congr_obj (T.colourRead_comp n) ((colourObjects T.keepsLifts (n + 1)).obj
          ((BaseSlots.toSlots P (n + 1)).obj x))).symm := by
  have h := Functor.congr_hom (T.read_comp (n + 1)) ((keepColours P (n + 1)).app
    ((BaseSlots.toSlots P (n + 1)).obj x))
  have h' : ∃ p q, (Z (n + 1)).map ((T.read (n + 1)).map ((keepColours P (n + 1)).app
      ((BaseSlots.toSlots P (n + 1)).obj x))) = eqToHom p ≫
        (CommonSlots.colourPositions.{u} (Fin (n + 1))).forgetOthers.app x.base.obj ≫ eqToHom q :=
    ⟨_, _, h.trans (congrArg (eqToHom _ ≫ ·) (congrArg (· ≫ eqToHom _) (Category.comp_id _)))⟩
  exact map_comp_eqToHom (Z (n + 1)) (Functor.congr_obj (T.colours_read n) _) h' _ _

theorem SystemReading.selectColours_relabel {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1))
    (x : BaseChange (BaseSlots.forget.{u} (Fin (m + 1))) P) :
    (T.selectColours n).app ((BaseSlots.relabelObjects P φ).obj x) =
      eqToHom (Functor.congr_obj (T.relabel_read φ) ((levelObjects P 0 (m + 1)).obj
        ((BaseSlots.toSlots P (m + 1)).obj x))) ≫
        (T.pull φ).functor.map ((T.selectColours m).app x) ≫
          eqToHom (Functor.congr_obj (T.relabel_colourRead φ)
            ((colourObjects T.keepsLifts (m + 1)).obj
              ((BaseSlots.toSlots P (m + 1)).obj x))).symm :=
  comp_eqToHom_of_conj (T.pull φ).functor (Functor.congr_obj (T.colours_read m) _)
    ⟨_, _, Functor.congr_hom (T.relabel_read φ) ((keepColours P (m + 1)).app
      ((BaseSlots.toSlots P (m + 1)).obj x))⟩ _ _ _

variable (X) in
/-- **The colours of the spectral family are read on local systems with points.** -/
def spectralColours (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (W : Prestack k) :
    ColourRead (spectralReading (X := X) x₀ W (isCoCartesianFamily_moduleFamilyProj k)).bundleRead
      (sheafFamily.pullback_proj (representationPoints X W).hom rfl rfl)
        (isCoCartesianFamily_moduleFamilyProj k) (keepsLifts_keepColours W) where
  read n := (spectralReading x₀ W _).colourRead n
  read_comp n := (spectralReading x₀ W _).colourRead_comp n
  isUniversalArrow_read {n _ _ γ} h :=
    (pullPointTuples _ (restrictToTuple X W (Labels.{u} n))).preservesUniversal _
      ((representationReading X W _).isUniversalArrow_read γ
        (@Functor.IsStronglyCocartesian.of_isIso _ _ _ _ _ _ _ _ _ _ _ γ.isHomLift h))
  relabel_read φ := (spectralReading x₀ W _).relabel_colourRead φ
  pull n := pullPointTuples _ ((systemSpaces X W).tuple (n + 1))
  sheaf_pull _ := congrArg OperatorMap.functor (toPointwise_comp_pullPointTuples _ _)
  mapObjects_read n :=
    (congrArg (· ⋙ (pullPointTuples _ (restrictToTuple X W (Labels.{u} n))).functor)
      (mapObjects_pullback_read (representationPoints X W).hom rfl rfl _ _ _ _
        (isCoCartesianFibration_representationFamily X W) (commonPoints_tuples X W n))).trans
      (congrArg (crystalRead X n _ ⋙ ·)
        (pullPointTuples_comp_functor (Tori.restrictToTuple_comp_spreadProj X W _)))
  select n := (spectralReading x₀ W _).selectColours n
  isUniversalArrow_select _ := SystemOp.isUniversalArrow_readColours (spectralReading x₀ W _)
  map_select x := (spectralReading x₀ W _).map_selectColours x
  select_relabel φ x := (spectralReading x₀ W _).selectColours_relabel φ x

/-- **The base colours of the spectral family are read as crystals.** -/
def spectralCrystals {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
    (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (W : Prestack k) :
    have := quasicategory_dgAlgebra k
    CrystalOps (spectralReading (X := X) x₀ W (isCoCartesianFamily_moduleFamilyProj k)).bundleRead
      (sheafFamily.pullback_proj (representationPoints X W).hom rfl rfl)
        (isCoCartesianFamily_moduleFamilyProj k) (keepsLifts_keepColours W) :=
  have := quasicategory_dgAlgebra k
  (spectralColours X x₀ W).crystalOps

end SatakeTheory.MainEquivalence

end
