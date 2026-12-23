import Canon.Lemmas.MainEquivalence.Families.Proofs.ActedReadings
import Canon.Lemmas.MainEquivalence.SlotReadings.LevelMaps
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.ColourRead

/-!
# Selections of the positions of the colours

Let the objects over operators be read at two levels: at all positions, or at the colours alone.
Then the map from the first level to the second selects the colours, naturally in the labels.

## Main definitions and results

* `SatakeTheory.MainEquivalence.selectLevel`: the map between the readings at both levels.
* `SatakeTheory.MainEquivalence.selectLevel_moveBase`: it is natural in the operators.
* `SatakeTheory.MainEquivalence.ColourRead.ofLevels`: colours that are read at the second level.
-/

universe w u

open CategoryTheory SSet DerivedGeometry InfinityCat LanglandsStatement AlgebraicGeometry
  InfinityCat.Operators LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
  SatakeTheory.ModuleFibre
open DerivedGeometry.Prestack (isSymMonFunctor_pullback qcohMonoidal)
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

section

variable {S D D' : Type w} [Category.{0} S] [Category.{0} D] [Category.{0} D'] {𝒳 ℰ ℰ' : Type*}
  [Category* 𝒳] [Category* ℰ] [Category* ℰ'] (κ : D ⥤ S) (Q : 𝒳 ⥤ S)

/-- Objects at one of two levels. -/
abbrev levelBase (i : Fin 2) :
    BaseChange κ Q ⥤ BaseChange (CategoryTheory.Prod.snd (Fin 2) D ⋙ κ) Q :=
  moveBase Q (Prod.sectR i D) rfl

/-- From the first level to the second. -/
def nextLevel : levelBase κ Q 0 ⟶ levelBase κ Q 1 where
  app x := ⟨(toSecondLevel D).app x.base, 𝟙 x.total,
    (κ.map_id x.base).symm ▸ IsHomLift.id x.obj_total⟩
  naturality _ _ f := BaseChange.Hom.ext ((toSecondLevel D).naturality f.base)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

variable {κ Q} {R : BaseChange (CategoryTheory.Prod.snd (Fin 2) D ⋙ κ) Q ⥤ ℰ}
  {A B : BaseChange κ Q ⥤ ℰ} (hA : levelBase κ Q 0 ⋙ R = A) (hB : levelBase κ Q 1 ⋙ R = B)

/-- **The map between the readings** at both levels. -/
def selectLevel : A ⟶ B :=
  eqToHom hA.symm ≫ CategoryTheory.Functor.whiskerRight (nextLevel κ Q) R ≫ eqToHom hB

theorem selectLevel_app (x : BaseChange κ Q) : (selectLevel hA hB).app x =
    eqToHom (Functor.congr_obj hA x).symm ≫ R.map ((nextLevel κ Q).app x) ≫
      eqToHom (Functor.congr_obj hB x) := by
  simp only [selectLevel, NatTrans.comp_app, eqToHom_app, CategoryTheory.Functor.whiskerRight_app]

theorem isUniversalArrow_selectLevel {Z : ℰ ⥤ FinPtd.{w}} {x : BaseChange κ Q}
    (h : IsUniversalArrow Z (R.map ((nextLevel κ Q).app x))) :
    IsUniversalArrow Z ((selectLevel hA hB).app x) := by
  subst hA hB
  rw [selectLevel_app]
  exact (isUniversalArrow_of_isIso _).comp (h.comp (isUniversalArrow_of_isIso _))

/-- The positions that are selected. -/
theorem map_selectLevel {T : Type*} [Category* T] {Z : ℰ ⥤ T} {G : Fin 2 × D ⥤ T}
    (h : R ⋙ Z = BaseChange.toBase _ _ ⋙ G) {A₀ B₀ : D ⥤ T} {s : A₀ ⟶ B₀}
    (hs : ∀ x, HEq (G.map ((toSecondLevel D).app x)) (s.app x)) (x : BaseChange κ Q)
    (hA₀ : Z.obj (A.obj x) = A₀.obj x.base) (hB₀ : B₀.obj x.base = Z.obj (B.obj x)) :
    Z.map ((selectLevel hA hB).app x) = eqToHom hA₀ ≫ s.app x.base ≫ eqToHom hB₀ := by
  subst hA hB
  refine (congrArg Z.map ((selectLevel_app _ _ _).trans ((Category.id_comp _).trans
    (Category.comp_id _)))).trans (eq_of_heq ?_)
  exact (Functor.hcongr_hom h ((nextLevel κ Q).app x)).trans ((hs x.base).trans
    ((comp_eqToHom_heq (s.app x.base) _).symm.trans (eqToHom_comp_heq _ _).symm))

/-- **The map is natural** in the operators. -/
theorem selectLevel_moveBase {F : D' ⥤ D}
    {R' : BaseChange (CategoryTheory.Prod.snd (Fin 2) D' ⋙ F ⋙ κ) Q ⥤ ℰ'}
    {A' B' : BaseChange (F ⋙ κ) Q ⥤ ℰ'} (hA' : levelBase (F ⋙ κ) Q 0 ⋙ R' = A')
    (hB' : levelBase (F ⋙ κ) Q 1 ⋙ R' = B') {V : ℰ' ⥤ ℰ}
    (hV : moveBase Q ((𝟭 (Fin 2)).prod F) rfl ⋙ R = R' ⋙ V) (x : BaseChange (F ⋙ κ) Q)
    (hVA : A.obj ((moveBase Q F rfl).obj x) = V.obj (A'.obj x))
    (hVB : V.obj (B'.obj x) = B.obj ((moveBase Q F rfl).obj x)) :
    (selectLevel hA hB).app ((moveBase Q F rfl).obj x) =
      eqToHom hVA ≫ V.map ((selectLevel hA' hB').app x) ≫ eqToHom hVB := by
  subst hA hB hA' hB'
  have h : (nextLevel κ Q).app ((moveBase Q F rfl).obj x) =
      (moveBase Q (κ := CategoryTheory.Prod.snd (Fin 2) D ⋙ κ) ((𝟭 (Fin 2)).prod F) rfl).map
        ((nextLevel (F ⋙ κ) Q).app x) :=
    BaseChange.Hom.ext (Prod.ext rfl (F.map_id x.base).symm) rfl
  have e := Functor.congr_hom hV ((nextLevel (F ⋙ κ) Q).app x)
  refine (selectLevel_app rfl rfl _).trans ?_
  refine (Category.id_comp _).trans ((Category.comp_id _).trans ((congrArg R.map h).trans
    (e.trans (congrArg (fun f => eqToHom _ ≫ V.map f ≫ eqToHom _) ?_))))
  exact ((selectLevel_app rfl rfl _).trans ((Category.id_comp _).trans (Category.comp_id _))).symm

end

/-- The positions of the colours among those of an operator without Hecke colours. -/
abbrev BaseSlots.positions (ι : Type) : PositionEmbedding
    (ObjectProperty.ι _ ⋙ CommonSlots.colours.{u + 1} : BaseSlots.{u} ι ⥤ _)
    (forget.{u} ι ⋙ HeckeActionOperad.toFinPtd)
      (CommonLabels.forget ι ⋙ FactorisationOperad.toFinPtd) :=
  (CommonSlots.colourPositions ι).along (ObjectProperty.ι _)

/-- The positions at both levels do not depend on the labels. -/
theorem BaseSlots.relabel_levels {m n : ℕ} (φ : Fin m → Fin n) :
    (𝟭 (Fin 2)).prod (BaseSlots.relabel.{u} φ) ⋙ (BaseSlots.positions (Fin n)).levels =
      (BaseSlots.positions.{u} (Fin m)).levels := by
  refine Functor.hext ?_ ?_
  · rintro ⟨i, x⟩
    match i with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨g, f⟩
    match i, j, g with
    | 0, 0, g => rfl
    | 0, 1, g => rfl
    | 1, 1, g => rfl

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {G : PointedSpaces X} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}}
  {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)]
  {I : ∀ n, ℳ n ⥤ sheafColours (G.space n)} (T : BundleRead G P Z I) {E : SSet.{u + 1}}
  {p : E ⟶ nerve FactorisationOperad.{u + 1}} {g : tupleFamily X ⟶ E}
  (hg : g ≫ p = tupleFamily.proj X) {c : 𝒴 ⥤ hoFunctor.obj E}
  {hc : KeepsLifts P (indexFunctor p) HeckeActionOperad.algebraPart c}

/-- **Colours that are read at the second level**, beside the objects at the first. -/
def ColourRead.ofLevels (read : ∀ n, BaseChange (CommonLabels.forget.{u + 1} (Fin (n + 1)))
      (indexFunctor p) ⥤ ℰ (n + 1))
    (read_comp : ∀ n, read n ⋙ Z (n + 1) =
      BaseChange.toBase _ _ ⋙ CommonLabels.forget _ ⋙ FactorisationOperad.toFinPtd)
    (isUniversalArrow_read : ∀ {n : ℕ} {x y : BaseChange (CommonLabels.forget.{u + 1}
      (Fin (n + 1))) (indexFunctor p)} {γ : x ⟶ y}, IsIso γ.total →
        IsUniversalArrow (Z (n + 1)) ((read n).map γ))
    (relabel_read : ∀ {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)),
      relabelObjects φ ⋙ read n = read m ⋙ (T.pull φ).functor)
    (pull : ∀ n, OperatorMap (homotopyIndex (valueTuples hm (tuplesDeRham X (Labels.{u} n))).proj)
      (Z (n + 1)))
    (sheaf_pull : ∀ n, (homotopyMap (C := qcohMonoidal hm (tuplesDeRham X (Labels.{u} n)))
        (D := valueTuples hm (tuplesDeRham X (Labels.{u} n)))
          (isSymMonFunctor_toPointwise hm _)).functor ⋙ (pull n).functor =
      (ofSymMon (C := qcohMonoidal hm (tuplesDeRham X (Labels.{u} n)))
        (D := qcohMonoidal hm (G.space (n + 1)))
          (isSymMonFunctor_pullback hm (G.tuple (n + 1)))).functor ⋙ (T.sheaf (n + 1)).functor)
    (mapObjects_read : ∀ n, mapObjects (CommonLabels.forget.{u + 1} (Fin (n + 1))) hg ⋙ read n =
      crystalRead X n hm ⋙ (pull n).functor)
    (both : ∀ n, BaseChange (CategoryTheory.Prod.snd (Fin 2) _ ⋙ BaseSlots.forget.{u} (Fin n)) P ⥤
      ℰ n)
    (both_comp : ∀ n, both n ⋙ Z n =
      BaseChange.toBase _ _ ⋙ (BaseSlots.positions (Fin n)).levels)
    (isUniversalArrow_both : ∀ {n} (x : BaseChange (BaseSlots.forget.{u} (Fin n)) P),
      IsUniversalArrow (Z n) ((both n).map ((nextLevel _ P).app x)))
    (relabel_both : ∀ {m n : ℕ} (φ : Fin m → Fin n), moveBase P (κ := CategoryTheory.Prod.snd
        (Fin 2) _ ⋙ BaseSlots.forget.{u} (Fin n)) ((𝟭 (Fin 2)).prod (BaseSlots.relabel φ)) rfl ⋙
      both n = both m ⋙ (T.pull φ).functor)
    (first : ∀ n, levelBase _ P 0 ⋙ both n = T.read n)
    (second : ∀ n, levelBase _ P 1 ⋙ both (n + 1) = baseColours hc (n + 1) ⋙ read n) :
    ColourRead T hg hm hc where
  read := read
  read_comp := read_comp
  isUniversalArrow_read := isUniversalArrow_read
  relabel_read := relabel_read
  pull := pull
  sheaf_pull := sheaf_pull
  mapObjects_read := mapObjects_read
  select n := selectLevel (first (n + 1)) (second n)
  isUniversalArrow_select x := isUniversalArrow_selectLevel _ _ (isUniversalArrow_both x)
  map_select {n} x := map_selectLevel (first (n + 1)) (second n) (both_comp (n + 1))
    (s := (BaseSlots.positions (Fin (n + 1))).forgetOthers) (fun y => heq_of_eq
      ((congrArg ((BaseSlots.positions (Fin (n + 1))).forgetOthers.app y ≫ ·)
        (CategoryTheory.Functor.map_id _ y)).trans (Category.comp_id _))) x _ _
  select_relabel {m n} φ x := selectLevel_moveBase (F := BaseSlots.relabel φ) (first (n + 1))
    (second n) (first (m + 1)) (second m) (relabel_both φ) x _ _

end SatakeTheory.MainEquivalence
