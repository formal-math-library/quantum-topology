import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PointThickening
import Canon.Lemmas.MainEquivalence.Deformations.ScalarClasses
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.CoordinatesOfLifts

/-!
# The bundle of a class as a deformation

A class of degree two on `Y` gives a line bundle on the product of `Y` with a derived point and any
prestack `Z`.  This product is a first-order thickening of `Z × Y`, and the class of the line bundle
as a deformation of the trivial one is the multiplication by the given class.

## Main results

* `SatakeTheory.MainEquivalence.isScalarClass_of_isBundleOfClass`
-/

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅ u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne Functor.LaxMonoidal

noncomputable section

namespace SatakeTheory.MainEquivalence

section Identifications

variable {P B₀ A B C : Type*} [Category* P] [Category* B₀] [Category* A] [Category* B] [Category* C]

/-- The inverse of the pullback of an identification. -/
theorem isIso_and_compMap_comp_eq {F₀ : P ⥤ B₀} {FA : P ⥤ A} {T : B₀ ⥤ A} (c : FA ≅ F₀ ⋙ T) {Λ : P}
    {b : B₀} (d : F₀.obj Λ ≅ b) {m : A} (f : FA.obj Λ ≅ m) :
    IsIso (T.map d.inv ≫ c.inv.app Λ ≫ f.hom) ∧
      compMap c d ≫ T.map d.inv ≫ c.inv.app Λ ≫ f.hom = f.hom :=
  ⟨inferInstance, by simp [compMap, ← Functor.map_comp_assoc]⟩

/-- Pullbacks of identifications compose. -/
theorem compMap_asIso_trans {FA : P ⥤ A} {FB : P ⥤ B} {F₀ : P ⥤ B₀} {T : B₀ ⥤ A} {T' : B₀ ⥤ B}
    {G : A ⥤ B} (c₁ : FB ≅ FA ⋙ G) (c₂ : FA ≅ F₀ ⋙ T) (c₃ : FB ≅ F₀ ⋙ T') (c₄ : T' ≅ T ⋙ G)
    (h₁ : ∀ M, ∃ h, c₁.hom.app M = eqToHom h) (h₂ : ∀ M, ∃ h, c₂.hom.app M = eqToHom h)
    (h₃ : ∀ M, ∃ h, c₃.hom.app M = eqToHom h) (h₄ : ∀ M, ∃ h, c₄.hom.app M = eqToHom h)
    {Λ : P} {b : B₀} (d : F₀.obj Λ ≅ b) {m : A} (l : T.obj b ≅ m) :
    compMap c₁ (asIso (compMap c₂ d) ≪≫ l) = compMap c₃ d ≫ compMap c₄ l := by
  obtain ⟨_, h₁⟩ := h₁ Λ
  obtain ⟨_, h₂⟩ := h₂ Λ
  obtain ⟨_, h₃⟩ := h₃ Λ
  obtain ⟨_, h₄⟩ := h₄ (F₀.obj Λ)
  simp only [compMap, Functor.map_comp, Category.assoc, c₄.hom.naturality_assoc, h₁, h₂, h₃, h₄,
    Iso.trans_hom, asIso_hom]
  simp [eqToHom_map]

/-- Two identifications of the image of a map from the unit. -/
theorem unitMap_comp_map_hom [MonoidalCategory C] [MonoidalCategory B] {FC : P ⥤ C} {S : C ⥤ B}
    [S.LaxMonoidal] {FA : P ⥤ A} {G : A ⥤ B} {FB : P ⥤ B} (c₁ : FB ≅ FC ⋙ S)
    (c₂ : FC ⋙ S ≅ FA ⋙ G) (c₃ : FB ≅ FA ⋙ G) (h₁ : ∀ M, ∃ h, c₁.hom.app M = eqToHom h)
    (h₂ : ∀ M, ∃ h, c₂.hom.app M = eqToHom h) (h₃ : ∀ M, ∃ h, c₃.hom.app M = eqToHom h) {Λ : P}
    {a : 𝟙_ C ⟶ FC.obj Λ} {b : 𝟙_ B ⟶ FB.obj Λ} (hb : b = ε S ≫ S.map a ≫ c₁.inv.app Λ) {m : A}
    (d : FA.obj Λ ≅ m) :
    (ε S ≫ S.map a ≫ c₂.hom.app Λ) ≫ G.map d.hom = b ≫ compMap c₃ d := by
  obtain ⟨h₁', h₁⟩ := h₁ Λ
  obtain ⟨_, h₂⟩ := h₂ Λ
  obtain ⟨_, h₃⟩ := h₃ Λ
  have e₁ : c₁.inv.app Λ = eqToHom h₁'.symm := by
    rw [← cancel_epi (c₁.hom.app Λ), Iso.hom_inv_id_app, h₁, eqToHom_trans, eqToHom_refl]
  simp [compMap, hb, h₂, h₃, e₁]

/-- Another way to write a map that is known up to an isomorphism. -/
theorem comp_comp_eq_of_comp_inv_eq {X₁ X₂ X₃ X₄ X₅ : A} {z : X₁ ⟶ X₅} {l₁ : X₃ ≅ X₅} {a : X₁ ⟶ X₂}
    {b : X₂ ⟶ X₃} {b' : X₂ ⟶ X₄} {y : X₃ ⟶ X₄} {l : X₄ ⟶ X₅} (h : z ≫ l₁.inv = a ≫ b)
    (hb : b' = b ≫ y) (hy : y ≫ l = l₁.hom) : (a ≫ b') ≫ l = z := by
  simpa [hb, hy] using ((Iso.comp_inv_eq l₁).1 h).symm

end Identifications

section Triangles

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {B : Type u₂} [Category.{v₂} B] [MonoidalCategory B]
  {C : Type u₃} [Category.{v₃} C] [MonoidalCategory C]
  {X : Type u₄} [Category.{v₄} X] [MonoidalCategory X] [Preadditive X] [HasShift X ℤ]
  [Limits.HasZeroObject X] [∀ n : ℤ, (shiftFunctor X n).Additive] [Pretriangulated X]
  {W : Type u₅} [Category.{v₅} W] [MonoidalCategory W] [Preadditive W] [HasShift W ℤ]
  [Limits.HasZeroObject W] [∀ n : ℤ, (shiftFunctor W n).Additive] [Pretriangulated W]
  {I₀ : X ⥤ A} [I₀.Monoidal] {S₀ : A ⥤ X} {adj₀ : I₀ ⊣ S₀}
  {I₁ : W ⥤ C} [I₁.Monoidal] {S₁ : C ⥤ W} {adj₁ : I₁ ⊣ S₁}
  {I₂ : W ⥤ B} [I₂.Monoidal] {S₂ : B ⥤ W} {adj₂ : I₂ ⊣ S₂}

/-- The classes of one object for two triangles that are base changes of a third one. -/
theorem exists_classOf_eq_of_isBaseChange {T₀ : UnitTriangle adj₀} {T₁ : UnitTriangle adj₁}
    {T₂ : UnitTriangle adj₂} {F : X ⥤ W} {G₁ : A ⥤ C} [G₁.Monoidal] {G₂ : C ⥤ B} [G₂.Monoidal]
    {G₃ : A ⥤ B} [G₃.Monoidal] {c₁ : F ⋙ I₁ ≅ I₀ ⋙ G₁} {c₃ : F ⋙ I₂ ≅ I₀ ⋙ G₃}
    {l₁ : G₁.obj T₀.degree ⟶ T₁.degree} [IsIso l₁] {l₃ : G₃.obj T₀.degree ≅ T₂.degree}
    (h₁ : T₀.IsBaseChange T₁ c₁ l₁) (h₃ : T₀.IsBaseChange T₂ c₃ l₃.hom)
    [IsIso (adj₀.exchangeMap adj₁ c₁.hom (𝟙_ A))] (c₂ : I₂ ≅ I₁ ⋙ G₂) (b : G₃ ≅ G₁ ⋙ G₂)
    [NatTrans.IsMonoidal b.hom] (hc₁ : ∀ M, ∃ h, c₁.hom.app M = eqToHom h)
    (hc₂ : ∀ M, ∃ h, c₂.hom.app M = eqToHom h) (hc₃ : ∀ M, ∃ h, c₃.hom.app M = eqToHom h)
    (hb : ∀ M, ∃ h, b.hom.app M = eqToHom h) {M : W} {t : I₁.obj M ≅ 𝟙_ C}
    {x : 𝟙_ C ⟶ G₁.obj T₀.degree} (hx : x ≫ l₁ = T₁.classOf t) :
    ∃ t' : I₂.obj M ≅ 𝟙_ B,
      T₂.classOf t' = (ε G₂ ≫ G₂.map x ≫ invApp b T₀.degree) ≫ l₃.hom := by
  have h := (UnitTriangle.IsBaseChange.of_comp_eqToHom (F₂ := 𝟭 W) (c₂ := c₂) (l₁ := asIso l₁) h₁
    h₃ F.rightUnitor.symm b hc₁ hc₂ hc₃ (fun _ => ⟨rfl, rfl⟩) hb).classOf_comp_inv _ t
  refine ⟨_, ((Iso.comp_inv_eq l₃).1 h).trans ?_⟩
  simp [← hx]

end Triangles

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O X Y Z W : Prestack k} {D : DerivedPoint hm O}
  {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}

/-- Identified degrees pull back. -/
theorem degreeMap_asIso_trans {q : Z ⟶ Y} {f : Y ⟶ X} {g : Z ⟶ X} (h : q ≫ f = g)
    {m : ColoursQCoh hm X} {m' : ColoursQCoh hm Y} (d : colourFromPoint hm X L ≅ m)
    (l : (pullbackColourMap hm f).obj m ≅ m') :
    degreeMap hm (asIso (degreeMap hm d f) ≪≫ l) q =
      degreeMap hm d g ≫ compMap (pullbackColourMapOfEq hm h) l :=
  compMap_asIso_trans (pullbackColourMapOfEq hm (toPoint_ext (q ≫ toPoint Y) (toPoint Z)))
    (pullbackColourMapOfEq hm (toPoint_ext (f ≫ toPoint X) (toPoint Y)))
    (pullbackColourMapOfEq hm (toPoint_ext (g ≫ toPoint X) (toPoint Z)))
    (pullbackColourMapOfEq hm h) (exists_pullbackColourMapOfEq_app hm _)
    (exists_pullbackColourMapOfEq_app hm _) (exists_pullbackColourMapOfEq_app hm _)
    (exists_pullbackColourMapOfEq_app hm _) d l

/-- A class on the second factor, on a product. -/
theorem constantClass_colourClass_comp {m : ColoursQCoh hm Z} (d : colourFromPoint hm Z L ≅ m)
    (e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L) :
    constantClass Z (colourClass hm e) ≫ (pullbackColourMap hm (prod.fst Z Y)).map d.hom =
      colourClass hm (RK1.pointClassPullback (prod.snd Z Y) e) ≫ degreeMap hm d (prod.fst Z Y) :=
  unitMap_comp_map_hom
    (pullbackColourMapOfEq hm (toPoint_ext (prod.snd Z Y ≫ toPoint Y) (toPoint _)))
    (pullbackSquare hm (toPoint_ext (prod.fst Z Y ≫ toPoint Z) (prod.snd Z Y ≫ toPoint Y)))
    (pullbackColourMapOfEq hm (toPoint_ext (prod.fst Z Y ≫ toPoint Z) (toPoint _)))
    (exists_pullbackColourMapOfEq_app hm _) (pullbackSquare_hom_app hm _)
    (exists_pullbackColourMapOfEq_app hm _) (colourClass_pullback hm (prod.snd Z Y) e) d

/-- **Objects trivialised along another inclusion.**  Let the triangle of `i : W ⟶ X × Y` be a base
change of the triangle of a thickening of `X`.  Then an object whose class along `i` comes from
`Y` has a scalar class. -/
theorem SplitThickening.isScalarClass_scalar (E : SplitThickening hm X) {i : W ⟶ prod X Y}
    {S : ColoursQCoh hm W ⥤ ColoursQCoh hm (prod X Y)} {adj : pullbackColourMap hm i ⊣ S}
    {T : UnitTriangle adj} {q : W ⟶ E.closed}
    {c : pullbackColourMap hm (prod.fst X Y) ⋙ pullbackColourMap hm i ≅
      pullbackColourMap hm E.incl ⋙ pullbackColourMap hm q}
    {l : (pullbackColourMap hm q).obj E.triangle.degree ⟶ T.degree} (hl : IsIso l)
    (h : E.triangle.IsBaseChange T c l) (hc : ∀ M, ∃ h, c.hom.app M = eqToHom h)
    (hE : IsIso (E.adj.exchangeMap adj c.hom (𝟙_ _))) {u : prod E.closed Y ⟶ W}
    (hu : u ≫ q = prod.fst E.closed Y) (hu' : u ≫ i = E.inclProd Y) {j : W ⟶ Y}
    (hj : u ≫ j = prod.snd E.closed Y) {M : ColoursQCoh hm (prod X Y)}
    {t : (pullbackColourMap hm i).obj M ≅ 𝟙_ _}
    {κ : colourFromPoint hm E.closed L ≅ E.triangle.degree}
    {e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L}
    (he : (colourClass hm (RK1.pointClassPullback j e) ≫ degreeMap hm κ q) ≫ l = T.classOf t) :
    IsScalarClass (E.triangleProd Y) (E.constants Y) M (E.scalar κ.hom (colourClass hm e)) := by
  obtain ⟨t', ht'⟩ := exists_classOf_eq_of_isBaseChange h (E.isBaseChange_triangleProd Y)
    (pullbackColourMapOfEq hm hu') (pullbackColourMapOfEq hm hu) hc
    (exists_pullbackColourMapOfEq_app hm hu') (pullbackSquare_hom_app hm _)
    (exists_pullbackColourMapOfEq_app hm hu) he
  have h₁ := colourClass_pullback_degreeMap hm κ u q (prod.fst E.closed Y) hu
    (RK1.pointClassPullback j e)
  rw [RK1.pointClassPullback_comp, hj] at h₁
  have h₂ : (E.triangleProd Y).classOf t' = E.scalar κ.hom (colourClass hm e) :=
    ht'.trans ((congrArg (· ≫ (E.degreeIso Y).hom)
      (h₁.symm.trans (constantClass_colourClass_comp κ e).symm)).trans (Category.assoc _ _ _))
  exact h₂ ▸ isScalarClass_classOf t'

/-- **The bundle of a class has a scalar class.** -/
theorem isScalarClass_of_isBundleOfClass {d : colourFromPoint hm D.base L ≅ D.baseTriangle.degree}
    {e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L} {c : SheafClasses (prod (prod O Z) Y)}
    (h : D.IsBundleOfClass d (prod.fst (prod O Z) Y ≫ prod.fst O Z) (prod.snd (prod O Z) Y) e c)
    {M : ColoursQCoh hm (prod (prod O Z) Y)} (hM : toSkeleton M = c) :
    IsScalarClass ((pointThickening D Z).triangleProd Y) ((pointThickening D Z).constants Y) M
      ((pointThickening D Z).scalar (pointDegree d Z).hom (colourClass hm e)) := by
  obtain ⟨x, t, hc, -, ht⟩ := h
  obtain ⟨i⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (hc.symm.trans hM.symm)
  let f := prod.fst (prod O Z) Y
  have hP := _root_.MainEquivalence.isPullback_of_points
    (D.isPullback_map (v := prod.fst O Z) f rfl)
  let u := hP.lift (prod.fst (D.closedPoint (prod.fst O Z)) Y) ((pointThickening D Z).inclProd Y)
    (prod.map_fst _ _).symm
  have hu : u ≫ D.incl (f ≫ prod.fst O Z) = (pointThickening D Z).inclProd Y := hP.lift_snd _ _ _
  obtain ⟨hl, hl'⟩ := isIso_and_compMap_comp_eq
    (pullbackColourMapOfEq hm (D.map_toBase (v := prod.fst O Z) f rfl))
    (D.degreeIso (prod.fst O Z)) (D.degreeIso (f ≫ prod.fst O Z))
  exact ((pointThickening D Z).isScalarClass_scalar hl
    (D.isBaseChange_map (v := prod.fst O Z) f rfl) (D.mapSquare_spec (v := prod.fst O Z) f rfl).2.1
    ((D.mapSquare_spec (v := prod.fst O Z) f rfl).2.2 (𝟙_ _)) (hP.lift_fst _ _ _) hu
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ prod.snd (prod O Z) Y) hu).trans
      ((prod.map_snd _ _).trans (Category.comp_id _))))
    (comp_comp_eq_of_comp_inv_eq ht (degreeMap_asIso_trans
      (D.map_toBase (v := prod.fst O Z) f rfl) d (D.degreeIso (prod.fst O Z))) hl')).of_iso i

end SatakeTheory.MainEquivalence

end
