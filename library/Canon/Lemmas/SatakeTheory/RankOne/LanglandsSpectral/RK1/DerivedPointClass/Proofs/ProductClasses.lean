import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ClassProperties
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ProductClosedPoint
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.PointUnit
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.SheafClass

/-!
# Line bundles of classes on a product with a derived point

Let `W` lie over a derived point `O` and map to `Y` so that the closed point of `W` is equivalent
to `Y`, as for `W = O × Y`.  A class of degree two on `Y` over the point is the class of a line
bundle on `W` trivial on the closed point, unique up to isomorphism.  This is natural, additive
and takes only zero to the trivial bundle.

See more: Ben-Zvi, Francis and Nadler, Proposition 3.10.

## Main definitions and results

* `LanglandsSpectral.RankOne.DerivedPoint.IsBundleOfClass`;
* `exists_isBundleOfClass`, `IsBundleOfClass.unique`, `IsBundleOfClass.pullback`,
  `IsBundleOfClass.mul`, `IsBundleOfClass.eq_one_iff`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations CommDGAlgCat DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack
open LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

/-- The inverse component of an identification of a functor with a composite. -/
abbrev invApp {P A B : Type*} [Category* P] [Category* A] [Category* B] {H : P ⥤ B} {F : P ⥤ A}
    {G : A ⥤ B} (c : H ≅ F ⋙ G) (M : P) : G.obj (F.obj M) ⟶ H.obj M :=
  c.inv.app M

/-- The pullback of an identification along a composite. -/
def compMap {P B₀ A : Type*} [Category* P] [Category* B₀] [Category* A] {FA : P ⥤ A}
    {F₀ : P ⥤ B₀} {T : B₀ ⥤ A} (c : FA ≅ F₀ ⋙ T) {Λ : P} {deg : B₀} (d : F₀.obj Λ ≅ deg) :
    FA.obj Λ ⟶ T.obj deg :=
  c.hom.app Λ ≫ T.map d.hom

instance {P B₀ A : Type*} [Category* P] [Category* B₀] [Category* A] {FA : P ⥤ A}
    {F₀ : P ⥤ B₀} {T : B₀ ⥤ A} (c : FA ≅ F₀ ⋙ T) {Λ : P} {deg : B₀} (d : F₀.obj Λ ≅ deg) :
    IsIso (compMap c d) := by
  unfold compMap
  infer_instance

/-- The identity behind the naturality of identified classes. -/
theorem comp_compMap_natural {P B₀ A B : Type*} [Category* P] [Category* B₀] [Category* A]
    [Category* B] [MonoidalCategory A] [MonoidalCategory B] {FA : P ⥤ A} {FB : P ⥤ B}
    {F₀ : P ⥤ B₀} {T : B₀ ⥤ A} {T' : B₀ ⥤ B} {G : A ⥤ B} [G.LaxMonoidal]
    (cM : FB ≅ FA ⋙ G) (cA : FA ≅ F₀ ⋙ T) (cB : FB ≅ F₀ ⋙ T') (cT : T' ≅ T ⋙ G)
    (hM : ∀ M, ∃ h, cM.hom.app M = eqToHom h) (hA : ∀ M, ∃ h, cA.hom.app M = eqToHom h)
    (hB : ∀ M, ∃ h, cB.hom.app M = eqToHom h) (hT : ∀ M, ∃ h, cT.hom.app M = eqToHom h)
    {Λ : P} {deg : B₀} (d : F₀.obj Λ ≅ deg) (a : 𝟙_ A ⟶ FA.obj Λ) {b : 𝟙_ B ⟶ FB.obj Λ}
    (hb : b = ε G ≫ G.map a ≫ cM.inv.app Λ) :
    b ≫ compMap cB d = ε G ≫ G.map (a ≫ compMap cA d) ≫ invApp cT deg := by
  obtain ⟨h₁', h₁⟩ := hM Λ
  obtain ⟨_, h₂⟩ := hA Λ
  obtain ⟨_, h₃⟩ := hB Λ
  obtain ⟨h₄', h₄⟩ := hT (F₀.obj Λ)
  have e₁ : cM.inv.app Λ = eqToHom h₁'.symm := by
    rw [← cancel_epi (cM.hom.app Λ), Iso.hom_inv_id_app, h₁, eqToHom_trans, eqToHom_refl]
  have e₄ : cT.inv.app (F₀.obj Λ) = eqToHom h₄'.symm := by
    rw [← cancel_epi (cT.hom.app _), Iso.hom_inv_id_app, h₄, eqToHom_trans, eqToHom_refl]
  have hd := cT.inv.naturality d.hom
  simp only [Functor.comp_map] at hd
  simp only [hb, compMap, invApp, Functor.map_comp, Category.assoc]
  rw [hd, e₁, h₃, h₂, e₄]
  simp [eqToHom_map]

section DegreeClass

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours RK1.preadditive_hoSheaves

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {X X' B : Prestack k}
  {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})} {deg : ColoursQCoh hm B}
  (d : colourFromPoint hm B L ≅ deg)

/-- The pullback of an identification of a pullback from the point. -/
def degreeMap (t : X ⟶ B) : colourFromPoint hm X L ⟶ (pullbackColourMap hm t).obj deg :=
  compMap (pullbackColourMapOfEq hm (toPoint_ext (t ≫ toPoint B) (toPoint X))) d

instance (t : X ⟶ B) : IsIso (degreeMap hm d t) := by
  unfold degreeMap
  infer_instance

/-- Identified classes are natural. -/
theorem colourClass_pullback_degreeMap (m : X' ⟶ X) (t : X ⟶ B) (t' : X' ⟶ B) (h : m ≫ t = t')
    (a : unitSheaf X ⟶ (hoPullback (toPoint X)).obj L) :
    colourClass hm (RK1.pointClassPullback m a) ≫ degreeMap hm d t' =
      ε (pullbackColourMap hm m) ≫
        (pullbackColourMap hm m).map (colourClass hm a ≫ degreeMap hm d t) ≫
          invApp (pullbackColourMapOfEq hm h) deg :=
  comp_compMap_natural (pullbackColourMapOfEq hm (toPoint_ext (m ≫ toPoint X) (toPoint X')))
    (pullbackColourMapOfEq hm (toPoint_ext (t ≫ toPoint B) (toPoint X)))
    (pullbackColourMapOfEq hm (toPoint_ext (t' ≫ toPoint B) (toPoint X')))
    (pullbackColourMapOfEq hm h) (exists_pullbackColourMapOfEq_app hm _)
    (exists_pullbackColourMapOfEq_app hm _) (exists_pullbackColourMapOfEq_app hm _)
    (exists_pullbackColourMapOfEq_app hm _) d (colourClass hm a) (colourClass_pullback hm m a)

/-- Identified classes are additive. -/
theorem colourClass_add_degreeMap (t : X ⟶ B)
    (a b : unitSheaf X ⟶ (hoPullback (toPoint X)).obj L) :
    colourClass hm (a + b) ≫ degreeMap hm d t =
      colourClass hm a ≫ degreeMap hm d t + colourClass hm b ≫ degreeMap hm d t :=
  (congrArg (· ≫ degreeMap hm d t) (colourClass_add hm a b)).trans
    (Preadditive.add_comp _ _ _ _ _ _)

/-- Only zero has zero identified class. -/
theorem eq_zero_of_colourClass_degreeMap (t : X ⟶ B)
    (a : unitSheaf X ⟶ (hoPullback (toPoint X)).obj L)
    (h : colourClass hm a ≫ degreeMap hm d t = 0) : a = 0 := by
  refine (colourClass_bijective hm).1 ((zero_of_comp_mono _ h).trans ?_)
  have h₀ := colourClass_add hm (0 : unitSheaf X ⟶ (hoPullback (toPoint X)).obj L) 0
  exact (show colourClass hm 0 = 0 by simpa using h₀).symm

end DegreeClass

namespace DerivedPoint

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap pushLax RK1.preadditive_hoSheaves

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k} (D : DerivedPoint hm O)
  {W W₂ Y Y₂ : Prestack k} {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
  (d : colourFromPoint hm D.base L ≅ D.baseTriangle.degree)

/-- The class on the closed point of a class on `Y` over the point. -/
def productClass (v : W ⟶ O) (j : W ⟶ Y) (e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L) :
    𝟙_ (ColoursQCoh hm (D.closedPoint v)) ⟶
      (pullbackColourMap hm (D.toBase v)).obj D.baseTriangle.degree :=
  colourClass hm (RK1.pointClassPullback (D.incl v ≫ j) e) ≫ degreeMap hm d (D.toBase v)

/-- The classes on the closed point are additive. -/
theorem productClass_add (v : W ⟶ O) (j : W ⟶ Y)
    (e e' : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L) :
    D.productClass d v j (e + e') = D.productClass d v j e + D.productClass d v j e' :=
  (congrArg (fun a => colourClass hm a ≫ degreeMap hm d (D.toBase v))
    (RK1.pointClassPullback_add (D.incl v ≫ j) e e')).trans
    (colourClass_add_degreeMap hm d (D.toBase v) _ _)

/-- The classes on the closed point of the zero class vanish. -/
theorem productClass_zero (v : W ⟶ O) (j : W ⟶ Y) : D.productClass d v j 0 = 0 := by
  simpa using D.productClass_add d v j 0 0

/-- The classes on the closed point are natural. -/
theorem productClass_pullback {v : W ⟶ O} {v₂ : W₂ ⟶ O} (j : W ⟶ Y) (j₂ : W₂ ⟶ Y₂) (f : W₂ ⟶ W)
    (g : Y₂ ⟶ Y) (hf : f ≫ v = v₂) (hg : f ≫ j = j₂ ≫ g)
    (e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L) :
    D.productClass d v₂ j₂ (RK1.pointClassPullback g e) =
      ε (pullbackColourMap hm (D.map f hf)) ≫
        (pullbackColourMap hm (D.map f hf)).map (D.productClass d v j e) ≫
          invApp (pullbackColourMapOfEq hm (D.map_toBase f hf)) D.baseTriangle.degree := by
  have he : RK1.pointClassPullback (D.incl v₂ ≫ j₂) (RK1.pointClassPullback g e) =
      RK1.pointClassPullback (D.map f hf) (RK1.pointClassPullback (D.incl v ≫ j) e) := by
    rw [RK1.pointClassPullback_comp, RK1.pointClassPullback_comp, Category.assoc, ← hg,
      ← Category.assoc, ← D.map_incl f hf, Category.assoc]
  exact (congrArg (fun a => colourClass hm a ≫ degreeMap hm d (D.toBase v₂)) he).trans
    (colourClass_pullback_degreeMap hm d (D.map f hf) (D.toBase v) (D.toBase v₂)
      (D.map_toBase f hf) (RK1.pointClassPullback (D.incl v ≫ j) e))

/-- `c` is the class of a line bundle on `W` that is trivial on the closed point and has there
the class of `e`. -/
def IsBundleOfClass (v : W ⟶ O) (j : W ⟶ Y) (e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L)
    (c : SheafClasses W) : Prop :=
  ∃ (x : (QCoh W : SSet.{u + 1}) _⦋0⦌)
    (t : (pullbackColourMap hm (D.incl v)).obj ((hoToColours hm W).obj (hoObj x)) ≅ 𝟙_ _),
    c = sheafClass x ∧ IsLineBundle W x ∧ D.cls v t = D.productClass d v j e

variable {v : W ⟶ O} {j : W ⟶ Y}

/-- **Every class is the class of a line bundle.** -/
theorem exists_isBundleOfClass (v : W ⟶ O) (j : W ⟶ Y)
    (e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L) : ∃ c, D.IsBundleOfClass d v j e c := by
  obtain ⟨x, t, hx, ht⟩ := D.exists_isLineBundle_cls_eq (D.productClass d v j e)
  exact ⟨_, x, t, rfl, hx, ht⟩

variable {D d}

/-- **A class determines the bundle.** -/
theorem IsBundleOfClass.unique {e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L}
    {c c' : SheafClasses W} (h : D.IsBundleOfClass d v j e c)
    (h' : D.IsBundleOfClass d v j e c') : c = c' := by
  obtain ⟨x, t, rfl, -, ht⟩ := h
  obtain ⟨x', t', rfl, -, ht'⟩ := h'
  obtain ⟨y, s, -, hs⟩ := D.exists_isLineBundle_cls_eq (-D.cls v t')
  obtain ⟨i⟩ := D.nonempty_iso_unit_of_cls_eq_zero (UnitTriangle.tensorTrivialisation s t')
    (by rw [D.cls_tensor, hs, neg_add_cancel])
  obtain ⟨a⟩ := D.nonempty_iso_of_cls_eq i t t' (ht.trans ht'.symm)
  have : (hoToColours hm W).IsEquivalence := isEquivalence_underlyingToColours _
  exact sheafClass_eq_iff.2 ⟨(hoToColours hm W).preimageIso a⟩

/-- A sheaf trivialised on the closed point is a line bundle. -/
theorem isLineBundle_of_trivialisation {x : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    (t : (pullbackColourMap hm (D.incl v)).obj ((hoToColours hm W).obj (hoObj x)) ≅ 𝟙_ _) :
    IsLineBundle W x := by
  obtain ⟨x', t', -, ht'⟩ := D.exists_isLineBundle_cls_eq (-D.cls v t)
  obtain ⟨i⟩ := D.nonempty_iso_unit_of_cls_eq_zero (UnitTriangle.tensorTrivialisation t t')
    (by rw [D.cls_tensor, ht', add_neg_cancel])
  exact (isLineBundle_iff (isSymmetricMonoidal_qcohProj hm W)).2
    ⟨D.isConnectiveSheaf_of_trivialisation t, x', D.isConnectiveSheaf_of_trivialisation t', ⟨i⟩⟩

/-- **Bundles of classes pull back.** -/
theorem IsBundleOfClass.pullback {e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L}
    {c : SheafClasses W} (h : D.IsBundleOfClass d v j e c) {v₂ : W₂ ⟶ O} (j₂ : W₂ ⟶ Y₂)
    (f : W₂ ⟶ W) (g : Y₂ ⟶ Y) (hf : f ≫ v = v₂) (hg : f ≫ j = j₂ ≫ g) :
    D.IsBundleOfClass d v₂ j₂ (RK1.pointClassPullback g e) (pullbackClass f c) := by
  obtain ⟨x, t, rfl, -, ht⟩ := h
  let t₂ : (pullbackColourMap hm (D.incl v₂)).obj
      ((hoToColours hm W₂).obj (hoObj ((underlyingPullback f).app (op ⦋0⦌) x))) ≅ 𝟙_ _ :=
    (D.mapSquare f hf).app ((hoToColours hm W).obj (hoObj x)) ≪≫
      (pullbackColourMap hm (D.map f hf)).mapIso t ≪≫
        (Functor.Monoidal.εIso (pullbackColourMap hm (D.map f hf))).symm
  refine ⟨(underlyingPullback f).app (op ⦋0⦌) x, t₂, pullbackClassFun_sheafClass f x,
    isLineBundle_of_trivialisation t₂, ?_⟩
  rw [D.productClass_pullback d j j₂ f g hf hg e, ← ht]
  exact D.cls_pullback f hf t

/-- **Bundles of classes multiply.** -/
theorem IsBundleOfClass.mul {e e' : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L}
    {c c' : SheafClasses W} (h : D.IsBundleOfClass d v j e c)
    (h' : D.IsBundleOfClass d v j e' c') : D.IsBundleOfClass d v j (e + e') (c * c') := by
  obtain ⟨x, t, rfl, -, ht⟩ := h
  obtain ⟨x', t', rfl, -, ht'⟩ := h'
  obtain ⟨y, hy⟩ := exists_sheafClass_eq (sheafClass x * sheafClass x')
  obtain ⟨i⟩ := sheafClass_eq_mul_iff.1 hy
  let i' : (hoToColours hm W).obj (hoObj y) ≅
      (hoToColours hm W).obj (hoObj x) ⊗ (hoToColours hm W).obj (hoObj x') := i
  let s := (pullbackColourMap hm (D.incl v)).mapIso i' ≪≫ UnitTriangle.tensorTrivialisation t t'
  refine ⟨y, s, hy.symm, isLineBundle_of_trivialisation s, ?_⟩
  have hs : D.cls v s = D.cls v (UnitTriangle.tensorTrivialisation t t') :=
    congrArg (· ≫ (D.degreeIso v).inv) ((D.triangle v).classOf_congr i'.hom _ _ rfl)
  rw [hs, D.cls_tensor, ht, ht', D.productClass_add]

variable (D) in
/-- When the closed point is equivalent to `Y`, endomorphisms of its unit lift. -/
theorem exists_map_comp_η_eq
    (hπ : (pullbackColourMap hm (D.incl v ≫ j)).IsEquivalence)
    (a : 𝟙_ (ColoursQCoh hm (D.closedPoint v)) ⟶ 𝟙_ _) :
    ∃ b : 𝟙_ (ColoursQCoh hm W) ⟶ 𝟙_ _,
      (pullbackColourMap hm (D.incl v)).map b ≫ η (pullbackColourMap hm (D.incl v)) =
        η (pullbackColourMap hm (D.incl v)) ≫ a := by
  let J := pullbackColourMap hm j
  let I := pullbackColourMap hm (D.incl v)
  have : (J ⋙ I).IsEquivalence :=
    Functor.isEquivalence_of_iso (pullbackColourMapComp hm (D.incl v) j).symm
  obtain ⟨b₀, hb⟩ := (J ⋙ I).map_surjective (η (J ⋙ I) ≫ a ≫ ε (J ⋙ I))
  refine ⟨ε J ≫ J.map b₀ ≫ η J, ?_⟩
  simp only [Functor.comp_map] at hb
  simp [hb, I]

omit [Quasicategory (DGAlgebra k)] in
/-- Maps of the unit of the point to shifts of it other than zero vanish. -/
theorem eq_zero_of_class_point (i : L ≅
      letI := RK1.hasShift_hoSheaves (Prestack.point k); (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
    (e : unitSheaf (Prestack.point k) ⟶ (hoPullback (toPoint (Prestack.point k))).obj L) :
    e = 0 := by
  let := RK1.hasShift_hoSheaves (Prestack.point k)
  have h : toPoint (Prestack.point k) = 𝟙 _ := toPoint_ext _ _
  let r : (hoPullback (toPoint (Prestack.point k))).obj L ≅
      (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧ :=
    eqToIso (by rw [h, hoPullback, underlyingPullback_id, CategoryTheory.Functor.map_id]; rfl) ≪≫ i
  exact (cancel_mono r.hom).1
    ((LanglandsSpectral.RK1.eq_zero_of_hom_unit_shift_point k 2 (by norm_num) (e ≫ r.hom)).trans
        zero_comp.symm)

/-- The unit is the bundle of the zero class. -/
theorem isBundleOfClass_zero (d : colourFromPoint hm D.base L ≅ D.baseTriangle.degree)
    (v : W ⟶ O) (j : W ⟶ Y) : D.IsBundleOfClass d v j 0 1 := by
  obtain ⟨c, hc⟩ := D.exists_isBundleOfClass d v j 0
  obtain ⟨x, t, rfl, hx, ht⟩ := hc
  obtain ⟨a⟩ := D.nonempty_iso_unit_of_cls_eq_zero t (ht.trans (D.productClass_zero d v j))
  have h1 : sheafClass x = 1 := CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨a⟩
  exact ⟨x, t, h1.symm, hx, ht⟩

/-- **Only the zero class has the trivial bundle.** -/
theorem IsBundleOfClass.eq_one_iff {e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L}
    {c : SheafClasses W} (h : D.IsBundleOfClass d v j e c)
    (hπ : InfinityCat.IsEquivalence (Hom.points (D.incl v ≫ j))) : c = 1 ↔ e = 0 := by
  refine ⟨fun hc => ?_, fun he => h.unique (he ▸ isBundleOfClass_zero d v j)⟩
  obtain ⟨x, t, rfl, -, ht⟩ := h
  obtain ⟨i⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hc
  let i' : (hoToColours hm W).obj (hoObj x) ≅ 𝟙_ _ := i
  let I := pullbackColourMap hm (D.incl v)
  have h₁ : D.cls v t = 0 := by
    rw [← D.cls_unit (v := v)]
    refine congrArg (· ≫ (D.degreeIso v).inv) ?_
    refine ((D.triangle v).classOf_eq_classOf
      (D.exists_map_comp_η_eq (j := j) (isEquivalence_pullbackColourMap hm _ hπ)) t
      (I.mapIso i' ≪≫ (Functor.Monoidal.εIso I).symm)).trans ?_
    exact (D.triangle v).classOf_congr i'.hom _ _ rfl
  have h₂ : RK1.pointClassPullback (D.incl v ≫ j) e = 0 :=
    eq_zero_of_colourClass_degreeMap hm d (D.toBase v) _ (ht.symm.trans h₁)
  have := hm.1.1
  have := SSet.quasicategory_of_innerFibration (moduleFamilyProj k)
  have : (hoPullback (D.incl v ≫ j)).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlyingPullback_of_isEquivalence _ hπ)
  refine (hoPullback (D.incl v ≫ j)).map_injective ?_
  have h₀ := RK1.pointClassPullback_zero (L := L) (D.incl v ≫ j)
  exact (cancel_mono _).1 ((cancel_epi _).1 (h₂.trans h₀.symm))

end DerivedPoint

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
