import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.SheafReading
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ColourPairs

/-!
# Restriction and exterior products of the colours of sheaves

Let objects over colours with labels be read as tuples of sheaves.  Then the colour of a sheaf maps
to that of its pullback along a map of labels, by the map whose reading is the identity.  A pair of
colours of sheaves maps over the convolution to the colour of their exterior product, by the map
whose reading is the tensor product of the two sheaves.

See more: Beilinson–Drinfeld, *Chiral algebras*, Section 3.4.

## Main definitions

* `SatakeTheory.CoarseFunctor.SheafReading.restrictHom`: the map along a map of labels.
* `SatakeTheory.CoarseFunctor.SheafReading.fuseHom`: the map over the convolution.
-/

universe v u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement InfinityCat InfinityCat.Operators
  LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory
open CategoryTheory.Functor (BaseChange)
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsStatement.HeckeActionOperad (leftLabel rightLabel)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open NewLabels

/-- A map of labels as a map of Hecke colours. -/
def CommonLabels.ofMap {Q Q' : NewLabels.{u + 1} 0} (s : Q ⟶ Q') :
    (CommonLabels.relabel (Hom.label s)).obj (CommonLabels.whole Q.card) ⟶
      CommonLabels.whole Q'.card :=
  ⟨colour.map s, fun (_ _ : Fin 1) _ _ => rfl⟩

/-- Two colours with labels in the union. -/
def CommonLabels.pair (Z : NewLabels.{u + 1} 0 × NewLabels.{u + 1} 0) :
    CommonLabels.{u + 1} (Fin ((union.obj Z).card + 1)) where
  colours := (besideColour ⋙ LabelledOperator.colours).obj Z
  cluster (a : Fin 2) _ _ :=
    match a with
    | 0 => trivial
    | 1 => trivial
  mark (a : Fin 2) :=
    match a with
    | 0 => leftLabel Z.1.card Z.2.card
    | 1 => rightLabel Z.1.card Z.2.card

/-- The first colour. -/
def CommonLabels.first (Z : NewLabels.{u + 1} 0 × NewLabels.{u + 1} 0) : pair Z ⟶
    (relabel (leftLabel Z.1.card Z.2.card)).obj (whole Z.1.card) :=
  ⟨keepLabels.app Z, fun (a : Fin 2) (b : Fin 1) h i => by
    match a with
    | 0 => rfl
    | 1 => exact nomatch h⟩

/-- The second colour. -/
def CommonLabels.second (Z : NewLabels.{u + 1} 0 × NewLabels.{u + 1} 0) : pair Z ⟶
    (relabel (rightLabel Z.1.card Z.2.card)).obj (whole Z.2.card) :=
  ⟨keepFurther.app Z, fun (a : Fin 2) (b : Fin 1) h i => by
    match a with
    | 0 => exact nomatch h
    | 1 => rfl⟩

/-- The convolution. -/
def CommonLabels.convolve (Z : NewLabels.{u + 1} 0 × NewLabels.{u + 1} 0) :
    pair Z ⟶ whole (union.obj Z).card :=
  ⟨NewLabels.convolve.app Z, fun (a : Fin 2) (b : Fin 1) h i => by
    match a with
    | 0 => rfl
    | 1 => rfl⟩

namespace SheafReading

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} (R : SheafReading hm X W P O)

/-- The pullback of sheaves along a map of labels. -/
abbrev sheafRelabel {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) :
    ColoursQCoh hm (spreadPrestack X W (Labels.{u} m)) ⥤
      ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)) :=
  pullbackColourMap hm (spreadDiagonal X W fun i => ⟨φ i.down⟩)

/-- The reading of the colour of a sheaf at other labels is its pullback. -/
theorem read_relabel_point {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1))
    (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} m))) :
    (R.read n).obj ((relabelObjects φ).obj ((R.point m).obj A)) =
      (R.sheaf n).functor.obj ((sheafRelabel φ).obj A).1 :=
  (Functor.congr_obj (R.relabel_read φ) _).trans
    ((congrArg (R.pull φ).functor.obj (R.read_point A)).trans
      (Functor.congr_obj (R.sheaf_pull φ) A.1))

/-- Identifications over one position. -/
private theorem isHomLift_eqToHom {n : ℕ} {S T : FactorisationOperad.{u + 1}} {f : S ⟶ T}
    {a b : 𝒞 n} (h : a = b) {e : (O n).obj b = FactorisationOperad.toFinPtd.obj T}
    (hf : ∃ h, FactorisationOperad.toFinPtd.map f = eqToHom h) :
    (O n).IsHomLift (FactorisationOperad.toFinPtd.map f) (eqToHom h) := by
  obtain ⟨h', hf⟩ := hf
  rw [hf]
  subst h
  exact IsHomLift.id_lift_eqToHom_codomain h' e

/-- There is one map to the colour of the pullback whose reading is the identity. -/
theorem existsUnique_restrict {Q Q' : NewLabels.{u + 1} 0} (s : Q ⟶ Q')
    (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Q.card))) :
    ∃! φ : (relabelObjects (Hom.label s)).obj ((R.point Q.card).obj A) ⟶
        (R.point Q'.card).obj ((sheafRelabel (Hom.label s)).obj A),
      φ.base = CommonLabels.ofMap s ∧ (R.read Q'.card).map φ =
        eqToHom ((R.read_relabel_point _ A).trans (R.read_point _).symm) :=
  R.existsUnique_hom _ (isHomLift_eqToHom _ (e := Functor.congr_obj (R.read_comp _) _)
    ⟨rfl, funext fun (a : Fin 1) => by
      rw [Subsingleton.elim a 0]
      rfl⟩)

/-- The map of the colour of a sheaf to that of its pullback along a map of labels. -/
def restrictHom {Q Q' : NewLabels.{u + 1} 0} (s : Q ⟶ Q')
    (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Q.card))) :
    (relabelObjects (Hom.label s)).obj ((R.point Q.card).obj A) ⟶
      (R.point Q'.card).obj ((sheafRelabel (Hom.label s)).obj A) :=
  (R.existsUnique_restrict s A).choose

variable {Z : NewLabels.{u + 1} 0 × NewLabels.{u + 1} 0} {T : 𝒳}
  {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Z.1.card))}
  {B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Z.2.card))}

/-- An object over two colours. -/
abbrev pairObject (h : P.obj T = (besideColour ⋙ LabelledOperator.colours).obj Z) :
    BaseChange (CommonLabels.forget (Fin ((union.obj Z).card + 1))) P :=
  ⟨CommonLabels.pair Z, T, h⟩

variable (h : P.obj T = (besideColour ⋙ LabelledOperator.colours).obj Z)

/-- The first sheaf of a pair of colours. -/
def readFirst {a : T ⟶ (R.colour Z.1.card).obj A} (ha : P.IsHomLift (keepLabels.app Z) a) :
    (R.read (union.obj Z).card).obj (pairObject h) ⟶ (R.sheaf (union.obj Z).card).functor.obj
      ((sheafRelabel (leftLabel Z.1.card Z.2.card)).obj A).1 :=
  (R.read _).map (⟨CommonLabels.first Z, a, ha⟩ : BaseChange.Hom (pairObject h)
    ((relabelObjects (leftLabel Z.1.card Z.2.card)).obj ((R.point Z.1.card).obj A))) ≫
      eqToHom (R.read_relabel_point _ A)

/-- The second sheaf of a pair of colours. -/
def readSecond {b : T ⟶ (R.colour Z.2.card).obj B} (hb : P.IsHomLift (keepFurther.app Z) b) :
    (R.read (union.obj Z).card).obj (pairObject h) ⟶ (R.sheaf (union.obj Z).card).functor.obj
      ((sheafRelabel (rightLabel Z.1.card Z.2.card)).obj B).1 :=
  (R.read _).map (⟨CommonLabels.second Z, b, hb⟩ : BaseChange.Hom (pairObject h)
    ((relabelObjects (rightLabel Z.1.card Z.2.card)).obj ((R.point Z.2.card).obj B))) ≫
      eqToHom (R.read_relabel_point _ B)

/-- The positions of the reading of an operation. -/
theorem selection_read {n : ℕ} {x y : BaseChange (CommonLabels.forget (Fin (n + 1))) P} (f : x ⟶ y)
    {c : Colour (O n)} (e : (R.read n).obj y = c.1)
    (hy : FactorisationOperad.toFinPtd.obj y.base.colours = FinPtd.of 1) :
    selection (x := c) ((R.read n).map f ≫ eqToHom e) =
      eqToHom (Functor.congr_obj (R.read_comp n) x) ≫
        FactorisationOperad.toFinPtd.map f.base.1 ≫ eqToHom hy := by
  have h := Functor.congr_hom (R.read_comp n) f
  rw [Functor.comp_map] at h
  rw [selection, Functor.map_comp, h, eqToHom_map]
  simp
  rfl

/-- The two sheaves are read at different positions. -/
theorem disjoint_read {a : T ⟶ (R.colour Z.1.card).obj A} (ha : P.IsHomLift (keepLabels.app Z) a)
    {b : T ⟶ (R.colour Z.2.card).obj B} (hb : P.IsHomLift (keepFurther.app Z) b) :
    Disjoint (selection (x := (R.sheaf _).colour ((sheafRelabel _).obj B)) (R.readSecond h hb))
      (selection (x := (R.sheaf _).colour ((sheafRelabel _).obj A)) (R.readFirst h ha)) := by
  refine (congrArg₂ Disjoint (R.selection_read _ _ rfl) (R.selection_read _ _ rfl)).mpr ?_
  refine Disjoint.comp (fun (i : Fin 2) => ?_) _
  match i with
  | 0 => exact .inl rfl
  | 1 => exact .inr rfl

/-- The exterior product of the two sheaves of a pair of colours. -/
def readFuse {a : T ⟶ (R.colour Z.1.card).obj A} (ha : P.IsHomLift (keepLabels.app Z) a)
    {b : T ⟶ (R.colour Z.2.card).obj B} (hb : P.IsHomLift (keepFurther.app Z) b) :
    (R.read (union.obj Z).card).obj (pairObject h) ⟶ (R.sheaf (union.obj Z).card).functor.obj
      ((sheafRelabel (rightLabel Z.1.card Z.2.card)).obj B ⊗
        (sheafRelabel (leftLabel Z.1.card Z.2.card)).obj A).1 :=
  combine (R.isOperatorCategory _) _ _ (R.disjoint_read h ha hb) ≫
    (tensorComparison (isOperatorCategory_homotopyIndex _) (R.isOperatorCategory _)
      (R.sheaf _) ((sheafRelabel _).obj B) ((sheafRelabel _).obj A)).hom.1

/-- Operations lie over their selection. -/
private theorem isHomLift_of_selection {n : ℕ} {S : FinPtd.{u + 1}} {φ : S ⟶ FinPtd.of 1}
    {a d : 𝒞 n} {c : Colour (O n)} {g : a ⟶ c.1} (e : c.1 = d) {ha : (O n).obj a = S}
    (h : selection g = eqToHom ha ≫ φ) : (O n).IsHomLift φ (g ≫ eqToHom e) := by
  subst ha e
  rw [eqToHom_refl, Category.comp_id]
  refine IsHomLift.of_fac (O n) _ _ rfl c.2 ?_
  rw [eqToHom_refl, Category.id_comp] at h ⊢
  exact h.symm

/-- The exterior product lies over the convolution. -/
theorem isHomLift_readFuse {a : T ⟶ (R.colour Z.1.card).obj A}
    (ha : P.IsHomLift (keepLabels.app Z) a) {b : T ⟶ (R.colour Z.2.card).obj B}
    (hb : P.IsHomLift (keepFurther.app Z) b) :
    (O _).IsHomLift (FactorisationOperad.toFinPtd.map (CommonLabels.convolve Z).1)
      (R.readFuse h ha hb ≫ eqToHom (R.read_point _).symm) := by
  have e : selection (x := (R.sheaf _).colour _) (R.readFuse h ha hb) =
      eqToHom (Functor.congr_obj (R.read_comp _) (pairObject h)) ≫
        FactorisationOperad.toFinPtd.map (CommonLabels.convolve Z).1 := by
    refine (selection_comp_colourHom _ _).trans ((selection_combine _ _ _ _).trans ?_)
    refine (congrArg₂ Operators.union (R.selection_read _ _ rfl)
      (R.selection_read _ _ rfl)).trans ?_
    refine (comp_union _ _ _).symm.trans (congrArg (_ ≫ ·) (funext fun (i : Fin 2) => ?_))
    match i with
    | 0 => rfl
    | 1 => rfl
  exact isHomLift_of_selection _ e

/-- There is one map to the colour of the exterior product whose reading is the tensor product. -/
theorem existsUnique_fuse {a : T ⟶ (R.colour Z.1.card).obj A}
    (ha : P.IsHomLift (keepLabels.app Z) a) {b : T ⟶ (R.colour Z.2.card).obj B}
    (hb : P.IsHomLift (keepFurther.app Z) b) :
    ∃! φ : pairObject h ⟶ (R.point (union.obj Z).card).obj
        ((sheafRelabel (rightLabel Z.1.card Z.2.card)).obj B ⊗
          (sheafRelabel (leftLabel Z.1.card Z.2.card)).obj A),
      φ.base = CommonLabels.convolve Z ∧
        (R.read _).map φ = R.readFuse h ha hb ≫ eqToHom (R.read_point _).symm :=
  R.existsUnique_hom _ (R.isHomLift_readFuse h ha hb)

/-- The map over the convolution of a pair of colours of sheaves to the colour of their exterior
product. -/
def fuseHom {a : T ⟶ (R.colour Z.1.card).obj A} (ha : P.IsHomLift (keepLabels.app Z) a)
    {b : T ⟶ (R.colour Z.2.card).obj B} (hb : P.IsHomLift (keepFurther.app Z) b) :
    pairObject h ⟶ (R.point (union.obj Z).card).obj
      ((sheafRelabel (rightLabel Z.1.card Z.2.card)).obj B ⊗
        (sheafRelabel (leftLabel Z.1.card Z.2.card)).obj A) :=
  (R.existsUnique_fuse h ha hb).choose

end SheafReading

end SatakeTheory.CoarseFunctor

end
