import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.CentralLift
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Summand.Inclusion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.BoxWords
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Path.Central

/-!
# Words of summands

A 2-morphism between summands of 1-morphisms is the part of a 2-morphism between the 1-morphisms
that commutes with the idempotents.  The operations of a linear Gray category respect parts.

## Main definitions

* `StatementNotions.IsPart`: parts of 2-morphisms.
* `StatementNotions.underObj`, `StatementNotions.underArrow`: the objects and 1-morphisms of summands.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

noncomputable section

namespace StatementNotions

open FurtherProofs Cells
open FurtherProofs.GrayCategories (Summand)
open FurtherProofs.MultifusionClassification (word_castEnd)
open UniversalMonoid (word word_comp word_id)

section TwoCat

variable {k : Type w} [Field k] {B : LinearTwoCat.{w, u} k}

/-- A 2-morphism `θ` between summands of two 1-morphisms and a 2-morphism between the 1-morphisms
which commutes with the idempotents and has `θ` as its part between the summands. -/
def IsPart {P Q : (Summand.core B).toTwoCat} (f g : P ⟶ Q) (u : Cells (Summand.core B).toTwoCat)
    (v : Cells B) : Prop :=
  ∃ (θ : f ⟶ g) (η : Summand.Hom.obj f ⟶ Summand.Hom.obj g), Summand.Hom.idem f ≫ η = θ.1 ∧
    η ≫ Summand.Hom.idem g = θ.1 ∧ u = cell θ ∧ v = cell η

namespace IsPart

variable {P Q R : (Summand.core B).toTwoCat} {f g h : P ⟶ Q}
  {u u' : Cells (Summand.core B).toTwoCat} {v v' : Cells B}

theorem eq (h₁ : IsPart f g u v) (h₂ : IsPart f g u' v') (h : v = v') : u = u' := by
  obtain ⟨θ, η, e, -, rfl, rfl⟩ := h₁
  obtain ⟨θ', η', e', -, rfl, rfl⟩ := h₂
  obtain rfl := cell_injective h
  exact congrArg cell (Subtype.ext (e.symm.trans e'))

theorem comp (h₁ : IsPart f g u v) (h₂ : IsPart g h u' v') : IsPart f h (u * u') (v * v') := by
  obtain ⟨θ, η, e, e₁, rfl, rfl⟩ := h₁
  obtain ⟨θ', η', e', e₁', rfl, rfl⟩ := h₂
  refine ⟨θ ≫ θ', η ≫ η', ?_, ?_, (cell_comp θ θ').symm, (cell_comp η η').symm⟩
  · change _ = θ.1 ≫ θ'.1
    rw [← Category.assoc, e, ← e', ← Category.assoc, θ.2.2]
  · change _ = θ.1 ≫ θ'.1
    rw [Category.assoc, e₁', ← e₁, Category.assoc, θ'.2.1]

theorem cast {P' Q' : (Summand.core B).toTwoCat} {f' g' : P' ⟶ Q'} (h : IsPart f g u v)
    (hP : P = P') (hQ : Q = Q') (hf : f ≍ f') (hg : g ≍ g') : IsPart f' g' u v := by
  subst hP hQ
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact h

theorem congr (h : IsPart f g u v) (hu : u = u') (hv : v = v') : IsPart f g u' v' := by
  subst hu hv; exact h

/-- The ends of the summands may be renamed. -/
theorem rename {P' Q' : (Summand.core B).toTwoCat} {f' g' : P' ⟶ Q'} (h : IsPart f g u v)
    (hP : P = P') (hQ : Q = Q') (hf : word f = word f') (hg : word g = word g') :
    IsPart f' g' u v := by
  subst hP hQ
  exact h.cast rfl rfl (heq_of_eq (UniversalMonoid.word_injective hf))
    (heq_of_eq (UniversalMonoid.word_injective hg))

theorem whiskerLeft (p : R ⟶ P) (h : IsPart f g u v) :
    IsPart (p ≫ f) (p ≫ g) (left p u) (left (Summand.Hom.obj p) v) := by
  obtain ⟨θ, η, e, e₁, rfl, rfl⟩ := h
  refine ⟨p ◁ θ, Summand.Hom.obj p ◁ η, ?_, ?_, left_cell p θ, left_cell _ η⟩
  · change (_ ▷ _ ≫ _ ◁ _) ≫ _ = Summand.Hom.idem p ▷ _ ≫ Summand.Hom.obj p ◁ θ.1
    rw [Category.assoc, ← whiskerLeft_comp, e]
  · change _ ≫ (_ ▷ _ ≫ _ ◁ _) = Summand.Hom.idem p ▷ _ ≫ Summand.Hom.obj p ◁ θ.1
    rw [← Category.assoc, whisker_exchange, Category.assoc, ← whiskerLeft_comp, e₁]

theorem whiskerRight (h : IsPart f g u v) (q : Q ⟶ R) :
    IsPart (f ≫ q) (g ≫ q) (right q u) (right (Summand.Hom.obj q) v) := by
  obtain ⟨θ, η, e, e₁, rfl, rfl⟩ := h
  refine ⟨θ ▷ q, η ▷ Summand.Hom.obj q, ?_, ?_, right_cell q θ, right_cell _ η⟩
  · change (_ ▷ _ ≫ _ ◁ _) ≫ _ = θ.1 ▷ _ ≫ _ ◁ Summand.Hom.idem q
    rw [Category.assoc, whisker_exchange, ← Category.assoc, ← comp_whiskerRight, e]
  · change _ ≫ (_ ▷ _ ≫ _ ◁ _) = θ.1 ▷ _ ≫ _ ◁ Summand.Hom.idem q
    rw [← Category.assoc, ← comp_whiskerRight, e₁]

end IsPart

section

variable {x y : Summand B} {f g : Summand.Hom x y} (η : f.obj ⟶ g.obj)
  (h : f.idem ≫ η = η ≫ g.idem)

/-- The part of a 2-morphism that commutes with the idempotents. -/
def part : f ⟶ g :=
  ⟨f.idem ≫ η, by rw [← Category.assoc, f.idem_comp], by rw [h, Category.assoc, g.idem_comp]⟩

theorem isPart_part : IsPart (P := x) (Q := y) f g
    (cell (B := (Summand.core B).toTwoCat) (part η h)) (cell η) :=
  ⟨part η h, η, rfl, h.symm, rfl, rfl⟩

end

end TwoCat

section Gray

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l : ι}

/-- The object of a summand. -/
abbrev underObj (x : (Summand.functor.obj D).hom i j) : D.hom i j :=
  Summand.obj (B := D.hom i j) x

/-- The 1-morphism of a summand of a 1-morphism. -/
abbrev underArrow {x y : (Summand.functor.obj D).hom i j} (f : x ⟶ y) : underObj x ⟶ underObj y :=
  Summand.Hom.obj (B := D.hom i j) f

/-- The element of a product with an identity on the left. -/
theorem cell_boxMap_one {a : D.hom i j} {o : a ⟶ a} (ho : o = 𝟙 a) {x y : D.hom j l}
    {f g : x ⟶ y} (η : f ⟶ g) : cell (GrayCategories.boxMap D (𝟙 o) η) =
      tensorLeft D a (cell η) := by
  subst ho
  exact cell_of_cell (GrayCategories.cell_id_boxMap a η)

/-- The element of a product with an identity on the right. -/
theorem cell_boxMap_one' {b : D.hom j l} {o : b ⟶ b} (ho : o = 𝟙 b) {x y : D.hom i j}
    {f g : x ⟶ y} (η : f ⟶ g) : cell (GrayCategories.boxMap D η (𝟙 o)) =
      tensorRight D b (cell η) := by
  subst ho
  exact cell_of_cell (GrayCategories.cell_boxMap_id b η)

/-- Two products with identities, as a product of composites. -/
theorem box_comp_box (D : GrayCategories.GrayBox.{w, u} k ι) {a a' : D.hom i j} {b b' : D.hom j l}
    (p : a ⟶ a') (q : b ⟶ b') :
    D.box p (𝟙 b) ≫ D.box (𝟙 a') q = D.box (𝟙 a ≫ p) (q ≫ 𝟙 b') := by
  rw [GrayCategories.dom_eq (D.comp_id_left p (𝟙 b) q), Strict.id_comp, Strict.id_comp,
    Strict.comp_id]

/-- The comparison of a product with a composite, with two identities, is an inverse interchange. -/
theorem cell_boxComp_one {a a' : D.hom i j} {b b' : D.hom j l} {o : a ⟶ a} (ho : o = 𝟙 a)
    (p : a ⟶ a') (q : b ⟶ b') {o' : b' ⟶ b'} (ho' : o' = 𝟙 b') :
    cell (GrayCategories.boxComp D o q p o').inv = cross D p q := by
  subst ho ho'
  exact (cell_of_cell (GrayCategories.cell_boxComp_interchange p q)).symm

/-- The comparison of a composite with a product, with two identities, is an interchange. -/
theorem cell_boxComp_one' {a a' : D.hom i j} {b b' : D.hom j l} {o : a ⟶ a} (ho : o = 𝟙 a)
    (p : a ⟶ a') (q : b ⟶ b') {o' : b' ⟶ b'} (ho' : o' = 𝟙 b') :
    cell (GrayCategories.boxComp D o q p o').hom = crossInv D p q := by
  subst ho ho'
  exact (cell_of_cell (GrayCategories.cell_inv
    (e' := (GrayCategories.boxComp D (𝟙 a) q p (𝟙 b')).symm)
    (GrayCategories.cell_boxComp_interchange p q))).symm

namespace IsPart

section

variable {x y : (Summand.functor.obj D).hom j l} {f g : x ⟶ y}
  {u : Cells ((Summand.functor.obj D).hom j l)} {v : Cells (D.hom j l)}

theorem tensorLeft (a : (Summand.functor.obj D).hom i j) (h : IsPart (B := D.hom j l) f g u v) :
    IsPart (B := D.hom i l) ((((Summand.functor.obj D).left a).map x y).obj f)
      ((((Summand.functor.obj D).left a).map x y).obj g)
      (Cells.tensorLeft (Summand.functor.obj D) a u) (Cells.tensorLeft D (underObj a) v) := by
  obtain ⟨θ, η, e, e₁, rfl, rfl⟩ := h
  refine ⟨(((Summand.functor.obj D).left a).map x y).map θ,
    GrayCategories.boxMap D (𝟙 (Summand.one (B := D.hom i j) a)) η, ?_, ?_, rfl,
    (cell_boxMap_one (Summand.one_eq (B := D.hom i j) a) η).symm⟩
  · exact ((GrayCategories.toBox D).map_comp _ _ _ _).symm.trans
      (congrArg₂ (GrayCategories.boxMap D) (Category.comp_id _) e)
  · exact ((GrayCategories.toBox D).map_comp _ _ _ _).symm.trans
      (congrArg₂ (GrayCategories.boxMap D) (Category.id_comp _) e₁)

end

section

variable {x y : (Summand.functor.obj D).hom i j} {f g : x ⟶ y}
  {u : Cells ((Summand.functor.obj D).hom i j)} {v : Cells (D.hom i j)}

theorem tensorRight (h : IsPart (B := D.hom i j) f g u v) (b : (Summand.functor.obj D).hom j l) :
    IsPart (B := D.hom i l) ((((Summand.functor.obj D).right b).map x y).obj f)
      ((((Summand.functor.obj D).right b).map x y).obj g)
      (Cells.tensorRight (Summand.functor.obj D) b u) (Cells.tensorRight D (underObj b) v) := by
  obtain ⟨θ, η, e, e₁, rfl, rfl⟩ := h
  refine ⟨(((Summand.functor.obj D).right b).map x y).map θ,
    GrayCategories.boxMap D η (𝟙 (Summand.one (B := D.hom j l) b)), ?_, ?_, rfl,
    (cell_boxMap_one' (Summand.one_eq (B := D.hom j l) b) η).symm⟩
  · exact ((GrayCategories.toBox D).map_comp _ _ _ _).symm.trans
      (congrArg₂ (GrayCategories.boxMap D) e (Category.comp_id _))
  · exact ((GrayCategories.toBox D).map_comp _ _ _ _).symm.trans
      (congrArg₂ (GrayCategories.boxMap D) e₁ (Category.id_comp _))

end

section

variable {a a' : (Summand.functor.obj D).hom i j} {b b' : (Summand.functor.obj D).hom j l}
  (p : a ⟶ a') (q : b ⟶ b')

theorem cross : IsPart (B := D.hom i l) ((((Summand.functor.obj D).right b).map _ _).obj p ≫
      (((Summand.functor.obj D).left a').map _ _).obj q)
    ((((Summand.functor.obj D).left a).map _ _).obj q ≫
      (((Summand.functor.obj D).right b').map _ _).obj p)
    (Cells.cross (Summand.functor.obj D) p q) (Cells.cross D (underArrow p) (underArrow q)) := by
  have h : IsPart (B := D.hom i l) _ _
      (cell (B := (Summand.functor.obj D).hom i l)
        (Summand.Hom.boxComp (D := GrayCategories.toBox D) (𝟙 a) q p (𝟙 b')).inv)
      (Cells.cross D (underArrow p) (underArrow q)) :=
    ⟨_, (GrayCategories.boxComp D _ _ _ _).inv, rfl,
      Summand.Hom.inv_idem (D := GrayCategories.toBox D) (𝟙 a) q p (𝟙 b'), rfl,
      (cell_boxComp_one (Summand.one_eq (B := D.hom i j) a) _ _
        (Summand.one_eq (B := D.hom j l) b')).symm⟩
  have h' : Cells.cross (Summand.functor.obj D) p q = _ := cell_of_cell
    ((Summand.grayCore (GrayCategories.toBox D)).toGrayBox.cell_interchange p q)
  rw [h']
  exact h.cast rfl rfl (heq_of_eq
    (box_comp_box (Summand.grayCore (GrayCategories.toBox D)).toGrayBox p q).symm) HEq.rfl

theorem crossInv : IsPart (B := D.hom i l) ((((Summand.functor.obj D).left a).map _ _).obj q ≫
      (((Summand.functor.obj D).right b').map _ _).obj p)
    ((((Summand.functor.obj D).right b).map _ _).obj p ≫
      (((Summand.functor.obj D).left a').map _ _).obj q)
    (Cells.crossInv (Summand.functor.obj D) p q)
    (Cells.crossInv D (underArrow p) (underArrow q)) := by
  have h : IsPart (B := D.hom i l) _ _
      (cell (B := (Summand.functor.obj D).hom i l)
        (Summand.Hom.boxComp (D := GrayCategories.toBox D) (𝟙 a) q p (𝟙 b')).hom)
      (Cells.crossInv D (underArrow p) (underArrow q)) :=
    ⟨_, (GrayCategories.boxComp D _ _ _ _).hom,
      Summand.Hom.comp_idem (D := GrayCategories.toBox D) (𝟙 a) q p (𝟙 b'), rfl, rfl,
      (cell_boxComp_one' (Summand.one_eq (B := D.hom i j) a) _ _
        (Summand.one_eq (B := D.hom j l) b')).symm⟩
  have h' : Cells.crossInv (Summand.functor.obj D) p q = _ := cell_of_cell
    (GrayCategories.cell_inv (e' := ((Summand.grayCore (GrayCategories.toBox D)).toGrayBox.comp
      (𝟙 a) q p (𝟙 b')).symm)
      ((Summand.grayCore (GrayCategories.toBox D)).toGrayBox.cell_interchange p q))
  rw [h']
  exact h.cast rfl rfl HEq.rfl (heq_of_eq
    (box_comp_box (Summand.grayCore (GrayCategories.toBox D)).toGrayBox p q).symm)

end

end IsPart

section

variable {x y z : (Summand.functor.obj D).hom i j}

theorem word_underArrow_id (x : (Summand.functor.obj D).hom i j) :
    word (underArrow (𝟙 x)) = 1 :=
  (congrArg word (Summand.one_eq (B := D.hom i j) x)).trans (word_id _)

theorem word_underArrow_comp (f : x ⟶ y) (g : y ⟶ z) :
    word (underArrow (f ≫ g)) = word (underArrow f) * word (underArrow g) := word_comp _ _

theorem word_underArrow_eqToHom (h : x = y) : word (underArrow (eqToHom h)) = 1 := by
  subst h; exact word_underArrow_id x

theorem word_underArrow_castEnd (h : x = y) (f : x ⟶ x) :
    word (underArrow ((LinearTwoCat.castEnd h).obj f)) = word (underArrow f) := by
  subst h; rfl

end

theorem word_underArrow_left (a : (Summand.functor.obj D).hom i j)
    {x y : (Summand.functor.obj D).hom j l} (f : x ⟶ y) :
    word (underArrow ((((Summand.functor.obj D).left a).map x y).obj f)) =
      word (((D.left (underObj a)).map _ _).obj (underArrow f)) := by
  refine (word_comp _ _).trans ?_
  refine (congrArg (· * _) ?_).trans (one_mul _)
  refine (congrArg word ?_).trans (word_id _)
  exact (congrArg _ (Summand.one_eq (B := D.hom i j) a)).trans (LinearTwoFun.map_id _ _)

theorem word_underArrow_right {x y : (Summand.functor.obj D).hom i j} (f : x ⟶ y)
    (b : (Summand.functor.obj D).hom j l) :
    word (underArrow ((((Summand.functor.obj D).right b).map x y).obj f)) =
      word (((D.right (underObj b)).map _ _).obj (underArrow f)) := by
  refine (word_comp _ _).trans ?_
  refine (congrArg (_ * ·) ?_).trans (mul_one _)
  refine (congrArg word ?_).trans (word_id _)
  exact (congrArg _ (Summand.one_eq (B := D.hom j l) b)).trans (LinearTwoFun.map_id _ _)

theorem underArrow_actLeft (x : (Summand.functor.obj D).hom i j)
    (z : (Summand.functor.obj D).EndUnit j) :
    underArrow (((Summand.functor.obj D).actLeft x).obj z) =
      (D.actLeft (underObj x)).obj (underArrow z) :=
  UniversalMonoid.word_injective ((word_underArrow_castEnd _ _).trans
    ((word_underArrow_left x z).trans (word_castEnd _ _).symm))

/-- The idempotent of a summand of a 1-morphism. -/
abbrev idemOf {x y : (Summand.functor.obj D).hom i j} (f : x ⟶ y) :
    underArrow f ⟶ underArrow f :=
  Summand.Hom.idem (B := D.hom i j) f

section Idem

variable {x y z : (Summand.functor.obj D).hom i j}

theorem cell_idemOf_rename {x' y' : (Summand.functor.obj D).hom i j} (h : x' = x) (f : x ⟶ y)
    (h' : y = y') : cell (idemOf (eqToHom h ≫ f ≫ eqToHom h')) = cell (idemOf f) := by
  subst h h'
  rw [eqToHom_refl, eqToHom_refl, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id]

theorem cell_idemOf_comp (f : x ⟶ y) (g : y ⟶ z) : cell (idemOf (f ≫ g)) =
    right (underArrow g) (cell (idemOf f)) * left (underArrow f) (cell (idemOf g)) := by
  rw [right_cell, left_cell, ← cell_comp]
  rfl

/-- The idempotent of a 1-morphism lies in the summand of the target. -/
theorem cell_idemOf_mul (f : x ⟶ y) : cell (idemOf f) *
    left (underArrow f) (cell (Summand.idem (B := D.hom i j) y)) = cell (idemOf f) := by
  have h := cell_idemOf_comp f (𝟙 y)
  rw [Bicategory.Strict.comp_id] at h
  refine Eq.trans (congrArg (· * _) ?_) h.symm
  exact (right_id_cell _).symm.trans
    (congrArg (right · _) (Summand.one_eq (B := D.hom i j) y)).symm

theorem cell_idemOf_left (a : D.hom i j) {x y : (Summand.functor.obj D).hom j l} (f : x ⟶ y) :
    cell (idemOf ((((Summand.functor.obj D).left (Summand.whole (B := D.hom i j) a)).map x y).obj
      f)) = tensorLeft D a (cell (idemOf f)) :=
  cell_boxMap_one rfl _

theorem cell_idemOf_right (f : x ⟶ y) (b : D.hom j l) :
    cell (idemOf ((((Summand.functor.obj D).right (Summand.whole (B := D.hom j l) b)).map x y).obj
      f)) = tensorRight D b (cell (idemOf f)) :=
  cell_boxMap_one' rfl _

theorem cell_idemOf_castEnd {x y : (Summand.functor.obj D).hom i j} (h : x = y) (f : x ⟶ x) :
    cell (idemOf ((LinearTwoCat.castEnd h).obj f)) = cell (idemOf f) := by
  subst h; rfl

/-- The element of a product with a 1-morphism on the right. -/
theorem cell_boxMap_id_right {x y : D.hom i j} {f g : x ⟶ y} (θ : f ⟶ g) (z : D.EndUnit j) :
    cell (GrayCategories.boxMap D θ (𝟙 z)) = right ((D.actLeft y).obj z) (cell θ) := by
  refine (CoherentSections.cell_boxMap D θ (𝟙 z)).trans ?_
  rw [cell_id, map_one, map_one, mul_one, Cells.tensorRight_unit]
  exact DFunLike.congr_fun (right_castEnd _ _).symm _

/-- The idempotent of the action of an endomorphism of a unit. -/
theorem cell_idemOf_actLeft (x : (Summand.functor.obj D).hom i j) (z : D.EndUnit j) :
    cell (idemOf (((Summand.functor.obj D).actLeft x).obj (Summand.Hom.whole z))) =
      right ((D.actLeft (underObj x)).obj z) (cell (Summand.idem (B := D.hom i j) x)) := by
  exact (cell_idemOf_castEnd _ _).trans (cell_boxMap_id_right _ z)

end Idem

end Gray

end StatementNotions
