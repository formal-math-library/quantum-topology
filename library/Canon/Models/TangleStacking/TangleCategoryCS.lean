import Canon.Models.TangleStacking.TangleCategory
import Canon.Models.TangleStacking.CompactSupportEquivalence
import Canon.Models.TangleStacking.CompactSupportUnitLaw
import Canon.Models.TangleStacking.CompactSupportAssoc
import Canon.Models.TangleStacking.CompactSupportStackRespects

open Set CategoryTheory

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

/-- The objects of the tangle category up to isotopy with compact support: words of labelled
directed ends (a copy of `TangObj`, which carries the category up to isotopy). -/
def TangObjCS (Lab : Type w) : Type w := List (Lab × Bool)

variable {Lab : Type w}

/-- The morphisms from `x` to `y`: ribbon tangles from `x` to `y`, up to isotopy with compact
support. -/
def TangHomCS (x y : TangObjCS Lab) : Type w :=
  Quot fun T T' : {T : RibbonTangle Lab // T.source = x ∧ T.target = y} => IsotopicCS T.1 T'.1

/-- The stacked tangle of two tangles `x → y` and `y → z`, as a tangle `x → z`. -/
def stackOnCS {x y z : TangObjCS Lab} (T₁ : {T : RibbonTangle Lab // T.source = x ∧ T.target = y})
    (T₂ : {T : RibbonTangle Lab // T.source = y ∧ T.target = z}) :
    {T : RibbonTangle Lab // T.source = x ∧ T.target = z} :=
  ⟨stackTangle T₁.1 T₂.1 (T₁.2.2.trans T₂.2.1.symm), T₁.2.1, T₂.2.2⟩

/-- The stacked tangle of `T₁` and `T₂` is a stacking of `T₁` and `T₂`. -/
theorem isStacking_stackOnCS {x y z : TangObjCS Lab}
    (T₁ : {T : RibbonTangle Lab // T.source = x ∧ T.target = y})
    (T₂ : {T : RibbonTangle Lab // T.source = y ∧ T.target = z}) :
    T₁.1.IsStacking T₂.1 (stackOnCS T₁ T₂).1 :=
  isStacking_stackTangle _ _ _

/-- Stacking on classes: factors isotopic with compact support give stacked tangles isotopic
with compact support. -/
theorem isotopicCS_stackOnCS {x y z : TangObjCS Lab}
    {T₁ T₁' : {T : RibbonTangle Lab // T.source = x ∧ T.target = y}}
    {T₂ T₂' : {T : RibbonTangle Lab // T.source = y ∧ T.target = z}}
    (h₁ : IsotopicCS T₁.1 T₁'.1) (h₂ : IsotopicCS T₂.1 T₂'.1) :
    IsotopicCS (stackOnCS T₁ T₂).1 (stackOnCS T₁' T₂').1 :=
  IsStacking.isotopic_of_isotopicCS h₁ h₂ rfl rfl rfl rfl (isStacking_stackOnCS T₁ T₂)
    (isStacking_stackOnCS T₁' T₂')

/-- The class of a tangle `x → y` up to isotopy with compact support. -/
def TangHomCS.mk {x y : TangObjCS Lab}
    (T : {T : RibbonTangle Lab // T.source = x ∧ T.target = y}) : TangHomCS x y :=
  Quot.mk _ T

/-- The composite of two classes: the class of the stacked tangle of any two representatives. -/
def TangHomCS.comp {x y z : TangObjCS Lab} : TangHomCS x y → TangHomCS y z → TangHomCS x z :=
  Quot.lift₂ (fun T₁ T₂ => TangHomCS.mk (stackOnCS T₁ T₂))
    (fun _ _ _ h => Quot.sound (isotopicCS_stackOnCS (isotopicCS_refl _) h))
    (fun _ _ _ h => Quot.sound (isotopicCS_stackOnCS h (isotopicCS_refl _)))

/-- The vertical tangle on `x`, as a tangle `x → x`. -/
def verticalAtCS (x : TangObjCS Lab) : {T : RibbonTangle Lab // T.source = x ∧ T.target = x} :=
  ⟨verticalOn x, rfl, rfl⟩

/-- The composite of two classes of tangles is the class of their stacked tangle. -/
theorem TangHomCS.comp_mk {x y z : TangObjCS Lab}
    (T₁ : {T : RibbonTangle Lab // T.source = x ∧ T.target = y})
    (T₂ : {T : RibbonTangle Lab // T.source = y ∧ T.target = z}) :
    TangHomCS.comp (TangHomCS.mk T₁) (TangHomCS.mk T₂) = TangHomCS.mk (stackOnCS T₁ T₂) :=
  rfl

/-- The category of ribbon tangles up to isotopy with compact support: objects are words of
labelled directed ends, morphisms are classes of ribbon tangles under isotopy with compact
support, the composite `f ≫ g` places `g` above `f` (stacking), and the identity is the class of
the vertical tangle. -/
instance instCategoryTangObjCS : Category.{w} (TangObjCS Lab) where
  Hom := TangHomCS
  id x := TangHomCS.mk (verticalAtCS x)
  comp := TangHomCS.comp
  id_comp := by
    intro x y f
    induction f using Quot.ind with
    | mk T =>
      refine Quot.sound ?_
      exact isStacking_vertical_leftCS (verticalOn x) T.1 (stackOnCS (verticalAtCS x) T).1
        T.2.1.symm T.2.1.symm rfl (verticalOn_vertical x) T.2.1.symm rfl
        (isStacking_stackOnCS (verticalAtCS x) T)
  comp_id := by
    intro x y f
    induction f using Quot.ind with
    | mk T =>
      refine Quot.sound ?_
      exact isStacking_vertical_rightCS T.1 (verticalOn y) (stackOnCS T (verticalAtCS y)).1
        T.2.2.symm T.2.2.symm rfl (verticalOn_vertical y) rfl T.2.2.symm
        (isStacking_stackOnCS T (verticalAtCS y))
  assoc := by
    intro w x y z f g h
    induction f using Quot.ind with
    | mk T₁ =>
    induction g using Quot.ind with
    | mk T₂ =>
    induction h using Quot.ind with
    | mk T₃ =>
      refine Quot.sound ?_
      exact IsStacking.assocCS (T₁ := T₁.1) (T₂ := T₂.1) (T₃ := T₃.1)
        (T₁₂ := (stackOnCS T₁ T₂).1) (T₂₃ := (stackOnCS T₂ T₃).1)
        (L := (stackOnCS (stackOnCS T₁ T₂) T₃).1) (R := (stackOnCS T₁ (stackOnCS T₂ T₃)).1)
        rfl rfl rfl rfl rfl rfl rfl rfl
        (isStacking_stackOnCS T₁ T₂) (isStacking_stackOnCS (stackOnCS T₁ T₂) T₃)
        (isStacking_stackOnCS T₂ T₃) (isStacking_stackOnCS T₁ (stackOnCS T₂ T₃))

/-- Isotopy with compact support of tangles with given ends is an equivalence relation. -/
theorem isotopicCS_subtype_equivalence (x y : TangObjCS Lab) :
    Equivalence fun T T' : {T : RibbonTangle Lab // T.source = x ∧ T.target = y} =>
      IsotopicCS T.1 T'.1 :=
  ⟨fun T => isotopicCS_refl T.1, fun h => h.symm, fun h h' => h.trans h'⟩

/-- Two tangles from `x` to `y` have the same class exactly when they are isotopic through an
isotopy with compact support. -/
theorem TangHomCS.mk_eq_mk_iff {x y : TangObjCS Lab}
    (T T' : {T : RibbonTangle Lab // T.source = x ∧ T.target = y}) :
    TangHomCS.mk T = TangHomCS.mk T' ↔ IsotopicCS T.1 T'.1 :=
  ⟨fun h => (isotopicCS_subtype_equivalence x y).eqvGen_iff.1 (Quot.eqvGen_exact h),
    fun h => Quot.sound h⟩

/-- Every morphism is the class of a tangle. -/
theorem TangHomCS.exists_mk {x y : TangObjCS Lab} (f : x ⟶ y) :
    ∃ T : {T : RibbonTangle Lab // T.source = x ∧ T.target = y}, TangHomCS.mk T = f :=
  Quot.exists_rep f

/-- The identity of `x` is the class of the vertical tangle on `x`. -/
theorem TangHomCS.id_eq (x : TangObjCS Lab) : 𝟙 x = TangHomCS.mk (verticalAtCS x) :=
  rfl

/-- The class of any stacking of two tangles is the composite of their classes. -/
theorem TangHomCS.mk_comp {x y z : TangObjCS Lab}
    (T₁ : {T : RibbonTangle Lab // T.source = x ∧ T.target = y})
    (T₂ : {T : RibbonTangle Lab // T.source = y ∧ T.target = z})
    (S : {T : RibbonTangle Lab // T.source = x ∧ T.target = z}) (h : T₁.1.IsStacking T₂.1 S.1) :
    CategoryStruct.comp (obj := TangObjCS Lab) (TangHomCS.mk T₁) (TangHomCS.mk T₂) =
      TangHomCS.mk S :=
  Quot.sound (isotopic_of_isStackingCS (isStacking_stackOnCS T₁ T₂) h
    (T₁.2.1.trans S.2.1.symm) (T₂.2.2.trans S.2.2.symm))

/-- Transport of a class along equalities of words: composing with `eqToHom` on both sides
leaves the tangle as it is and only re-records its ends. -/
theorem TangHomCS.eqToHom_comp_mk_comp_eqToHom {x x' y y' : TangObjCS Lab} (hx : x' = x)
    (hy : y = y') (T : {T : RibbonTangle Lab // T.source = x ∧ T.target = y}) :
    eqToHom hx ≫ (TangHomCS.mk T : x ⟶ y) ≫ eqToHom hy =
      TangHomCS.mk ⟨T.1, T.2.1.trans hx.symm, T.2.2.trans hy⟩ := by
  subst hx hy
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- `eqToHom` along an equality of words is the class of the vertical tangle, read with the new
word as its top. -/
theorem TangHomCS.eqToHom_eq {x y : TangObjCS Lab} (h : x = y) :
    eqToHom h = TangHomCS.mk ⟨verticalOn x, rfl, h⟩ := by
  subst h
  rfl

end TangleStacking

end
