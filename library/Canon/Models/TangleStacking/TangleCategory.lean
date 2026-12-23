import Canon.Models.TangleStacking.StackingExists
import Canon.Models.TangleStacking.StackIsotopic
import Canon.Models.TangleStacking.UnitLawRight
import Canon.Models.TangleStacking.AssocLaw
import Canon.Models.TangleStacking.VerticalTangle
import Mathlib.CategoryTheory.EqToHom

open Set CategoryTheory

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

/-- The objects of the tangle category: words of labelled directed ends, as the ends of a ribbon
tangle are recorded. -/
def TangObj (Lab : Type w) : Type w := List (Lab × Bool)

variable {Lab : Type w}

/-- The morphisms from `x` to `y`: ribbon tangles from `x` to `y`, up to isotopy. -/
def TangHom (x y : TangObj Lab) : Type w :=
  Quot fun T T' : {T : RibbonTangle Lab // T.source = x ∧ T.target = y} => T.1.Isotopic T'.1

/-- The stacked tangle is a stacking of its two factors: the flags of the two squeezed factors
are flags of it, and each of its flags is a finite concatenation of them. -/
theorem isStacking_stackTangle (T₁ T₂ : RibbonTangle Lab) (h : T₁.target = T₂.source) :
    T₁.IsStacking T₂ (stackTangle T₁ T₂ h) := by
  refine ⟨union_subset ?_ ?_, fun q hq => flag_split hq⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨c, hc⟩ := mem_iUnion.1 hq
    exact lower_flag_mem hc
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨c, hc⟩ := mem_iUnion.1 hq
    exact upper_flag_mem hc

/-- The stacked tangle of two tangles `x → y` and `y → z`, as a tangle `x → z`. -/
def stackOn {x y z : TangObj Lab} (T₁ : {T : RibbonTangle Lab // T.source = x ∧ T.target = y})
    (T₂ : {T : RibbonTangle Lab // T.source = y ∧ T.target = z}) :
    {T : RibbonTangle Lab // T.source = x ∧ T.target = z} :=
  ⟨stackTangle T₁.1 T₂.1 (T₁.2.2.trans T₂.2.1.symm), T₁.2.1, T₂.2.2⟩

/-- The stacked tangle of `T₁` and `T₂` is a stacking of `T₁` and `T₂`. -/
theorem isStacking_stackOn {x y z : TangObj Lab}
    (T₁ : {T : RibbonTangle Lab // T.source = x ∧ T.target = y})
    (T₂ : {T : RibbonTangle Lab // T.source = y ∧ T.target = z}) :
    T₁.1.IsStacking T₂.1 (stackOn T₁ T₂).1 :=
  isStacking_stackTangle _ _ _

/-- Stacking on isotopy classes: isotopic factors give isotopic stacked tangles. -/
theorem isotopic_stackOn {x y z : TangObj Lab}
    {T₁ T₁' : {T : RibbonTangle Lab // T.source = x ∧ T.target = y}}
    {T₂ T₂' : {T : RibbonTangle Lab // T.source = y ∧ T.target = z}}
    (h₁ : T₁.1.Isotopic T₁'.1) (h₂ : T₂.1.Isotopic T₂'.1) :
    (stackOn T₁ T₂).1.Isotopic (stackOn T₁' T₂').1 :=
  IsStacking.isotopic_of_isotopic h₁ h₂ rfl rfl rfl rfl (isStacking_stackOn T₁ T₂)
    (isStacking_stackOn T₁' T₂')

/-- The class of a tangle `x → y`. -/
def TangHom.mk {x y : TangObj Lab} (T : {T : RibbonTangle Lab // T.source = x ∧ T.target = y}) :
    TangHom x y :=
  Quot.mk _ T

/-- The composite of two classes: the class of the stacked tangle of any two representatives. -/
def TangHom.comp {x y z : TangObj Lab} : TangHom x y → TangHom y z → TangHom x z :=
  Quot.lift₂ (fun T₁ T₂ => TangHom.mk (stackOn T₁ T₂))
    (fun _ _ _ h => Quot.sound (isotopic_stackOn (isotopic_refl _) h))
    (fun _ _ _ h => Quot.sound (isotopic_stackOn h (isotopic_refl _)))

/-- The vertical tangle on `x`, as a tangle `x → x`. -/
def verticalAt (x : TangObj Lab) : {T : RibbonTangle Lab // T.source = x ∧ T.target = x} :=
  ⟨verticalOn x, rfl, rfl⟩

/-- The composite of two classes of tangles is the class of their stacked tangle. -/
theorem TangHom.comp_mk {x y z : TangObj Lab}
    (T₁ : {T : RibbonTangle Lab // T.source = x ∧ T.target = y})
    (T₂ : {T : RibbonTangle Lab // T.source = y ∧ T.target = z}) :
    TangHom.comp (TangHom.mk T₁) (TangHom.mk T₂) = TangHom.mk (stackOn T₁ T₂) :=
  rfl

/-- The category of ribbon tangles: objects are words of labelled directed ends, morphisms are
isotopy classes of ribbon tangles, the composite `f ≫ g` places `g` above `f` (stacking), and the
identity is the class of the vertical tangle. -/
instance : Category.{w} (TangObj Lab) where
  Hom := TangHom
  id x := TangHom.mk (verticalAt x)
  comp := TangHom.comp
  id_comp := by
    intro x y f
    induction f using Quot.ind with
    | mk T =>
      refine Quot.sound ?_
      exact isStacking_vertical_left (verticalOn x) T.1 (stackOn (verticalAt x) T).1 T.2.1.symm
        T.2.1.symm rfl (verticalOn_vertical x) T.2.1.symm rfl
        (isStacking_stackOn (verticalAt x) T)
  comp_id := by
    intro x y f
    induction f using Quot.ind with
    | mk T =>
      refine Quot.sound ?_
      exact isStacking_vertical_right T.1 (verticalOn y) (stackOn T (verticalAt y)).1 T.2.2.symm
        T.2.2.symm rfl (verticalOn_vertical y) rfl T.2.2.symm
        (isStacking_stackOn T (verticalAt y))
  assoc := by
    intro w x y z f g h
    induction f using Quot.ind with
    | mk T₁ =>
    induction g using Quot.ind with
    | mk T₂ =>
    induction h using Quot.ind with
    | mk T₃ =>
      refine Quot.sound ?_
      exact IsStacking.assoc (T₁ := T₁.1) (T₂ := T₂.1) (T₃ := T₃.1) (T₁₂ := (stackOn T₁ T₂).1)
        (T₂₃ := (stackOn T₂ T₃).1) (L := (stackOn (stackOn T₁ T₂) T₃).1)
        (R := (stackOn T₁ (stackOn T₂ T₃)).1) rfl rfl rfl rfl rfl rfl rfl rfl
        (isStacking_stackOn T₁ T₂) (isStacking_stackOn (stackOn T₁ T₂) T₃)
        (isStacking_stackOn T₂ T₃) (isStacking_stackOn T₁ (stackOn T₂ T₃))

end TangleStacking

end
