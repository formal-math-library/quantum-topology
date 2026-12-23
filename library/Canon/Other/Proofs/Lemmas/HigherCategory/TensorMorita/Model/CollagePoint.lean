import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Collage
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Equality of collages, and the collage of a coded tensor category

Collages are equal when their categories, compositions, units, associators and unitors agree,
checked one tuple of points at a time. A coded category with a bilinear right exact monoidal
structure is a collage on `[0]`.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w

/-- A monoidal structure is determined by tensor products, whiskering, unit and constraints. -/
theorem monoidalCategory_ext_of_heq {C : Type*} [Category C] {I J : MonoidalCategory C}
    (obj : I.tensorObj = J.tensorObj) (left : HEq (@I.whiskerLeft) (@J.whiskerLeft))
    (right : HEq (@I.whiskerRight) (@J.whiskerRight)) (unit : I.tensorUnit = J.tensorUnit)
    (assoc : HEq (@I.associator) (@J.associator))
    (leftUnitor : HEq (@I.leftUnitor) (@J.leftUnitor))
    (rightUnitor : HEq (@I.rightUnitor) (@J.rightUnitor)) : I = J := by
  obtain @⟨⟨o, wl, wr, th, u, a, l, r⟩, td, _⟩ := I
  obtain @⟨⟨o', wl', wr', th', u', a', l', r'⟩, td', _⟩ := J
  cases obj; cases unit; cases left; cases right; cases assoc; cases leftUnitor; cases rightUnitor
  obtain rfl : @th = @th' := by
    funext X₁ Y₁ X₂ Y₂ f g
    exact (td f g).trans (td' f g).symm
  rfl

namespace Collage

variable {k : Type w} [Field k] {P : Type} [Preorder P]

/-- Collages with the same data are equal. -/
theorem ext_of_heq {B B' : Collage k P}
    (hom : ∀ i j h, B.hom i j h = B'.hom i j h)
    (comp : ∀ {i j l} (h : i ≤ j) (h' : j ≤ l), HEq (B.comp h h') (B'.comp h h'))
    (unit : ∀ i, HEq (B.unit i) (B'.unit i))
    (assoc : ∀ {i j l p} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p),
      HEq (B.assoc h h' h'') (B'.assoc h h' h''))
    (leftUnitor : ∀ {i j} (h : i ≤ j), HEq (B.leftUnitor h) (B'.leftUnitor h))
    (rightUnitor : ∀ {i j} (h : i ≤ j), HEq (B.rightUnitor h) (B'.rightUnitor h)) :
    B = B' := by
  obtain ⟨H, c, hl, hr, u, a, a₁, a₂, a₃, lu, ru, pe, tr⟩ := B
  obtain ⟨H', c', hl', hr', u', a', a₁', a₂', a₃', lu', ru', pe', tr'⟩ := B'
  obtain rfl : H = H' := funext fun i ↦ funext fun j ↦ funext fun h ↦ hom i j h
  obtain rfl : @c = @c' := by
    funext i j l h h'
    exact eq_of_heq (comp h h')
  obtain rfl : u = u' := funext fun i ↦ eq_of_heq (unit i)
  obtain rfl : @a = @a' := by
    funext i j l p h h' h''
    exact eq_of_heq (assoc h h' h'')
  obtain rfl : @lu = @lu' := by
    funext i j h
    exact eq_of_heq (leftUnitor h)
  obtain rfl : @ru = @ru' := by
    funext i j h
    exact eq_of_heq (rightUnitor h)
  rfl

variable (A : FiniteCode k) [MonoidalCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : A.Obj, PreservesFiniteColimits (tensorRight X)]

/-- The collage on `[0]` of a coded tensor category. -/
def point : CollageData k (SimplexCategory.mk 0) where
  hom _ _ _ := A
  comp _ _ := curriedTensor A.Obj
  rightExactLinear_left _ _ X := ⟨inferInstanceAs (tensorLeft X).Additive,
    inferInstanceAs ((tensorLeft X).Linear k),
    inferInstanceAs (PreservesFiniteColimits (tensorLeft X))⟩
  rightExactLinear_right _ _ Y := ⟨inferInstanceAs (tensorRight Y).Additive,
    inferInstanceAs ((tensorRight Y).Linear k),
    inferInstanceAs (PreservesFiniteColimits (tensorRight Y))⟩
  unit _ := 𝟙_ A.Obj
  assoc _ _ _ X Y Z := α_ X Y Z
  assoc_naturality_left _ _ _ _ _ f Y Z := associator_naturality_left f Y Z
  assoc_naturality_middle _ _ _ X _ _ g Z := associator_naturality_middle X g Z
  assoc_naturality_right _ _ _ X Y _ _ e := associator_naturality_right X Y e
  leftUnitor _ := leftUnitorNatIso A.Obj
  rightUnitor _ := rightUnitorNatIso A.Obj
  pentagon _ _ _ _ W X Y Z := MonoidalCategory.pentagon W X Y Z
  triangle _ _ X Y := MonoidalCategory.triangle X Y

/-- The diagonal category of the collage of a coded tensor category is that category. -/
theorem point_monoidal (i : Fin 1) : (point A).monoidal i = ‹MonoidalCategory A.Obj› :=
  monoidalCategory_ext_of_heq rfl HEq.rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl

end Collage

end Canon

end
