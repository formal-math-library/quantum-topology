import Canon.Lemmas.TensorCat.PointedSkelCutNets
import Canon.TensorCat.TubeCategory

/-!
# String nets on the annulus with colours in the pointed category of a monoid

In the skeletal pointed category `TensorCat.PointedSkel k A` every morphism is a scalar, so a
slide across the radius does not change a cut net: the space of string nets on the annulus from
`V` to `W` is the direct sum, over the objects `X`, of the spaces of morphisms
`X ⊗ V ⟶ W ⊗ X` (`TensorCat.Tube.slide_pointedSkel`, `homEquivPointedSkel`). Over a field its
dimension is the number of labels `x` with `x * v = w * x`
(`TensorCat.Tube.finrank_hom_pointedSkel`): for a group, the number of elements that conjugate
`v` to `w`. The nets `TensorCat.Tube.pointedNet` with one strand and the scalar `1` compose by
multiplying the labels of their strands.
-/

universe w u

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory DirectSum PointedSkel

namespace Tube

section Ring

variable {k : Type w} [CommRing k] {A : Type u} [Monoid A]

/-- In the skeletal pointed category of a monoid there is no slide but zero: a morphism between
two objects with different labels is zero, and a scalar commutes with every cut net. -/
theorem slide_pointedSkel (V W : PointedSkel k A) : slide k V W = ⊥ := by
  classical
  exact span_slides_eq_bot V W

/-- The space of string nets on the annulus in the skeletal pointed category of a monoid is the
direct sum of the spaces of cut nets. -/
def homEquivPointedSkel (V W : PointedSkel k A) :
    Hom k V W ≃ₗ[k] ⨁ X : PointedSkel k A, (X ⊗ V ⟶ W ⊗ X) :=
  Submodule.quotEquivOfEqBot _ (slide_pointedSkel V W)

end Ring

section Field

variable {k : Type w} [Field k] {A : Type u} [Monoid A]

/-- The dimension of the space of string nets on the annulus from `V` to `W` in the skeletal
pointed category of a finite monoid: the number of labels `x` with `x * v = w * x`. -/
theorem finrank_hom_pointedSkel [Fintype A] [DecidableEq A] (V W : PointedSkel k A) :
    Module.finrank k (Hom k V W) = Fintype.card {x : A // x * V.as = W.as * x} :=
  finrank_cutNets_quotient V W (slide_pointedSkel V W)

/-- The space of string nets on the annulus in the skeletal pointed category of a finite
monoid has finite dimension. -/
instance finite_hom_pointedSkel [Finite A] (V W : PointedSkel k A) :
    Module.Finite k (Hom k V W) := by
  classical
  have : Finite (PointedSkel k A) :=
    Finite.of_injective (fun X : PointedSkel k A => X.as) fun X Y h => by
      cases X; cases Y; cases h; rfl
  exact Module.Finite.equiv (homEquivPointedSkel V W).symm

/-- The net on the annulus in the skeletal pointed category with the strand `x` across the
radius and the scalar `1` in the rectangle, from the point `v` to the point `w`, for labels
with `x * v = w * x`. -/
def pointedNet {v w x : A} (h : x * v = w * x) :
    Hom k (⟨v⟩ : PointedSkel k A) (⟨w⟩ : PointedSkel k A) :=
  mk k (⟨x⟩ : PointedSkel k A) (ofScalar h 1)

/-- The composite of the nets with the strands `x` and `y` across the radius and the scalar `1` in
the rectangle is the net with the strand `y * x` and the scalar `1`. -/
theorem pointedNet_comp {u v w x y : A} (h : x * u = v * x) (h' : y * v = w * y) :
    comp k _ _ _ (pointedNet (k := k) h) (pointedNet h') =
      pointedNet (k := k) (show y * x * u = w * (y * x) by
        rw [mul_assoc, h, ← mul_assoc, h', mul_assoc]) := by
  rw [pointedNet, pointedNet, comp_mk_mk]
  exact congrArg (mk k _) (hom_ext (by simp))

/-- The net with the strand `1` across the radius and the scalar `1` in the rectangle is the
identity net of the point `v`. -/
theorem pointedNet_one (v : A) :
    pointedNet (k := k) (show 1 * v = v * 1 by rw [one_mul, mul_one]) = id k (⟨v⟩ : PointedSkel k A) := by
  rw [pointedNet, id]
  exact congrArg (mk k _) (hom_ext (by simp))

/-- The net `pointedNet h` depends only on the label of the strand across the radius: equal labels
give equal nets. -/
theorem pointedNet_congr {v w x x' : A} (hx : x = x') (h : x * v = w * x) :
    pointedNet (k := k) h = pointedNet (k := k) (show x' * v = w * x' by rw [← hx]; exact h) := by
  subst hx
  rfl

end Field

end Tube


end TensorCat
