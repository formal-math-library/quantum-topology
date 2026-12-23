import Canon.HigherFusion.FusionTwo.Classification.GrayCat

/-!
# The strict functor laws of a linear Gray category

The clauses on tensoring in a linear Gray category are given on each category of 1-morphisms.
Here they are assembled into equalities of strict linear 2-functors: tensoring with a unit is the
identity 2-functor, tensoring twice is tensoring with the product, and the two sides commute.
-/

universe w u

open CategoryTheory HigherFusion

namespace ShortProofs.FusionTwo

variable {k : Type w} [Field k]

/-- Two strict linear 2-functors with one map of objects and the same functors on the categories
of 1-morphisms are equal, up to transport along that equality of maps of objects. -/
theorem linearTwoFun_heq {B C : LinearTwoCat.{w, u} k} {f g : B → C} {F : LinearTwoFun B C f}
    {G : LinearTwoFun B C g} (hfg : f = g) (h : ∀ x y, HEq (F.map x y) (G.map x y)) :
    HEq F G := by
  subst hfg
  obtain ⟨P, hP, hPid, hPc, hPl, hPr⟩ := F
  obtain ⟨Q, hQ, hQid, hQc, hQl, hQr⟩ := G
  obtain rfl : P = Q := funext fun x => funext fun y => eq_of_heq (h x y)
  rfl

variable {ι : Type} (D : LinearGrayCat.{w, u} k ι)

/-- Tensoring on the left with a unit is the identity 2-functor. -/
theorem left_unit_heq_id (i j : ι) :
    HEq (D.left (l := j) (D.unit i)) (LinearTwoFun.id (D.hom i j)) :=
  linearTwoFun_heq (funext fun a => D.unit_tensor a) fun x y => D.left_unit x y

/-- Tensoring on the right with a unit is the identity 2-functor. -/
theorem right_unit_heq_id (i j : ι) :
    HEq (D.right (i := i) (D.unit j)) (LinearTwoFun.id (D.hom i j)) :=
  linearTwoFun_heq (funext fun a => D.tensor_unit a) fun x y => D.right_unit x y

/-- Tensoring on the left with `b` and then with `a` is tensoring on the left with `a ⊗ b`. -/
theorem left_comp_left_heq {i j l m : ι} (a : D.hom i j) (b : D.hom j l) :
    HEq ((D.left (l := m) b).comp (D.left a)) (D.left (l := m) (D.tensor a b)) :=
  linearTwoFun_heq (funext fun c => (D.tensor_assoc a b c).symm) fun x y => D.left_tensor a b x y

/-- Tensoring on the right with `a` and then with `b` is tensoring on the right with `a ⊗ b`. -/
theorem right_comp_right_heq {i j l m : ι} (a : D.hom j l) (b : D.hom l m) :
    HEq ((D.right (i := i) a).comp (D.right b)) (D.right (i := i) (D.tensor a b)) :=
  linearTwoFun_heq (funext fun c => D.tensor_assoc c a b) fun x y => D.right_tensor a b x y

/-- Tensoring on the left commutes with tensoring on the right. -/
theorem left_comp_right_heq {i j l m : ι} (a : D.hom i j) (b : D.hom l m) :
    HEq ((D.right (i := j) b).comp (D.left a)) ((D.left (l := l) a).comp (D.right b)) :=
  linearTwoFun_heq (funext fun c => (D.tensor_assoc a c b).symm) fun x y => D.left_right a b x y

end ShortProofs.FusionTwo
