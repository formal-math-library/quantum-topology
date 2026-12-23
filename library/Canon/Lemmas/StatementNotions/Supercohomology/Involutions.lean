import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Values

/-!
# Central endomorphisms of order two in linear Gray categories

Endomorphisms `κ i` of order two of the objects of a linear Gray category which commute with all
morphisms between these, and the two tensor products of a 1-morphism with them.

## Main definitions

* `StatementNotions.Involutions`: the endomorphisms.
* `StatementNotions.Involutions.after`, `StatementNotions.Involutions.before`: the tensor products.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace StatementNotions

open FurtherProofs GrayWords
open UniversalMonoid (word word_comp word_eqToHom)

variable {k : Type w} [Field k] {ι : Type} {i j l : ι}

section Rename

variable {B C : LinearTwoCat.{w, u} k} {a b a' b' : B}

/-- Renaming the ends of a 1-morphism does not change its word. -/
theorem word_rename (h : a' = a) (f : a ⟶ b) (h' : b = b') :
    word (eqToHom h ≫ f ≫ eqToHom h') = word f := by
  rw [word_comp, word_comp, word_eqToHom, word_eqToHom, one_mul, mul_one]

/-- The word of the value of a functor at a renamed 1-morphism. -/
theorem word_map_rename {G : B → C} (Φ : LinearTwoFun B C G) (h : a' = a) (f : a ⟶ b)
    (h' : b = b') :
    word ((Φ.map a' b').obj (eqToHom h ≫ f ≫ eqToHom h')) = word ((Φ.map a b).obj f) := by
  subst h h'
  rw [eqToHom_refl, eqToHom_refl, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id]

end Rename

variable {D : LinearGrayCat.{w, u} k ι}

theorem word_left_congr {a b : D.hom i j} (h : a = b) {x y : D.hom j l} (f : x ⟶ y) :
    word (((D.left a).map x y).obj f) = word (((D.left b).map x y).obj f) := by
  subst h; rfl

theorem word_right_congr {a b : D.hom j l} (h : a = b) {x y : D.hom i j} (f : x ⟶ y) :
    word (((D.right a).map x y).obj f) = word (((D.right b).map x y).obj f) := by
  subst h; rfl

variable (D) in
/-- Endomorphisms `κ i` of order two of the objects of a linear Gray category, which commute with
all morphisms between the objects. -/
structure Involutions where
  /-- The endomorphisms. -/
  kappa (i : ι) : D.hom i i
  mul_self (i : ι) : D.tensor (kappa i) (kappa i) = D.unit i
  comm {i j : ι} (x : D.hom i j) : D.tensor (kappa i) x = D.tensor x (kappa j)

namespace Involutions

variable (K : Involutions D)

theorem left_comm (a : D.hom i j) (x : D.hom j l) :
    D.tensor a (D.tensor (K.kappa j) x) = D.tensor (K.kappa i) (D.tensor a x) := by
  rw [← D.tensor_assoc, ← K.comm, D.tensor_assoc]

variable {x y z : D.hom i j} (f : x ⟶ y) (g : y ⟶ z)

/-- The 1-morphism `f ⊗ κ`, as one from `κ ⊗ x` to `κ ⊗ y`. -/
abbrev after : D.tensor (K.kappa i) x ⟶ D.tensor (K.kappa i) y :=
  eqToHom (K.comm x) ≫ ((D.right (K.kappa j)).map x y).obj f ≫ eqToHom (K.comm y).symm

/-- The 1-morphism `κ ⊗ f`. -/
abbrev before : D.tensor (K.kappa i) x ⟶ D.tensor (K.kappa i) y :=
  ((D.left (K.kappa i)).map x y).obj f

theorem word_after : word (K.after f) = word (((D.right (K.kappa j)).map x y).obj f) :=
  word_rename _ _ _

theorem after_comp : K.after f ≫ K.after g = K.after (f ≫ g) := by
  refine UniversalMonoid.word_injective ?_
  simp only [word_comp, word_eqToHom, LinearTwoFun.map_comp, one_mul, mul_one]

theorem before_comp : K.before f ≫ K.before g = K.before (f ≫ g) :=
  ((D.left (K.kappa i)).map_comp f g).symm

theorem word_after_after : word (((D.right (K.kappa j)).map _ _).obj (K.after f)) = word f :=
  (word_map_rename _ _ _ _).trans ((word_tensor_right D _ _ f).trans
    ((word_right_congr (K.mul_self j) f).trans (word_unit_right D f)))

theorem word_before_before : word (((D.left (K.kappa i)).map _ _).obj (K.before f)) = word f :=
  (word_tensor_left D _ _ f).trans ((word_left_congr (K.mul_self i) f).trans (word_unit_left D f))

theorem word_before_after : word (((D.right (K.kappa j)).map _ _).obj (K.before f)) =
    word (((D.left (K.kappa i)).map _ _).obj (K.after f)) :=
  ((word_map_rename _ _ _ _).trans (word_left_right D _ _ f)).symm

theorem word_right_after (a : D.hom j l) :
    word (((D.right a).map _ _).obj (K.after f)) = word (K.after (((D.right a).map x y).obj f)) :=
  (word_map_rename _ _ _ _).trans ((word_tensor_right D _ a f).trans
    ((word_right_congr (K.comm a) f).trans ((word_tensor_right D a _ f).symm.trans
      (K.word_after _).symm)))

theorem word_right_before (a : D.hom j l) :
    word (((D.right a).map _ _).obj (K.before f)) = word (K.before (((D.right a).map x y).obj f)) :=
  (word_left_right D _ a f).symm

theorem word_left_after (a : D.hom l i) {x y : D.hom i j} (f : x ⟶ y) :
    word (((D.left a).map _ _).obj (K.after f)) = word (K.after (((D.left a).map x y).obj f)) :=
  (word_map_rename _ _ _ _).trans ((word_left_right D a _ f).trans (K.word_after _).symm)

theorem word_left_before (a : D.hom l i) {x y : D.hom i j} (f : x ⟶ y) :
    word (((D.left a).map _ _).obj (K.before f)) = word (K.before (((D.left a).map x y).obj f)) :=
  (word_tensor_left D a _ f).trans ((word_left_congr (K.comm a).symm f).trans
    (word_tensor_left D _ a f).symm)

end Involutions

end StatementNotions
