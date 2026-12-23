import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Values

/-!
# Words of 1-morphisms

Strict functors of linear 2-categories act on the universal monoid of 1-morphisms, in which no
equality of ends has to be mentioned.  In particular the objects of a linear Gray category act.

## Main definitions

* `StatementNotions.mapWord Φ`: the action of a strict functor.
* `StatementNotions.leftWord D a`, `StatementNotions.rightWord D b`: tensoring with an object.
-/

universe w u

open CategoryTheory HigherFusion

namespace StatementNotions

open FurtherProofs
open UniversalMonoid (word word_comp word_id word_eqToHom hom_ext)

variable {k : Type w} [Field k]

section

variable {B C : LinearTwoCat.{w, u} k} {G : B → C} (Φ : LinearTwoFun B C G)

/-- The action of a strict functor on words of 1-morphisms. -/
def mapWord : UniversalMonoid B →* UniversalMonoid C :=
  UniversalMonoid.lift (fun f => word ((Φ.map _ _).obj f))
    (fun f g => by rw [Φ.map_comp, word_comp]) (fun a => by rw [Φ.map_id, word_id])

theorem mapWord_word {a b : B} (f : a ⟶ b) : mapWord Φ (word f) = word ((Φ.map a b).obj f) := rfl

end

variable {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l m : ι}

/-- Tensoring with an object on the left. -/
def leftWord (a : D.hom i j) : UniversalMonoid (D.hom j l) →* UniversalMonoid (D.hom i l) :=
  mapWord (D.left a)

theorem leftWord_word (a : D.hom i j) {x y : D.hom j l} (f : x ⟶ y) :
    leftWord D a (word f) = word (((D.left a).map x y).obj f) := rfl

/-- Tensoring with an object on the right. -/
def rightWord (b : D.hom j l) : UniversalMonoid (D.hom i j) →* UniversalMonoid (D.hom i l) :=
  mapWord (D.right b)

theorem rightWord_word (b : D.hom j l) {x y : D.hom i j} (f : x ⟶ y) :
    rightWord D b (word f) = word (((D.right b).map x y).obj f) := rfl

theorem leftWord_tensor (a : D.hom i j) (b : D.hom j l) (x : UniversalMonoid (D.hom l m)) :
    leftWord D (D.tensor a b) x = leftWord D a (leftWord D b x) :=
  DFunLike.congr_fun (g := (leftWord D a).comp (leftWord D b))
    (hom_ext fun f => (GrayWords.word_tensor_left D a b f).symm) x

theorem rightWord_tensor (a : D.hom j l) (b : D.hom l m) (x : UniversalMonoid (D.hom i j)) :
    rightWord D (D.tensor a b) x = rightWord D b (rightWord D a x) :=
  DFunLike.congr_fun (g := (rightWord D b).comp (rightWord D a))
    (hom_ext fun f => (GrayWords.word_tensor_right D a b f).symm) x

theorem leftWord_rightWord (a : D.hom i j) (b : D.hom l m) (x : UniversalMonoid (D.hom j l)) :
    leftWord D a (rightWord D b x) = rightWord D b (leftWord D a x) :=
  DFunLike.congr_fun (f := (leftWord D a).comp (rightWord D b))
    (g := (rightWord D b).comp (leftWord D a))
    (hom_ext fun f => GrayWords.word_left_right D a b f) x

theorem leftWord_unit (x : UniversalMonoid (D.hom i j)) : leftWord D (D.unit i) x = x :=
  DFunLike.congr_fun (g := MonoidHom.id _) (hom_ext fun f => GrayWords.word_unit_left D f) x

theorem rightWord_unit (x : UniversalMonoid (D.hom i j)) : rightWord D (D.unit j) x = x :=
  DFunLike.congr_fun (g := MonoidHom.id _) (hom_ext fun f => GrayWords.word_unit_right D f) x

end StatementNotions
