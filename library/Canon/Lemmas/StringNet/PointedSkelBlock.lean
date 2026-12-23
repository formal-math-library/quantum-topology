import Canon.Lemmas.StringNet.BlockMap
import Canon.Lemmas.StringNet.PointedSkel

/-!
# Scalars of block maps in the pointed category of a group

In the pointed category `TensorCat.PointedSkel k A` of a group every morphism is a scalar. This
file gives the scalars of the transports and comparisons of list tensor products and of block
maps.

## Main results

* `StringNet.blockMap_val`: the scalar of a block map is the product of the scalars of the
  morphisms out of the blocks.
-/

universe w u

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

variable {k : Type w} [Field k] {A : Type u} [Group A] {L : Type*} {L' : Type*}

omit [Group A] in
/-- The scalar of a composite of isomorphisms of the pointed category is the product of the
scalars. -/
theorem trans_hom_val {X Y Z : PointedSkel k A} (e : X ≅ Y) (e' : Y ≅ Z) :
    (e ≪≫ e').hom.1 = e.hom.1 * e'.hom.1 := rfl

omit [Group A] in
/-- The isomorphism of an equality of objects of the pointed category has scalar `1`. -/
theorem eqToIso_hom_val {X Y : PointedSkel k A} (h : X = Y) : (eqToIso h).hom.1 = 1 := by
  subst h
  rfl

/-- In the pointed category the transport of a list tensor product along an equality of lists
has scalar `1`. -/
theorem castIso_hom_val (B : L → PointedSkel k A) {l l' : List L} (h : l = l') :
    (castIso B h).hom.1 = 1 := by
  subst h
  rfl

/-- In the pointed category the comparison of the tensor product of a concatenation with the
tensor product of the two products has scalar `1`. -/
theorem appIso_hom_val (B : L → PointedSkel k A) (l l' : List L) :
    (appIso B l l').hom.1 = 1 := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

/-- In the pointed category the scalar of a block map is the product of the scalars of the
morphisms out of the blocks. -/
theorem blockMap_val {B : L → PointedSkel k A} {B' : L' → PointedSkel k A} (s : L' → List L)
    (g : ∀ x, listObj B (s x) ⟶ B' x) (l : List L') :
    (blockMap s g l).1 = (l.map fun x => (g x).1).prod := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [blockMap_cons, appIso_hom_val, ih]

end StringNet
