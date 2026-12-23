/-
The algebraic input of the state sum of modified 6j-symbols.
-/
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Systems of 6j-symbols

The invariance of the state sum of modified 6j-symbols uses the category only through the data
and laws collected in `RelativeModular.SixJSystem`. Colours sit on directed edges, `flip` reverses
an edge, and the colours `x, y, z` of the edges `u → v → w → u` of an oriented triangle give a
space of vectors. All these spaces lie in one module `Vec`, so that no transport along equalities
of colours is needed: a pairing and a family of dual vectors are given for every three colours.

A positively ordered tetrahedron has the four faces `RelativeModular.faceFrame`, oriented as its
boundary, each with a first vertex. Its symbol is multilinear in one vector for each face. The
laws are the invariance under the rotations of the tetrahedron, the Biedenharn–Elliott identity,
the orthonormality relation and the multiplicative law of the weight.

## Main definitions

* `RelativeModular.faceFrame`: the faces of an ordered tetrahedron.
* `RelativeModular.setEdge`: the change of the colour of one edge.
* `RelativeModular.SixJSystem`: the data and laws.
-/

open scoped TensorProduct

namespace RelativeModular

universe u₁ u₂ w₁ w

/-- The vertices of the face opposite to `a` in a positively ordered tetrahedron, in the order of
the boundary orientation. -/
def faceFrame : Fin 4 → Fin 3 → Fin 4 :=
  ![![1, 2, 3], ![0, 3, 2], ![0, 1, 3], ![0, 2, 1]]

/-- The colours `c` with the edge from `p` to `q` recoloured by `x`, read backwards by `flip`. -/
def setEdge {K V : Type*} [DecidableEq V] (flip : K → K) (c : V → V → K) (p q : V) (x : K)
    (a b : V) : K :=
  if a = p ∧ b = q then x else if a = q ∧ b = p then flip x else c a b

/-- The data and laws of 6j-symbols that make their state sums invariants. -/
structure SixJSystem (k : Type w) [Field k] (G : Type w₁) [AddCommGroup G] (X : Set G) where
  /-- The colours of directed edges. -/
  Colour : Type u₁
  /-- The colour of the reversed edge. -/
  flip : Colour → Colour
  /-- Reversing twice changes nothing. -/
  flip_flip : Function.Involutive flip
  /-- The degree of a colour. -/
  deg : Colour → G
  /-- The reversed edge has the opposite degree. -/
  deg_flip : ∀ x, deg (flip x) = -deg x
  /-- Colours have generic degrees. -/
  deg_notMem : ∀ x, deg x ∉ X
  /-- The modified dimension. -/
  dim : Colour → k
  /-- The weight of the edges of the link. -/
  weight : Colour → k
  /-- The dimension does not depend on the direction. -/
  dim_flip : ∀ x, dim (flip x) = dim x
  /-- The weight does not depend on the direction. -/
  weight_flip : ∀ x, weight (flip x) = weight x
  /-- The dimension is not zero. -/
  dim_ne_zero : ∀ x, dim x ≠ 0
  /-- The finite sets of colours over which an edge of the given degree is summed. -/
  IsSystem : G → Finset Colour → Prop
  /-- A set for a degree has colours of that degree. -/
  deg_eq : ∀ {g S}, IsSystem g S → ∀ x ∈ S, deg x = g
  /-- Every generic degree has such a set. -/
  exists_isSystem : ∀ g, g ∉ X → ∃ S, IsSystem g S
  /-- The reversed colours form a set for the opposite degree. -/
  isSystem_flip : ∀ {g S}, IsSystem g S → IsSystem (-g) (S.map ⟨flip, flip_flip.injective⟩)
  /-- The module containing the vectors of all triangles. -/
  Vec : Type (max u₁ u₂)
  /-- Vectors can be added. -/
  [addCommGroup : AddCommGroup Vec]
  /-- Vectors can be scaled. -/
  [module : Module k Vec]
  /-- The change of the first vertex `u` of a triangle `u → v → w → u` to `v`. -/
  rot : Vec ≃ₗ[k] Vec
  /-- Three changes lead back. -/
  rot_rot_rot : ∀ v, rot (rot (rot v)) = v
  /-- The pairing of the vectors of `u → v → w → u`, coloured `x, y, z`, with those of the
  opposite triangle `u → w → v → u`. -/
  pairing : Colour → Colour → Colour → Vec →ₗ[k] Vec →ₗ[k] k
  /-- The number of dual vectors of three colours. -/
  rank : Colour → Colour → Colour → ℕ
  /-- The dual vectors of a triangle. -/
  vec : ∀ x y z, Fin (rank x y z) → Vec
  /-- The dual vectors of the opposite triangle. -/
  covec : ∀ x y z, Fin (rank x y z) → Vec
  /-- The vectors are dual. -/
  pairing_vec : ∀ x y z r s, pairing x y z (vec x y z r) (covec x y z s) = if r = s then 1 else 0
  /-- The pairing is symmetric. -/
  pairing_swap : ∀ x y z u v, pairing (flip z) (flip y) (flip x) v u = pairing x y z u v
  /-- The pairing does not depend on the first vertex. -/
  pairing_rot : ∀ x y z u v, pairing y z x (rot u) (rot.symm v) = pairing x y z u v
  /-- The pairing sees only the spans of the dual vectors. -/
  pairing_expand : ∀ x y z u v,
    ∑ r, pairing x y z u (covec x y z r) * pairing x y z (vec x y z r) v = pairing x y z u v
  /-- The number of dual vectors does not depend on the first vertex. -/
  rank_rot : ∀ x y z, rank y z x = rank x y z
  /-- The number of dual vectors is the same for the opposite triangle. -/
  rank_swap : ∀ x y z, rank (flip z) (flip y) (flip x) = rank x y z
  /-- The degrees around a triangle with non-zero space add up to zero. -/
  deg_add_eq_zero : ∀ {x y z}, rank x y z ≠ 0 → deg x + deg y + deg z = 0
  /-- The contraction does not depend on the side that comes first. -/
  copairing_swap : ∀ x y z,
    ∑ r, vec (flip z) (flip y) (flip x) r ⊗ₜ[k] covec (flip z) (flip y) (flip x) r =
      ∑ r, covec x y z r ⊗ₜ[k] vec x y z r
  /-- The contraction does not depend on the first vertex. -/
  copairing_rot : ∀ x y z, ∑ r, vec y z x r ⊗ₜ[k] covec y z x r =
    ∑ r, rot (vec x y z r) ⊗ₜ[k] rot.symm (covec x y z r)
  /-- The symbol of a positively ordered tetrahedron, one vector for each `faceFrame`. -/
  symbol : (Fin 4 → Fin 4 → Colour) → MultilinearMap k (fun _ : Fin 4 => Vec) k
  /-- The symbol sees only the colours of the edges between different vertices. -/
  symbol_congr : ∀ e e' : Fin 4 → Fin 4 → Colour, (∀ a b, a ≠ b → e a b = e' a b) →
    symbol e = symbol e'
  /-- The rotations of the tetrahedron keep the symbol. -/
  symbol_relabel : ∀ (e : Fin 4 → Fin 4 → Colour), (∀ a b, a ≠ b → e b a = flip (e a b)) →
    ∀ (σ : Equiv.Perm (Fin 4)) (n : Fin 4 → Fin 3),
      (∀ a j, σ (faceFrame a j) = faceFrame (σ a) (j + n a)) → ∀ v : Fin 4 → Vec,
        (symbol fun a b => e (σ a) (σ b)) (fun a => rot^[n a] (v (σ a))) = symbol e v
  /-- The Biedenharn–Elliott identity: two tetrahedra with the common face `0, 2, 4` against
  three tetrahedra around the edge from `1` to `3`. -/
  biedenharnElliott : ∀ (c : Fin 5 → Fin 5 → Colour), (∀ a b, a ≠ b → c b a = flip (c a b)) →
    ∀ {g : G} {S : Finset Colour}, IsSystem g S → deg (c 1 2) + deg (c 2 3) = g →
      ∀ A B C D E F : Vec,
        ∑ r : Fin (rank (c 0 2) (c 2 4) (c 4 0)),
          (symbol fun a b => c (![0, 2, 3, 4] a) (![0, 2, 3, 4] b))
              ![A, B, vec _ _ _ r, C] *
            (symbol fun a b => c (![0, 1, 2, 4] a) (![0, 1, 2, 4] b))
              ![D, covec _ _ _ r, E, F] =
        ∑ j ∈ S, dim j * ∑ r : Fin (rank (c 1 2) (c 2 3) (flip j)),
          ∑ y : Fin (rank (c 0 1) j (c 3 0)), ∑ z : Fin (rank j (c 3 4) (c 4 1)),
          (symbol fun a b => setEdge flip c 1 3 j (![0, 1, 2, 3] a) (![0, 1, 2, 3] b))
              ![vec _ _ _ r, C, vec _ _ _ y, F] *
            (symbol fun a b => setEdge flip c 1 3 j (![0, 1, 3, 4] a) (![0, 1, 3, 4] b))
              ![vec _ _ _ z, B, E, covec _ _ _ y] *
            (symbol fun a b => setEdge flip c 1 3 j (![1, 2, 3, 4] a) (![1, 2, 3, 4] b))
              ![A, covec _ _ _ z, D, covec _ _ _ r]
  /-- The orthonormality relation: two tetrahedra glued along the two faces at the summed edge
  from `1` to `3`, with the colours `e`, `e'` on the two copies of the edge from `0` to `2`. -/
  orthonormality : ∀ (c : Fin 4 → Fin 4 → Colour), (∀ a b, a ≠ b → c b a = flip (c a b)) →
    ∀ {g g₀ : G} {S S₀ : Finset Colour}, IsSystem g S → IsSystem g₀ S₀ →
      deg (c 1 2) + deg (c 2 3) = g → ∀ e ∈ S₀, ∀ e' ∈ S₀, ∀ [Decidable (e = e')],
        ∀ A A' B B' : Vec,
          ∑ j ∈ S, dim j * ∑ r : Fin (rank (c 1 2) (c 2 3) (flip j)),
            ∑ y : Fin (rank (c 0 1) j (c 3 0)),
              symbol (setEdge flip (setEdge flip c 0 2 e) 1 3 j)
                  ![vec _ _ _ r, A, vec _ _ _ y, B] *
                (symbol fun a b => setEdge flip (setEdge flip c 0 2 e') 1 3 j
                    (![0, 1, 3, 2] a) (![0, 1, 3, 2] b))
                  ![covec _ _ _ r, A', B', covec _ _ _ y] =
          if e = e' then (dim e)⁻¹ * pairing (c 0 3) (c 3 2) (flip e) A A' *
            pairing e (c 2 1) (c 1 0) B B' else 0
  /-- The weight is multiplicative. -/
  weight_fusion : ∀ {g₁ g₂ : G} {S₁ S₂ : Finset Colour}, IsSystem g₁ S₁ → IsSystem g₂ S₂ →
    ∀ x, deg x = g₁ + g₂ →
      ∑ l ∈ S₁, ∑ m ∈ S₂, weight l * weight m * (rank l m (flip x) : k) = weight x
  /-- The colours that occur in states with non-zero contributions. -/
  Good : Colour → Prop
  /-- A colour of non-zero weight occurs. -/
  good_of_weight_ne_zero : ∀ {x}, weight x ≠ 0 → Good x
  /-- The direction does not matter. -/
  good_flip : ∀ {x}, Good x → Good (flip x)
  /-- An edge next to a good one in a triangle with non-zero space is good. -/
  good_of_rank_ne_zero : ∀ {x y z}, Good x → rank x y z ≠ 0 → Good y
  /-- A good colour splits into any two generic degrees. -/
  exists_rank_ne_zero : ∀ {g₁ g₂ : G} {S₁ S₂ : Finset Colour}, IsSystem g₁ S₁ →
    IsSystem g₂ S₂ → ∀ {x}, Good x → deg x = g₁ + g₂ →
      ∃ l ∈ S₁, ∃ m ∈ S₂, rank l m (flip x) ≠ 0

variable {k : Type w} [Field k] {G : Type w₁} [AddCommGroup G] {X : Set G}

instance (S : SixJSystem.{u₁, u₂, w₁, w} k G X) : AddCommGroup S.Vec :=
  S.addCommGroup

instance (S : SixJSystem.{u₁, u₂, w₁, w} k G X) : Module k S.Vec :=
  S.module

end RelativeModular
