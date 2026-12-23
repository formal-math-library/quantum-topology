/-
The fusion rules of the metaplectic modular categories with odd parameter.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Dist
import Mathlib.Order.Interval.Finset.Nat

/-!
# Fusion rules of `SO(N)₂` for odd `N`

For an odd integer `N > 1` the modular category `SO(N)₂` has `(N + 7) / 2` simple objects up
to isomorphism: the unit `1`, an invertible object `Z`, objects `Y₁, …, Y_r` with
`r = (N - 1) / 2`, and two objects `X₁`, `X₂`.  This file records their labels and the
decomposition of the tensor product of any two of them.

## Main definitions

* `Metaplectic.Label N hN`, for `hN : Odd N`: the labels `one`, `Z`, `Y i`
  (`1 ≤ i ≤ (N - 1) / 2`), `X 0`, `X 1`.
* `Metaplectic.fusion N a b`: the tensor product of the objects labelled `a` and `b`, as a
  formal sum (a multiset) of labels.
* `Metaplectic.fusionCoeff N a b c`: the multiplicity of `c` in that sum.

Oddness of `N` is an argument of the type of labels, so nothing is said about even `N`, where
`SO(N)₂` has other simple objects and other fusion rules.  The value `N = 1` is allowed: there
are then no `Y i`, and the rules are the multiplication table of the Klein four-group.
-/

namespace Metaplectic

/-- The indices of the objects `Y i`: the natural numbers `i` with `1 ≤ i ≤ (N - 1) / 2`. -/
abbrev IsIndex (N i : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ (N - 1) / 2

/-- The labels of the simple objects of `SO(N)₂` for an odd number `N`: the unit object `one`,
the invertible object `Z`, the objects `Y i` for `1 ≤ i ≤ (N - 1) / 2`, and the two objects
`X 0` and `X 1`, which the sources call `X₁` and `X₂`.

Convention: the cited source takes odd `N > 1`; `N = 1`, outside that range, is allowed too, with no `Y`; `X 0`, `X 1` are X₁, X₂.

See more: ardonne-cheng-rowell-wang-metaplectic p.3 -/
inductive Label (N : ℕ) (hN : Odd N) : Type
  | one : Label N hN
  | Z : Label N hN
  | Y (i : ℕ) (hi : IsIndex N i) : Label N hN
  | X (a : Fin 2) : Label N hN

open Label

/-- Equality of labels is decidable. -/
instance Label.decidableEq (N : ℕ) (hN : Odd N) : DecidableEq (Label N hN)
  | .one, .one | .Z, .Z => isTrue rfl
  | .Y i _, .Y j _ => decidable_of_iff (i = j) (by simp)
  | .X a, .X b => decidable_of_iff (a = b) (by simp)
  | .one, .Z | .one, .Y _ _ | .one, .X _ | .Z, .one | .Z, .Y _ _ | .Z, .X _ => isFalse (by simp)
  | .Y _ _, .one | .Y _ _, .Z | .Y _ _, .X _ | .X _, .one | .X _, .Z | .X _, .Y _ _ =>
    isFalse (by simp)

/-- The distinguished label `0` is the label `one` of the unit object. -/
instance Label.instZero (N : ℕ) (hN : Odd N) : Zero (Label N hN) :=
  ⟨one⟩

/-- The object `Y m` as a formal sum of labels: the single label `Y m` when `m` is an index,
and the empty sum when it is not. -/
def yOf (N m : ℕ) {hN : Odd N} : Multiset (Label N hN) :=
  if h : IsIndex N m then {Y m h} else 0

/-- The formal sum of all the objects `Y i`, each once. -/
def allY (N : ℕ) {hN : Odd N} : Multiset (Label N hN) :=
  ∑ m ∈ Finset.Icc 1 ((N - 1) / 2), yOf N m

instance Label.fintype (N : ℕ) (hN : Odd N) : Fintype (Label N hN) where
  elems := {one, Z, X 0, X 1} ∪ (Finset.range N.succ).biUnion fun m => (yOf N m).toFinset
  complete l := by
    cases l with
    | one => simp
    | Z => simp
    | X a =>
      have h : a = 0 ∨ a = 1 := by omega
      rcases h with rfl | rfl <;> simp
    | Y i hi =>
      have hlt : i < N.succ :=
        Nat.lt_succ_of_le ((hi.2.trans (Nat.div_le_self _ _)).trans (Nat.sub_le _ _))
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hlt, ?_⟩)
      rw [yOf, dif_pos hi]
      simp

/-- The decomposition of the tensor product of two simple objects of `SO(N)₂`, `N` odd, as
a formal sum of labels, each label occurring as often as the corresponding simple object
occurs as a direct summand:

* `one ⊗ b = b` and `a ⊗ one = a`;
* `Z ⊗ Z = one`, `Z ⊗ Y i = Y i = Y i ⊗ Z`, and `Z ⊗ X a = X a ⊗ Z` is the other one of the
  two objects `X 0`, `X 1`;
* `X a ⊗ X a = one + ∑ Y i` and `X a ⊗ X b = Z + ∑ Y i` for `a ≠ b`;
* `Y i ⊗ Y i = one + Z + Y (min (2 i) (N - 2 i))` and, for `i ≠ j`,
  `Y i ⊗ Y j = Y (min (i + j) (N - i - j)) + Y |i - j|`;
* `X a ⊗ Y i = X 0 + X 1 = Y i ⊗ X a`.

The sources list the rules up to the order of the factors and leave out the last one; both
are forced, because every one of these objects is its own dual. -/
def fusion (N : ℕ) {hN : Odd N} : Label N hN → Label N hN → Multiset (Label N hN)
  | .one, b => {b}
  | a, .one => {a}
  | .Z, .Z => {one}
  | .Z, .Y i hi => {Y i hi}
  | .Y i hi, .Z => {Y i hi}
  | .Z, .X a => {X (1 - a)}
  | .X a, .Z => {X (1 - a)}
  | .X a, .X b => if a = b then one ::ₘ allY N else Z ::ₘ allY N
  | .X _, .Y _ _ => {X 0, X 1}
  | .Y _ _, .X _ => {X 0, X 1}
  | .Y i _, .Y j _ =>
      if i = j then {one, Z} + yOf N (min (2 * i) (N - 2 * i))
      else yOf N (min (i + j) (N - i - j)) + yOf N (Nat.dist i j)

/-- The fusion rules of `SO(N)₂` for odd `N`: `fusionCoeff N a b c` is the multiplicity of
the simple object labelled `c` in the tensor product of those labelled `a` and `b`, read
off from the decomposition `fusion N a b`.

Convention: what the sources leave implicit is filled in: `one` is the unit, products are commutative, and an `X` times a `Y`, which they do not list, is `X 0 + X 1`, as Frobenius reciprocity forces; at `N = 1`, outside their range, the same rules give the Klein four-group.

See more: ardonne-cheng-rowell-wang-metaplectic p.3
See more: gustafson-rowell-ruan-metaplectic-property-f p.4 -/
def fusionCoeff (N : ℕ) {hN : Odd N} (a b c : Label N hN) : ℕ :=
  (fusion N a b).count c

end Metaplectic
