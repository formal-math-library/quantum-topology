import Canon.Lemmas.Quantum.PauliString
import Canon.Lemmas.Quantum.LocalOperator
import Canon.Lemmas.Quantum.ErrorCorrection
import Canon.Lemmas.Quantum.GroundSpace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The code space of the toric code

The toric code on the `L × L` square lattice on the torus has one qubit on each edge
`ZMod L × ZMod L × Fin 2`. Its vertex operator at a vertex `s` is the `x`-string of the star of
`s`, the bit pattern `starVec L s` of the four edges at `s`, and its face operator at a face `p`
is the `z`-string of the boundary `faceVec L p` of `p`. This file studies these strings and the
Hamiltonian `-J_e ∑ X(star s) - J_m ∑ Z(∂p)` that they build. It is stated for the strings
themselves, so that it does not depend on the definition of the toric code operators.

## Contents

* Mod 2 cohomology of the lattice: a cocycle whose sums along one row of horizontal edges and one
  column of vertical edges vanish is a coboundary; a cocycle supported on fewer than `L` edges is
  a coboundary; each of the four cohomology classes has a representative that avoids a given set
  of fewer than `L` edges.
* Stars and boundaries: an edge lies in the stars of its two ends and in the boundaries of the two
  faces on its sides, and a star and a boundary share an even number of edges.
* The vectors fixed by all star and boundary strings are spanned by the indicator vectors of the
  four cohomology classes of cocycles, so they form a space of dimension `4`.
* An operator supported on fewer than `L` edges acts as a scalar on this space, after projecting
  back, and the product of the operators `σᶻ` over the `L` horizontal edges of a row does not.
* For positive couplings the ground space of the Hamiltonian is this space, and the ground energy
  is `-(J_e + J_m) L²`.
-/

namespace ToricCode

section Cocycle

/-! ### Mod 2 cohomology of the square lattice on the torus

Bit patterns on the edges `ZMod L × ZMod L × Fin 2` of the `L × L` square lattice on the torus
are its 1-cochains mod 2. This file proves the facts about them that the toric code needs: a
cocycle whose sums along one row of horizontal edges and one column of vertical edges vanish is a
coboundary; a cocycle supported on fewer than `L` edges is a coboundary; and each of the four
cohomology classes has a representative that avoids a given set of fewer than `L` edges.
-/

variable {L : ℕ} [NeZero L]

/-- The sum of a function over the residues `0, …, L - 1` is its sum over `ZMod L`. -/
theorem sum_range_natCast {A : Type*} [AddCommMonoid A] (g : ZMod L → A) :
    ∑ i ∈ Finset.range L, g (i : ZMod L) = ∑ x, g x := by
  refine Finset.sum_bij' (fun i _ => (i : ZMod L)) (fun x _ => x.val) ?_ ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_univ _
  · intro x _
    exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro i hi
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)
  · intro x _
    exact ZMod.natCast_zmod_val x
  · intro i _
    rfl

/-- A function on `ZMod L` that is invariant under the shift by `1` is constant. -/
theorem eq_of_shift_invariant {α : Type*} (g : ZMod L → α) (h : ∀ x, g (x + 1) = g x)
    (x : ZMod L) : g x = g 0 := by
  have key : ∀ n : ℕ, g (n : ZMod L) = g 0 := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih => rw [Nat.cast_succ, h, ih]
  rw [← ZMod.natCast_zmod_val x]
  exact key _

/-- The value of `x + 1` in `ZMod L` as a residue. -/
theorem val_add_one (x : ZMod L) : (x + 1).val = (x.val + 1) % L := by
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]

/-- A function on `ZMod L` with values in an abelian group whose sum vanishes is the difference
of a function and its shift by `1`. -/
theorem exists_sub_eq_of_sum_eq_zero {A : Type*} [AddCommGroup A] (g : ZMod L → A)
    (h : ∑ x, g x = 0) : ∃ f : ZMod L → A, ∀ x, f (x + 1) - f x = g x := by
  refine ⟨fun x => ∑ i ∈ Finset.range x.val, g (i : ZMod L), fun x => ?_⟩
  have hx : x.val < L := ZMod.val_lt x
  have hg : g ((x.val : ℕ) : ZMod L) = g x := by rw [ZMod.natCast_zmod_val]
  rcases Nat.lt_or_ge (x.val + 1) L with h1 | h1
  · simp only [val_add_one, Nat.mod_eq_of_lt h1, Finset.sum_range_succ, hg]
    abel
  · have h2 : x.val + 1 = L := le_antisymm hx h1
    have h3 : ∑ i ∈ Finset.range (x.val + 1), g (i : ZMod L) = 0 := by
      rw [h2, sum_range_natCast, h]
    rw [Finset.sum_range_succ, hg] at h3
    simp only [val_add_one, h2, Nat.mod_self, Finset.range_zero, Finset.sum_empty]
    rw [zero_sub, neg_eq_iff_add_eq_zero]
    exact h3

/-- A function on `ZMod L` with values in `ZMod 2` whose sum vanishes is the sum of a function and
its shift by `1`. -/
theorem exists_add_eq_of_sum_eq_zero (g : ZMod L → ZMod 2) (h : ∑ x, g x = 0) :
    ∃ f : ZMod L → ZMod 2, ∀ x, f (x + 1) + f x = g x := by
  obtain ⟨f, hf⟩ := exists_sub_eq_of_sum_eq_zero g h
  exact ⟨f, fun x => by rw [← hf x, ZModModule.sub_eq_add]⟩

/-- A bit pattern on the edges is a cocycle when its sum over the four edges bounding each face
vanishes. -/
def IsCocycle (z : ZMod L × ZMod L × Fin 2 → ZMod 2) : Prop :=
  ∀ x y, z (x, y, 0) + z (x, y + 1, 0) + z (x, y, 1) + z (x + 1, y, 1) = 0

/-- The coboundary of a bit pattern on the vertices: on each edge, the sum of the bits at its two
ends. -/
def coboundary (f : ZMod L × ZMod L → ZMod 2) : ZMod L × ZMod L × Fin 2 → ZMod 2 :=
  fun e => if e.2.2 = 0 then f (e.1 + 1, e.2.1) + f (e.1, e.2.1)
    else f (e.1, e.2.1 + 1) + f (e.1, e.2.1)

/-- The sum of a bit pattern over the horizontal edges of the row `y`. -/
def rowSum (z : ZMod L × ZMod L × Fin 2 → ZMod 2) (y : ZMod L) : ZMod 2 :=
  ∑ x, z (x, y, 0)

/-- The sum of a bit pattern over the vertical edges of the column `x`. -/
def colSum (z : ZMod L × ZMod L × Fin 2 → ZMod 2) (x : ZMod L) : ZMod 2 :=
  ∑ y, z (x, y, 1)

omit [NeZero L] in
/-- The coboundary on a horizontal edge. -/
theorem coboundary_apply_zero (f : ZMod L × ZMod L → ZMod 2) (x y : ZMod L) :
    coboundary f (x, y, 0) = f (x + 1, y) + f (x, y) := by
  simp [coboundary]

omit [NeZero L] in
/-- The coboundary on a vertical edge. -/
theorem coboundary_apply_one (f : ZMod L × ZMod L → ZMod 2) (x y : ZMod L) :
    coboundary f (x, y, 1) = f (x, y + 1) + f (x, y) := by
  simp [coboundary]

omit [NeZero L] in
/-- The coboundary is additive. -/
theorem coboundary_add (f g : ZMod L × ZMod L → ZMod 2) :
    coboundary (f + g) = coboundary f + coboundary g := by
  funext e
  simp only [coboundary, Pi.add_apply]
  split_ifs <;> abel

omit [NeZero L] in
/-- The coboundary of the zero pattern is zero. -/
theorem coboundary_zero : coboundary (0 : ZMod L × ZMod L → ZMod 2) = 0 := by
  funext e
  simp [coboundary]

omit [NeZero L] in
/-- Every coboundary is a cocycle. -/
theorem isCocycle_coboundary (f : ZMod L × ZMod L → ZMod 2) : IsCocycle (coboundary f) := by
  intro x y
  simp only [coboundary_apply_zero, coboundary_apply_one]
  have h : ∀ a b c d : ZMod 2, a + b + (c + d) + (d + b) + (c + a) = 0 := by decide
  exact h _ _ _ _

omit [NeZero L] in
/-- The sum of two cocycles is a cocycle. -/
theorem IsCocycle.add {z w : ZMod L × ZMod L × Fin 2 → ZMod 2} (hz : IsCocycle z)
    (hw : IsCocycle w) : IsCocycle (z + w) := by
  intro x y
  have h1 := hz x y
  have h2 := hw x y
  simp only [Pi.add_apply]
  linear_combination h1 + h2

/-- Row sums are additive. -/
theorem rowSum_add (z w : ZMod L × ZMod L × Fin 2 → ZMod 2) (y : ZMod L) :
    rowSum (z + w) y = rowSum z y + rowSum w y := by
  simp [rowSum, Finset.sum_add_distrib]

/-- Column sums are additive. -/
theorem colSum_add (z w : ZMod L × ZMod L × Fin 2 → ZMod 2) (x : ZMod L) :
    colSum (z + w) x = colSum z x + colSum w x := by
  simp [colSum, Finset.sum_add_distrib]

/-- The row sums of a coboundary vanish. -/
theorem rowSum_coboundary (f : ZMod L × ZMod L → ZMod 2) (y : ZMod L) :
    rowSum (coboundary f) y = 0 := by
  simp only [rowSum, coboundary_apply_zero, Finset.sum_add_distrib]
  rw [Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) (fun x => f (x + 1, y)) (fun x => f (x, y))
    fun x => rfl]
  exact ZModModule.add_self _

/-- The column sums of a coboundary vanish. -/
theorem colSum_coboundary (f : ZMod L × ZMod L → ZMod 2) (x : ZMod L) :
    colSum (coboundary f) x = 0 := by
  simp only [colSum, coboundary_apply_one, Finset.sum_add_distrib]
  rw [Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) (fun y => f (x, y + 1)) (fun y => f (x, y))
    fun y => rfl]
  exact ZModModule.add_self _

/-- The row sums of a cocycle do not depend on the row. -/
theorem IsCocycle.rowSum_eq {z : ZMod L × ZMod L × Fin 2 → ZMod 2} (hz : IsCocycle z)
    (y : ZMod L) : rowSum z y = rowSum z 0 := by
  refine eq_of_shift_invariant (rowSum z) (fun y => ?_) y
  have h : ∑ x, (z (x, y, 0) + z (x, y + 1, 0) + z (x, y, 1) + z (x + 1, y, 1)) = 0 :=
    Finset.sum_eq_zero fun x _ => hz x y
  simp only [Finset.sum_add_distrib] at h
  rw [Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) (fun x => z (x + 1, y, 1))
    (fun x => z (x, y, 1)) fun x => rfl] at h
  have h' : rowSum z y + rowSum z (y + 1) = 0 := by
    simp only [rowSum]
    linear_combination h - ZModModule.add_self (∑ x, z (x, y, 1))
  have h'' := congrArg (fun t => t + rowSum z y) h'
  simp only [zero_add] at h''
  rw [add_comm (rowSum z y), add_assoc, ZModModule.add_self, add_zero] at h''
  exact h''

/-- The column sums of a cocycle do not depend on the column. -/
theorem IsCocycle.colSum_eq {z : ZMod L × ZMod L × Fin 2 → ZMod 2} (hz : IsCocycle z)
    (x : ZMod L) : colSum z x = colSum z 0 := by
  refine eq_of_shift_invariant (colSum z) (fun x => ?_) x
  have h : ∑ y, (z (x, y, 0) + z (x, y + 1, 0) + z (x, y, 1) + z (x + 1, y, 1)) = 0 :=
    Finset.sum_eq_zero fun y _ => hz x y
  simp only [Finset.sum_add_distrib] at h
  rw [Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) (fun y => z (x, y + 1, 0))
    (fun y => z (x, y, 0)) fun y => rfl] at h
  have h' : colSum z x + colSum z (x + 1) = 0 := by
    simp only [colSum]
    linear_combination h - ZModModule.add_self (∑ y, z (x, y, 0))
  have h'' := congrArg (fun t => t + colSum z x) h'
  simp only [zero_add] at h''
  rw [add_comm (colSum z x), add_assoc, ZModModule.add_self, add_zero] at h''
  exact h''

/-- A cocycle whose sums over the horizontal edges of row `0` and over the vertical edges of
column `0` vanish is a coboundary. -/
theorem IsCocycle.exists_eq_coboundary {z : ZMod L × ZMod L × Fin 2 → ZMod 2} (hz : IsCocycle z)
    (hrow : rowSum z 0 = 0) (hcol : colSum z 0 = 0) :
    ∃ f : ZMod L × ZMod L → ZMod 2, z = coboundary f := by
  have hc : ∀ x, ∃ f : ZMod L → ZMod 2, ∀ y, f (y + 1) + f y = z (x, y, 1) := fun x =>
    exists_add_eq_of_sum_eq_zero (fun y => z (x, y, 1)) (by rw [← hcol, ← hz.colSum_eq x]; rfl)
  choose f₁ hf₁ using hc
  set g : ZMod L × ZMod L → ZMod 2 := fun v => f₁ v.1 v.2 with hg
  set w : ZMod L × ZMod L × Fin 2 → ZMod 2 := z + coboundary g with hw
  have hwc : IsCocycle w := hz.add (isCocycle_coboundary g)
  have hw1 : ∀ x y, w (x, y, 1) = 0 := by
    intro x y
    simp only [hw, Pi.add_apply, coboundary_apply_one, hg, hf₁]
    exact ZModModule.add_self _
  have hw0 : ∀ x y, w (x, y, 0) = w (x, 0, 0) := by
    intro x y
    refine eq_of_shift_invariant (fun y => w (x, y, 0)) (fun y => ?_) y
    have h := hwc x y
    rw [hw1, hw1, add_zero, add_zero] at h
    have h' := congrArg (fun t => w (x, y, 0) + t) h
    simp only [add_zero] at h'
    rw [← add_assoc, ZModModule.add_self, zero_add] at h'
    exact h'
  have hsum : ∑ x, w (x, 0, 0) = 0 := by
    have h : rowSum w 0 = 0 := by rw [hw, rowSum_add, hrow, rowSum_coboundary, add_zero]
    exact h
  obtain ⟨k, hk⟩ := exists_add_eq_of_sum_eq_zero (fun x => w (x, 0, 0)) hsum
  have hwk : w = coboundary fun v => k v.1 := by
    funext e
    obtain ⟨x, y, d⟩ := e
    revert d
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [coboundary_apply_zero, hw0, hk]
    · rw [coboundary_apply_one, hw1]
      exact (ZModModule.add_self _).symm
  refine ⟨(fun v => k v.1) + g, ?_⟩
  rw [coboundary_add, ← hwk, hw, add_assoc, ZModModule.add_self, add_zero]

omit [NeZero L] in
/-- For a set of fewer than `L` edges and a coordinate function on the edges with values in
`ZMod L`, some value of the coordinate is taken by no edge of the set. -/
theorem exists_forall_ne_of_card_lt [NeZero L] (S : Finset (ZMod L × ZMod L × Fin 2))
    (hS : S.card < L) (π : ZMod L × ZMod L × Fin 2 → ZMod L) : ∃ v, ∀ e ∈ S, π e ≠ v := by
  by_contra hcon
  push Not at hcon
  have hsurj : Finset.univ ⊆ S.image π := by
    intro v _
    obtain ⟨e, he, hev⟩ := hcon v
    exact Finset.mem_image.mpr ⟨e, he, hev⟩
  have h1 := Finset.card_le_card hsurj
  have h2 := Finset.card_image_le (s := S) (f := π)
  rw [Finset.card_univ, ZMod.card] at h1
  omega

/-- A cocycle that vanishes outside a set of fewer than `L` edges is a coboundary. -/
theorem IsCocycle.exists_eq_coboundary_of_card_lt {z : ZMod L × ZMod L × Fin 2 → ZMod 2}
    (hz : IsCocycle z) (S : Finset (ZMod L × ZMod L × Fin 2)) (hS : S.card < L)
    (hzS : ∀ e, e ∉ S → z e = 0) : ∃ f : ZMod L × ZMod L → ZMod 2, z = coboundary f := by
  obtain ⟨y₁, hy₁⟩ := exists_forall_ne_of_card_lt S hS fun e => e.2.1
  obtain ⟨x₁, hx₁⟩ := exists_forall_ne_of_card_lt S hS fun e => e.1
  refine hz.exists_eq_coboundary ?_ ?_
  · rw [← hz.rowSum_eq y₁]
    exact Finset.sum_eq_zero fun x _ => hzS _ fun h => hy₁ _ h rfl
  · rw [← hz.colSum_eq x₁]
    exact Finset.sum_eq_zero fun y _ => hzS _ fun h => hx₁ _ h rfl

/-- The bit pattern of the horizontal edges that leave the column `x₀` to the right: a loop of
the dual lattice winding once around the torus in the vertical direction. -/
def loopH (x₀ : ZMod L) : ZMod L × ZMod L × Fin 2 → ZMod 2 :=
  fun e => if e.1 = x₀ ∧ e.2.2 = 0 then 1 else 0

/-- The bit pattern of the vertical edges that leave the row `y₀` upwards: a loop of the dual
lattice winding once around the torus in the horizontal direction. -/
def loopV (y₀ : ZMod L) : ZMod L × ZMod L × Fin 2 → ZMod 2 :=
  fun e => if e.2.1 = y₀ ∧ e.2.2 = 1 then 1 else 0

omit [NeZero L] in
/-- The dual loop of horizontal edges is a cocycle. -/
theorem isCocycle_loopH (x₀ : ZMod L) : IsCocycle (loopH x₀) := by
  intro x y
  by_cases h : x = x₀
  · simp only [loopH, h, and_true, if_true, and_false, if_false,
      (by decide : ¬(1 : Fin 2) = 0), add_zero]
    decide
  · simp [loopH, h]

omit [NeZero L] in
/-- The dual loop of vertical edges is a cocycle. -/
theorem isCocycle_loopV (y₀ : ZMod L) : IsCocycle (loopV y₀) := by
  intro x y
  by_cases h : y = y₀
  · simp only [loopV, h, and_true, if_true, and_false, if_false,
      (by decide : ¬(0 : Fin 2) = 1), zero_add]
    decide
  · simp [loopV, h]

/-- The dual loop of horizontal edges meets every row once. -/
theorem rowSum_loopH (x₀ y : ZMod L) : rowSum (loopH x₀) y = 1 := by
  simp [rowSum, loopH]

/-- The dual loop of horizontal edges has no vertical edge. -/
theorem colSum_loopH (x₀ x : ZMod L) : colSum (loopH x₀) x = 0 := by
  simp [colSum, loopH]

/-- The dual loop of vertical edges has no horizontal edge. -/
theorem rowSum_loopV (y₀ y : ZMod L) : rowSum (loopV y₀) y = 0 := by
  simp [rowSum, loopV]

/-- The dual loop of vertical edges meets every column once. -/
theorem colSum_loopV (y₀ x : ZMod L) : colSum (loopV y₀) x = 1 := by
  simp [colSum, loopV]

end Cocycle

section Incidence

/-! ### Stars and boundaries

The star of a vertex `s` is the bit pattern `starVec L s` of the four edges at `s`, and the
boundary of a face `p` is the bit pattern `faceVec L p` of the four edges around `p`. An edge lies
in the stars of its two ends and in the boundaries of the two faces on its sides, and a star and a
boundary share an even number of edges. In terms of Pauli strings: the `x`-string of a star
commutes with the `z`-string of a boundary, a `σᶻ` on an edge anticommutes exactly with the
`x`-strings of the stars of its two ends, and a `σˣ` on an edge anticommutes exactly with the
`z`-strings of the boundaries of the two faces on its sides.
-/

open Quantum

variable (L : ℕ) [NeZero L]

/-- The bit pattern of the four edges that meet the vertex `s`. -/
def starVec (s : ZMod L × ZMod L) : ZMod L × ZMod L × Fin 2 → ZMod 2 :=
  Pi.single (s.1, s.2, 0) 1 + Pi.single (s.1 - 1, s.2, 0) 1 + Pi.single (s.1, s.2, 1) 1 +
    Pi.single (s.1, s.2 - 1, 1) 1

/-- The bit pattern of the four edges that bound the face `p`. -/
def faceVec (p : ZMod L × ZMod L) : ZMod L × ZMod L × Fin 2 → ZMod 2 :=
  Pi.single (p.1, p.2, 0) 1 + Pi.single (p.1, p.2 + 1, 0) 1 + Pi.single (p.1, p.2, 1) 1 +
    Pi.single (p.1 + 1, p.2, 1) 1

/-- The mod 2 dot product of the boundary of a face with a bit pattern is the sum of the pattern
over the four edges of the face. -/
theorem faceVec_dotProduct (p : ZMod L × ZMod L) (z : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    faceVec L p ⬝ᵥ z =
      z (p.1, p.2, 0) + z (p.1, p.2 + 1, 0) + z (p.1, p.2, 1) + z (p.1 + 1, p.2, 1) := by
  simp [faceVec, add_dotProduct, single_dotProduct]

omit [NeZero L] in
/-- The star of a vertex is the coboundary of the indicator of that vertex. -/
theorem starVec_eq_coboundary (s : ZMod L × ZMod L) :
    starVec L s = coboundary (Pi.single s 1) := by
  funext e
  obtain ⟨x, y, d⟩ := e
  revert d
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [starVec, coboundary_apply_zero, Pi.add_apply, Pi.single_apply, Prod.ext_iff,
      eq_sub_iff_add_eq, and_true, (by decide : ¬(0 : Fin 2) = 1), and_false, if_false, add_zero]
    exact add_comm _ _
  · simp only [starVec, coboundary_apply_one, Pi.add_apply, Pi.single_apply, Prod.ext_iff,
      eq_sub_iff_add_eq, and_true, (by decide : ¬(1 : Fin 2) = 0), and_false, if_false, zero_add]
    exact add_comm _ _

/-- A bit pattern is a cocycle if and only if its mod 2 dot product with the boundary of every
face vanishes. -/
theorem isCocycle_iff_faceVec_dotProduct (z : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    IsCocycle z ↔ ∀ p, faceVec L p ⬝ᵥ z = 0 := by
  simp only [faceVec_dotProduct, IsCocycle, Prod.forall]

omit [NeZero L] in
/-- The star of `s` contains the horizontal edge from `(x, y)` to `(x + 1, y)` once for each of
its ends equal to `s`. -/
theorem starVec_apply_zero (s : ZMod L × ZMod L) (x y : ZMod L) :
    starVec L s (x, y, 0) = (if (x + 1, y) = s then 1 else 0) + if (x, y) = s then 1 else 0 := by
  rw [starVec_eq_coboundary, coboundary_apply_zero]
  simp only [Pi.single_apply]

omit [NeZero L] in
/-- The star of `s` contains the vertical edge from `(x, y)` to `(x, y + 1)` once for each of its
ends equal to `s`. -/
theorem starVec_apply_one (s : ZMod L × ZMod L) (x y : ZMod L) :
    starVec L s (x, y, 1) = (if (x, y + 1) = s then 1 else 0) + if (x, y) = s then 1 else 0 := by
  rw [starVec_eq_coboundary, coboundary_apply_one]
  simp only [Pi.single_apply]

omit [NeZero L] in
/-- The boundary of `p` contains the horizontal edge from `(x, y)` to `(x + 1, y)` once for each
of the faces `(x, y)` above it and `(x, y - 1)` below it equal to `p`. -/
theorem faceVec_apply_zero (p : ZMod L × ZMod L) (x y : ZMod L) :
    faceVec L p (x, y, 0) = (if (x, y) = p then 1 else 0) + if (x, y - 1) = p then 1 else 0 := by
  simp only [faceVec, Pi.add_apply, Pi.single_apply, Prod.ext_iff, sub_eq_iff_eq_add, and_true,
    (by decide : ¬(0 : Fin 2) = 1), and_false, if_false, add_zero]

omit [NeZero L] in
/-- The boundary of `p` contains the vertical edge from `(x, y)` to `(x, y + 1)` once for each of
the faces `(x, y)` to its right and `(x - 1, y)` to its left equal to `p`. -/
theorem faceVec_apply_one (p : ZMod L × ZMod L) (x y : ZMod L) :
    faceVec L p (x, y, 1) = (if (x, y) = p then 1 else 0) + if (x - 1, y) = p then 1 else 0 := by
  simp only [faceVec, Pi.add_apply, Pi.single_apply, Prod.ext_iff, sub_eq_iff_eq_add, and_true,
    (by decide : ¬(1 : Fin 2) = 0), and_false, if_false, zero_add]

/-- The star of a vertex and the boundary of a face share an even number of edges. -/
theorem starVec_dotProduct_faceVec (s p : ZMod L × ZMod L) :
    starVec L s ⬝ᵥ faceVec L p = 0 := by
  rw [dotProduct_comm, starVec_eq_coboundary]
  exact (isCocycle_iff_faceVec_dotProduct L _).mp (isCocycle_coboundary _) p

/-- The `x`-string of the star of a vertex commutes with the `z`-string of the boundary of a
face. -/
theorem commute_pauliXString_starVec_pauliZString_faceVec (s p : ZMod L × ZMod L) :
    Commute (pauliXString (starVec L s)) (pauliZString (faceVec L p)) :=
  commute_pauliXString_pauliZString (starVec_dotProduct_faceVec L s p)

omit [NeZero L] in
/-- For `L ≥ 2`, a step of `1` moves every element of `ZMod L`. -/
theorem add_one_ne_self (hL : 2 ≤ L) (x : ZMod L) : x + 1 ≠ x := by
  have : Fact (1 < L) := ⟨hL⟩
  simp

omit [NeZero L] in
/-- For `L ≥ 2`, a step of `-1` moves every element of `ZMod L`. -/
theorem sub_one_ne_self (hL : 2 ≤ L) (x : ZMod L) : x - 1 ≠ x := by
  have : Fact (1 < L) := ⟨hL⟩
  simp

omit [NeZero L] in
/-- For `L ≥ 2`, the horizontal edge from `(x, y)` to `(x + 1, y)` lies in the star of `s` exactly
when `s` is one of its two ends. -/
theorem starVec_apply_zero_eq_zero_iff (hL : 2 ≤ L) (s : ZMod L × ZMod L) (x y : ZMod L) :
    starVec L s (x, y, 0) = 0 ↔ ¬(s = (x, y) ∨ s = (x + 1, y)) := by
  rw [starVec_apply_zero]
  by_cases h1 : s = (x, y)
  · subst h1
    simp [add_one_ne_self L hL x]
  · by_cases h2 : s = (x + 1, y)
    · subst h2
      simp [(add_one_ne_self L hL x).symm]
    · simp [h1, h2, eq_comm]

omit [NeZero L] in
/-- For `L ≥ 2`, the vertical edge from `(x, y)` to `(x, y + 1)` lies in the star of `s` exactly
when `s` is one of its two ends. -/
theorem starVec_apply_one_eq_zero_iff (hL : 2 ≤ L) (s : ZMod L × ZMod L) (x y : ZMod L) :
    starVec L s (x, y, 1) = 0 ↔ ¬(s = (x, y) ∨ s = (x, y + 1)) := by
  rw [starVec_apply_one]
  by_cases h1 : s = (x, y)
  · subst h1
    simp [add_one_ne_self L hL y]
  · by_cases h2 : s = (x, y + 1)
    · subst h2
      simp [(add_one_ne_self L hL y).symm]
    · simp [h1, h2, eq_comm]

omit [NeZero L] in
/-- For `L ≥ 2`, the horizontal edge from `(x, y)` to `(x + 1, y)` lies in the boundary of `p`
exactly when `p` is the face above it or the face below it. -/
theorem faceVec_apply_zero_eq_zero_iff (hL : 2 ≤ L) (p : ZMod L × ZMod L) (x y : ZMod L) :
    faceVec L p (x, y, 0) = 0 ↔ ¬(p = (x, y) ∨ p = (x, y - 1)) := by
  rw [faceVec_apply_zero]
  by_cases h1 : p = (x, y)
  · subst h1
    simp [sub_one_ne_self L hL y]
  · by_cases h2 : p = (x, y - 1)
    · subst h2
      simp [(sub_one_ne_self L hL y).symm]
    · simp [h1, h2, eq_comm]

omit [NeZero L] in
/-- For `L ≥ 2`, the vertical edge from `(x, y)` to `(x, y + 1)` lies in the boundary of `p`
exactly when `p` is the face to its right or the face to its left. -/
theorem faceVec_apply_one_eq_zero_iff (hL : 2 ≤ L) (p : ZMod L × ZMod L) (x y : ZMod L) :
    faceVec L p (x, y, 1) = 0 ↔ ¬(p = (x, y) ∨ p = (x - 1, y)) := by
  rw [faceVec_apply_one]
  by_cases h1 : p = (x, y)
  · subst h1
    simp [sub_one_ne_self L hL x]
  · by_cases h2 : p = (x - 1, y)
    · subst h2
      simp [(sub_one_ne_self L hL x).symm]
    · simp [h1, h2, eq_comm]

/-- A `σᶻ` on an edge commutes with the `x`-string of the star of `s` when the star does not
contain the edge, and anticommutes with it otherwise. -/
theorem pauliXString_starVec_mul_pauliZString_single (s : ZMod L × ZMod L)
    (e : ZMod L × ZMod L × Fin 2) :
    pauliXString (starVec L s) * pauliZString (Pi.single e 1) =
      (if starVec L s e = 0 then 1 else -1 : ℂ) •
        (pauliZString (Pi.single e 1) * pauliXString (starVec L s)) := by
  rw [pauliXString_mul_pauliZString, dotProduct_single_one]

/-- A `σˣ` on an edge commutes with the `z`-string of the boundary of `p` when the boundary does
not contain the edge, and anticommutes with it otherwise. -/
theorem pauliZString_faceVec_mul_pauliXString_single (p : ZMod L × ZMod L)
    (e : ZMod L × ZMod L × Fin 2) :
    pauliZString (faceVec L p) * pauliXString (Pi.single e 1) =
      (if faceVec L p e = 0 then 1 else -1 : ℂ) •
        (pauliXString (Pi.single e 1) * pauliZString (faceVec L p)) := by
  rw [pauliZString_mul_pauliXString, dotProduct_single_one]

omit [NeZero L] in
/-- For `L ≥ 2` the star of a vertex is not empty. -/
theorem starVec_ne_zero (hL : 2 ≤ L) (s : ZMod L × ZMod L) : starVec L s ≠ 0 := by
  intro h
  have h1 := (starVec_apply_zero_eq_zero_iff L hL s s.1 s.2).mp (by rw [h]; rfl)
  exact h1 (Or.inl rfl)

omit [NeZero L] in
/-- For `L ≥ 2` the boundary of a face is not empty. -/
theorem faceVec_ne_zero (hL : 2 ≤ L) (p : ZMod L × ZMod L) : faceVec L p ≠ 0 := by
  intro h
  have h1 := (faceVec_apply_zero_eq_zero_iff L hL p p.1 p.2).mp (by rw [h]; rfl)
  exact h1 (Or.inl rfl)

/-- For `L = 1` the star of the vertex is empty: each of the two loops occurs twice. -/
theorem starVec_one (s : ZMod 1 × ZMod 1) : starVec 1 s = 0 := by
  revert s
  decide

/-- For `L = 1` the boundary of the face is empty: each of the two loops occurs twice. -/
theorem faceVec_one (p : ZMod 1 × ZMod 1) : faceVec 1 p = 0 := by
  revert p
  decide

end Incidence

section CodeSpace

/-! ### The common fixed vectors of the star and boundary strings

The vertex operator of the toric code at a vertex `s` is the `x`-string of the star of `s`, the
bit pattern `starVec L s` of the four edges at `s`, and the face operator at a face `p` is the
`z`-string of the boundary `faceVec L p` of `p`. This file studies the vectors fixed by all these
strings: they are the functions on bit patterns of the edges that vanish outside the cocycles and
are invariant under adding coboundaries. They are spanned by the indicator vectors of the four
cohomology classes of cocycles, which are linearly independent, so the space has dimension `4`.

The file is stated for the strings themselves, so that it does not depend on the definition of
the toric code operators.
-/

open Quantum

variable (L : ℕ) [NeZero L]

/-- A vector is fixed by the `x`-strings of the stars of all vertices if and only if it is
invariant under adding coboundaries. -/
theorem forall_pauliXString_starVec_apply_eq_iff
    (ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)) :
    (∀ s, pauliXString (starVec L s) ψ = ψ) ↔ ∀ f x, ψ.ofLp (x + coboundary f) = ψ.ofLp x := by
  simp only [pauliXString_apply_eq_self_iff, starVec_eq_coboundary]
  constructor
  · intro h f
    rw [← Finset.univ_sum_single f]
    refine Finset.sum_induction _ (fun g => ∀ x, ψ.ofLp (x + coboundary g) = ψ.ofLp x) ?_ ?_ ?_
    · intro g g' hg hg' x
      rw [coboundary_add, ← add_assoc, hg', hg]
    · intro x
      rw [coboundary_zero, add_zero]
    · intro s _ x
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (f s) with h0 | h1
      · rw [h0, Pi.single_zero, coboundary_zero, add_zero]
      · rw [h1]
        exact h s x
  · intro h s x
    exact h _ x

/-- A vector is fixed by the `z`-strings of the boundaries of all faces if and only if it
vanishes outside the cocycles. -/
theorem forall_pauliZString_faceVec_apply_eq_iff
    (ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)) :
    (∀ p, pauliZString (faceVec L p) ψ = ψ) ↔ ∀ x, ¬IsCocycle x → ψ.ofLp x = 0 := by
  simp only [pauliZString_apply_eq_self_iff, isCocycle_iff_faceVec_dotProduct L]
  constructor
  · intro h x hx
    push Not at hx
    obtain ⟨p, hp⟩ := hx
    exact h p x hp
  · intro h p x hx
    exact h x fun hc => hx (hc p)

variable {L}

omit [NeZero L] in
/-- A multiple of a cocycle is a cocycle. -/
theorem IsCocycle.const_mul {z : ZMod L × ZMod L × Fin 2 → ZMod 2} (hz : IsCocycle z)
    (c : ZMod 2) : IsCocycle fun e => c * z e := by
  intro x y
  have h := hz x y
  linear_combination c * h

omit [NeZero L] in
/-- Adding a cocycle does not change whether a bit pattern is a cocycle. -/
theorem IsCocycle.add_iff {z w : ZMod L × ZMod L × Fin 2 → ZMod 2} (hw : IsCocycle w) :
    IsCocycle (z + w) ↔ IsCocycle z := by
  constructor
  · intro h
    have h' := h.add hw
    rwa [add_assoc, ZModModule.add_self, add_zero] at h'
  · intro h
    exact h.add hw

/-- A representative of the cohomology class `q`: `q.1` times the dual loop through the
horizontal edges of the column `x₀` plus `q.2` times the dual loop through the vertical edges of
the row `y₀`. -/
def classRep (x₀ y₀ : ZMod L) (q : ZMod 2 × ZMod 2) : ZMod L × ZMod L × Fin 2 → ZMod 2 :=
  fun e => q.1 * loopH x₀ e + q.2 * loopV y₀ e

omit [NeZero L] in
/-- The representative of a class is a cocycle. -/
theorem isCocycle_classRep (x₀ y₀ : ZMod L) (q : ZMod 2 × ZMod 2) :
    IsCocycle (classRep x₀ y₀ q) :=
  ((isCocycle_loopH x₀).const_mul q.1).add ((isCocycle_loopV y₀).const_mul q.2)

/-- The row sum of the representative of the class `q` is `q.1`. -/
theorem rowSum_classRep (x₀ y₀ : ZMod L) (q : ZMod 2 × ZMod 2) (y : ZMod L) :
    rowSum (classRep x₀ y₀ q) y = q.1 := by
  have h1 := rowSum_loopH x₀ y
  have h2 := rowSum_loopV y₀ y
  simp only [rowSum] at h1 h2
  simp only [rowSum, classRep, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, mul_one,
    mul_zero, add_zero]

/-- The column sum of the representative of the class `q` is `q.2`. -/
theorem colSum_classRep (x₀ y₀ : ZMod L) (q : ZMod 2 × ZMod 2) (x : ZMod L) :
    colSum (classRep x₀ y₀ q) x = q.2 := by
  have h1 := colSum_loopH x₀ x
  have h2 := colSum_loopV y₀ x
  simp only [colSum] at h1 h2
  simp only [colSum, classRep, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, mul_one,
    mul_zero, zero_add]

omit [NeZero L] in
/-- The representative vanishes on the edges outside the column `x₀` and the row `y₀`. -/
theorem classRep_apply_eq_zero (x₀ y₀ : ZMod L) (q : ZMod 2 × ZMod 2)
    (e : ZMod L × ZMod L × Fin 2) (h1 : e.1 ≠ x₀) (h2 : e.2.1 ≠ y₀) : classRep x₀ y₀ q e = 0 := by
  simp [classRep, loopH, loopV, h1, h2]

variable (L)

open Classical in
/-- The indicator vector of the set of cocycles in the cohomology class `q`, that is, with row
sum `q.1` and column sum `q.2`. -/
noncomputable def classVec (q : ZMod 2 × ZMod 2) :
    EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) :=
  WithLp.toLp 2 fun x => if IsCocycle x ∧ rowSum x 0 = q.1 ∧ colSum x 0 = q.2 then 1 else 0

open Classical in
/-- The values of the indicator vector of a class. -/
theorem classVec_apply (q : ZMod 2 × ZMod 2) (x : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    (classVec L q).ofLp x = if IsCocycle x ∧ rowSum x 0 = q.1 ∧ colSum x 0 = q.2 then 1 else 0 :=
  rfl

open Classical in
/-- The indicator vectors of two classes take the same value at two bit patterns when membership
of the first pattern in the first class is equivalent to membership of the second pattern in the
second class. -/
theorem classVec_apply_congr {q q' : ZMod 2 × ZMod 2}
    {x x' : ZMod L × ZMod L × Fin 2 → ZMod 2}
    (h : (IsCocycle x ∧ rowSum x 0 = q.1 ∧ colSum x 0 = q.2) ↔
      (IsCocycle x' ∧ rowSum x' 0 = q'.1 ∧ colSum x' 0 = q'.2)) :
    (classVec L q).ofLp x = (classVec L q').ofLp x' := by
  rw [classVec_apply, classVec_apply]
  exact if_congr h rfl rfl

/-- The indicator vector of a class vanishes at the bit patterns outside the class. -/
theorem classVec_apply_eq_zero {q : ZMod 2 × ZMod 2} {x : ZMod L × ZMod L × Fin 2 → ZMod 2}
    (h : ¬(IsCocycle x ∧ rowSum x 0 = q.1 ∧ colSum x 0 = q.2)) : (classVec L q).ofLp x = 0 := by
  rw [classVec_apply, if_neg h]

/-- The values of the indicator vector of a class are real. -/
theorem conj_classVec_apply (q : ZMod 2 × ZMod 2) (x : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    starRingEnd ℂ ((classVec L q).ofLp x) = (classVec L q).ofLp x := by
  rw [classVec_apply]
  split_ifs <;> simp

/-- The indicator vector of the class `q` takes the value `1` at the representative of `q'` if
`q' = q`, and `0` otherwise. -/
theorem classVec_apply_classRep (x₀ y₀ : ZMod L) (q q' : ZMod 2 × ZMod 2) :
    (classVec L q).ofLp (classRep x₀ y₀ q') = if q' = q then 1 else 0 := by
  rw [classVec_apply]
  simp only [isCocycle_classRep, rowSum_classRep, colSum_classRep, true_and, Prod.ext_iff]

open Classical in
/-- The indicator vector of a class is fixed by the `x`-strings of the stars of all vertices and
by the `z`-strings of the boundaries of all faces. -/
theorem classVec_fixed (q : ZMod 2 × ZMod 2) :
    (∀ s, pauliXString (starVec L s) (classVec L q) = classVec L q) ∧
      ∀ p, pauliZString (faceVec L p) (classVec L q) = classVec L q := by
  rw [forall_pauliXString_starVec_apply_eq_iff, forall_pauliZString_faceVec_apply_eq_iff]
  refine ⟨fun f x => ?_, fun x hx => ?_⟩
  · rw [classVec_apply, classVec_apply]
    have h : (IsCocycle (x + coboundary f) ∧ rowSum (x + coboundary f) 0 = q.1 ∧
        colSum (x + coboundary f) 0 = q.2) ↔
        (IsCocycle x ∧ rowSum x 0 = q.1 ∧ colSum x 0 = q.2) := by
      rw [(isCocycle_coboundary f).add_iff, rowSum_add, colSum_add, rowSum_coboundary,
        colSum_coboundary, add_zero, add_zero]
    exact if_congr h rfl rfl
  · rw [classVec_apply, if_neg fun h => hx h.1]

/-- A vector fixed by all star and boundary strings is the combination of the indicator vectors
of the four classes with coefficients its values at the representatives of the classes. -/
theorem eq_sum_smul_classVec (ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2))
    (hψ : (∀ s, pauliXString (starVec L s) ψ = ψ) ∧ ∀ p, pauliZString (faceVec L p) ψ = ψ) :
    ψ = ∑ q, ψ.ofLp (classRep 0 0 q) • classVec L q := by
  rw [forall_pauliXString_starVec_apply_eq_iff, forall_pauliZString_faceVec_apply_eq_iff] at hψ
  ext x
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, classVec_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hx : IsCocycle x
  · rw [Finset.sum_eq_single (rowSum x 0, colSum x 0)]
    · rw [if_pos ⟨hx, rfl, rfl⟩]
      have hc : IsCocycle (x + classRep 0 0 (rowSum x 0, colSum x 0)) :=
        hx.add (isCocycle_classRep _ _ _)
      obtain ⟨f, hf⟩ := hc.exists_eq_coboundary
        (by rw [rowSum_add, rowSum_classRep]; exact ZModModule.add_self _)
        (by rw [colSum_add, colSum_classRep]; exact ZModModule.add_self _)
      have hx' : x = classRep 0 0 (rowSum x 0, colSum x 0) + coboundary f := by
        rw [← hf, add_comm x, ← add_assoc, ZModModule.add_self, zero_add]
      conv_lhs => rw [hx']
      exact hψ.1 f _
    · intro q _ hq
      rw [if_neg]
      rintro ⟨-, h1, h2⟩
      exact hq (Prod.ext h1.symm h2.symm)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [hψ.2 x hx]
    symm
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [if_neg fun h => hx h.1]

/-- A vector is fixed by all star and boundary strings if and only if it lies in the span of the
indicator vectors of the four classes. -/
theorem fixed_iff_mem_span (ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)) :
    ((∀ s, pauliXString (starVec L s) ψ = ψ) ∧ ∀ p, pauliZString (faceVec L p) ψ = ψ) ↔
      ψ ∈ Submodule.span ℂ (Set.range (classVec L)) := by
  constructor
  · intro hψ
    rw [eq_sum_smul_classVec L ψ hψ]
    exact Submodule.sum_mem _ fun q _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
  · intro hψ
    induction hψ using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨q, rfl⟩ := hψ
      exact classVec_fixed L q
    | zero => exact ⟨fun s => map_zero _, fun p => map_zero _⟩
    | add ψ φ _ _ h₁ h₂ =>
      exact ⟨fun s => by rw [map_add, h₁.1 s, h₂.1 s], fun p => by rw [map_add, h₁.2 p, h₂.2 p]⟩
    | smul a ψ _ ih =>
      exact ⟨fun s => by rw [map_smul, ih.1 s], fun p => by rw [map_smul, ih.2 p]⟩

/-- The indicator vectors of the four classes are linearly independent. -/
theorem linearIndependent_classVec : LinearIndependent ℂ (classVec L) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg q
  have h := congrArg (fun ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) =>
    ψ.ofLp (classRep 0 0 q)) hg
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    classVec_apply_classRep, smul_eq_mul, mul_ite, mul_one, mul_zero, WithLp.ofLp_zero,
    Pi.zero_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  exact h

/-- The span of the indicator vectors of the four classes has dimension `4`. -/
theorem finrank_span_classVec :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (classVec L))) = 4 := by
  rw [finrank_span_eq_card (linearIndependent_classVec L)]
  simp [ZMod.card]

/-- The indicator vector of a class is not zero. -/
theorem classVec_ne_zero (q : ZMod 2 × ZMod 2) : classVec L q ≠ 0 := by
  intro h
  have h' := congrArg (fun ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) =>
    ψ.ofLp (classRep 0 0 q)) h
  simp [classVec_apply_classRep] at h'

end CodeSpace

section Detection

/-! ### Detection of errors on fewer than `L` qubits

An operator supported on fewer than `L` edges of the `L × L` torus has no matrix elements between
indicator vectors of different cohomology classes, and the same diagonal matrix element on each
class. Hence it acts as a scalar on the span of these vectors, after projecting back.

The bound is sharp: the product of the operators `σᶻ` over the `L` horizontal edges of a row
multiplies the indicator vector of a class by a sign that depends on the class, so it does not act
as a scalar.
-/

open Quantum

variable (L : ℕ) [NeZero L]

/-- The matrix elements, between the indicator vectors of the cohomology classes, of an operator
supported on fewer than `L` edges: they vanish for distinct classes and do not depend on the class
on the diagonal. -/
theorem inner_classVec_apply_classVec (S : Finset (ZMod L × ZMod L × Fin 2)) (hS : S.card < L)
    (O : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2))
    (hO : SupportedOn S O) (q q' : ZMod 2 × ZMod 2) :
    inner ℂ (classVec L q') (O (classVec L q)) =
      if q = q' then inner ℂ (classVec L 0) (O (classVec L 0)) else 0 := by
  obtain ⟨h0, ht⟩ := (supportedOn_iff S O).mp hO
  simp only [inner_apply_eq_sum, conj_classVec_apply]
  split_ifs with hq
  · subst hq
    obtain ⟨x₀, hx₀⟩ := exists_forall_ne_of_card_lt S hS fun e => e.1
    obtain ⟨y₀, hy₀⟩ := exists_forall_ne_of_card_lt S hS fun e => e.2.1
    have htS : ∀ i ∈ S, classRep x₀ y₀ q i = 0 := fun i hi =>
      classRep_apply_eq_zero x₀ y₀ q i (hx₀ i hi) (hy₀ i hi)
    have hK : ∀ x : ZMod L × ZMod L × Fin 2 → ZMod 2,
        (IsCocycle (x + classRep x₀ y₀ q) ∧ rowSum (x + classRep x₀ y₀ q) 0 = q.1 ∧
          colSum (x + classRep x₀ y₀ q) 0 = q.2) ↔
        (IsCocycle x ∧ rowSum x 0 = (0 : ZMod 2 × ZMod 2).1 ∧
          colSum x 0 = (0 : ZMod 2 × ZMod 2).2) := by
      intro x
      rw [(isCocycle_classRep x₀ y₀ q).add_iff, rowSum_add, colSum_add, rowSum_classRep,
        colSum_classRep, add_eq_right, add_eq_right]
      rfl
    rw [← Equiv.sum_comp (Equiv.addRight (classRep x₀ y₀ q))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight (classRep x₀ y₀ q))]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Equiv.coe_addRight]
    rw [ht x y _ htS, classVec_apply_congr L (hK x), classVec_apply_congr L (hK y)]
  · refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hx : IsCocycle x ∧ rowSum x 0 = q'.1 ∧ colSum x 0 = q'.2
    · by_cases hy : IsCocycle y ∧ rowSum y 0 = q.1 ∧ colSum y 0 = q.2
      · by_cases hxy : ∀ i, i ∉ S → x i = y i
        · exfalso
          have hd : IsCocycle (x + y) := hx.1.add hy.1
          have hdS : ∀ e, e ∉ S → (x + y) e = 0 := by
            intro e he
            rw [Pi.add_apply, hxy e he]
            exact ZModModule.add_self _
          obtain ⟨f, hf⟩ := hd.exists_eq_coboundary_of_card_lt S hS hdS
          have h1 : rowSum (x + y) 0 = 0 := by rw [hf, rowSum_coboundary]
          have h2 : colSum (x + y) 0 = 0 := by rw [hf, colSum_coboundary]
          rw [rowSum_add, hx.2.1, hy.2.1] at h1
          rw [colSum_add, hx.2.2, hy.2.2] at h2
          have key : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
          exact hq (Prod.ext (key _ _ h1) (key _ _ h2))
        · rw [h0 x y hxy, mul_zero, zero_mul]
      · rw [classVec_apply_eq_zero L hy, mul_zero]
    · rw [classVec_apply_eq_zero L hx, zero_mul, zero_mul]

/-- On a subspace spanned by the indicator vectors of the cohomology classes, an operator
supported on fewer than `L` edges acts as a scalar, after projecting back to the subspace. -/
theorem exists_starProjection_mul_mul_eq_smul
    (C : Submodule ℂ (EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)))
    (hC : C = Submodule.span ℂ (Set.range (classVec L)))
    (S : Finset (ZMod L × ZMod L × Fin 2)) (hS : S.card < L)
    (O : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2))
    (hO : SupportedOn S O) :
    ∃ c : ℂ, C.starProjection * O * C.starProjection = c • C.starProjection := by
  have hne : inner ℂ (classVec L 0) (classVec L 0) ≠ 0 :=
    inner_self_ne_zero.mpr (classVec_ne_zero L 0)
  refine ⟨inner ℂ (classVec L 0) (O (classVec L 0)) / inner ℂ (classVec L 0) (classVec L 0),
    starProjection_mul_mul_eq_smul_of_span (classVec L) C hC O _ fun q q' => ?_⟩
  have h1 := inner_classVec_apply_classVec L S hS O hO q q'
  have h2 := inner_classVec_apply_classVec L S hS 1 (supportedOn_one S) q q'
  simp only [one_apply_eq_self] at h2
  rw [h1, h2]
  split_ifs
  · rw [div_mul_cancel₀ _ hne]
  · rw [mul_zero]

variable {L}

/-- The bit pattern of the horizontal edges of the row `y₀`: a loop of the lattice winding once
around the torus in the horizontal direction. -/
def rowLoop (y₀ : ZMod L) : ZMod L × ZMod L × Fin 2 → ZMod 2 :=
  fun e => if e.2.1 = y₀ ∧ e.2.2 = 0 then 1 else 0

/-- The mod 2 dot product of a row loop with a bit pattern is the row sum of the pattern. -/
theorem rowLoop_dotProduct (y₀ : ZMod L) (z : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    rowLoop y₀ ⬝ᵥ z = rowSum z y₀ := by
  simp only [dotProduct, rowLoop, rowSum, Fintype.sum_prod_type, Fin.sum_univ_two, and_true,
    ite_mul, one_mul, zero_mul, (by decide : ¬(1 : Fin 2) = 0), and_false, if_false, add_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The set of the horizontal edges of the row `y₀`. -/
def rowEdges (y₀ : ZMod L) : Finset (ZMod L × ZMod L × Fin 2) :=
  Finset.univ.image fun x : ZMod L => (x, y₀, (0 : Fin 2))

/-- A row has `L` horizontal edges. -/
theorem card_rowEdges (y₀ : ZMod L) : (rowEdges y₀).card = L := by
  rw [rowEdges, Finset.card_image_of_injective _ fun x x' h => (Prod.ext_iff.mp h).1,
    Finset.card_univ, ZMod.card]

/-- A row loop vanishes outside the horizontal edges of its row. -/
theorem rowLoop_apply_eq_zero (y₀ : ZMod L) (e : ZMod L × ZMod L × Fin 2) (he : e ∉ rowEdges y₀) :
    rowLoop y₀ e = 0 := by
  rw [rowLoop, if_neg]
  rintro ⟨h1, h2⟩
  refine he (Finset.mem_image.mpr ⟨e.1, Finset.mem_univ _, ?_⟩)
  rw [← h1, ← h2]

variable (L)

/-- The `z`-string of a row loop multiplies the indicator vector of the class `q` by the sign
`(-1)^(q.1)`. -/
theorem pauliZString_rowLoop_classVec (y₀ : ZMod L) (q : ZMod 2 × ZMod 2) :
    pauliZString (rowLoop y₀) (classVec L q) = (if q.1 = 0 then 1 else -1 : ℂ) • classVec L q := by
  ext x
  rw [pauliZString_apply, rowLoop_dotProduct, PiLp.smul_apply, smul_eq_mul]
  by_cases hx : IsCocycle x ∧ rowSum x 0 = q.1 ∧ colSum x 0 = q.2
  · rw [hx.1.rowSum_eq y₀, hx.2.1]
  · rw [classVec_apply_eq_zero L hx, mul_zero, mul_zero]

/-- On a subspace spanned by the indicator vectors of the cohomology classes, the `z`-string of a
row loop, which is supported on `L` edges, does not act as a scalar after projecting back to the
subspace. -/
theorem exists_card_eq_not_starProjection_mul_mul_eq_smul
    (C : Submodule ℂ (EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)))
    (hC : C = Submodule.span ℂ (Set.range (classVec L))) :
    ∃ (S : Finset (ZMod L × ZMod L × Fin 2))
      (O : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) →L[ℂ]
        EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)),
      S.card = L ∧ SupportedOn S O ∧
        ¬∃ c : ℂ, C.starProjection * O * C.starProjection = c • C.starProjection := by
  refine ⟨rowEdges 0, pauliZString (rowLoop 0), card_rowEdges 0,
    supportedOn_pauliZString _ _ (rowLoop_apply_eq_zero 0), ?_⟩
  have hmem : ∀ q, classVec L q ∈ C := fun q => by
    rw [hC]
    exact Submodule.subset_span ⟨q, rfl⟩
  refine not_exists_starProjection_mul_mul_eq_smul C _ (hmem (0, 0)) (hmem (1, 0))
    (classVec_ne_zero L _) (classVec_ne_zero L _) (pauliZString_rowLoop_classVec L 0 (0, 0))
    (pauliZString_rowLoop_classVec L 0 (1, 0)) ?_
  norm_num

end Detection

section GroundSpace

/-! ### The ground space of the Hamiltonian

The toric code Hamiltonian is `-J_e ∑ X(star s) - J_m ∑ Z(∂p)`, the sums running over the vertices
`s` and the faces `p` of the `L × L` torus, where `X(star s)` is the `x`-string of the four edges
at `s` and `Z(∂p)` is the `z`-string of the four edges around `p`. For positive couplings its
ground energy is `-(J_e + J_m) L²`, and its ground space is the space of vectors fixed by all
these strings, which is the span of the indicator vectors of the four cohomology classes of
cocycles.

The file is stated for the strings themselves, so that it does not depend on the definition of
the toric code operators.
-/

open Quantum

variable (L : ℕ) [NeZero L]

/-- The star and boundary strings have a common non-zero fixed vector. -/
theorem exists_ne_zero_fixed :
    ∃ ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2), ψ ≠ 0 ∧
      (∀ s, pauliXString (starVec L s) ψ = ψ) ∧ ∀ p, pauliZString (faceVec L p) ψ = ψ :=
  ⟨classVec L 0, classVec_ne_zero L 0, classVec_fixed L 0⟩

/-- For positive couplings, the ground energy of the Hamiltonian built from the star and boundary
strings is `-(J_e + J_m) L²`. -/
theorem groundEnergy_neg_smul_sum_strings (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    groundEnergy (-(Je • ∑ s : ZMod L × ZMod L, pauliXString (starVec L s)) -
        Jm • ∑ p : ZMod L × ZMod L, pauliZString (faceVec L p)) = -((Je + Jm) * (L : ℝ) ^ 2) := by
  rw [groundEnergy_neg_smul_sum_sub_smul_sum Je Jm hJe hJm _ _
    (fun _ => norm_pauliXString_apply _) (fun _ => norm_pauliZString_apply _)
    (exists_ne_zero_fixed L)]
  simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul]
  ring

/-- For positive couplings, the ground space of the Hamiltonian built from the star and boundary
strings is the set of vectors fixed by all these strings. -/
theorem coe_groundSpace_neg_smul_sum_strings (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    (groundSpace (-(Je • ∑ s : ZMod L × ZMod L, pauliXString (starVec L s)) -
        Jm • ∑ p : ZMod L × ZMod L, pauliZString (faceVec L p)) :
        Set (EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2))) =
      {ψ | (∀ s, pauliXString (starVec L s) ψ = ψ) ∧ ∀ p, pauliZString (faceVec L p) ψ = ψ} :=
  coe_groundSpace_neg_smul_sum_sub_smul_sum Je Jm hJe hJm _ _
    (fun _ => norm_pauliXString_apply _) (fun _ => norm_pauliZString_apply _)
    (fun _ => star_pauliXString _) (fun _ => star_pauliZString _) (exists_ne_zero_fixed L)

/-- For positive couplings, the ground space of the Hamiltonian built from the star and boundary
strings is spanned by the indicator vectors of the four cohomology classes of cocycles. -/
theorem groundSpace_neg_smul_sum_strings_eq_span (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    groundSpace (-(Je • ∑ s : ZMod L × ZMod L, pauliXString (starVec L s)) -
        Jm • ∑ p : ZMod L × ZMod L, pauliZString (faceVec L p)) =
      Submodule.span ℂ (Set.range (classVec L)) := by
  apply SetLike.coe_injective
  rw [coe_groundSpace_neg_smul_sum_strings L Je Jm hJe hJm]
  ext ψ
  exact fixed_iff_mem_span L ψ

/-- For positive couplings, the ground space of the Hamiltonian built from the star and boundary
strings has dimension `4`. -/
theorem finrank_groundSpace_neg_smul_sum_strings (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    Module.finrank ℂ (groundSpace (-(Je • ∑ s : ZMod L × ZMod L, pauliXString (starVec L s)) -
        Jm • ∑ p : ZMod L × ZMod L, pauliZString (faceVec L p))) = 4 := by
  rw [groundSpace_neg_smul_sum_strings_eq_span L Je Jm hJe hJm]
  exact finrank_span_classVec L

/-- For `L ≥ 2`, the expectation value of the Hamiltonian built from the star and boundary
strings in the basis state of the zero bit pattern is `-J_m L²`: the star strings have expectation
`0` and the boundary strings have expectation `1`. -/
theorem inner_single_zero_neg_smul_sum_strings (hL : 2 ≤ L) (Je Jm : ℝ) :
    inner ℂ (EuclideanSpace.single (0 : ZMod L × ZMod L × Fin 2 → ZMod 2) (1 : ℂ))
      ((-(Je • ∑ s : ZMod L × ZMod L, pauliXString (starVec L s)) -
        Jm • ∑ p : ZMod L × ZMod L, pauliZString (faceVec L p))
          (EuclideanSpace.single (0 : ZMod L × ZMod L × Fin 2 → ZMod 2) (1 : ℂ))) =
      ((-(Jm * (L : ℝ) ^ 2) : ℝ) : ℂ) := by
  have hX : ∀ s : ZMod L × ZMod L,
      (EuclideanSpace.single (0 + starVec L s) (1 : ℂ)).ofLp 0 = 0 := fun s => by
    rw [zero_add, PiLp.single_apply, if_neg (starVec_ne_zero L hL s).symm]
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul, sub_apply, neg_apply, smul_apply,
    sum_apply, pauliXString_apply_single, pauliZString_apply_single, dotProduct_zero, if_true,
    one_smul, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    hX, Finset.sum_const_zero, smul_zero, neg_zero, zero_sub, PiLp.single_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, ZMod.card, Complex.real_smul]
  push_cast
  ring

end GroundSpace

end ToricCode
