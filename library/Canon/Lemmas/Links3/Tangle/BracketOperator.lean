/-
The operators of the Kauffman bracket on sliced tangle diagrams.
-/
import Canon.Diagram.StripTangle
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Stream.Init
import Mathlib.Tactic

/-!
# The operators of the Kauffman bracket on sliced tangle diagrams

The Kauffman bracket with values in a commutative ring `R`, at a unit `A`, turns the rows of a
sliced tangle diagram into linear operators: a maximum and a minimum become a pairing and its
inverse, and a crossing becomes `A` times the identity plus `A⁻¹` times a minimum above a maximum.
The operators act on the functions of a sequence of two-valued labels, one for each strand, with
infinitely many further vertical strands on the right; so no number of strands has to be kept.

The operator of a diagram does not change under regular isotopy, nor when two opposite curls on a
strand are removed, and a curl is multiplication by `-A³` or `-A⁻³`.

## Main definitions

* `Published3.BracketOperator.word`: the operator of a sliced tangle diagram.

## Main results

* `Published3.BracketOperator.word_map_pad`: vertical strands on both sides.
* `Published3.BracketOperator.word_eq_of_isLocalRegularMove`: the two sides of a move of regular
  isotopy have the same operator.
* `Published3.BracketOperator.word_curl_crossPos`, `Published3.BracketOperator.word_curls`: the
  operator of a curl, and of two opposite ones.
-/

namespace Published3

namespace BracketOperator

open Diagram Diagram.Sliced

variable {R : Type*} [CommRing R]

/-- The functions of a sequence of labels of strands. -/
abbrev Space (R : Type*) : Type _ := Stream' Bool → R

/-- The operator `φ` on all strands but the first one. -/
def under (φ : Module.End R (Space R)) : Module.End R (Space R) where
  toFun v t := φ (fun b => v (.cons t.head b)) t.tail
  map_add' _ _ := funext fun t => congrFun (φ.map_add _ _) t.tail
  map_smul' c _ := funext fun t => congrFun (φ.map_smul c _) t.tail

/-- The operator of a maximum of the first two strands. -/
def cap (A : Rˣ) : Module.End R (Space R) where
  toFun v t := A * v (.cons false (.cons true t)) - (A⁻¹ : Rˣ) * v (.cons true (.cons false t))
  map_add' v w := funext fun t => by simp only [Pi.add_apply]; ring
  map_smul' c v := funext fun t => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The value of a minimum on the labels of its two ends. -/
def cupValue (A : Rˣ) (x y : Bool) : R :=
  if x = y then 0 else if x then (A⁻¹ : Rˣ) else -(A : R)

/-- The operator of a minimum of the first two strands. -/
def cup (A : Rˣ) : Module.End R (Space R) where
  toFun v t := cupValue A t.head t.tail.head * v t.tail.tail
  map_add' v w := funext fun t => mul_add _ _ _
  map_smul' c v := funext fun t => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The operator of an elementary piece on the first strands. -/
def piece (A : Rˣ) : Elementary → Module.End R (Space R)
  | .id => 1
  | .crossPos => (A : R) • 1 + ((A⁻¹ : Rˣ) : R) • (cup A * cap A)
  | .crossNeg => ((A⁻¹ : Rˣ) : R) • 1 + (A : R) • (cup A * cap A)
  | .max => cap A
  | .min => cup A

/-- The operator of a row of elementary pieces. -/
def row (A : Rˣ) : List Elementary → Module.End R (Space R)
  | [] => 1
  | e :: s => piece A e * under^[e.ends false] (row A s)

/-- The operator of a word of rows, listed from the top down. -/
def word (A : Rˣ) : List (List Elementary) → Module.End R (Space R)
  | [] => 1
  | s :: w => row A s * word A w

theorem under_one : under (1 : Module.End R (Space R)) = 1 :=
  LinearMap.ext fun v => funext fun t => congrArg v (Stream'.eta t)

theorem under_mul (φ ψ : Module.End R (Space R)) : under (φ * ψ) = under φ * under ψ :=
  rfl

theorem under_add (φ ψ : Module.End R (Space R)) : under (φ + ψ) = under φ + under ψ :=
  rfl

theorem under_smul (c : R) (φ : Module.End R (Space R)) : under (c • φ) = c • under φ :=
  rfl

theorem under_iterate_one (n : ℕ) : under^[n] (1 : Module.End R (Space R)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, under_one, ih]

theorem under_iterate_mul (n : ℕ) (φ ψ : Module.End R (Space R)) :
    under^[n] (φ * ψ) = under^[n] φ * under^[n] ψ := by
  induction n generalizing φ ψ with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, under_mul, ih]

/-- A maximum of the first two strands may be drawn below or above what happens on the others. -/
theorem cap_mul_under (A : Rˣ) (φ : Module.End R (Space R)) :
    cap A * under (under φ) = φ * cap A := by
  refine LinearMap.ext fun v => funext fun t => ?_
  have h : (cap A v : Space R) = (A : R) • (fun b => v (.cons false (.cons true b))) -
      ((A⁻¹ : Rˣ) : R) • fun b => v (.cons true (.cons false b)) := rfl
  rw [Module.End.mul_apply, Module.End.mul_apply, h, map_sub, map_smul, map_smul]
  rfl

/-- A minimum of the first two strands may be drawn above or below what happens on the others. -/
theorem cup_mul (A : Rˣ) (φ : Module.End R (Space R)) :
    cup A * φ = under (under φ) * cup A := by
  refine LinearMap.ext fun v => funext fun t => ?_
  change cupValue A t.head t.tail.head * φ v t.tail.tail =
    φ (cupValue A t.head t.tail.head • v) t.tail.tail
  rw [map_smul]
  rfl

/-- An elementary piece may be drawn above or below what happens on the strands on its right. -/
theorem piece_mul_under (A : Rˣ) (e : Elementary) (φ : Module.End R (Space R)) :
    piece A e * under^[e.ends false] φ = under^[e.ends true] φ * piece A e := by
  have h : cup A * cap A * under (under φ) = under (under φ) * (cup A * cap A) := by
    rw [mul_assoc, cap_mul_under, ← mul_assoc, cup_mul, mul_assoc]
  cases e
  · exact (one_mul _).trans (mul_one _).symm
  · change ((A : R) • 1 + ((A⁻¹ : Rˣ) : R) • (cup A * cap A)) * under (under φ) =
      under (under φ) * ((A : R) • 1 + ((A⁻¹ : Rˣ) : R) • (cup A * cap A))
    rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, h, mul_smul_comm, mul_smul_comm, one_mul,
      mul_one]
  · change (((A⁻¹ : Rˣ) : R) • 1 + (A : R) • (cup A * cap A)) * under (under φ) =
      under (under φ) * (((A⁻¹ : Rˣ) : R) • 1 + (A : R) • (cup A * cap A))
    rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, h, mul_smul_comm, mul_smul_comm, one_mul,
      mul_one]
  · exact cap_mul_under A φ
  · exact cup_mul A φ

theorem simpleEnds_cons (e : Elementary) (s : List Elementary) (b : Bool) :
    simpleEnds (e :: s) b = e.ends b + simpleEnds s b := by
  simp [simpleEnds]

/-- Two rows side by side: the first row above the second one. -/
theorem row_append (A : Rˣ) (s₁ s₂ : List Elementary) :
    row A (s₁ ++ s₂) = row A s₁ * under^[simpleEnds s₁ false] (row A s₂) := by
  induction s₁ with
  | nil => exact (one_mul _).symm
  | cons e s ih =>
    rw [List.cons_append, row, ih, under_iterate_mul, row, mul_assoc, simpleEnds_cons,
      Function.iterate_add_apply]

/-- Two rows side by side: the second row above the first one. -/
theorem row_append' (A : Rˣ) (s₁ s₂ : List Elementary) :
    row A (s₁ ++ s₂) = under^[simpleEnds s₁ true] (row A s₂) * row A s₁ := by
  induction s₁ with
  | nil => exact (mul_one _).symm
  | cons e s ih =>
    rw [List.cons_append, row, ih, under_iterate_mul, row, ← mul_assoc, piece_mul_under, mul_assoc,
      simpleEnds_cons, Function.iterate_add_apply]

/-- A row of vertical strands is the identity. -/
theorem row_replicate_id (A : Rˣ) (n : ℕ) : row A (List.replicate n Elementary.id) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, row, ih, under_iterate_one]
    rfl

theorem simpleEnds_replicate_id (n : ℕ) (b : Bool) :
    simpleEnds (List.replicate n Elementary.id) b = n := by
  simp [simpleEnds, Elementary.ends]

/-- A row with vertical strands on both sides. -/
theorem row_pad (A : Rˣ) (l r : ℕ) (s : List Elementary) :
    row A (pad l r s) = under^[l] (row A s) := by
  rw [pad, row_append, row_replicate_id, under_iterate_one, mul_one, row_append, row_replicate_id,
    one_mul, simpleEnds_replicate_id]

/-- A word with vertical strands on both sides. -/
theorem word_map_pad (A : Rˣ) (l r : ℕ) (w : List (List Elementary)) :
    word A (w.map (pad l r)) = under^[l] (word A w) := by
  induction w with
  | nil => exact (under_iterate_one l).symm
  | cons s w ih => rw [List.map_cons, word, ih, row_pad, word, under_iterate_mul]

/-- The operator of two words one above the other. -/
theorem word_append (A : Rˣ) (w w' : List (List Elementary)) :
    word A (w ++ w') = word A w * word A w' := by
  induction w with
  | nil => exact (one_mul _).symm
  | cons s w ih => rw [List.cons_append, word, ih, word, mul_assoc]

/-! ### The moves -/

/-- A maximum whose right end is the left end of a minimum is a vertical strand. -/
theorem cap_mul_under_cup (A : Rˣ) : cap A * under (cup A) = 1 := by
  refine LinearMap.ext fun v => funext fun t => ?_
  change A * (cupValue A true t.head * v (.cons false t.tail)) -
    (A⁻¹ : Rˣ) * (cupValue A false t.head * v (.cons true t.tail)) = v t
  conv_rhs => rw [← Stream'.eta t]
  cases t.head <;> simp [cupValue]

/-- A maximum whose left end is the right end of a minimum is a vertical strand. -/
theorem under_cap_mul_cup (A : Rˣ) : under (cap A) * cup A = 1 := by
  refine LinearMap.ext fun v => funext fun t => ?_
  change A * (cupValue A t.head false * v (.cons true t.tail)) -
    (A⁻¹ : Rˣ) * (cupValue A t.head true * v (.cons false t.tail)) = v t
  conv_rhs => rw [← Stream'.eta t]
  cases t.head <;> simp [cupValue]

/-- A circle is multiplication by `-A² - A⁻²`. -/
theorem cap_mul_cup (A : Rˣ) :
    cap A * cup A = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • (1 : Module.End R (Space R)) := by
  refine LinearMap.ext fun v => funext fun t => ?_
  change A * (cupValue A false true * v t) - (A⁻¹ : Rˣ) * (cupValue A true false * v t) =
    (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * v t
  simp [cupValue]
  ring

/-- A minimum above a maximum, of the first two strands. -/
def turnBack (A : Rˣ) : Module.End R (Space R) :=
  cup A * cap A

theorem turnBack_mul_self (A : Rˣ) :
    turnBack A * turnBack A = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • turnBack A := by
  rw [turnBack, mul_assoc, ← mul_assoc (cap A), cap_mul_cup, smul_mul_assoc, one_mul,
    mul_smul_comm]

theorem turnBack_mul_under (A : Rˣ) :
    turnBack A * (under (turnBack A) * turnBack A) = turnBack A := by
  calc turnBack A * (under (turnBack A) * turnBack A)
      = cup A * (cap A * under (cup A)) * (under (cap A) * cup A) * cap A := by
        simp only [turnBack, under_mul, mul_assoc]
    _ = turnBack A := by rw [cap_mul_under_cup, under_cap_mul_cup, mul_one, mul_one, turnBack]

theorem under_mul_turnBack (A : Rˣ) :
    under (turnBack A) * (turnBack A * under (turnBack A)) = under (turnBack A) := by
  calc under (turnBack A) * (turnBack A * under (turnBack A))
      = under (cup A) * (under (cap A) * cup A) * (cap A * under (cup A)) * under (cap A) := by
        simp only [turnBack, under_mul, mul_assoc]
    _ = under (turnBack A) := by
        rw [cap_mul_under_cup, under_cap_mul_cup, mul_one, mul_one, turnBack, under_mul]

theorem piece_crossPos (A : Rˣ) :
    piece A .crossPos = (A : R) • 1 + ((A⁻¹ : Rˣ) : R) • turnBack A :=
  rfl

theorem piece_crossNeg (A : Rˣ) :
    piece A .crossNeg = ((A⁻¹ : Rˣ) : R) • 1 + (A : R) • turnBack A :=
  rfl

/-- The second Reidemeister move. -/
theorem crossPos_mul_crossNeg (A : Rˣ) : piece A .crossPos * piece A .crossNeg = 1 := by
  have h : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  simp only [piece_crossPos, piece_crossNeg, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, turnBack_mul_self, smul_smul, smul_add]
  match_scalars
  · linear_combination h
  · linear_combination (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * h

/-- The second Reidemeister move, with the other crossing above. -/
theorem crossNeg_mul_crossPos (A : Rˣ) : piece A .crossNeg * piece A .crossPos = 1 := by
  have h : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  simp only [piece_crossPos, piece_crossNeg, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, turnBack_mul_self, smul_smul, smul_add]
  match_scalars
  · linear_combination h
  · linear_combination (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * h

/-- The third Reidemeister move. -/
theorem crossPos_braid (A : Rˣ) :
    piece A .crossPos * (under (piece A .crossPos) * piece A .crossPos) =
      under (piece A .crossPos) * (piece A .crossPos * under (piece A .crossPos)) := by
  have h : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  have h₂ : under (turnBack A) * under (turnBack A) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • under (turnBack A) := by
    rw [← under_mul, turnBack_mul_self, under_smul]
  simp only [piece_crossPos, under_add, under_smul, under_one, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, turnBack_mul_self, turnBack_mul_under, under_mul_turnBack, h₂,
    smul_smul, smul_add]
  match_scalars
  · ring
  · linear_combination (-(((A⁻¹ : Rˣ) : R) ^ 3 + (A : R) ^ 2 * ((A⁻¹ : Rˣ) : R))) * h
  · linear_combination (((A⁻¹ : Rˣ) : R) ^ 3 + (A : R) ^ 2 * ((A⁻¹ : Rˣ) : R)) * h
  · ring
  · ring

/-- A crossing under the left end of a maximum, and the opposite crossing under its right end. -/
theorem under_cap_mul_crossPos (A : Rˣ) :
    under (cap A) * piece A .crossPos = cap A * under (piece A .crossNeg) := by
  simp only [piece_crossPos, piece_crossNeg, turnBack, under_add, under_smul, under_one, under_mul,
    mul_add, mul_smul_comm, mul_one, ← mul_assoc, under_cap_mul_cup, cap_mul_under_cup, one_mul]
  exact add_comm _ _

/-- The same with the two crossings exchanged. -/
theorem under_cap_mul_crossNeg (A : Rˣ) :
    under (cap A) * piece A .crossNeg = cap A * under (piece A .crossPos) := by
  simp only [piece_crossPos, piece_crossNeg, turnBack, under_add, under_smul, under_one, under_mul,
    mul_add, mul_smul_comm, mul_one, ← mul_assoc, under_cap_mul_cup, cap_mul_under_cup, one_mul]
  exact add_comm _ _

/-- A strand with a curl of the crossing `crossPos` on its right. -/
theorem curl_crossPos (A : Rˣ) :
    under (cap A) * (piece A .crossPos * under (cup A)) =
      (-(A : R) ^ 3) • (1 : Module.End R (Space R)) := by
  have h : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  calc under (cap A) * (piece A .crossPos * under (cup A))
      = (A : R) • under (cap A * cup A) +
          ((A⁻¹ : Rˣ) : R) • ((under (cap A) * cup A) * (cap A * under (cup A))) := by
        simp only [piece_crossPos, turnBack, under_mul, add_mul, mul_add, smul_mul_assoc,
          mul_smul_comm, one_mul, mul_assoc]
    _ = (-(A : R) ^ 3) • (1 : Module.End R (Space R)) := by
        rw [cap_mul_cup, under_cap_mul_cup, cap_mul_under_cup, under_smul, under_one, mul_one,
          smul_smul]
        match_scalars
        linear_combination (-((A⁻¹ : Rˣ) : R)) * h

/-- A strand with a curl of the crossing `crossNeg` on its right. -/
theorem curl_crossNeg (A : Rˣ) :
    under (cap A) * (piece A .crossNeg * under (cup A)) =
      (-((A⁻¹ : Rˣ) : R) ^ 3) • (1 : Module.End R (Space R)) := by
  have h : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  calc under (cap A) * (piece A .crossNeg * under (cup A))
      = ((A⁻¹ : Rˣ) : R) • under (cap A * cup A) +
          (A : R) • ((under (cap A) * cup A) * (cap A * under (cup A))) := by
        simp only [piece_crossNeg, turnBack, under_mul, add_mul, mul_add, smul_mul_assoc,
          mul_smul_comm, one_mul, mul_assoc]
    _ = (-((A⁻¹ : Rˣ) : R) ^ 3) • (1 : Module.End R (Space R)) := by
        rw [cap_mul_cup, under_cap_mul_cup, cap_mul_under_cup, under_smul, under_one, mul_one,
          smul_smul]
        match_scalars
        linear_combination (-(A : R)) * h

/-- The operator of a single piece. -/
theorem row_singleton (A : Rˣ) (e : Elementary) : row A [e] = piece A e := by
  rw [row, row, under_iterate_one, mul_one]

/-- The operator of a single piece beside a vertical strand on its right. -/
theorem row_pair_id (A : Rˣ) (e : Elementary) : row A [e, .id] = piece A e := by
  rw [row, row_singleton, piece, under_iterate_one, mul_one]

/-- The operator of a row whose first piece is a vertical strand. -/
theorem row_id_cons (A : Rˣ) (s : List Elementary) : row A (.id :: s) = under (row A s) :=
  one_mul _

/-- The two sides of a move of regular isotopy have the same operator. -/
theorem word_eq_of_isLocalRegularMove (A : Rˣ) {L M : List (List Elementary)}
    (h : IsLocalRegularMove L M) : word A L = word A M := by
  rcases h with h | ⟨s₁, s₂, rfl, rfl | rfl⟩
  · simp only [regularMoves, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [word, row_pair_id, row_singleton, row_id_cons, mul_one, piece]
    · rfl
    · exact crossPos_mul_crossNeg A
    · exact crossNeg_mul_crossPos A
    · exact crossPos_braid A
    · exact cap_mul_under_cup A
    · exact under_cap_mul_cup A
    · exact under_cap_mul_crossPos A
    · exact under_cap_mul_crossNeg A
  · simp only [word, mul_one]
    rw [row_append, row_append _ _ (List.replicate _ _), row_append _ (List.replicate _ _),
      row_replicate_id, row_replicate_id, under_iterate_one, mul_one, one_mul,
      simpleEnds_replicate_id]
  · simp only [word, mul_one]
    rw [row_append', row_append _ _ (List.replicate _ _), row_append _ (List.replicate _ _),
      row_replicate_id, row_replicate_id, under_iterate_one, mul_one, one_mul,
      simpleEnds_replicate_id]

/-- A vertical strand is the identity. -/
theorem word_strand (A : Rˣ) : word A [[.id]] = 1 :=
  (mul_one _).trans (row_replicate_id A 1)

/-- The operator of a strand with a curl of the crossing `crossPos` on its right. -/
theorem word_curl_crossPos (A : Rˣ) :
    word A [[.id, .max], [.crossPos, .id], [.id, .min]] = (-(A : R) ^ 3) • 1 := by
  rw [← curl_crossPos]
  simp only [word, row_id_cons, row_pair_id, row_singleton, piece, mul_one]

/-- The operator of a strand with a curl of the crossing `crossNeg` on its right. -/
theorem word_curl_crossNeg (A : Rˣ) :
    word A [[.id, .max], [.crossNeg, .id], [.id, .min]] = (-((A⁻¹ : Rˣ) : R) ^ 3) • 1 := by
  rw [← curl_crossNeg]
  simp only [word, row_id_cons, row_pair_id, row_singleton, piece, mul_one]

/-- Two opposite curls one above the other have the operator of a vertical strand. -/
theorem word_curls (A : Rˣ) :
    word A [[.id, .max], [.crossPos, .id], [.id, .min], [.id, .max], [.crossNeg, .id],
        [.id, .min]] = 1 ∧
      word A [[.id, .max], [.crossNeg, .id], [.id, .min], [.id, .max], [.crossPos, .id],
        [.id, .min]] = 1 := by
  have h : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  have h₁ := word_append A [[.id, .max], [.crossPos, .id], [.id, .min]]
    [[.id, .max], [.crossNeg, .id], [.id, .min]]
  have h₂ := word_append A [[.id, .max], [.crossNeg, .id], [.id, .min]]
    [[.id, .max], [.crossPos, .id], [.id, .min]]
  rw [word_curl_crossPos, word_curl_crossNeg, smul_mul_smul_comm, one_mul] at h₁ h₂
  have e₁ : -(A : R) ^ 3 * -((A⁻¹ : Rˣ) : R) ^ 3 = 1 := by
    rw [neg_mul_neg, ← mul_pow, h, one_pow]
  have e₂ : -((A⁻¹ : Rˣ) : R) ^ 3 * -(A : R) ^ 3 = 1 := by rw [mul_comm, e₁]
  rw [e₁, one_smul] at h₁
  rw [e₂, one_smul] at h₂
  exact ⟨h₁, h₂⟩

end BracketOperator

end Published3
