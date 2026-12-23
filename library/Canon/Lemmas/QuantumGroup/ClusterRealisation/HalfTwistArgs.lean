/-
The vectors at which the half Dehn twist mutates, read in two punctured discs.
-/
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistMonomial
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistPairs

/-!
# The arguments of the mutations of the half Dehn twist

At the centre of the square `(a, b)` of a step of a flip the seed of the flip is summed over the
segment through the centre.  Along the four flips these sums, pulled back to two punctured discs,
are pairs of partial products of a `Λ`-path and a `V`-path.

* `Cluster.FlipSeed.stepVector_squarePoint`: the segment by points of the two triangles.
* `QuantumGroup.ClusterRealisation.args_map_exponentPullback`: the arguments are `halfTwistPairs`.
-/

namespace Cluster.FlipSeed

/-- The vector mutated at a centre, by the points of the two triangles on its segment. -/
theorem stepVector_squarePoint {I L : Type*} [AddCommGroup L] {n : ℕ} (hm : 2 ≤ n + 1)
    (T₁ T₂ : TriangleVertex (n + 1) → I) (S : I → L) {s a b : ℕ} (ha : a ≤ s) (hb : b + s < n) :
    stepVector (S ∘ quadVertex hm T₁ T₂) ((s : ℤ) + 1) (squarePoint (n + 1) s a b) =
      ∑ z ∈ Finset.range (s - a + 1), pointSeed S T₁ (a + b + 1) (n - (a + b) - z) +
        ∑ z ∈ Finset.range a, pointSeed S T₂ (n - (a + b)) (a + b - z) := by
  rw [stepVector, segment, show ((s : ℤ) + 1).toNat = (s - a + 1) + a by omega,
    Finset.sum_range_add, ← Finset.sum_range_reflect]
  congr 1
  · refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.mem_range] at hz
    rw [pointSeed_eq S T₁ (.of (a + b + 1) (n - (a + b) - z) z (by omega)) rfl rfl,
      Function.comp_apply]
    refine congrArg S ((congrArg _ ?_).trans (quadVertex_first _))
    simp only [squarePoint, Prod.mk.injEq]
    omega
  · refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.mem_range] at hz
    rw [pointSeed_eq S T₂ (.of (n - (a + b)) (a + b - z) (z + 1) (by omega)) rfl rfl,
      Function.comp_apply]
    refine congrArg S ((congrArg _ ?_).trans (quadVertex_second _ (Nat.succ_pos z)))
    simp only [squarePoint, Prod.mk.injEq]
    omega

end Cluster.FlipSeed

namespace QuantumGroup.ClusterRealisation

open Cluster FlipSeed

variable {n : ℕ}

/-- The vertices of a path as points of the two triangles. -/
theorem pathExponent_eq_sum (s : Bool) (i : Fin n) {j : ℕ} (hj : j ≤ 2 * (i : ℕ) + 3) :
    pathExponent s i j = ∑ l ∈ Finset.range j, if l ≤ (i : ℕ) + 1 then discUnit n s l (n - i)
      else discUnit n (!s) (2 * i + 2 - l) (l - (i + 1)) := by
  have := i.isLt
  have hg : ∀ l : Fin (2 * (i : ℕ) + 3), (Pi.single (pathVertex s i l) 1 : DiscVertex n → ℤ) =
      if (l : ℕ) ≤ i + 1 then discUnit n s l (n - i)
      else discUnit n (!s) (2 * i + 2 - l) (l - (i + 1)) := by
    intro l
    have := l.isLt
    unfold pathVertex
    split_ifs with h
    · exact (discUnit_eq s _ _ rfl rfl).symm
    · exact (discUnit_eq (!s) _ _ rfl rfl).symm
  rw [pathExponent, Finset.sum_congr rfl fun l _ => hg l]
  refine Finset.sum_nbij (fun l => (l : ℕ)) (fun l hl => ?_) (fun l _ l' _ h => Fin.ext h)
    (fun l hl => ?_) fun l _ => rfl
  · simpa using hl
  · simp only [Finset.coe_range, Set.mem_Iio] at hl
    exact ⟨⟨l, by omega⟩, by simpa using hl, rfl⟩

/-- A part of a path within its first triangle. -/
theorem pathExponent_first (s : Bool) (i : Fin n) {j : ℕ} (hj : j ≤ (i : ℕ) + 2) :
    pathExponent s i j = ∑ l ∈ Finset.range j, discUnit n s l (n - i) := by
  rw [pathExponent_eq_sum s i (by omega)]
  exact Finset.sum_congr rfl fun l hl => if_pos (by have := Finset.mem_range.1 hl; omega)

/-- A part of a path that leaves its first triangle. -/
theorem pathExponent_second (s : Bool) (i : Fin n) {j : ℕ} (hj : j ≤ (i : ℕ) + 1) :
    pathExponent s i ((i : ℕ) + 2 + j) = ∑ l ∈ Finset.range ((i : ℕ) + 2), discUnit n s l (n - i) +
      ∑ l ∈ Finset.range j, discUnit n (!s) (i - l) (l + 1) := by
  rw [pathExponent_eq_sum s i (by omega), Finset.sum_range_add]
  congr 1
  · exact Finset.sum_congr rfl fun l hl => if_pos (by have := Finset.mem_range.1 hl; omega)
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [if_neg (by omega)]
    congr 1 <;> omega

/-- The points of the inner left triangle in a row, in the two discs. -/
theorem pullback_row_one {b k : ℕ} (hb : 0 < b) (hb' : b ≤ n) (hk : b + k ≤ n + 1) :
    exponentPullback n (∑ z ∈ Finset.range (k + 1), unitPoint n 1 z b) =
      Sum.elim (∑ z ∈ Finset.range (k + 1), discUnit n true z b)
        (discUnit n false 0 (n + 1 - b)) := by
  rw [map_sum, Finset.sum_congr rfl fun z hz => pullback_unitPoint_one hb hb'
    (by have := Finset.mem_range.1 hz; omega), sum_elim_sum]
  simp [Finset.sum_ite_eq']

/-- The points of the inner right triangle in a row, in the two discs. -/
theorem pullback_row_two {b k : ℕ} (hb : 0 < b) (hb' : b ≤ n) (hk : b + k ≤ n + 1) :
    exponentPullback n (∑ z ∈ Finset.range (k + 1), unitPoint n 2 z b) =
      Sum.elim (discUnit n true 0 (n + 1 - b))
        (∑ z ∈ Finset.range (k + 1), discUnit n false z b) := by
  rw [map_sum, Finset.sum_congr rfl fun z hz => pullback_unitPoint_two hb hb'
    (by have := Finset.mem_range.1 hz; omega), sum_elim_sum]
  simp [Finset.sum_ite_eq']

/-- The points of the inner left triangle in a row off the glued side. -/
theorem pullback_inner_one {b k : ℕ} (hb : 0 < b) (hb' : b ≤ n) (hk : b + k ≤ n + 1) :
    exponentPullback n (∑ z ∈ Finset.range k, unitPoint n 1 (z + 1) b) =
      Sum.elim (∑ z ∈ Finset.range k, discUnit n true (z + 1) b) (0 : DiscVertex n → ℤ) := by
  rw [map_sum, Finset.sum_congr rfl fun z hz => pullback_unitPoint_one hb hb'
    (by have := Finset.mem_range.1 hz; omega), sum_elim_sum]
  simp

/-- The points of the inner right triangle in a row off the glued side. -/
theorem pullback_inner_two {b k : ℕ} (hb : 0 < b) (hb' : b ≤ n) (hk : b + k ≤ n + 1) :
    exponentPullback n (∑ z ∈ Finset.range k, unitPoint n 2 (z + 1) b) =
      Sum.elim (0 : DiscVertex n → ℤ) (∑ z ∈ Finset.range k, discUnit n false (z + 1) b) := by
  rw [map_sum, Finset.sum_congr rfl fun z hz => pullback_unitPoint_two hb hb'
    (by have := Finset.mem_range.1 hz; omega), sum_elim_sum]
  simp

/-- The points of the outer left triangle on a line, in the two discs. -/
theorem pullback_line_zero {j k : ℕ} (hk : j + k ≤ n) :
    exponentPullback n (∑ z ∈ Finset.range k, unitPoint n 0 (n - 1 - j - z) (z + 1)) =
      Sum.elim (∑ z ∈ Finset.range k, discUnit n false (n - 1 - j - z) (z + 1))
        (0 : DiscVertex n → ℤ) := by
  rw [map_sum, Finset.sum_congr rfl fun z hz =>
    have := Finset.mem_range.1 hz
    pullback_unitPoint_zero (Nat.succ_pos z) (by omega) (by omega), sum_elim_sum,
    Finset.sum_eq_zero (f := fun _ => (0 : DiscVertex n → ℤ)) fun _ _ => rfl]

/-- The points of the outer right triangle on a line, in the two discs. -/
theorem pullback_line_three {j k : ℕ} (hk : j + k ≤ n) :
    exponentPullback n (∑ z ∈ Finset.range k, unitPoint n 3 (n - 1 - j - z) (z + 1)) =
      Sum.elim (0 : DiscVertex n → ℤ)
        (∑ z ∈ Finset.range k, discUnit n true (n - 1 - j - z) (z + 1)) := by
  rw [map_sum, Finset.sum_congr rfl fun z hz =>
    have := Finset.mem_range.1 hz
    pullback_unitPoint_three (Nat.succ_pos z) (by omega) (by omega), sum_elim_sum,
    Finset.sum_eq_zero (f := fun _ => (0 : DiscVertex n → ℤ)) fun _ _ => rfl]

variable (hn : 1 ≤ n) {s a b : ℕ} (ha : a ≤ s) (hb : b + s < n)
include hn ha hb

/-- A vector mutated in the first flip. -/
theorem stepVector_firstPair (i : Fin n) (hi : (i : ℕ) = a + b) :
    exponentPullback n (stepVector (unitSeed n ∘ quadVertex (two_le_succ hn) (firstPair n).1
        (firstPair n).2) ((s : ℤ) + 1) (squarePoint (n + 1) s a b)) =
      Sum.elim (pathExponent true i.rev (s - a + 1)) (pathExponent false i (a + 1)) := by
  have h₁ : ∀ z ∈ Finset.range (s - a + 1),
      pointSeed (unitSeed n) (firstPair n).1 (a + b + 1) (n - (a + b) - z) =
        unitPoint n 1 z (a + b + 1) := fun z hz => by
    rw [Finset.mem_range] at hz
    rw [pointSeed_eq _ _ (.of (a + b + 1) (n - (a + b) - z) z (by omega)) rfl rfl,
      unitPoint_eq 1 (.of z (a + b + 1) (n - (a + b) - z) (by omega)) rfl rfl]
    rfl
  have h₂ : ∀ z ∈ Finset.range a,
      pointSeed (unitSeed n) (firstPair n).2 (n - (a + b)) (a + b - z) =
        unitPoint n 2 (z + 1) (n - (a + b)) := fun z hz => by
    rw [Finset.mem_range] at hz
    rw [pointSeed_eq _ _ (.of (n - (a + b)) (a + b - z) (z + 1) (by omega)) rfl rfl,
      unitPoint_eq 2 (.of (z + 1) (n - (a + b)) (a + b - z) (by omega)) rfl rfl]
    rfl
  rw [stepVector_squarePoint _ _ _ _ ha hb, Finset.sum_congr rfl h₁, Finset.sum_congr rfl h₂,
    map_add, pullback_row_one (by omega) (by omega) (by omega),
    pullback_inner_two (by omega) (by omega) (by omega),
    pathExponent_first true i.rev (by rw [Fin.val_rev]; omega),
    pathExponent_first false i (by omega), ← Sum.elim_add_add, add_zero,
    Finset.sum_range_succ' (fun l => discUnit n false l (n - (i : ℕ))) a, Fin.val_rev, hi,
    show n - (n - (a + b + 1)) = a + b + 1 by omega,
    show n + 1 - (a + b + 1) = n - (a + b) by omega]
  congr 1
  exact add_comm _ _

/-- A vector mutated in the second flip. -/
theorem stepVector_secondPair (i : Fin n) (hi : (i : ℕ) = a + b) :
    exponentPullback n (stepVector (stageOne n ∘ quadVertex (two_le_succ hn) (secondPair n).1
        (secondPair n).2) ((s : ℤ) + 1) (squarePoint (n + 1) s a b)) =
      Sum.elim (pathExponent true i.rev (n - (a + b) + 1 + (s - a)))
        (pathExponent false i (a + 1)) := by
  let r : TriangleVertex (n + 1) := .of (n - (a + b)) (a + b + 1) 0 (by omega)
  have h₀ : pointSeed (stageOne n) (secondPair n).1 (a + b + 1) (n - (a + b)) =
      ∑ k ∈ Finset.range (n - (a + b) + 1), unitPoint n 1 k (a + b + 1) := by
    rw [pointSeed_eq _ _ (.of (a + b + 1) (n - (a + b)) 0 (by omega)) rfl rfl,
      secondPair_agree _ r rfl rfl rfl]
    exact stageOne_upper_side hn r rfl
  have h₁ : ∀ z ∈ Finset.range (s - a),
      pointSeed (stageOne n) (secondPair n).1 (a + b + 1) (n - (a + b) - (z + 1)) =
        unitPoint n 0 (n - 1 - (a + b) - z) (z + 1) := fun z hz => by
    rw [Finset.mem_range] at hz
    rw [pointSeed_eq _ _ (.of (a + b + 1) (n - (a + b) - (z + 1)) (z + 1) (by omega)) rfl rfl,
      unitPoint_eq 0 (.of (n - (a + b) - (z + 1)) (z + 1) (a + b + 1) (by omega))
        (by first | omega | (simp only; omega)) rfl]
    exact stageOne_initial_zero hn _ (Nat.succ_pos z)
  have h₂ : ∀ z ∈ Finset.range a,
      pointSeed (stageOne n) (secondPair n).2 (n - (a + b)) (a + b - z) =
        unitPoint n 2 (z + 1) (n - (a + b)) := fun z hz => by
    rw [Finset.mem_range] at hz
    rw [pointSeed_eq _ _ (.of (n - (a + b)) (a + b - z) (z + 1) (by omega)) rfl rfl]
    exact stageOne_upper hn _ (by first | omega | (simp only; omega))
      (Nat.succ_pos z)
  rw [stepVector_squarePoint _ _ _ _ ha hb, Finset.sum_range_succ', Nat.sub_zero, h₀,
    Finset.sum_congr rfl h₁, Finset.sum_congr rfl h₂, map_add, map_add,
    pullback_row_one (by omega) (by omega) (by omega),
    pullback_inner_two (by omega) (by omega) (by omega), pullback_line_zero (by omega),
    pathExponent_first false i (by omega), ← Sum.elim_add_add, ← Sum.elim_add_add,
    show n - (a + b) + 1 + (s - a) = (i.rev : ℕ) + 2 + (s - a) by rw [Fin.val_rev]; omega,
    pathExponent_second true i.rev (by rw [Fin.val_rev]; omega),
    Finset.sum_range_succ' (fun l => discUnit n false l (n - (i : ℕ))) a]
  simp only [Fin.val_rev, hi, Bool.not_true, show n - (n - (a + b + 1)) = a + b + 1 by omega,
    show n + 1 - (a + b + 1) = n - (a + b) by omega,
    show n - (a + b + 1) + 2 = n - (a + b) + 1 by omega, zero_add, add_zero]
  congr 1
  · rw [add_comm, show n - 1 - (a + b) = n - (a + b + 1) by omega]
  · rw [add_comm]

/-- A vector mutated in the third flip, whose path is that of the node counted backwards. -/
theorem stepVector_thirdPair (i : Fin n) (hi : (i : ℕ) + (a + b) + 1 = n) :
    exponentPullback n (stepVector (stageTwo n ∘ quadVertex (two_le_succ hn) (thirdPair n).1
        (thirdPair n).2) ((s : ℤ) + 1) (squarePoint (n + 1) s a b)) =
      Sum.elim (pathExponent true i.rev (a + 1))
        (pathExponent false i (n - (a + b) + 1 + (s - a))) := by
  let r : TriangleVertex (n + 1) := .of (n - (a + b)) (a + b + 1) 0 (by omega)
  have h₀ : pointSeed (stageTwo n) (thirdPair n).1 (a + b + 1) (n - (a + b)) =
      ∑ k ∈ Finset.range (n - (a + b) + 1), unitPoint n 2 k (a + b + 1) := by
    rw [pointSeed_eq _ _ (.of (a + b + 1) (n - (a + b)) 0 (by omega)) rfl rfl,
      thirdPair_agree _ r rfl rfl rfl]
    exact (stageTwo_lower_first hn r (show 0 < a + b + 1 by omega)).trans
      (stageOne_lower_side hn r rfl)
  have h₁ : ∀ z ∈ Finset.range (s - a),
      pointSeed (stageTwo n) (thirdPair n).1 (a + b + 1) (n - (a + b) - (z + 1)) =
        unitPoint n 3 (n - 1 - (a + b) - z) (z + 1) := fun z hz => by
    rw [Finset.mem_range] at hz
    rw [pointSeed_eq _ _ (.of (a + b + 1) (n - (a + b) - (z + 1)) (z + 1) (by omega)) rfl rfl,
      unitPoint_eq 3 (.of (n - (a + b) - (z + 1)) (z + 1) (a + b + 1) (by omega))
        (by first | omega | (simp only; omega)) rfl]
    exact stageTwo_initial_three hn
      (.of (n - (a + b) - (z + 1)) (z + 1) (a + b + 1) (by omega)) (Nat.succ_pos z)
  have h₂ : ∀ z ∈ Finset.range a,
      pointSeed (stageTwo n) (thirdPair n).2 (n - (a + b)) (a + b - z) =
        unitPoint n 1 (z + 1) (n - (a + b)) := fun z hz => by
    rw [Finset.mem_range] at hz
    rw [pointSeed_eq _ _ (.of (n - (a + b)) (a + b - z) (z + 1) (by omega)) rfl rfl]
    exact (stageTwo_lower_first hn _ (show 0 < a + b - z by omega)).trans
      (stageOne_lower hn _ (by first | omega | (simp only; omega))
      (Nat.succ_pos z))
  rw [stepVector_squarePoint _ _ _ _ ha hb, Finset.sum_range_succ', Nat.sub_zero, h₀,
    Finset.sum_congr rfl h₁, Finset.sum_congr rfl h₂, map_add, map_add,
    pullback_row_two (by omega) (by omega) (by omega),
    pullback_inner_one (by omega) (by omega) (by omega), pullback_line_three (by omega),
    pathExponent_first true i.rev (by rw [Fin.val_rev]; omega), ← Sum.elim_add_add,
    ← Sum.elim_add_add,
    show n - (a + b) + 1 + (s - a) = (i : ℕ) + 2 + (s - a) by omega,
    pathExponent_second false i (by omega),
    Finset.sum_range_succ' (fun l => discUnit n true l (n - (i.rev : ℕ))) a]
  simp only [Fin.val_rev, Bool.not_false, zero_add, add_zero,
    show n + 1 - (a + b + 1) = n - (a + b) by omega, show (i : ℕ) = n - 1 - (a + b) by omega,
    show n - (n - (n - 1 - (a + b) + 1)) = n - (a + b) by omega,
    show n - (n - 1 - (a + b)) = a + b + 1 by omega,
    show n - 1 - (a + b) + 2 = n - (a + b) + 1 by omega]
  congr 1 <;> rw [add_comm]

/-- A vector mutated in the fourth flip. -/
theorem stepVector_fourthPair (i : Fin n) (hi : (i : ℕ) = a + b) :
    exponentPullback n (stepVector (stageThree n ∘ quadVertex (two_le_succ hn) (fourthPair n).1
        (fourthPair n).2) ((s : ℤ) + 1) (squarePoint (n + 1) s a b)) =
      Sum.elim (pathExponent true i.rev (n - (a + b) + 1 + (s - a)))
        (pathExponent false i (a + b + 2 + a)) := by
  let q : TriangleVertex (n + 1) := .of (a + b + 1) (n - (a + b)) 0 (by omega)
  have h₀ : pointSeed (stageThree n) (fourthPair n).1 (a + b + 1) (n - (a + b)) =
      (∑ k ∈ Finset.range (n - (a + b)), unitPoint n 1 (k + 1) (a + b + 1)) +
        ∑ k ∈ Finset.range (a + b + 1 + 1), unitPoint n 2 k (n - (a + b)) := by
    rw [pointSeed_eq _ _ q rfl rfl]
    exact stageThree_lower_side hn q rfl
  have h₁ : ∀ z ∈ Finset.range (s - a),
      pointSeed (stageThree n) (fourthPair n).1 (a + b + 1) (n - (a + b) - (z + 1)) =
        unitPoint n 0 (n - 1 - (a + b) - z) (z + 1) := fun z hz => by
    rw [Finset.mem_range] at hz
    rw [pointSeed_eq _ _ (.of (a + b + 1) (n - (a + b) - (z + 1)) (z + 1) (by omega)) rfl rfl,
      show n - 1 - (a + b) - z = n - (a + b) - (z + 1) by omega]
    exact stageThree_lower_second_inner hn _ (by first | omega | (simp only; omega))
      (Nat.succ_pos z)
  have h₂ : ∀ z ∈ Finset.range a,
      pointSeed (stageThree n) (fourthPair n).2 (n - (a + b)) (a + b - z) =
        unitPoint n 3 (n - 1 - (n - 1 - (a + b)) - z) (z + 1) := fun z hz => by
    rw [Finset.mem_range] at hz
    rw [pointSeed_eq _ _ (.of (n - (a + b)) (a + b - z) (z + 1) (by omega)) rfl rfl,
      show n - 1 - (n - 1 - (a + b)) - z = a + b - z by omega]
    exact stageThree_lower_third_inner hn _ (by first | omega | (simp only; omega))
      (Nat.succ_pos z)
  rw [stepVector_squarePoint _ _ _ _ ha hb, Finset.sum_range_succ', Nat.sub_zero, h₀,
    Finset.sum_congr rfl h₁, Finset.sum_congr rfl h₂]
  simp only [map_add]
  rw [pullback_inner_one (by omega) (by omega) (by omega),
    pullback_row_two (by omega) (by omega) (by omega), pullback_line_zero (by omega),
    pullback_line_three (by omega), ← Sum.elim_add_add, ← Sum.elim_add_add, ← Sum.elim_add_add,
    show n - (a + b) + 1 + (s - a) = (i.rev : ℕ) + 2 + (s - a) by rw [Fin.val_rev]; omega,
    show a + b + 2 + a = (i : ℕ) + 2 + a by omega,
    pathExponent_second true i.rev (by rw [Fin.val_rev]; omega),
    pathExponent_second false i (by omega)]
  simp only [Fin.val_rev, hi, Bool.not_true, Bool.not_false,
    show n - (n - (a + b + 1)) = a + b + 1 by omega,
    show n + 1 - (n - (a + b)) = a + b + 1 by omega,
    show n - (a + b + 1) + 2 = n - (a + b) + 1 by omega,
    show n - 1 - (n - 1 - (a + b)) = a + b by omega,
    Finset.sum_range_succ' (fun l => discUnit n true l (a + b + 1)) (n - (a + b)),
    zero_add, add_zero]
  congr 1
  rw [show n - 1 - (a + b) = n - (a + b + 1) by omega]
  abel

omit ha hb

/-- **The arguments of the half twist.** In two punctured discs the vectors at which the half
twist mutates are the pairs of partial products of paths, in their order. -/
theorem args_map_exponentPullback :
    (GreenRun.args (-quiverForm (twiceMatrix n)) (unitSeed n) (halfTwistMutations n)).map
      (exponentPullback n) = halfTwistPairs n := by
  have hskew := quiverForm_twiceMatrix_skew (n := n)
  rw [args_halfTwistMutations,
    (flip_mutations _ hskew _ _ (isFlipPair_firstPair hn) (isRest_firstPair hn)
      form_unitSeed).1,
    (flip_mutations _ hskew _ _ (isFlipPair_secondPair hn) (isRest_secondPair hn)
      (form_stageOne hn)).1,
    (flip_mutations _ hskew _ _ (isFlipPair_thirdPair hn) (isRest_thirdPair hn)
      (form_stageTwo hn)).1,
    (flip_mutations _ hskew _ _ (isFlipPair_fourthPair hn) (isRest_fourthPair hn)
      (form_stageThree hn)).1]
  simp only [halfTwistPairs, turnIndex, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_append, squareCentres, List.map_flatMap, List.map_map, Nat.add_sub_cancel,
    ← List.map_coe_finRange_eq_range, List.flatMap_map, Function.comp_def, Prod.mk.injEq,
    one_ne_zero, zero_ne_one, and_false, false_and, and_self, if_true, if_false,
    zero_mul, one_mul, add_zero, List.append_assoc]
  refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_)) <;>
    refine List.flatMap_congr fun s _ => List.flatMap_congr fun a _ =>
      List.map_congr_left fun b _ => ?_ <;>
    have hs := s.isLt <;> have ha := a.isLt <;> have hb := b.isLt
  · exact stepVector_firstPair hn (by omega) (by omega) ⟨(a : ℕ) + b, by omega⟩ rfl
  · refine (stepVector_secondPair hn (s := (s : ℕ)) (a := (a : ℕ)) (b := (b : ℕ)) (by omega)
      (by omega) ⟨(a : ℕ) + b, by omega⟩ rfl).trans ?_
    exact congrArg₂ Sum.elim (congrArg _ (by omega)) rfl
  · refine (stepVector_thirdPair hn (s := (s : ℕ)) (a := (a : ℕ)) (b := (b : ℕ)) (by omega)
      (by omega) ⟨(a.rev : ℕ) + (b.rev : ℕ), by simp only [Fin.val_rev]; omega⟩
      (by simp only [Fin.val_rev]; omega)).trans ?_
    exact congrArg₂ Sum.elim (congrArg _ (by simp only [Fin.val_rev]; omega))
      (congrArg _ (by simp only [Fin.val_rev]; omega))
  · refine (stepVector_fourthPair hn (s := (s : ℕ)) (a := (a : ℕ)) (b := (b : ℕ)) (by omega)
      (by omega) ⟨(a : ℕ) + b, by omega⟩ rfl).trans ?_
    exact congrArg₂ Sum.elim (congrArg _ (by omega))
      (congrArg _ (by omega))

end QuantumGroup.ClusterRealisation
