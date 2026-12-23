/-
The word of a polygon of heights, and of a small circle at a spot, in turned blocks.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightLine
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.StripChange
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.TwistWord

/-!
# Words of polygons in turned blocks

In blocks turned by `m` the polygon of heights `h` has, over the strip `j`, the step of the
integral parts of `h` less the turn of the part of the strip. So it spells a product of
`U ^ (-step) * S * V ^ (-step)` over the pairs of strips. A small circle at a spot spells
`V * U⁻¹`, whatever the turn.

## Main definitions

* `Manifold3.SeifertIsotopy.turnedStep`

## Main results

* `Manifold3.SeifertBlocks.representsLoop_heightLine`
* `Manifold3.SeifertBlocks.representsLoop_spotCircle`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The step of the integral parts of the heights over the strip `j`, less the turn there. -/
def turnedStep (m : Fin 3 → ℤ) (h : ℤ → ℝ) (j : ℤ) : ℤ :=
  ⌊h (j + 1)⌋ - ⌊h j⌋ - m (stripPart j)

namespace BandCoord

/-- Across a strip the rise grows by the turn of its part. -/
theorem turnRise_succ (m : Fin 3 → ℤ) (j : ℤ) :
    turnRise m (j + 1) = turnRise m j + m (stripPart j) := by
  obtain ⟨l, rfl | rfl⟩ := Int.even_or_odd' j
  · rw [turnRise, turnRise, stripPart, if_pos (even_two_mul l),
      show (2 * l + 1 + 1) / 2 = l + 1 by omega, show (2 * l + 1) / 2 = l by omega,
      show 2 * l / 2 = l by omega]
    ring
  · rw [turnRise, turnRise, stripPart, if_neg (by simp),
      show (2 * l + 1 + 1 + 1) / 2 = l + 1 by omega, show (2 * l + 1 + 1) / 2 = l + 1 by omega,
      show (2 * l + 1) / 2 = l by omega]
    ring

end BandCoord

/-- The steps of periodic heights are periodic. -/
theorem turnedStep_add_period {P Q : ℤ} {h : ℤ → ℝ} (hh : ∀ m, h (m + 2 * P) = h m + Q)
    (m : Fin 3 → ℤ) (j : ℤ) : turnedStep m h (j + 2 * P) = turnedStep m h j := by
  have hs : stripPart (j + 2 * P) = stripPart j := by simp [stripPart, Int.even_add]
  simp only [turnedStep, hs]
  rw [show j + 2 * P + 1 = j + 1 + 2 * P by ring, hh, hh, Int.floor_add_intCast,
    Int.floor_add_intCast]
  ring

end Manifold3.SeifertIsotopy

namespace Manifold3.SeifertBlocks

open SeifertIsotopy SeifertIsotopy.Blowup SeifertIsotopy.Quarters

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {α β a b α' a' : Fin 3 → ℤ} (B : SeifertBlocks o α β a b) (B' : SeifertBlocks o α' β a' b)
  {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (hg : IsSaddleProfile (Sweep.profile ε))
  {m : Fin 3 → ℤ}
  (hB' : ∀ φ, ∀ z ∈ domain, B'.pants (φ, z) = B.pants (φ + Complex.arg (turnMap m z), z))
  {Q' : Quarters ↥(B'.height ε ⁻¹' {midValue})} (hQ' : B'.IsLevelQuarters hg Q')
  (f : C(↥(B.height ε ⁻¹' {midValue}), ↥(B'.height ε ⁻¹' {midValue}))) (hf : ∀ x, (f x : M) = x)

omit [T2Space M] in
include hε hε' hB' hQ' hf in
/-- **The word of a closed polygon of heights** over `2 P` strips in turned blocks. -/
theorem representsLoop_heightLine {P : ℕ} (hP : 0 < P) {h : ℤ → ℝ} (hh' : ∀ n, ∀ z : ℤ, h n ≠ z)
    {c : C(Circle, ↥(B'.height ε ⁻¹' {midValue}))}
    (hc : ∀ t : ℝ, (c (Circle.exp (2 * π * t)) : M) = B.levelChart hg (heightLine P h t)) :
    FundamentalGroup.RepresentsLoop ((List.range P).map fun l : ℕ =>
      Q'.letters.U⁻¹ ^ turnedStep m h (2 * (l : ℤ)) * Q'.letters.S *
        Q'.letters.V⁻¹ ^ turnedStep m h (2 * (l : ℤ) + 1)).prod⁻¹ c := by
  have hPR : (0 : ℝ) < P := Nat.cast_pos.2 hP
  have hτ : ∀ j : ℕ, 2 * ((P : ℤ) : ℝ) * ((j : ℝ) / (2 * P)) = ((j : ℤ) : ℝ) := fun j => by
    push_cast
    field_simp
  have hc' : ∀ t : unitInterval,
      (c (Circle.exp (2 * π * t)) : M) = B.levelChart hg (heightLine P h t) := fun t => hc t
  have ha : ∀ j ≤ 2 * P, (fun j : ℕ => ⌊h j⌋ + 1) j =
      ⌊(heightLine P h ((j : ℝ) / (2 * P))).im⌋ + 1 := fun j _ => by
    rw [heightLine_im, hτ, interpolate_intCast]
  have key := B.representsLoop_levelChart_resected B' hε hε' hg hB' hQ' f hf (c := c)
    (γ := heightLine P h) (continuous_heightLine _ _) (heightLine_notMem_spots hh')
    hc' (N := 2 * P) (τ := fun j => (j : ℝ) / (2 * P)) (by simp)
    (by push_cast; field_simp) (k := fun j => (j : ℤ)) (s := fun j => (j : ℤ))
    (fun j _ => by rw [heightLine_re]; push_cast; field_simp)
    ha
    (fun j _ => ⟨.inl rfl, .inr (by push_cast; ring)⟩)
    fun j _ t ht => by
      rw [uIcc_of_le (by gcongr; omega)] at ht
      rw [heightLine_re]
      push_cast at ht ⊢
      rw [mem_Icc, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)] at ht
      constructor <;> linarith [ht.1, ht.2]
  convert key using 2
  rw [Quarters.prod_range_two_mul]
  refine congrArg List.prod (List.map_congr_left fun l _ => ?_)
  have he : Even (((2 * l : ℕ) : ℤ)) := ⟨l, by push_cast; ring⟩
  have ho : ¬Even (((2 * l + 1 : ℕ) : ℤ)) := by
    rw [Int.not_even_iff_odd]; exact ⟨l, by push_cast; ring⟩
  have hstep : ∀ j : ℕ, ⌊h ((j + 1 : ℕ) : ℤ)⌋ + 1 -
      BandCoord.turnRise m ((j + 1 : ℕ) : ℤ) - (⌊h (j : ℤ)⌋ + 1 - BandCoord.turnRise m (j : ℤ)) =
        turnedStep m h (j : ℤ) := fun j => by
    rw [turnedStep, Nat.cast_succ, BandCoord.turnRise_succ]
    ring
  have he' : Even (((2 * l + 1 + 1 : ℕ) : ℤ)) := ⟨l + 1, by push_cast; ring⟩
  rw [Q'.pieceWord_of_even he, Q'.pieceWord_of_odd ho, if_neg ho, if_pos he', inv_one, mul_one,
    hstep (2 * l), hstep (2 * l + 1)]
  push_cast
  simp only [Quarters.letters, mul_assoc]

omit [T2Space M] in
include hε hε' hB' hQ' hf in
/-- **The word of a small circle at the origin**, run from the top to the left. -/
theorem representsLoop_spotCircle {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2)
    {c : C(Circle, ↥(B'.height ε ⁻¹' {midValue}))}
    (hc : ∀ t : ℝ, (c (Circle.exp (2 * π * t)) : M) =
      B.levelChart hg ⟨-(r * Real.sin (2 * π * t)), r * Real.cos (2 * π * t)⟩) :
    FundamentalGroup.RepresentsLoop (Q'.letters.V * Q'.letters.U⁻¹)⁻¹ c := by
  set γ : ℝ → ℂ := fun t => ⟨-(r * Real.sin (2 * π * t)), r * Real.cos (2 * π * t)⟩ with hγdef
  have hγ : Continuous γ := Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous fun t : ℝ => (-(r * Real.sin (2 * π * t)), r * Real.cos (2 * π * t)) by
      fun_prop)
  have hoff : ∀ t, γ t ∉ spots := by
    rintro t ⟨i, j, hi, hj⟩
    set S := Real.sin (2 * π * t)
    set C := Real.cos (2 * π * t)
    simp only [γ] at hi hj
    have hS : |r * S| ≤ r := by
      rw [abs_mul, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (Real.abs_sin_le_one _)
    have hC : |r * C| ≤ r := by
      rw [abs_mul, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (Real.abs_cos_le_one _)
    have hi0 : i = 0 := Int.abs_lt_one_iff.1 <| by
      have : |(i : ℝ)| < 1 := by
        rw [show (i : ℝ) = -(2 * (r * S)) by linarith, abs_neg, abs_mul, abs_two]
        linarith
      exact_mod_cast this
    have hj0 : j = 0 := Int.abs_lt_one_iff.1 <| by
      have : |(j : ℝ)| < 1 := by
        rw [← hj]
        linarith
      exact_mod_cast this
    have hS0 : S = 0 := by
      rw [hi0, Int.cast_zero, zero_div, neg_eq_zero, mul_eq_zero] at hi
      exact hi.resolve_left hr.ne'
    have hC0 : C = 0 := by
      rw [hj0, Int.cast_zero, mul_eq_zero] at hj
      exact hj.resolve_left hr.ne'
    simpa [S, C, hS0, hC0] using Real.sin_sq_add_cos_sq (2 * π * t)
  have hneg : ⌊-r⌋ = (-1 : ℤ) := Int.floor_eq_iff.2
    ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hpos : ⌊r⌋ = (0 : ℤ) := Int.floor_eq_iff.2
    ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hc' : ∀ t : unitInterval, (c (Circle.exp (2 * π * t)) : M) = B.levelChart hg (γ t) :=
    fun t => hc t
  have ha : ∀ j ≤ 2, (fun j : ℕ => if j = 1 then (0 : ℤ) else 1) j =
      ⌊(γ ((j : ℝ) / 2)).im⌋ + 1 := fun j hj => by
    interval_cases j <;> norm_num [γ, show 2 * π * (1 / 2 : ℝ) = π by ring, hneg, hpos]
  have key := B.representsLoop_levelChart_resected B' hε hε' hg hB' hQ' f hf (c := c)
    (γ := γ) hγ hoff hc' (N := 2) (τ := fun j => (j : ℝ) / 2) (by simp) (by norm_num)
    (k := fun j => if j = 0 then -1 else 0) (s := fun _ => 0)
    (fun j hj => by interval_cases j <;> norm_num [γ, show 2 * π * (1 / 2 : ℝ) = π by ring])
    ha
    (fun j hj => by interval_cases j <;> simp)
    fun j hj t ht => by
      interval_cases j <;> norm_num [uIcc_of_le] at ht ⊢ <;> simp only [γ]
      · have h0 : 0 ≤ Real.sin (2 * π * t) := Real.sin_nonneg_of_nonneg_of_le_pi
          (by nlinarith [Real.pi_pos, ht.1]) (by nlinarith [Real.pi_pos, ht.2])
        constructor <;> nlinarith [Real.sin_le_one (2 * π * t)]
      · have h0 : Real.sin (2 * π * t) ≤ 0 := by
          rw [← Real.sin_sub_two_pi]
          exact Real.sin_nonpos_of_nonpos_of_neg_pi_le
            (by nlinarith [Real.pi_pos, ht.2]) (by nlinarith [Real.pi_pos, ht.1])
        constructor <;> nlinarith [Real.neg_one_le_sin (2 * π * t)]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one, Nat.reduceAdd,
    Quarters.pieceWord_of_odd Q' (show ¬Even (-1 : ℤ) by decide), if_pos Even.zero,
    Quarters.pieceWord_of_even Q' Even.zero, if_true, Nat.one_ne_zero,
    OfNat.ofNat_ne_one, zero_ne_one, if_false, one_mul, inv_one] at key
  norm_num [BandCoord.turnRise] at key
  convert key using 2
  simp [Quarters.letters]

end Manifold3.SeifertBlocks

end
