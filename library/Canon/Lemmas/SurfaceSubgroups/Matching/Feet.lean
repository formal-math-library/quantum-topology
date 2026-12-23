import Canon.Lemmas.SurfaceSubgroups.Matching.Cells
import Canon.Lemmas.SurfaceSubgroups.Matching.Grid
import Canon.Lemmas.SurfaceSubgroups.Matching.Weights

/-!
# Matching equidistributed feet

Weighted slots whose feet are equidistributed on the torus of periods of each axis can be glued
with shears near one: a slot is matched to a slot on the same axis whose foot is nearly the
reversed translate by one, and is paired with the reversal of the latter.

## Main definitions

* `SurfaceSubgroups.Matching.WeightedFeet`: weighted slots with their feet on the axes.
* `SurfaceSubgroups.Matching.WeightedFeet.IsEquidistributed`: two-sided bounds on the translated
  cells of a grid.

## Main results

* `SurfaceSubgroups.Matching.WeightedFeet.exists_gluedPants`: the glued pants.
-/

open scoped MatrixGroups Real
open Finset
open Hyperbolic.GoodPants (axisShift seamShift)

noncomputable section

namespace SurfaceSubgroups.Matching

/-- The coordinates `(u, v)` of `z` on the torus of periods `τ` and `2πi`, with
`z = uτ + 2πiv`. -/
def coords (τ z : ℂ) : ℝ × ℝ :=
  (z.re / τ.re, (z.im - z.re / τ.re * τ.im) / (2 * π))

/-- A number is recovered from its coordinates. -/
theorem coords_spec {τ : ℂ} (hτ : τ.re ≠ 0) (z : ℂ) :
    ((coords τ z).1 : ℂ) * τ + ((coords τ z).2 : ℂ) * (2 * π * Complex.I) = z := by
  have hπ := Real.pi_ne_zero
  have h₁ : (coords τ z).1 * τ.re = z.re := by simp [coords, hτ]
  have h₂ : (coords τ z).1 * τ.im + (coords τ z).2 * (2 * π) = z.im := by
    simp [coords]
  apply Complex.ext <;> simp [h₁, h₂]

/-- The translations along the axis compose by adding. -/
theorem axisShift_add (z w : ℂ) : axisShift (z + w) = axisShift z * axisShift w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Hyperbolic.GoodPants.coe_axisShift, Matrix.mul_apply, ← Complex.exp_add] <;> ring_nf

/-- The flip reverses a translation. -/
theorem flip_mul_axisShift (z : ℂ) :
    Hyperbolic.GoodPants.flip * axisShift z = axisShift (-z) * Hyperbolic.GoodPants.flip := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Hyperbolic.GoodPants.coe_axisShift, Hyperbolic.GoodPants.coe_flip, Matrix.mul_apply,
      neg_div]

/-- The whole turn about the axis is `-1`. -/
theorem axisShift_two_pi_I : axisShift (2 * π * Complex.I) = -1 := by
  have h : Complex.exp (π * Complex.I) = -1 := Complex.exp_pi_mul_I
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Hyperbolic.GoodPants.coe_axisShift, show (2 * (π : ℂ) * Complex.I) / 2 = π * Complex.I by
      ring, Complex.exp_neg, h]

variable {Γ : Subgroup SL(2, ℂ)}

variable (Γ) in
/-- Weighted slots with the positions of their feet on finitely many axes. -/
structure WeightedFeet where
  /-- The slots. -/
  Slot : Type
  [fintype : Fintype Slot]
  /-- The axes, each with an orientation. -/
  Axis : Type
  /-- The next cuff of the same pants. -/
  rot : Equiv.Perm Slot
  /-- The pants have three cuffs. -/
  rot_rot_rot : ∀ s, rot (rot (rot s)) = s
  /-- The rotation fixes no slot. -/
  rot_ne : ∀ s, rot s ≠ s
  /-- The slot of the reversed pants at the same foot. -/
  rev : Equiv.Perm Slot
  /-- Reversing twice changes nothing. -/
  rev_rev : ∀ s, rev (rev s) = s
  /-- The complex half length of the cuff of a slot. -/
  halfLength : Slot → ℂ
  /-- The reversed slot has the same half length. -/
  halfLength_rev : ∀ s, halfLength (rev s) = halfLength s
  /-- The oriented axis of a slot. -/
  axis : Slot → Axis
  /-- Slots on one axis have one half length. -/
  halfLength_axis : ∀ s t, axis s = axis t → halfLength s = halfLength t
  /-- A frame on the axis. -/
  base : Axis → SL(2, ℂ)
  /-- The period along the axis. -/
  period : Axis → ℂ
  /-- Periods have positive translation part. -/
  period_re_pos : ∀ a, 0 < (period a).re
  /-- The translation by the period belongs to the group. -/
  base_mem : ∀ a, base a * axisShift (period a) * (base a)⁻¹ ∈ Γ
  /-- The frame at the foot. -/
  frame : Slot → SL(2, ℂ)
  /-- The position of the foot on its axis. -/
  position : Slot → ℂ
  /-- The foot is the frame on the axis moved to the position. -/
  frame_mem : ∀ s, frame s * (base (axis s) * axisShift (position s))⁻¹ ∈ Γ
  /-- The frame of the reversed slot. -/
  rev_mem : ∀ s, frame (rev s) *
    (frame s * (Hyperbolic.GoodPants.flip * axisShift (π * Complex.I)))⁻¹ ∈ Γ
  /-- A cuff is a closed geodesic. -/
  cuff_mem : ∀ s, frame s * axisShift (2 * halfLength s) * (frame s)⁻¹ ∈ Γ
  /-- The frame of the next cuff. -/
  rot_mem : ∀ s, frame (rot s) *
    (frame s * seamShift
        (seam (halfLength s) (halfLength (rot s)) (halfLength (rot (rot s)))) *
      Hyperbolic.GoodPants.flip * axisShift (halfLength (rot s)))⁻¹ ∈ Γ
  /-- The weight of a slot. -/
  weight : Slot → ℝ
  /-- Weights are nonnegative. -/
  weight_nonneg : ∀ s, 0 ≤ weight s
  /-- Slots of one pair of pants have one weight. -/
  weight_rot : ∀ s, weight (rot s) = weight s
  /-- Reversed pants have the same weight. -/
  weight_rev : ∀ s, weight (rev s) = weight s

namespace WeightedFeet

instance (F : WeightedFeet Γ) : Fintype F.Slot := F.fintype

variable (F : WeightedFeet Γ)

/-- The coordinates of the foot of a slot on its torus. -/
def foot (s : F.Slot) : ℝ × ℝ :=
  coords (F.period (F.axis s)) (F.position s)

open Classical in
/-- The weight of the slots on an axis whose feet satisfy a condition. -/
def massWhere (a : F.Axis) (p : ℝ × ℝ → Prop) : ℝ :=
  ∑ s with F.axis s = a ∧ p (F.foot s), F.weight s

/-- The weight of the slots on an axis. -/
def mass (a : F.Axis) : ℝ :=
  F.massWhere a fun _ => True

/-- On each axis every translate of a cell of the `n × m` grid carries between `1 - η` and
`1 + η` times the average weight. -/
def IsEquidistributed (n m : ℕ) [NeZero n] [NeZero m] (η : ℝ) : Prop :=
  ∀ (a : F.Axis) (p : ℝ × ℝ) (k : Fin n × Fin m),
    F.mass a / (n * m) * (1 - η) ≤ F.massWhere a (fun q => cell n m (q + p) = k) ∧
      F.massWhere a (fun q => cell n m (q + p) = k) ≤ F.mass a / (n * m) * (1 + η)

/-- A larger condition gives a larger weight. -/
theorem massWhere_mono (a : F.Axis) {p q : ℝ × ℝ → Prop} (h : ∀ x, p x → q x) :
    F.massWhere a p ≤ F.massWhere a q := by
  classical
  exact sum_le_sum_of_subset_of_nonneg (fun s hs => by
    simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact ⟨hs.1, h _ hs.2⟩)
    fun s _ _ => F.weight_nonneg s

/-- The weight of a condition is nonnegative. -/
theorem massWhere_nonneg (a : F.Axis) (p : ℝ × ℝ → Prop) : 0 ≤ F.massWhere a p := by
  classical exact sum_nonneg fun s _ => F.weight_nonneg s

open Classical in
/-- A sum over a partition of an axis is the weight of the axis. -/
theorem sum_massWhere_eq {κ : Type} [Fintype κ] (a : F.Axis) (g : ℝ × ℝ → κ) :
    ∑ k, F.massWhere a (fun q => g q = k) = F.mass a := by
  simp only [mass, massWhere]
  rw [← sum_fiberwise (s := {s | F.axis s = a ∧ True}) (g := fun s => g (F.foot s))
    (f := F.weight)]
  simp [filter_filter]

/-- A flow between the cells of the feet on an axis and the cells of their translates. -/
theorem exists_cell_flow {n m : ℕ} [NeZero n] [NeZero m] {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1 / 3)
    (hF : F.IsEquidistributed n m η) (a : F.Axis) (p : ℝ × ℝ) :
    ∃ w : Fin n × Fin m → Fin n × Fin m → ℝ, (∀ x y, 0 ≤ w x y) ∧
      (∀ x, ∑ y, w x y = F.massWhere a fun q => cell n m q = x) ∧
      (∀ y, ∑ x, w x y = F.massWhere a fun q => cell n m (q + p) = y) ∧
      ∀ x y, w x y ≠ 0 →
        |(x.1 : ℝ) - y.1| < 1 + 12 * η * n ∧ |(x.2 : ℝ) - y.2| < 1 + 12 * η * m := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  rcases (F.massWhere_nonneg a fun _ => True).eq_or_lt with h0 | hpos
  · have h1 : ∀ c, F.massWhere a c = 0 := fun c =>
      le_antisymm ((F.massWhere_mono a fun _ _ => trivial).trans h0.ge) (F.massWhere_nonneg a c)
    exact ⟨fun _ _ => 0, fun _ _ => le_rfl, fun x => by simp [h1], fun y => by simp [h1],
      fun x y h => absurd rfl h⟩
  obtain ⟨w, hw, hrow, hcol, hnear⟩ := exists_flow_near
    (fun i j => F.massWhere a fun q => cell n m q = (i, j))
    (fun i j => F.massWhere a fun q => cell n m (q + p) = (i, j))
    (div_pos hpos (mul_pos hn hm)) hη hη'
    (by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      exact (F.sum_massWhere_eq a (cell n m)).trans
        (F.sum_massWhere_eq a fun q => cell n m (q + p)).symm)
    (fun i j => by simpa only [add_zero, mass] using hF a 0 (i, j))
    (fun i j => hF a p (i, j))
  exact ⟨w, hw, hrow, hcol, hnear⟩

/-- Two fractional parts in cells at most `d` apart differ by less than `(d + 1) / n`. -/
theorem abs_fract_sub_lt {n : ℕ} [NeZero n] {u v d : ℝ}
    (h : |((⌊Int.fract u * n⌋₊ : ℕ) : ℝ) - (⌊Int.fract v * n⌋₊ : ℕ)| < d) :
    |Int.fract v - Int.fract u| < (d + 1) / n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  obtain ⟨h₁, h₂⟩ := (floor_fract_eq_iff u _).1 (rfl : ⌊Int.fract u * n⌋₊ = _)
  obtain ⟨h₃, h₄⟩ := (floor_fract_eq_iff v _).1 (rfl : ⌊Int.fract v * n⌋₊ = _)
  rw [div_le_iff₀ hn] at h₁ h₃
  rw [lt_div_iff₀ hn] at h₂ h₄
  obtain ⟨h₅, h₆⟩ := abs_lt.1 h
  rw [abs_lt]
  constructor
  · rw [neg_lt, neg_sub, lt_div_iff₀ hn]; nlinarith
  · rw [lt_div_iff₀ hn]; nlinarith

/-- The translation of the feet that makes a perfect partner land on the foot: back by one and by
a half turn. -/
def shift (a : F.Axis) : ℝ × ℝ :=
  coords (F.period a) (-(1 + π * Complex.I))

/-- Slots in nearby cells can be glued, one of them reversed, with a shear near one. -/
theorem exists_shear (hneg : (-1 : SL(2, ℂ)) ∈ Γ) {n m : ℕ} [NeZero n] [NeZero m] {d d' : ℝ}
    {s t : F.Slot} (ht : F.axis (F.rev t) = F.axis s)
    (h₁ : |((cell n m (F.foot s)).1 : ℝ) -
      (cell n m (F.foot (F.rev t) + F.shift (F.axis s))).1| < d)
    (h₂ : |((cell n m (F.foot s)).2 : ℝ) -
      (cell n m (F.foot (F.rev t) + F.shift (F.axis s))).2| < d') :
    ∃ σ : ℂ, ‖σ - 1‖ ≤ ‖F.period (F.axis s)‖ * ((d + 1) / n) + 2 * π * ((d' + 1) / m) ∧
      F.frame t * (F.frame s * axisShift σ * Hyperbolic.GoodPants.flip)⁻¹ ∈ Γ := by
  set a := F.axis s
  set τ := F.period a
  have hτ : τ.re ≠ 0 := (F.period_re_pos a).ne'
  set P := F.foot s with hPdef
  set Q := F.foot (F.rev t) + F.shift a with hQdef
  set du : ℝ := Int.fract Q.1 - Int.fract P.1
  set dv : ℝ := Int.fract Q.2 - Int.fract P.2
  let σ : ℂ := 1 + du * τ + dv * (2 * π * Complex.I)
  refine ⟨σ, ?_, ?_⟩
  · have hdu : |du| ≤ (d + 1) / n := (abs_fract_sub_lt h₁).le
    have hdv : |dv| ≤ (d' + 1) / m := (abs_fract_sub_lt h₂).le
    calc ‖σ - 1‖ ≤ ‖(du : ℂ) * τ‖ + ‖(dv : ℂ) * (2 * π * Complex.I)‖ := by
          simp only [σ, add_sub_cancel_left, add_assoc]; exact norm_add_le _ _
      _ = |du| * ‖τ‖ + |dv| * (2 * π) := by simp [abs_of_pos Real.pi_pos]
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hdu (norm_nonneg τ)
        have := mul_le_mul_of_nonneg_left hdv (by positivity : (0 : ℝ) ≤ 2 * π)
        nlinarith
  · set k : ℤ := ⌊Q.1⌋ - ⌊P.1⌋
    set j : ℤ := ⌊Q.2⌋ - ⌊P.2⌋
    set r := F.position (F.rev t)
    have hpos : r + -(π * Complex.I) =
        ((k : ℂ) * τ + (j : ℂ) * (2 * π * Complex.I)) + F.position s + σ := by
      have hP := coords_spec hτ (F.position s)
      have hT := coords_spec hτ r
      have h1 := coords_spec hτ (-(1 + π * Complex.I))
      have e1 : (Q.1 : ℂ) = (coords τ r).1 + (coords τ (-(1 + π * Complex.I))).1 := by
        simp [hQdef, foot, shift, ht, τ, r, a]
      have e2 : (Q.2 : ℂ) = (coords τ r).2 + (coords τ (-(1 + π * Complex.I))).2 := by
        simp [hQdef, foot, shift, ht, τ, r, a]
      have e3 : (du : ℂ) + k = Q.1 - P.1 := by
        simp only [du, k, Int.fract]; push_cast; ring
      have e4 : (dv : ℂ) + j = Q.2 - P.2 := by
        simp only [dv, j, Int.fract]; push_cast; ring
      have e5 : (P.1 : ℂ) * τ + (P.2 : ℂ) * (2 * π * Complex.I) = F.position s := hP
      simp only [σ]
      linear_combination -hT - h1 + e5 - τ * e1 - (2 * π * Complex.I) * e2
        - τ * e3 - (2 * π * Complex.I) * e4
    have hlat : F.base a * axisShift ((k : ℂ) * τ + (j : ℂ) * (2 * π * Complex.I)) *
        (F.base a)⁻¹ ∈ Γ := by
      let φ : Multiplicative ℂ →* SL(2, ℂ) :=
        { toFun := fun z => F.base a * axisShift z.toAdd * (F.base a)⁻¹
          map_one' := by
            have h : axisShift 0 = 1 := by
              ext i j; fin_cases i <;> fin_cases j <;> simp [Hyperbolic.GoodPants.coe_axisShift]
            simp [h]
          map_mul' := fun z w => by simp [axisShift_add, mul_assoc] }
      have hl' : φ (Multiplicative.ofAdd τ) ∈ Γ := F.base_mem a
      have hπ : φ (Multiplicative.ofAdd (2 * π * Complex.I)) ∈ Γ := by
        show F.base a * axisShift _ * (F.base a)⁻¹ ∈ Γ
        simpa [axisShift_two_pi_I] using hneg
      have := mul_mem (zpow_mem hl' k) (zpow_mem hπ j)
      rw [← map_zpow φ, ← map_zpow φ, ← map_mul, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add,
        zsmul_eq_mul, zsmul_eq_mul] at this
      exact this
    have hrev := F.rev_mem (F.rev t)
    rw [F.rev_rev] at hrev
    have hframe := F.frame_mem (F.rev t)
    rw [ht] at hframe
    set L := axisShift ((k : ℂ) * τ + (j : ℂ) * (2 * π * Complex.I))
    set fl : SL(2, ℂ) := Hyperbolic.GoodPants.flip
    have h' : axisShift r * (fl * axisShift (π * Complex.I)) =
        L * axisShift (F.position s) * axisShift σ * fl := by
      rw [flip_mul_axisShift, ← mul_assoc, ← axisShift_add, hpos, axisShift_add, axisShift_add]
    have key : F.frame t * (F.frame s * axisShift σ * fl)⁻¹ =
        (F.frame t * (F.frame (F.rev t) * (fl * axisShift (π * Complex.I)))⁻¹) *
        (F.frame (F.rev t) * (F.base a * axisShift r)⁻¹) *
        (F.base a * L * (F.base a)⁻¹) *
        (F.frame s * (F.base a * axisShift (F.position s))⁻¹)⁻¹ := by
      rw [show fl * axisShift (π * Complex.I) = (axisShift r)⁻¹ *
        (L * axisShift (F.position s) * axisShift σ * fl) from eq_inv_mul_iff_mul_eq.2 h']
      group
    rw [key]
    exact mul_mem (mul_mem (mul_mem hrev hframe) hlat) (inv_mem (F.frame_mem s))

open Classical in
/-- Equidistributed weighted feet give glued pants containing every slot of nonzero weight. -/
theorem exists_gluedPants (hneg : (-1 : SL(2, ℂ)) ∈ Γ) {R ε : ℝ}
    (hlen : ∀ s, ‖F.halfLength s - R‖ ≤ ε) {n m : ℕ} [NeZero n] [NeZero m] {η : ℝ} (hη : 0 ≤ η)
    (hη' : η ≤ 1 / 3) (hF : F.IsEquidistributed n m η)
    (hsmall : ∀ a, ‖F.period a‖ * (2 / n + 12 * η) + 2 * π * (2 / m + 12 * η) ≤ ε / R)
    {s₀ : F.Slot} (hs₀ : F.weight s₀ ≠ 0) :
    ∃ S : GluedPants Γ, S.IsGood R ε ∧
      ∃ x : S.Slot, S.frame x = F.frame s₀ ∧ S.halfLength x = F.halfLength s₀ := by
  choose w hw hrow hcol hnear using fun a => F.exists_cell_flow hη hη' hF a (F.shift a)
  let A : F.Axis → Fin n × Fin m → ℝ := fun a x => F.massWhere a fun q => cell n m q = x
  let B : F.Axis → Fin n × Fin m → ℝ := fun a y =>
    F.massWhere a fun q => cell n m (q + F.shift a) = y
  let P : F.Slot → Fin n × Fin m := fun s => cell n m (F.foot s)
  let Q : F.Slot → Fin n × Fin m := fun t => cell n m (F.foot t + F.shift (F.axis t))
  -- the flow between two slots of one axis
  let f : F.Slot → F.Slot → ℝ := fun s t => if F.axis t = F.axis s then
    w (F.axis s) (P s) (Q t) * F.weight s * F.weight t /
      (A (F.axis s) (P s) * B (F.axis s) (Q t)) else 0
  have hf : ∀ s t, 0 ≤ f s t := fun s t => by
    simp only [f]
    split_ifs
    · exact div_nonneg (mul_nonneg (mul_nonneg (hw _ _ _) (F.weight_nonneg _))
        (F.weight_nonneg _)) (mul_nonneg (F.massWhere_nonneg _ _) (F.massWhere_nonneg _ _))
    · exact le_rfl
  have hBfib : ∀ a y, ∑ t with F.axis t = a ∧ Q t = y, F.weight t = B a y := fun a y => by
    simp only [B, massWhere]
    refine sum_congr (Finset.ext fun t => ?_) fun _ _ => rfl
    simp only [mem_filter, mem_univ, true_and, Q]
    exact and_congr_right fun h => by rw [h]
  have hAfib : ∀ a x, ∑ s with F.axis s = a ∧ P s = x, F.weight s = A a x := fun a x => by
    simp only [A, massWhere]
    refine sum_congr (Finset.ext fun t => ?_) fun _ _ => rfl
    simp only [mem_filter, mem_univ, true_and, P]
  have hsum : ∀ s, ∑ t, f s t = F.weight s := by
    intro s
    set a := F.axis s
    rcases eq_or_ne (F.weight s) 0 with h0 | h0
    · simp [f, h0]
    have hA : A a (P s) ≠ 0 := fun h => h0 ((sum_eq_zero_iff_of_nonneg fun t _ =>
      F.weight_nonneg t).1 ((hAfib a (P s)).trans h) s (by simp [a]))
    calc ∑ t, f s t = ∑ y, ∑ t with F.axis t = a ∧ Q t = y,
          w a (P s) y * F.weight s / (A a (P s) * B a y) * F.weight t := by
          rw [← sum_fiberwise univ Q]
          refine sum_congr rfl fun y _ => ?_
          simp only [f, sum_filter]
          refine sum_congr rfl fun t _ => ?_
          split_ifs with ha hb hb <;> (simp_all [a]; try ring)
      _ = ∑ y, w a (P s) y * (F.weight s / A a (P s)) := by
          refine sum_congr rfl fun y _ => ?_
          rw [← mul_sum, hBfib]
          rcases eq_or_ne (B a y) 0 with hB | hB
          · have : w a (P s) y = 0 := le_antisymm
              ((single_le_sum (f := fun x => w a x y) (fun x _ => hw a x y) (mem_univ _)).trans
                ((hcol a y).trans hB).le) (hw _ _ _)
            simp [this]
          · field_simp
      _ = F.weight s := by
          rw [← sum_mul, hrow a (P s)]
          exact mul_div_cancel₀ _ hA
  have hsum' : ∀ t, ∑ s, f s t = F.weight t := by
    intro t
    rcases eq_or_ne (F.weight t) 0 with h0 | h0
    · simp [f, h0]
    set a := F.axis t
    have hB : B a (Q t) ≠ 0 := fun h => h0 ((sum_eq_zero_iff_of_nonneg fun t _ =>
      F.weight_nonneg t).1 ((hBfib a (Q t)).trans h) t (by simp [a]))
    calc ∑ s, f s t = ∑ x, ∑ s with F.axis s = a ∧ P s = x,
          w a x (Q t) * F.weight t / (A a x * B a (Q t)) * F.weight s := by
          rw [← sum_fiberwise univ P]
          refine sum_congr rfl fun x _ => ?_
          simp only [f, sum_filter]
          refine sum_congr rfl fun s _ => ?_
          by_cases ha : F.axis s = a
          · by_cases hx : P s = x
            · rw [if_pos hx, if_pos ha.symm, if_pos ⟨ha, hx⟩, ha, hx]; ring
            · rw [if_neg hx, if_neg fun h => hx h.2]
          · rw [if_neg (Ne.symm ha), ite_self, if_neg fun h => ha h.1]
      _ = ∑ x, w a x (Q t) * (F.weight t / B a (Q t)) := by
          refine sum_congr rfl fun x _ => ?_
          rw [← mul_sum, hAfib]
          rcases eq_or_ne (A a x) 0 with hA | hA
          · have : w a x (Q t) = 0 := le_antisymm
              ((single_le_sum (f := fun y => w a x y) (fun y _ => hw a x y) (mem_univ _)).trans
                ((hrow a x).trans hA).le) (hw _ _ _)
            simp [this]
          · field_simp
      _ = F.weight t := by
          rw [← sum_mul, hcol a (Q t)]
          exact mul_div_cancel₀ _ hB
  have hcand : ∀ s t, f s (F.rev t) ≠ 0 → F.halfLength t = F.halfLength s ∧
      ∃ σ : ℂ, ‖σ - 1‖ ≤ ε / R ∧
        F.frame t * (F.frame s * axisShift σ * Hyperbolic.GoodPants.flip)⁻¹ ∈ Γ := by
    intro s t h
    simp only [f, ne_eq, ite_eq_right_iff, not_forall] at h
    obtain ⟨hc, h⟩ := h
    refine ⟨(F.halfLength_rev t).symm.trans (F.halfLength_axis _ _ hc), ?_⟩
    simp only [mul_eq_zero, div_eq_zero_iff, not_or] at h
    obtain ⟨h₁, h₂⟩ := hnear _ _ _ h.1.1.1
    simp only [P, Q, hc] at h₁ h₂
    obtain ⟨σ, hσ, hmem⟩ := F.exists_shear hneg hc h₁ h₂
    refine ⟨σ, hσ.trans (le_trans (le_of_eq ?_) (hsmall (F.axis s))), hmem⟩
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
    have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
    field_simp
    ring
  refine exists_gluedPants_of_matching hneg F.rot F.rot_rot_rot F.rot_ne
    F.halfLength F.frame F.cuff_mem F.rot_mem hlen F.weight
    F.weight_rot (fun s t => (f s (F.rev t) + f t (F.rev s)) / 2)
    (fun s t => by linarith [hf s (F.rev t), hf t (F.rev s)])
    (fun s => ?_) (fun s t => by ring) (fun s t h => ?_) hs₀
  · rw [← sum_div, sum_add_distrib, Equiv.sum_comp F.rev (fun t => f s t), hsum, hsum',
      F.weight_rev]
    ring
  · by_cases h₁ : f s (F.rev t) = 0
    · obtain ⟨hl, σ, hσ, hmem⟩ := hcand t s fun h₂ => h (by simp [h₁, h₂])
      exact ⟨hl.symm, σ, hσ, pair_mem_symm hneg hmem⟩
    · exact hcand s t h₁

end WeightedFeet

end SurfaceSubgroups.Matching
