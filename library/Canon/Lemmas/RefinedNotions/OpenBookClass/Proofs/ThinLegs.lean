/-
Disjoint arcs in the plane from places on a line to a short interval, close to the line.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.Hairpins

/-!
# Thin legs

The feet of tunnels stand on a line.  From each foot an arc leads at a small height over the feet
before it to a short interval of the line.  The arcs are disjoint: those from later feet run higher.

## Main definitions

* `RefinedNotions.OpenBookClass.IsLegData`: the positions of the feet and the directions of the arcs
  there.
* `RefinedNotions.OpenBookClass.thinLeg`: the arcs.

## Main results

* `RefinedNotions.OpenBookClass.IsLegData.thinLeg_injective`: they are embedded and disjoint.
-/

open Set Function Topology
open FurtherProofs.ContactClass
open scoped Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {d : ℕ}

/-- The positions `a k x` of the points of the feet `k` and the angles `g j` under which an arc
passes the tunnel `j`, up to the distance `R` from its middle. -/
structure IsLegData (b δ R : ℝ) (a : Fin d × Bool → ℝ → ℝ) (g : Fin d → ℝ → ℝ) : Prop where
  pos : 0 < δ
  radius_mem : R ∈ Ioc (0 : ℝ) 1
  continuous_position : ∀ k, Continuous (a k)
  injective : ∀ k, Injective (a k)
  mem : ∀ k, ∀ x ∈ Icc (-1 : ℝ) 1, a k x ∈ Ioo (b + 2 * δ) (b + 2 * π - 2 * δ)
  position_ne : ∀ k k', k ≠ k' → a k 0 ≠ a k' 0
  position_lt : ∀ k k', a k 0 < a k' 0 → ∀ x x', a k x < a k' x'
  continuous_angle : ∀ j, Continuous (g j)
  abs_lt : ∀ j t, |t| ≤ 1 → |g j t| < π / 2
  mul_cos_lt : ∀ (k : Fin d × Bool), ∀ y ∈ Ico (0 : ℝ) 1,
    y * Real.cos (g k.1 (endHeight k.2 * y)) < Real.cos (g k.1 (endHeight k.2))
  cos_lt : ∀ k k' : Fin d × Bool, a k 0 < a k' 0 →
    Real.cos (g k.1 (endHeight k.2)) < Real.cos (g k'.1 (endHeight k'.2))

/-- The point of the foot `k` at the distance `R * y` from its middle, in the coordinates position
and height. -/
def footPoint (R : ℝ) (a : Fin d × Bool → ℝ → ℝ) (g : Fin d → ℝ → ℝ) (k : Fin d × Bool) (y : ℝ) :
    ℝ × ℝ :=
  (a k (R * y * Real.sin (g k.1 (endHeight k.2 * y))),
    Real.arctan (R * y * Real.cos (g k.1 (endHeight k.2 * y))))

/-- **The leg** from the foot `k`: out of the foot, along to a place beside `b` and down. -/
def thinLeg (b δ R : ℝ) (a : Fin d × Bool → ℝ → ℝ) (g : Fin d → ℝ → ℝ) (k : Fin d × Bool) (y : ℝ) :
    ℝ × ℝ :=
  ((footPoint R a g k (unitClamp y)).1 +
      (hairpinEnd b δ (a k 0) - (footPoint R a g k 1).1) * unitClamp (y - 1),
    (footPoint R a g k (unitClamp y)).2 * (1 - unitClamp (y - 2)))

section Clamp

variable {y : ℝ}

/-- Numbers below zero. -/
theorem unitClamp_of_nonpos (hy : y ≤ 0) : unitClamp y = 0 := by
  rw [unitClamp, max_eq_left ((min_le_right _ _).trans hy)]

/-- Numbers above one. -/
theorem unitClamp_of_one_le (hy : 1 ≤ y) : unitClamp y = 1 := by
  rw [unitClamp, min_eq_left hy, max_eq_right zero_le_one]

/-- Numbers between. -/
theorem unitClamp_of_mem (hy : y ∈ Icc (0 : ℝ) 1) : unitClamp y = y := by
  rw [unitClamp, min_eq_right hy.2, max_eq_right hy.1]

end Clamp

variable {b δ R : ℝ} {a : Fin d × Bool → ℝ → ℝ} {g : Fin d → ℝ → ℝ} {k k' : Fin d × Bool}
  {y y' : ℝ}

/-- The three parts of a leg. -/
theorem thinLeg_cases (hy : y ∈ Icc (0 : ℝ) 3) :
    (y ≤ 1 ∧ thinLeg b δ R a g k y = footPoint R a g k y) ∨
      (1 < y ∧ y ≤ 2 ∧ thinLeg b δ R a g k y = ((footPoint R a g k 1).1 +
        (hairpinEnd b δ (a k 0) - (footPoint R a g k 1).1) * (y - 1), (footPoint R a g k 1).2)) ∨
      2 < y ∧ thinLeg b δ R a g k y =
        (hairpinEnd b δ (a k 0), (footPoint R a g k 1).2 * (3 - y)) := by
  rcases le_or_gt y 1 with h | h
  · refine Or.inl ⟨h, ?_⟩
    rw [thinLeg, unitClamp_of_mem ⟨hy.1, h⟩, unitClamp_of_nonpos (by linarith),
      unitClamp_of_nonpos (by linarith), mul_zero, add_zero, sub_zero, mul_one]
  rcases le_or_gt y 2 with h' | h'
  · refine Or.inr (Or.inl ⟨h, h', ?_⟩)
    rw [thinLeg, unitClamp_of_one_le h.le, unitClamp_of_mem ⟨by linarith, by linarith⟩,
      unitClamp_of_nonpos (by linarith), sub_zero, mul_one]
  · refine Or.inr (Or.inr ⟨h', ?_⟩)
    rw [thinLeg, unitClamp_of_one_le h.le, unitClamp_of_one_le (by linarith),
      unitClamp_of_mem ⟨by linarith, by linarith [hy.2]⟩]
    refine Prod.ext ?_ ?_ <;>
    · simp only [mul_one]
      ring

namespace IsLegData

variable (hD : IsLegData b δ R a g)
include hD

/-- Legs are continuous. -/
theorem continuous_thinLeg (k : Fin d × Bool) : Continuous (thinLeg b δ R a g k) := by
  have h1 : Continuous unitClamp := by
    unfold unitClamp
    fun_prop
  have h2 := hD.continuous_position k
  have h3 := hD.continuous_angle k.1
  unfold thinLeg footPoint
  fun_prop

/-- The sine and the cosine of the angle on the way out of a foot. -/
theorem cos_pos (k : Fin d × Bool) (hy : y ∈ Icc (0 : ℝ) 1) :
    0 < Real.cos (g k.1 (endHeight k.2 * y)) := by
  refine Real.cos_pos_of_mem_Ioo (_root_.abs_lt.1 (hD.abs_lt k.1 _ ?_))
  have h1 : |endHeight k.2| = 1 := by cases k.2 <;> simp [endHeight]
  rw [abs_mul, h1, one_mul, abs_of_nonneg hy.1]
  exact hy.2

/-- A point of a foot is at a position of the foot. -/
theorem mul_sin_mem (k : Fin d × Bool) (hy : y ∈ Icc (0 : ℝ) 1) :
    R * y * Real.sin (g k.1 (endHeight k.2 * y)) ∈ Icc (-1 : ℝ) 1 := by
  refine abs_le.1 ?_
  rw [abs_mul, abs_of_nonneg (mul_nonneg hD.radius_mem.1.le hy.1)]
  exact mul_le_one₀ (mul_le_one₀ hD.radius_mem.2 hy.1 hy.2) (abs_nonneg _) (Real.abs_sin_le_one _)

/-- The height of a leg. -/
theorem footPoint_snd_pos (k : Fin d × Bool) (hy : y ∈ Ioc (0 : ℝ) 1) :
    0 < (footPoint R a g k y).2 :=
  Real.arctan_pos.2 (mul_pos (mul_pos hD.radius_mem.1 hy.1) (hD.cos_pos k (Ioc_subset_Icc_self hy)))

/-- The foot is below the leg. -/
theorem footPoint_snd_lt (k : Fin d × Bool) (hy : y ∈ Ico (0 : ℝ) 1) :
    (footPoint R a g k y).2 < (footPoint R a g k 1).2 := by
  refine Real.arctan_strictMono ?_
  have h1 := mul_lt_mul_of_pos_left (hD.mul_cos_lt k y hy) hD.radius_mem.1
  rwa [mul_one, mul_one, mul_assoc]

/-- The end of a leg is before all feet. -/
theorem hairpinEnd_mem (k : Fin d × Bool) : hairpinEnd b δ (a k 0) ∈ Ioo b (b + δ) := by
  have h1 := hD.mem k 0 (by simp)
  exact (hairpinEnd_spec hD.pos ⟨h1.1, by linarith [h1.2, hD.pos]⟩).1

/-- The extent of a leg. -/
theorem thinLeg_mem (hy : y ∈ Icc (0 : ℝ) 3) : hairpinEnd b δ (a k 0) ≤ (thinLeg b δ R a g k y).1 ∧
    (∃ x ∈ Icc (-1 : ℝ) 1, (thinLeg b δ R a g k y).1 ≤ a k x) ∧
    (thinLeg b δ R a g k y).2 ≤ (footPoint R a g k 1).2 ∧ 0 ≤ (thinLeg b δ R a g k y).2 := by
  have hE := hD.hairpinEnd_mem k
  have hδ := hD.pos
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := by simp
  have hu := hD.footPoint_snd_pos k h1
  have hc := hD.mul_sin_mem k (Ioc_subset_Icc_self h1)
  have hca := hD.mem k _ hc
  change (footPoint R a g k 1).1 ∈ _ at hca
  rcases thinLeg_cases (b := b) (δ := δ) (R := R) (a := a) (g := g) (k := k) hy with
    ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;> rw [e]
  · have hx := hD.mul_sin_mem k ⟨hy.1, h⟩
    have hxa := hD.mem k _ hx
    refine ⟨?_, ⟨_, hx, le_rfl⟩, ?_, ?_⟩
    · change _ ≤ a k _
      linarith [hE.2, hxa.1]
    · rcases h.lt_or_eq with h | rfl
      exacts [(hD.footPoint_snd_lt k ⟨hy.1, h⟩).le, le_rfl]
    · rcases hy.1.lt_or_eq with h0 | rfl
      · exact (hD.footPoint_snd_pos k ⟨h0, h⟩).le
      · simp [footPoint]
  · refine ⟨?_, ⟨_, hc, ?_⟩, le_rfl, hu.le⟩
    · simp only
      nlinarith [hE.2, hca.1]
    · change _ ≤ (footPoint R a g k 1).1
      simp only
      nlinarith [hE.2, hca.1]
  · refine ⟨le_rfl, ⟨_, hc, ?_⟩, ?_, mul_nonneg hu.le (by linarith [hy.2])⟩
    · change _ ≤ (footPoint R a g k 1).1
      linarith [hE.2, hca.1]
    · simp only
      nlinarith

/-- Legs are above the line up to their ends. -/
theorem thinLeg_snd_mem (hy : y ∈ Ioo (0 : ℝ) 3) :
    (thinLeg b δ R a g k y).2 ∈ Ioo 0 (π / 2) := by
  have h1 := hD.footPoint_snd_pos k (y := 1) (by simp)
  refine ⟨?_, (hD.thinLeg_mem (k := k) (Ioo_subset_Icc_self hy)).2.2.1.trans_lt
    (Real.arctan_lt_pi_div_two _)⟩
  rcases thinLeg_cases (b := b) (δ := δ) (R := R) (a := a) (g := g) (k := k)
    (Ioo_subset_Icc_self hy) with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;> rw [e]
  exacts [hD.footPoint_snd_pos k ⟨hy.1, h⟩, h1, mul_pos h1 (sub_pos.2 hy.2)]

omit hD in
/-- The end of a leg. -/
theorem thinLeg_three : thinLeg b δ R a g k 3 = (hairpinEnd b δ (a k 0), 0) := by
  rcases thinLeg_cases (b := b) (δ := δ) (R := R) (a := a) (g := g) (k := k) (y := 3)
    (by norm_num) with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, e⟩
  · norm_num at h
  · norm_num at h
  · simpa using e

/-- Legs from two feet are disjoint. -/
theorem thinLeg_ne (hlt : a k 0 < a k' 0) (hy : y ∈ Icc (0 : ℝ) 3) (hy' : y' ∈ Icc (0 : ℝ) 3) :
    thinLeg b δ R a g k y ≠ thinLeg b δ R a g k' y' := fun he => by
  obtain ⟨h1, ⟨x, -, hx⟩, h2, -⟩ := hD.thinLeg_mem (k := k) hy
  rw [he] at h1 hx h2
  rcases thinLeg_cases (b := b) (δ := δ) (R := R) (a := a) (g := g) (k := k') hy' with
    ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;> rw [e] at h1 hx h2
  · exact (hD.position_lt k k' hlt x _).not_ge hx
  · refine h2.not_gt (Real.arctan_strictMono ?_)
    simpa using mul_lt_mul_of_pos_left (hD.cos_lt k k' hlt) hD.radius_mem.1
  · have := hD.pos
    refine h1.not_gt (show hairpinEnd b δ (a k' 0) < hairpinEnd b δ (a k 0) from ?_)
    rw [hairpinEnd, hairpinEnd]
    gcongr

/-- **Legs are embedded and disjoint.** -/
theorem thinLeg_injective (hy : y ∈ Ioc (0 : ℝ) 3) (hy' : y' ∈ Ioc (0 : ℝ) 3)
    (he : thinLeg b δ R a g k y = thinLeg b δ R a g k' y') : k = k' ∧ y = y' := by
  have hyc := Ioc_subset_Icc_self hy
  have hyc' := Ioc_subset_Icc_self hy'
  obtain rfl : k = k' := by
    by_contra hne
    rcases lt_or_gt_of_ne (hD.position_ne k k' hne) with h | h
    exacts [hD.thinLeg_ne h hyc hyc' he, hD.thinLeg_ne h hyc' hyc he.symm]
  refine ⟨rfl, ?_⟩
  have hE := hD.hairpinEnd_mem k
  have hδ := hD.pos
  have hR := hD.radius_mem.1
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := by simp
  have hu := hD.footPoint_snd_pos k h1
  have hpos : ∀ {y}, y ∈ Icc (0 : ℝ) 1 → b + 2 * δ < (footPoint R a g k y).1 := fun hy =>
    (hD.mem k _ (hD.mul_sin_mem k hy)).1
  have hca := hpos (Ioc_subset_Icc_self h1)
  -- the first part and the others
  have key : ∀ {y y'}, y ∈ Ioc (0 : ℝ) 1 → y' ∈ Ioc (1 : ℝ) 3 →
      footPoint R a g k y ≠ thinLeg b δ R a g k y' := fun {y y'} hy hy' he => by
    rcases thinLeg_cases (b := b) (δ := δ) (R := R) (a := a) (g := g) (k := k)
      (y := y') ⟨zero_le_one.trans hy'.1.le, hy'.2⟩ with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩
    · exact h.not_gt hy'.1
    · rw [e] at he
      rcases hy.2.lt_or_eq with h2 | rfl
      · exact (hD.footPoint_snd_lt k ⟨hy.1.le, h2⟩).ne (congrArg Prod.snd he :)
      · have h3 := congrArg Prod.fst he
        simp only at h3
        nlinarith [hE.2]
    · rw [e] at he
      have h3 := hpos (Ioc_subset_Icc_self hy)
      rw [he] at h3
      linarith [hE.2]
  have hcase := fun {y} => thinLeg_cases (b := b) (δ := δ) (R := R) (a := a) (g := g) (k := k)
    (y := y)
  rcases hcase hyc with ⟨h, e⟩ | ⟨h, h0, e⟩ | ⟨h, e⟩ <;>
    rcases hcase hyc' with ⟨h', e'⟩ | ⟨h', h0', e'⟩ | ⟨h', e'⟩
  · rw [e, e'] at he
    have h2 := hD.injective k (congrArg Prod.fst he)
    have h3 := Real.arctan_injective (congrArg Prod.snd he)
    have h4 : (R * y) ^ 2 = (R * y') ^ 2 := by
      have p := Real.sin_sq_add_cos_sq (g k.1 (endHeight k.2 * y))
      have p' := Real.sin_sq_add_cos_sq (g k.1 (endHeight k.2 * y'))
      generalize Real.sin (g k.1 (endHeight k.2 * y)) = s at *
      generalize Real.cos (g k.1 (endHeight k.2 * y)) = c at *
      generalize Real.sin (g k.1 (endHeight k.2 * y')) = s' at *
      generalize Real.cos (g k.1 (endHeight k.2 * y')) = c' at *
      linear_combination (-(R * y) ^ 2) * p + (R * y') ^ 2 * p' +
        (R * y * s + R * y' * s') * h2 + (R * y * c + R * y' * c') * h3
    rw [sq_eq_sq₀ (mul_nonneg hR.le hy.1.le) (mul_nonneg hR.le hy'.1.le)] at h4
    exact mul_left_cancel₀ hR.ne' h4
  · exact absurd (e.symm.trans he) (key ⟨hy.1, h⟩ ⟨h', hy'.2⟩)
  · exact absurd (e.symm.trans he) (key ⟨hy.1, h⟩ ⟨one_lt_two.trans h', hy'.2⟩)
  · exact absurd (e'.symm.trans he.symm) (key ⟨hy'.1, h'⟩ ⟨h, hy.2⟩)
  · rw [e, e'] at he
    have h2 := congrArg Prod.fst he
    simp only [add_right_inj] at h2
    linarith [mul_left_cancel₀ (by linarith [hE.2] :
      hairpinEnd b δ (a k 0) - (footPoint R a g k 1).1 ≠ 0) h2]
  · rw [e, e'] at he
    nlinarith [congrArg Prod.snd he]
  · exact absurd (e'.symm.trans he.symm) (key ⟨hy'.1, h'⟩ ⟨one_lt_two.trans h, hy.2⟩)
  · rw [e, e'] at he
    nlinarith [congrArg Prod.snd he]
  · rw [e, e'] at he
    linarith [mul_left_cancel₀ hu.ne' (congrArg Prod.snd he)]

end IsLegData

end RefinedNotions.OpenBookClass

end
