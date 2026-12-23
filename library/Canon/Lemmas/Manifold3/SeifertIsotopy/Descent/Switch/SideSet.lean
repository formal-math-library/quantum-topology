/-
The standard sides: collars of some ends with half of the fibre over the middle of the pants.
-/
import Canon.Lemmas.Manifold3.SeifertBlocks.Profile
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.Blocks

/-!
# Standard sides

For a parameter `u` and a set `S` of ends the standard side is the union of the collars of radius
`exp u` of the cores in `S` and the product of the middle of the pants with the half of the fibre
where `h cos φ ≤ 0`. The membership is read off on the circles around the ends.

## Main definitions

* `Manifold3.SeifertBlocks.collarEnd`, `Manifold3.SeifertBlocks.middleRegion`
* `Manifold3.SeifertBlocks.stdSide`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertBlocks

/-- The points of the pants beyond the circle with parameter `u` at the end `j`. -/
def collarEnd (u : ℝ) (j : Fin 3) (z : ℂ) : Prop :=
  ![outerRadius u ≤ ‖z‖, ‖z‖ ≤ innerRadius u, ‖z - Sweep.hole‖ ≤ innerRadius u] j

/-- The pants less the open collars. -/
def middleRegion (u : ℝ) : Set ℂ :=
  {z | ‖z‖ ≤ outerRadius u ∧ innerRadius u ≤ ‖z‖ ∧ innerRadius u ≤ ‖z - Sweep.hole‖}

theorem collarEnd_zero (u : ℝ) (z : ℂ) : collarEnd u 0 z ↔ outerRadius u ≤ ‖z‖ :=
  Iff.rfl

theorem collarEnd_one (u : ℝ) (z : ℂ) : collarEnd u 1 z ↔ ‖z‖ ≤ innerRadius u :=
  Iff.rfl

theorem collarEnd_two (u : ℝ) (z : ℂ) : collarEnd u 2 z ↔ ‖z - Sweep.hole‖ ≤ innerRadius u :=
  Iff.rfl

/-- Deep circles are narrow. -/
theorem radii_of_le {u : ℝ} (hu : u ≤ -2) : innerRadius u ≤ 1 / 16 ∧ 3 ≤ outerRadius u := by
  have he : Real.exp u ≤ 1 / 7 := by
    refine (Real.exp_le_exp.2 hu).trans ?_
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    nlinarith [Real.exp_one_gt_d9, Real.exp_pos 1]
  have hs1 : Real.exp u ^ 2 ≤ 1 / 49 := by nlinarith [Real.exp_pos u]
  refine ⟨?_, ?_⟩
  · have h8 := eight_mul_innerRadius_sq u
    have h1 : Real.exp u ^ 2 / (1 + Real.exp u ^ 2) ≤ Real.exp u ^ 2 :=
      div_le_self (sq_nonneg _) (by nlinarith [sq_nonneg (Real.exp u)])
    nlinarith [(innerRadius_mem u).1]
  · have h : 9 / 16 ≤ (1 + Real.exp u ^ 2) / (1 + 7 * Real.exp u ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    nlinarith [outerRadius_sq u, (outerRadius_mem u).1]

/-- The norms on the circles around the ends. -/
theorem norm_ring (v χ : ℝ) :
    ‖ring 0 v χ‖ = outerRadius v ∧ ‖ring 1 v χ‖ = innerRadius v ∧
      ‖ring 2 v χ - Sweep.hole‖ = innerRadius v := by
  have h := norm_mul_exp (innerRadius_mem v).1.le (-χ)
  push_cast at h
  refine ⟨norm_mul_exp (by linarith [(outerRadius_mem v).1]) χ, by simpa [ring] using h, ?_⟩
  simpa [ring, Sweep.hole] using h

/-- The collars in the circles around the ends. -/
theorem collarEnd_ring_iff {u v : ℝ} (hu : u ≤ -2) (hv : v ≤ -2) (i j : Fin 3) (χ : ℝ) :
    collarEnd u i (ring j v χ) ↔ i = j ∧ v ≤ u := by
  obtain ⟨hr, hR⟩ := radii_of_le hu
  obtain ⟨hr', hR'⟩ := radii_of_le hv
  obtain ⟨h0, h1, h2⟩ := norm_ring v χ
  have ha := norm_sub_norm_le (ring 0 v χ) Sweep.hole
  have hb := norm_sub_norm_le Sweep.hole (ring 1 v χ)
  have hc := Sweep.three_quarters_le (ring 2 v χ)
  have hd := norm_add_le (ring 2 v χ - Sweep.hole) Sweep.hole
  rw [Sweep.norm_hole, h0] at ha
  rw [Sweep.norm_hole, h1, norm_sub_rev] at hb
  rw [sub_add_cancel, Sweep.norm_hole, h2] at hd
  rw [h2] at hc
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  all_goals obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  all_goals simp only [collarEnd_zero, collarEnd_one, collarEnd_two, h0, h1, h2,
    strictAnti_outerRadius.le_iff_ge, strictMono_innerRadius.le_iff_le, true_and,
    Fin.reduceEq, false_and, iff_false, not_le]
  all_goals linarith

/-- The collars are filled by the circles around their ends. -/
theorem exists_ring_of_collarEnd {u : ℝ} (hu : u ≤ -2) {j : Fin 3} {z : ℂ} (hz : z ∈ domain)
    (h : collarEnd u j z) : ∃ v ≤ u, ∃ χ, z = ring j v χ := by
  obtain ⟨hr, hR⟩ := radii_of_le hu
  obtain ⟨h0, h1, h4⟩ := Sweep.pos_of_mem_domain hz
  have key : ∀ {w : ℂ}, w ≠ 0 → ‖w‖ ≤ innerRadius u →
      ∃ v ≤ u, ∃ χ : ℝ, w = (innerRadius v : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I) :=
    fun {w} hw hn => by
    have hn0 := norm_pos_iff.2 hw
    have h8 : 8 * ‖w‖ ^ 2 < 1 := by nlinarith
    refine ⟨innerLog ‖w‖, strictMono_innerRadius.le_iff_le.1
      (by rwa [innerRadius_innerLog hn0 h8]), -Complex.arg w, ?_⟩
    rw [innerRadius_innerLog hn0 h8]
    push_cast
    rw [neg_neg]
    exact (Complex.norm_mul_exp_arg_mul_I w).symm
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  · rw [collarEnd_zero] at h
    have h7 : 16 < 7 * ‖z‖ ^ 2 := by nlinarith
    refine ⟨outerLog ‖z‖, strictAnti_outerRadius.le_iff_ge.1
      (by rwa [outerRadius_outerLog h0 h4 h7]), Complex.arg z, ?_⟩
    show z = (outerRadius (outerLog ‖z‖) : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)
    rw [outerRadius_outerLog h0 h4 h7]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  · obtain ⟨v, hv, χ, hw⟩ := key (norm_pos_iff.1 h0) ((collarEnd_one u z).1 h)
    exact ⟨v, hv, χ, hw⟩
  · obtain ⟨v, hv, χ, hw⟩ := key (norm_pos_iff.1 h1) ((collarEnd_two u z).1 h)
    refine ⟨v, hv, χ, ?_⟩
    show z = ((3 / 4 : ℝ) : ℂ) + _
    rw [← hw, Sweep.hole, add_sub_cancel]

/-- The middle is what lies off the open collars. -/
theorem mem_middleRegion_iff {u : ℝ} (hu : u ≤ -2) {z : ℂ} (hz : z ∈ domain) :
    z ∈ middleRegion u ↔ ∀ j, ∀ v < u, ∀ χ, z ≠ ring j v χ := by
  constructor
  · rintro ⟨hR, hr, hr'⟩ j v hv χ rfl
    obtain ⟨h0, h1, h2⟩ := norm_ring v χ
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · exact (h0.symm.trans_le hR).not_gt (strictAnti_outerRadius hv)
    · exact (hr.trans h1.le).not_gt (strictMono_innerRadius hv)
    · exact (hr'.trans h2.le).not_gt (strictMono_innerRadius hv)
  · intro h
    have key : ∀ j, collarEnd u j z → ∀ χ v, z = ring j v χ → v = u → z ∈ middleRegion u := by
      rintro j - χ v rfl rfl
      obtain ⟨hr, hR⟩ := radii_of_le hu
      obtain ⟨h0, h1, h2⟩ := norm_ring v χ
      have ha := norm_sub_norm_le (ring 0 v χ) Sweep.hole
      have hb := norm_sub_norm_le Sweep.hole (ring 1 v χ)
      have hc := Sweep.three_quarters_le (ring 2 v χ)
      have hd := norm_add_le (ring 2 v χ - Sweep.hole) Sweep.hole
      rw [Sweep.norm_hole, h0] at ha
      rw [Sweep.norm_hole, h1, norm_sub_rev] at hb
      rw [sub_add_cancel, Sweep.norm_hole, h2] at hd
      rw [h2] at hc
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      all_goals exact ⟨by linarith, by linarith, by linarith⟩
    by_contra hne
    obtain ⟨j, hj⟩ : ∃ j, collarEnd u j z := by
      by_contra hno
      push Not at hno
      exact hne ⟨(not_le.1 (hno 0)).le, (not_le.1 (hno 1)).le, (not_le.1 (hno 2)).le⟩
    obtain ⟨v, hv, χ, rfl⟩ := exists_ring_of_collarEnd hu hz hj
    rcases hv.eq_or_lt with rfl | hlt
    · exact hne (key j hj χ v rfl rfl)
    · exact h j v hlt χ rfl

/-- The middle in the circles around the ends. -/
theorem ring_mem_middleRegion_iff {u v : ℝ} (hu : u ≤ -2) (hv : v ≤ -2) (j : Fin 3) (χ : ℝ) :
    ring j v χ ∈ middleRegion u ↔ u ≤ v := by
  rw [mem_middleRegion_iff hu (ring_mem_domain j v χ)]
  refine ⟨fun h => not_lt.1 fun hlt => h j v hlt χ rfl, fun h i w hw χ' he => ?_⟩
  have := (collarEnd_ring_iff (u := w) (hw.le.trans hu) (hw.le.trans hu) i i χ').2 ⟨rfl, le_rfl⟩
  rw [← he, collarEnd_ring_iff (hw.le.trans hu) hv] at this
  linarith [this.2]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b)

/-- The standard side. -/
def stdSide (u : ℝ) (S : Set (Fin 3)) (h : ℝ) : Set M :=
  {x | (∃ φ, ∃ z ∈ domain, B.pants (φ, z) = x ∧
      ((∃ j ∈ S, collarEnd u j z) ∨ (z ∈ middleRegion u ∧ h * Real.cos φ ≤ 0))) ∨
    ∃ j ∈ S, ∃ t, B.torus j (t, 0) = x}

theorem pants_mem_stdSide_iff {u : ℝ} {S : Set (Fin 3)} {h : ℝ} {φ : ℝ} {z : ℂ}
    (hz : z ∈ domain) :
    B.pants (φ, z) ∈ B.stdSide u S h ↔
      (∃ j ∈ S, collarEnd u j z) ∨ (z ∈ middleRegion u ∧ h * Real.cos φ ≤ 0) := by
  refine ⟨?_, fun hc => Or.inl ⟨φ, z, hz, rfl, hc⟩⟩
  rintro (⟨φ', z', hz', he, hc⟩ | ⟨j, -, t, he⟩)
  · obtain ⟨rfl, k, hk⟩ := (B.pants_eq_iff _ _ _ _ hz' hz).1 he
    rwa [show φ' = φ + k * (2 * π) by linarith, Real.cos_add_int_mul_two_pi] at hc
  · exact absurd he (B.torus_zero_ne j t φ z hz)

theorem core_mem_stdSide_iff {u : ℝ} {S : Set (Fin 3)} {h : ℝ} (j : Fin 3) (t : ℝ) :
    B.torus j (t, 0) ∈ B.stdSide u S h ↔ j ∈ S := by
  refine ⟨?_, fun hj => Or.inr ⟨j, hj, t, rfl⟩⟩
  rintro (⟨φ, z, hz, he, -⟩ | ⟨i, hi, s, he⟩)
  · exact absurd he.symm (B.torus_zero_ne j t φ z hz)
  · obtain ⟨rfl, -⟩ := (B.torus_eq_iff _ _ _ _ _ _).1 he
    exact hi

end Manifold3.SeifertBlocks

end
