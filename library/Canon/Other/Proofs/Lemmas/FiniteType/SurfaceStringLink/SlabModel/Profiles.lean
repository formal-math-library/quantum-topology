import Canon.Other.Proofs.Lemmas.Analysis.IncreasingFixedOutside
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Plane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Profiles of a slab map

The functions from which a slab map is built out of a half plane with bands: the levels of the
bands, the heights over the columns of the holes, the rise that lifts the lower halves of the
columns, and the moves of the line that carry, at each level, the feet of an arch to those of its
band.

## Main results

* `Canon.SlabModel.exists_twist`, `Canon.SlabModel.exists_rise`, `Canon.SlabModel.exists_heights`
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Real

namespace Canon.SlabModel

/-- The middle level of the band `j` of `h`. -/
def bandLevel {h : ℕ} (j : Fin h) : ℝ := ((h + j + 2 : ℕ) : ℝ) / (4 * ((h : ℝ) + 1))

/-- Half the height of a level. -/
def bandLevelRadius (h : ℕ) : ℝ := 1 / (16 * ((h : ℝ) + 1))

/-- The interval of heights of the band `j`. -/
def bandHeights {h : ℕ} (j : Fin h) : Set ℝ :=
  Ioo (bandLevel j - bandLevelRadius h) (bandLevel j + bandLevelRadius h)

lemma bandLevelRadius_pos (h : ℕ) : 0 < bandLevelRadius h := by
  unfold bandLevelRadius; positivity

lemma bandHeights_subset {h : ℕ} (j : Fin h) : bandHeights j ⊆ Ioo (1 / 8 : ℝ) (5 / 8) := by
  rintro u ⟨h1, h2⟩
  have hh : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  have e1 : 1 / 4 ≤ bandLevel j := by
    unfold bandLevel
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith [(Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ _)]
  have e2 : bandLevel j ≤ 1 / 2 := by
    unfold bandLevel
    rw [div_le_iff₀ (by positivity)]
    have : ((j : ℕ) : ℝ) + 1 ≤ h := by exact_mod_cast j.isLt
    push_cast
    linarith
  have e3 : bandLevelRadius h ≤ 1 / 16 := by
    unfold bandLevelRadius
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ _)]
  constructor <;> linarith

lemma four_mul_radius_le_abs_bandLevel_sub {h : ℕ} {i j : Fin h} (hij : i ≠ j) :
    4 * bandLevelRadius h ≤ |bandLevel i - bandLevel j| := by
  have hh : (0 : ℝ) < 4 * ((h : ℝ) + 1) := by positivity
  have h' : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - (j : ℕ)| :=
    Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast Fin.val_ne_of_ne hij))
  have h'' : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by exact_mod_cast h'
  rw [show bandLevel i - bandLevel j = (((i : ℕ) : ℝ) - (j : ℕ)) / (4 * ((h : ℝ) + 1)) by
      simp only [bandLevel]; push_cast; ring, abs_div, abs_of_pos hh, le_div_iff₀ hh]
  refine le_trans (le_of_eq ?_) h''
  unfold bandLevelRadius
  field_simp
  ring

/-- Heights of different bands are different. -/
lemma eq_of_mem_bandHeights {h : ℕ} {i j : Fin h} {u : ℝ} (hi : u ∈ bandHeights i)
    (hj : u ∈ bandHeights j) : i = j := by
  by_contra hij
  have := four_mul_radius_le_abs_bandLevel_sub hij
  have h1 : |bandLevel i - bandLevel j| < 2 * bandLevelRadius h :=
    abs_lt.2 ⟨by linarith [hi.2, hj.1], by linarith [hi.1, hj.2]⟩
  linarith [bandLevelRadius_pos h]

/-- The coordinate across a band of the distance from the middle of an arch. -/
def bandCoord (ρ : ℝ) : ℝ := 2 / π * arctan (100 * (ρ - 19 / 100))

lemma contDiff_bandCoord : ContDiff ℝ ∞ bandCoord :=
  contDiff_const.mul (contDiff_arctan.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

lemma deriv_bandCoord_pos (ρ : ℝ) : 0 < deriv bandCoord ρ := by
  have h : HasDerivAt bandCoord
      (2 / π * (1 / (1 + (100 * (ρ - 19 / 100)) ^ 2) * (100 * 1))) ρ :=
    (((hasDerivAt_id' ρ).sub_const (19 / 100 : ℝ)).const_mul 100).arctan.const_mul (2 / π)
  rw [h.deriv]
  positivity

lemma bandCoord_mem (ρ : ℝ) : bandCoord ρ ∈ Ioo (-1 : ℝ) 1 := by
  have h1 := neg_pi_div_two_lt_arctan (100 * (ρ - 19 / 100))
  have h2 := arctan_lt_pi_div_two (100 * (ρ - 19 / 100))
  have hp : (0 : ℝ) < π := pi_pos
  have h3 : bandCoord ρ * π = 2 * arctan (100 * (ρ - 19 / 100)) := by
    unfold bandCoord; field_simp
  constructor <;> nlinarith

lemma bandCoord_middle : bandCoord (19 / 100) = 0 := by simp [bandCoord]

lemma bandCoord_eighteen : bandCoord (18 / 100) = -(1 / 2) := by
  norm_num [bandCoord, arctan_neg, arctan_one]; field_simp; norm_num

/-- Every middle coordinate comes from a distance near `19 / 100`. -/
lemma exists_bandCoord_eq {u : ℝ} (hu : |u| < 1 / 2) :
    ∃ ρ ∈ Ioo (18 / 100 : ℝ) (20 / 100), bandCoord ρ = u := by
  have hl := bandCoord_eighteen
  have hr : bandCoord (20 / 100) = 1 / 2 := by
    norm_num [bandCoord, arctan_one]; field_simp; norm_num
  obtain ⟨ρ, hρ, h⟩ := intermediate_value_Ioo (by norm_num : (18 / 100 : ℝ) ≤ 20 / 100)
    contDiff_bandCoord.continuous.continuousOn
    (show u ∈ Ioo (bandCoord (18 / 100)) (bandCoord (20 / 100)) by
      rw [hl, hr]; exact abs_lt.1 hu)
  exact ⟨ρ, hρ, h⟩

/-- A multiple by a number of `[0, 1]` of a middle coordinate comes from a distance between the
given one and `19 / 100`. -/
lemma exists_bandCoord_mul {ρ c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ∃ ρ', ρ' ∈ uIcc ρ (19 / 100) ∧ bandCoord ρ' = c * bandCoord ρ := by
  obtain ⟨ρ', hρ', h⟩ := intermediate_value_uIcc (a := ρ) (b := 19 / 100)
    contDiff_bandCoord.continuous.continuousOn
    (show c * bandCoord ρ ∈ uIcc (bandCoord ρ) (bandCoord (19 / 100)) by
      rw [bandCoord_middle, mem_uIcc]
      rcases le_total (bandCoord ρ) 0 with h0 | h0
      · exact Or.inl ⟨by nlinarith [hc.2], mul_nonpos_of_nonneg_of_nonpos hc.1 h0⟩
      · exact Or.inr ⟨mul_nonneg hc.1 h0, by nlinarith [hc.2]⟩)
  exact ⟨ρ', hρ', h⟩

/-- The column over a hole: `1` in the middle two thirds, `0` from `9 / 20` on. -/
def holeColumn (X : ℝ) : ℝ := smoothTransition (12 * (81 / 400 - X ^ 2))

lemma contDiff_holeColumn : ContDiff ℝ ∞ holeColumn :=
  smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2)))

lemma holeColumn_eq_one {X : ℝ} (hX : |X| ≤ 1 / 3) : holeColumn X = 1 :=
  smoothTransition.one_of_one_le (by nlinarith [sq_abs X, abs_nonneg X])

lemma holeColumn_eq_zero {X : ℝ} (hX : 9 / 20 ≤ |X|) : holeColumn X = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [sq_abs X])

/-- At most one column is over a point of the line. -/
lemma holeColumn_cases (n h : ℕ) (x : ℝ) :
    (∀ j : Fin h, holeColumn (x - (holeCentre n j).re) = 0) ∨
      ∃ i : Fin h, ∀ j, j ≠ i → holeColumn (x - (holeCentre n j).re) = 0 := by
  by_cases hh : ∃ i : Fin h, |x - (holeCentre n i).re| < 9 / 20
  · obtain ⟨i, hi⟩ := hh
    refine Or.inr ⟨i, fun j hj => holeColumn_eq_zero ?_⟩
    have := one_le_abs_holeCentre_sub n hj
    have h2 := abs_sub_le (holeCentre n j).re x (holeCentre n i).re
    rw [abs_sub_comm (holeCentre n j).re x] at h2
    linarith
  · push Not at hh
    exact Or.inl fun j => holeColumn_eq_zero (hh j)

/-- Over the middle of a column a weighted sum over the columns is its term. -/
lemma sum_holeColumn_eq (n : ℕ) {h : ℕ} {x : ℝ} (i : Fin h)
    (hx : |x - (holeCentre n i).re| ≤ 1 / 3) (a : Fin h → ℝ) :
    ∑ j : Fin h, holeColumn (x - (holeCentre n j).re) * a j = a i := by
  rw [Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h),
    holeColumn_eq_one hx, one_mul]
  rw [holeColumn_eq_zero, zero_mul]
  have := one_le_abs_holeCentre_sub n hj
  have h2 := abs_sub_le (holeCentre n j).re x (holeCentre n i).re
  rw [abs_sub_comm (holeCentre n j).re x] at h2
  linarith

/-- A convex combination of two increasing functions increases. -/
private lemma deriv_convex_pos {f g : ℝ → ℝ} {x a b : ℝ} (hf : HasDerivAt f a x)
    (hg : HasDerivAt g b x) (ha : 0 < a) (hb : 0 < b) {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) :
    0 < deriv (fun t => f t + k * (g t - f t)) x := by
  have h : HasDerivAt (fun t => f t + k * (g t - f t)) (a + k * (b - a)) x :=
    hf.fun_add ((hg.fun_sub hf).const_mul k)
  rw [h.deriv]
  rcases hk.2.lt_or_eq with h | h
  · nlinarith [hk.1]
  · subst h; linarith

/-- Heights over the columns governed by the rise `m`: the identity where the rise is at most
`1 / 8`, the levels of the bands over the columns where it is at least `1 / 4`. -/
structure ColumnHeights (n h : ℕ) (m : ℝ × ℝ → ℝ) where
  /-- The heights. -/
  toFun : ℂ × ℝ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  deriv_pos : ∀ q z, 0 < deriv (fun t => toFun (q, t)) z
  mem_Ioo : ∀ q, ∀ z ∈ Ioo (0 : ℝ) 1, toFun (q, z) ∈ Ioo (0 : ℝ) 1
  eq_self : ∀ q z, m (q.re, q.im) ≤ 1 / 8 → toFun (q, z) = z
  mem_bandHeights : ∀ q (j : Fin h), |q.re - (holeCentre n j).re| ≤ 1 / 3 →
    1 / 4 ≤ m (q.re, q.im) → ∀ z ∈ Ioo (0 : ℝ) 1, toFun (q, z) ∈ bandHeights j
  exists_eq : ∀ q (j : Fin h), |q.re - (holeCentre n j).re| ≤ 1 / 3 → ∀ u ∈ bandHeights j,
    ∃ z ∈ Ioo (0 : ℝ) 1, toFun (q, z) = u
  /-- At a lower rise over the same point of the line there are more heights. -/
  exists_eq_of_le : ∀ q q' : ℂ, q'.re = q.re → m (q'.re, q'.im) ≤ m (q.re, q.im) →
    ∀ z ∈ Ioo (0 : ℝ) 1, ∃ z' ∈ Ioo (0 : ℝ) 1, toFun (q', z') = toFun (q, z)

/-- Every smooth rise has heights over the columns. -/
theorem exists_heights (n h : ℕ) {m : ℝ × ℝ → ℝ} (hm : ContDiff ℝ ∞ m) :
    Nonempty (ColumnHeights n h m) := by
  let A : Fin h → ℝ → ℝ := fun j z => bandLevel j + bandLevelRadius h * (2 * z - 1)
  let S : ℂ → ℝ := fun q => smoothTransition (8 * m (q.re, q.im) - 1)
  let η : ℂ × ℝ → ℝ := fun p =>
    p.2 + S p.1 * ∑ j, holeColumn (p.1.re - (holeCentre n j).re) * (A j p.2 - p.2)
  have hρ := bandLevelRadius_pos h
  have hcomb : ∀ q : ℂ, (∀ z, η (q, z) = z) ∨
      ∃ i, ∃ k ∈ Icc (0 : ℝ) 1, ∀ z, η (q, z) = z + k * (A i z - z) := by
    intro q
    rcases holeColumn_cases n h q.re with h0 | ⟨i, hi⟩
    · exact Or.inl fun z => by simp [η, h0]
    · refine Or.inr ⟨i, S q * holeColumn (q.re - (holeCentre n i).re),
        ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
          mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
            (smoothTransition.le_one _)⟩, fun z => ?_⟩
      simp only [η]
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hi j hj])
        (fun h => absurd (Finset.mem_univ i) h)]
      ring
  have hA : ∀ i z, HasDerivAt (A i) (bandLevelRadius h * (2 * 1)) z := fun i z =>
    ((((hasDerivAt_id' z).const_mul 2).sub_const 1).const_mul _).const_add _
  have hAm : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1, A i z ∈ Icc (1 / 8 : ℝ) (5 / 8) := by
    intro i z hz
    have h1 := bandHeights_subset i
    have h2 : Icc (bandLevel i - bandLevelRadius h) (bandLevel i + bandLevelRadius h) ⊆
        Icc (1 / 8 : ℝ) (5 / 8) := by
      rw [← closure_Ioo (show bandLevel i - bandLevelRadius h ≠
        bandLevel i + bandLevelRadius h by linarith),
        ← closure_Ioo (by norm_num : (1 / 8 : ℝ) ≠ 5 / 8)]
      exact closure_mono h1
    exact h2 ⟨by simp only [A]; nlinarith [hz.1], by simp only [A]; nlinarith [hz.2]⟩
  refine ⟨⟨η, ?_, fun q z => ?_, fun q z hz => ?_, fun q z hq => ?_,
    fun q j hq hy z hz => ?_, fun q j hq u hu => ?_, fun q q' hre hle z hz => ?_⟩⟩
  · have hre : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
    have him : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
    exact contDiff_snd.add ((smoothTransition.contDiff.comp
      ((contDiff_const.mul (hm.comp (hre.prodMk him))).sub contDiff_const)).mul
        (ContDiff.sum fun j _ => (contDiff_holeColumn.comp (hre.sub contDiff_const)).mul
          ((contDiff_const.add (contDiff_const.mul
            ((contDiff_const.mul contDiff_snd).sub contDiff_const))).sub contDiff_snd)))
  · rcases hcomb q with h0 | ⟨i, k, hk, h0⟩ <;> simp only [h0]
    · simp
    · exact deriv_convex_pos (hasDerivAt_id' z) (hA i z) one_pos (by linarith) hk
  · rcases hcomb q with h0 | ⟨i, k, hk, h0⟩ <;> rw [h0]
    · exact hz
    · obtain ⟨h1, h2⟩ := hAm i z (Ioo_subset_Icc_self hz)
      rcases hk.2.lt_or_eq with hk' | hk'
      · constructor <;> nlinarith [hz.1, hz.2, hk.1]
      · subst hk'; constructor <;> linarith
  · simp [η, S, smoothTransition.zero_of_nonpos (show 8 * m (q.re, q.im) - 1 ≤ 0 by linarith)]
  · have : η (q, z) = A j z := by
      simp only [η, S, smoothTransition.one_of_one_le (show 1 ≤ 8 * m (q.re, q.im) - 1 by linarith)]
      rw [sum_holeColumn_eq n j hq]
      ring
    rw [this]
    refine ⟨?_, ?_⟩ <;> simp only [A] <;> nlinarith [hz.1, hz.2]
  · have he : ∀ z, η (q, z) = z + S q * (A j z - z) := fun z => by
      simp only [η]; rw [sum_holeColumn_eq n j hq]
    have hc : Continuous fun z => η (q, z) := by
      simp only [he, A]; fun_prop
    obtain ⟨h1, h2⟩ := bandHeights_subset j hu
    have hS := smoothTransition.nonneg (8 * m (q.re, q.im) - 1)
    have hS' := smoothTransition.le_one (8 * m (q.re, q.im) - 1)
    obtain ⟨z, hz, e⟩ := intermediate_value_Ioo zero_le_one hc.continuousOn
      (show u ∈ Ioo (η (q, 0)) (η (q, 1)) by
        rw [he, he]
        constructor <;> simp only [A, S] <;> rcases hu with ⟨hu1, hu2⟩
        · rcases hS'.lt_or_eq with hk | hk
          · nlinarith
          · rw [hk]; linarith
        · rcases hS'.lt_or_eq with hk | hk
          · nlinarith
          · rw [hk]; linarith)
    exact ⟨z, hz, e⟩
  · rcases holeColumn_cases n h q.re with h0 | ⟨i, hi⟩
    · exact ⟨z, hz, by simp [η, hre, h0]⟩
    · set k := holeColumn (q.re - (holeCentre n i).re)
      have hk : k ∈ Icc (0 : ℝ) 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
      have hq : ∀ t, ∑ j, holeColumn (q.re - (holeCentre n j).re) * (A j t - t) =
          k * (A i t - t) := fun t =>
        Finset.sum_eq_single i (fun j _ hj => by simp [hi j hj])
          (fun h => absurd (Finset.mem_univ i) h)
      have e : ∀ t, η (q, t) = t + S q * (k * (A i t - t)) := fun t => by simp only [η, hq]
      have e' : ∀ t, η (q', t) = t + S q' * (k * (A i t - t)) := fun t => by
        simp only [η, hre, hq]
      have hS : S q' ≤ S q := smoothTransition.monotone (by linarith)
      have hc : Continuous fun t => η (q', t) := by simp only [e', A]; fun_prop
      obtain ⟨a0, -⟩ := hAm i 0 ⟨le_rfl, zero_le_one⟩
      obtain ⟨-, b1⟩ := hAm i 1 ⟨zero_le_one, le_rfl⟩
      obtain ⟨c0, c1⟩ : η (q, 0) < η (q, z) ∧ η (q, z) < η (q, 1) := by
        have hmono : StrictMono fun t => η (q, t) := strictMono_of_deriv_pos fun t => by
          simp only [e]
          rw [show (fun t => t + S q * (k * (A i t - t))) =
            fun t => t + (S q * k) * (A i t - t) by funext t; ring]
          exact deriv_convex_pos (hasDerivAt_id' t) (hA i t) one_pos (by linarith)
            ⟨mul_nonneg (smoothTransition.nonneg _) hk.1,
              mul_le_one₀ (smoothTransition.le_one _) hk.1 hk.2⟩
        exact ⟨hmono hz.1, hmono hz.2⟩
      obtain ⟨t, ht, et⟩ := intermediate_value_Ioo zero_le_one hc.continuousOn
        (show η (q, z) ∈ Ioo (η (q', 0)) (η (q', 1)) by
          rw [e'] ; rw [e'] ; rw [e 0] at c0; rw [e 1] at c1
          have := mul_le_mul_of_nonneg_right hS (mul_nonneg hk.1 (show 0 ≤ A i 0 - 0 by linarith))
          have := mul_le_mul_of_nonneg_right hS (mul_nonneg hk.1 (show 0 ≤ 1 - A i 1 by linarith))
          constructor <;> linarith)
      exact ⟨t, ht, et⟩

/-- The column of the rise: `1` within `22 / 100` of a hole, `0` from `1 / 4` on. -/
private def riseColumn (X : ℝ) : ℝ := smoothTransition (80 * (1 / 16 - X ^ 2))

private lemma riseColumn_eq_one {X : ℝ} (hX : |X| ≤ 22 / 100) : riseColumn X = 1 :=
  smoothTransition.one_of_one_le (by nlinarith [sq_abs X, abs_nonneg X])

private lemma riseColumn_eq_zero {X : ℝ} (hX : 1 / 4 ≤ |X|) : riseColumn X = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [sq_abs X])

/-- A rise of the columns: a line lies at sixteen times its height outside the columns and above
height `3 / 64`, and in the middle of a column the part below height `-1 / 100` is lifted by
`3 / 4`. -/
structure Rise (n h : ℕ) where
  /-- The height of the point `(x, y)`. -/
  toFun : ℝ × ℝ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  deriv_pos : ∀ x y, 0 < deriv (fun t => toFun (x, t)) y
  eq_of_le : ∀ x y, 3 / 64 ≤ y → toFun (x, y) = 16 * y
  eq_outside : ∀ x y, (∀ j : Fin h, 1 / 4 ≤ |x - (holeCentre n j).re|) → toFun (x, y) = 16 * y
  eq_lifted : ∀ x y (j : Fin h), |x - (holeCentre n j).re| ≤ 22 / 100 → y ≤ -(1 / 100) →
    toFun (x, y) = y + 3 / 4
  eq_middle : ∀ x x' y (j : Fin h), |x - (holeCentre n j).re| ≤ 22 / 100 →
    |x' - (holeCentre n j).re| ≤ 22 / 100 → toFun (x, y) = toFun (x', y)
  exists_low : ∀ x w, w ≤ 1 / 16 → ∃ y ≤ 1 / 256, toFun (x, y) = w ∧
    ∀ j : Fin h, |x - (holeCentre n j).re| ≤ 1 / 5 → y ≤ -(1 / 2)

/-- Columns have a rise. -/
theorem exists_rise (n h : ℕ) : Nonempty (Rise n h) := by
  obtain ⟨N, hN, hNd, hNa, hNb⟩ := exists_increasing_join
    (show (-(1 / 100) : ℝ) < 3 / 64 by norm_num)
    (f := fun y => y + 3 / 4) (g := fun y => 16 * y) (contDiff_id.add contDiff_const)
    (contDiff_const.mul contDiff_id) (fun y => by simp) (fun y => by simp) (by norm_num)
  have hNm : StrictMono N := strictMono_of_deriv_pos hNd
  let m : ℝ × ℝ → ℝ := fun p =>
    16 * p.2 + ∑ j : Fin h, riseColumn (p.1 - (holeCentre n j).re) * (N p.2 - 16 * p.2)
  have hother : ∀ {x : ℝ} {i : Fin h}, |x - (holeCentre n i).re| < 1 / 4 → ∀ j, j ≠ i →
      riseColumn (x - (holeCentre n j).re) = 0 := fun {x i} hi j hj => riseColumn_eq_zero (by
    have := one_le_abs_holeCentre_sub n hj
    have h2 := abs_sub_le (holeCentre n j).re x (holeCentre n i).re
    rw [abs_sub_comm (holeCentre n j).re x] at h2
    linarith)
  have hmid : ∀ x (j : Fin h), |x - (holeCentre n j).re| ≤ 22 / 100 → ∀ y, m (x, y) = N y := by
    intro x j hj y
    simp only [m]
    rw [Finset.sum_eq_single j (fun i _ hi => by
      simp [hother (x := x) (i := j) (lt_of_le_of_lt hj (by norm_num)) i hi])
      (fun h => absurd (Finset.mem_univ j) h), riseColumn_eq_one hj]
    ring
  have hcomb : ∀ x, ∃ k ∈ Icc (0 : ℝ) 1, ∀ y, m (x, y) = 16 * y + k * (N y - 16 * y) := by
    intro x
    by_cases hx : ∃ i : Fin h, |x - (holeCentre n i).re| < 1 / 4
    · obtain ⟨i, hi⟩ := hx
      refine ⟨riseColumn (x - (holeCentre n i).re),
        ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, fun y => ?_⟩
      simp only [m]
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hother hi j hj])
        (fun h => absurd (Finset.mem_univ i) h)]
    · push Not at hx
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun y => by simp [m, riseColumn_eq_zero (hx _)]⟩
  refine ⟨⟨m, ?_, fun x y => ?_, fun x y hy => ?_, fun x y hx => ?_,
    fun x y j hj hy => (hmid x j hj y).trans (hNa y hy),
    fun x x' y j hj hj' => (hmid x j hj y).trans (hmid x' j hj' y).symm, fun x w hw => ?_⟩⟩
  · exact (contDiff_const.mul contDiff_snd).add (ContDiff.sum fun j _ =>
      (smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub
        ((contDiff_fst.sub contDiff_const).pow 2)))).mul
        ((hN.comp contDiff_snd).sub (contDiff_const.mul contDiff_snd)))
  · obtain ⟨k, hk, h0⟩ := hcomb x
    simp only [h0]
    exact deriv_convex_pos ((hasDerivAt_id' y).const_mul 16)
      (hN.differentiable (by simp) y).hasDerivAt (by norm_num) (hNd y) hk
  · obtain ⟨k, -, h0⟩ := hcomb x
    rw [h0, hNb y hy]; ring
  · simp [m, riseColumn_eq_zero (hx _)]
  · obtain ⟨k, hk, h0⟩ := hcomb x
    have hc : Continuous fun y => 16 * y + k * (N y - 16 * y) := by
      have := hN.continuous; fun_prop
    set y₀ := min (w - 3 / 4) (-(1 / 2))
    have hy1 : y₀ ≤ w - 3 / 4 := min_le_left _ _
    have hy2 : y₀ ≤ -(1 / 2) := min_le_right _ _
    have hlo : 16 * y₀ + k * (N y₀ - 16 * y₀) ≤ w := by
      rw [hNa y₀ (by linarith)]
      nlinarith [hk.1, hk.2]
    have hhi : w ≤ 16 * (1 / 256) + k * (N (1 / 256) - 16 * (1 / 256)) := by
      have : N (-(1 / 100)) < N (1 / 256) := hNm (by norm_num)
      rw [hNa _ le_rfl] at this
      nlinarith [hk.1]
    obtain ⟨y, hy, e⟩ := intermediate_value_Icc (show y₀ ≤ 1 / 256 by linarith)
      hc.continuousOn (show w ∈ Icc _ _ from ⟨hlo, hhi⟩)
    refine ⟨y, hy.2, (h0 y).trans e, fun j hj => ?_⟩
    have he : N y = w := by rw [← hmid x j (by linarith), h0]; exact e
    by_contra hy'
    have := hNm (not_le.1 hy')
    rw [hNa (-(1 / 2)) (by norm_num)] at this
    linarith

/-- The feet of an arch go to those of a band by a change of the line that is a translation far
out. -/
private theorem exists_footMap {c P₀ P₁ w : ℝ} (hw : 0 < w) (hP : P₀ + 2 * w < P₁) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, 0 < deriv ψ x) ∧
      (∀ x, c - 1 / 2 ≤ x → x ≤ c - 1 / 12 → ψ x = P₀ - w * bandCoord (c - x)) ∧
      (∀ x, c + 1 / 12 ≤ x → x ≤ c + 1 / 2 → ψ x = P₁ + w * bandCoord (x - c)) ∧
      ∃ K, ∀ x, |ψ x - x| ≤ K := by
  let f₁ : ℝ → ℝ := fun x => P₀ - w * bandCoord (c - x)
  let f₂ : ℝ → ℝ := fun x => P₁ + w * bandCoord (x - c)
  have hf₁ : ContDiff ℝ ∞ f₁ := contDiff_const.sub
    (contDiff_const.mul (contDiff_bandCoord.comp (contDiff_const.sub contDiff_id)))
  have hf₂ : ContDiff ℝ ∞ f₂ := contDiff_const.add
    (contDiff_const.mul (contDiff_bandCoord.comp (contDiff_id.sub contDiff_const)))
  have hτ := fun t => (contDiff_bandCoord.differentiable (by simp) t).hasDerivAt
  have hd₁ : ∀ x, 0 < deriv f₁ x := fun x => by
    rw [show deriv f₁ x = -(w * (deriv bandCoord (c - x) * -1)) from
      ((((hτ _).comp x ((hasDerivAt_id' x).const_sub c)).const_mul w).const_sub P₀).deriv]
    nlinarith [deriv_bandCoord_pos (c - x)]
  have hd₂ : ∀ x, 0 < deriv f₂ x := fun x => by
    rw [show deriv f₂ x = w * (deriv bandCoord (x - c) * 1) from
      ((((hτ _).comp x ((hasDerivAt_id' x).sub_const c)).const_mul w).const_add P₁).deriv]
    nlinarith [deriv_bandCoord_pos (x - c)]
  have hb₁ : ∀ x, P₀ - w < f₁ x ∧ f₁ x < P₀ + w := fun x => by
    obtain ⟨h1, h2⟩ := bandCoord_mem (c - x)
    constructor <;> simp only [f₁] <;> nlinarith
  have hb₂ : ∀ x, P₁ - w < f₂ x ∧ f₂ x < P₁ + w := fun x => by
    obtain ⟨h1, h2⟩ := bandCoord_mem (x - c)
    constructor <;> simp only [f₂] <;> nlinarith
  obtain ⟨a, ha, had, hal, har⟩ := exists_increasing_join (show c - 1 < c - 1 / 2 by linarith)
    (f := fun x => x + (P₀ - w - c)) (contDiff_id.add contDiff_const) hf₁ (fun x => by simp) hd₁
    (by linarith [(hb₁ (c - 1 / 2)).1])
  obtain ⟨b, hb, hbd, hbl, hbr⟩ := exists_increasing_join
    (show c - 1 / 12 < c + 1 / 12 by linarith) ha hf₂ had hd₂ (by
      rw [har _ (by linarith)]
      linarith [(hb₁ (c - 1 / 12)).2, (hb₂ (c + 1 / 12)).1])
  obtain ⟨d, hd, hdd, hdl, hdr⟩ := exists_increasing_join (show c + 1 / 2 < c + 1 by linarith)
    hb (g := fun x => x + (P₁ + w - c)) (contDiff_id.add contDiff_const) hbd (fun x => by simp)
    (by rw [hbr _ (by linarith)]; linarith [(hb₂ (c + 1 / 2)).2])
  refine ⟨d, hd, hdd, fun x h1 h2 => ?_, fun x h1 h2 => ?_, ?_⟩
  · rw [hdl x (by linarith), hbl x h2, har x h1]
  · rw [hdl x h2, hbr x h1]
  · refine ⟨|P₀ - w - c| + |P₁ + w - c| + |P₀| + |P₁| + w + |c| + 2, fun x => ?_⟩
    have e1 := abs_nonneg (P₀ - w - c)
    have e2 := abs_nonneg (P₁ + w - c)
    rcases le_or_gt x (c - 1) with h | h
    · rw [hdl x (by linarith), hbl x (by linarith), hal x h]
      simp only [add_sub_cancel_left]
      linarith [abs_nonneg P₀, abs_nonneg P₁, abs_nonneg c]
    rcases le_or_gt (c + 1) x with h' | h'
    · rw [hdr x h', add_sub_cancel_left]
      linarith [abs_nonneg P₀, abs_nonneg P₁, abs_nonneg c]
    have hm := strictMono_of_deriv_pos hdd
    have l1 : d (c - 1) < d x := hm h
    have l2 : d x < d (c + 1) := hm h'
    rw [hdl _ (by linarith), hbl _ (by linarith), hal _ le_rfl] at l1
    rw [hdr _ le_rfl] at l2
    rw [abs_le]
    constructor <;> linarith [neg_abs_le P₀, le_abs_self P₁, neg_abs_le c, le_abs_self c,
      abs_nonneg P₀, abs_nonneg P₁]

/-- A twist: at each level the line moves so that the feet of the arch go to those of the band at
`P`, and near the ends it does not move. -/
structure FootTwist (n : ℕ) {h : ℕ} (P : Fin h → Bool → ℝ) (w : ℝ) where
  /-- The point to which `x` goes at the height `u`. -/
  toFun : ℝ × ℝ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  deriv_pos : ∀ x u, 0 < deriv (fun t => toFun (t, u)) x
  surjective : ∀ u, Function.Surjective fun x => toFun (x, u)
  eq_self : ∀ x u, u ∉ Ioo (1 / 16 : ℝ) (11 / 16) → toFun (x, u) = x
  eq_foot : ∀ (j : Fin h), ∀ u ∈ bandHeights j, ∀ X, |X| ≤ 1 / 2 →
    (X ≤ -(1 / 12) → toFun ((holeCentre n j).re + X, u) = P j false - w * bandCoord (-X)) ∧
    (1 / 12 ≤ X → toFun ((holeCentre n j).re + X, u) = P j true + w * bandCoord X)

/-- Feet with room between them have a twist. -/
theorem exists_twist (n : ℕ) {h : ℕ} {P : Fin h → Bool → ℝ} {w : ℝ} (hw : 0 < w)
    (hP : ∀ j, P j false + 2 * w < P j true) : Nonempty (FootTwist n P w) := by
  choose φ hφ hφd hφl hφr hK using fun j : Fin h =>
    exists_footMap (c := (holeCentre n j).re) hw (hP j)
  have hρ := bandLevelRadius_pos h
  set r := bandLevelRadius h
  let b : Fin h → ℝ → ℝ := fun j u =>
    smoothTransition ((4 * r ^ 2 - (u - bandLevel j) ^ 2) / (3 * r ^ 2))
  have hb1 : ∀ (j : Fin h), ∀ u ∈ bandHeights j, b j u = 1 := fun j u hu => by
    refine smoothTransition.one_of_one_le ?_
    rw [one_le_div (by positivity)]
    nlinarith [hu.1, hu.2]
  have hb0 : ∀ (j : Fin h) (u : ℝ), 2 * r ≤ |u - bandLevel j| → b j u = 0 := fun j u hu =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [sq_abs (u - bandLevel j)]) (by positivity))
  have hone : ∀ u, (∀ j, b j u = 0) ∨ ∃ i, ∀ j, j ≠ i → b j u = 0 := fun u => by
    by_cases hu : ∃ i : Fin h, |u - bandLevel i| < 2 * r
    · obtain ⟨i, hi⟩ := hu
      refine Or.inr ⟨i, fun j hj => hb0 j u ?_⟩
      have := four_mul_radius_le_abs_bandLevel_sub hj
      have h2 := abs_sub_le (bandLevel j) u (bandLevel i)
      rw [abs_sub_comm (bandLevel j) u] at h2
      linarith
    · push Not at hu
      exact Or.inl fun j => hb0 j u (hu j)
  let ψ : ℝ × ℝ → ℝ := fun p => p.1 + ∑ j, b j p.2 * (φ j p.1 - p.1)
  have hcomb : ∀ u, (∀ x, ψ (x, u) = x) ∨
      ∃ i, ∃ k ∈ Icc (0 : ℝ) 1, ∀ x, ψ (x, u) = x + k * (φ i x - x) := fun u => by
    rcases hone u with h0 | ⟨i, hi⟩
    · exact Or.inl fun x => by simp [ψ, h0]
    · refine Or.inr ⟨i, b i u, ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, fun x => ?_⟩
      simp only [ψ]
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hi j hj])
        (fun h => absurd (Finset.mem_univ i) h)]
  have hsm : ContDiff ℝ ∞ ψ := contDiff_fst.add (ContDiff.sum fun j _ =>
    (smoothTransition.contDiff.comp ((contDiff_const.sub
      ((contDiff_snd.sub contDiff_const).pow 2)).div_const _)).mul
      (((hφ j).comp contDiff_fst).sub contDiff_fst))
  refine ⟨⟨ψ, hsm, fun x u => ?_, fun u => ?_, fun x u hu => ?_, fun j u hu X hX => ?_⟩⟩
  · rcases hcomb u with h0 | ⟨i, k, hk, h0⟩ <;> simp only [h0]
    · simp
    · exact deriv_convex_pos (hasDerivAt_id' x) ((hφ i).differentiable (by simp) x).hasDerivAt
        one_pos (hφd i x) hk
  · rcases hcomb u with h0 | ⟨i, k, hk, h0⟩
    · exact fun y => ⟨y, h0 y⟩
    · obtain ⟨K, hK⟩ := hK i
      intro y
      have hc : Continuous fun x => ψ (x, u) := hsm.continuous.comp (by fun_prop)
      have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
      obtain ⟨x, -, e⟩ := intermediate_value_Icc (show y - K ≤ y + K by linarith) hc.continuousOn
        (show y ∈ Icc (ψ (y - K, u)) (ψ (y + K, u)) by
          rw [h0, h0]
          obtain ⟨a1, a2⟩ := abs_le.1 (hK (y - K))
          obtain ⟨b1, b2⟩ := abs_le.1 (hK (y + K))
          constructor <;> nlinarith [hk.1, hk.2])
      exact ⟨x, e⟩
  · have : ∀ j : Fin h, b j u = 0 := fun j => hb0 j u (by
      obtain ⟨h1, h2⟩ := bandHeights_subset j
        (show bandLevel j ∈ bandHeights j from ⟨by linarith, by linarith⟩)
      have hr : r ≤ 1 / 32 := by
        show bandLevelRadius h ≤ _
        unfold bandLevelRadius
        have : (1 : ℝ) ≤ h := by exact_mod_cast Fin.pos j
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      rcases not_and_or.1 hu with hu | hu <;> rw [not_lt] at hu
      · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith)
    simp [ψ, this]
  · have hj : ∀ x, ψ (x, u) = φ j x := fun x => by
      simp only [ψ]
      rw [Finset.sum_eq_single j (fun i _ hij => ?_) (fun h => absurd (Finset.mem_univ j) h),
        hb1 j u hu]
      · ring
      · have : b i u = 0 := hb0 i u (by
          have := four_mul_radius_le_abs_bandLevel_sub hij
          have h2 := abs_sub_le (bandLevel i) u (bandLevel j)
          rw [abs_sub_comm (bandLevel i) u] at h2
          have : |u - bandLevel j| < r := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
          linarith)
        simp [this]
    obtain ⟨hX1, hX2⟩ := abs_le.1 hX
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · rw [hj, hφl j _ (by linarith) (by linarith)]
      congr 3
      ring
    · rw [hj, hφr j _ (by linarith) (by linarith), add_sub_cancel_left]

end Canon.SlabModel
