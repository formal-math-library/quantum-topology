/-
The knots of two half twists in the torus chart and their pictures.
-/
import Canon.Lemmas.Skein.FiveHalves.TwistCore

/-!
# The twisted knots in the torus chart

For `e = 1` and `e = -1`, the band `Skein.HopfTriple.twistBands e` is the band of the knot `L₀`
of `Canon.Lemmas.Skein.HopfTriple` with its two arcs in the cube `[-3, 3]³` of the torus chart
turned about each other by a full turn, and `Skein.HopfTriple.halfBands e` is its mirror image,
which is the band of the knot `L∞` changed in the same way.

## Main results

* `Skein.HopfTriple.isBandFamily_twistBands`, `Skein.HopfTriple.isBandFamily_halfBands`: they
  are embedded annuli.
* `Skein.HopfTriple.bandSet_twistBands_inter`, `Skein.HopfTriple.bandSet_halfBands_inter`: their
  pictures in the cube.
* `Skein.HopfTriple.bandSet_plusBands_diff_eq_twistBands`,
  `Skein.HopfTriple.bandSet_plusBands_diff_eq_halfBands`: outside the cube they are the Hopf link
  `L₊`.
-/

open scoped ContDiff Manifold

noncomputable section

namespace Skein.HopfTriple

open Skein.TorusChart

/-- The band of the knot `L₀` with its two arcs in the cube turned about each other by a full
turn, with heights multiplied by `e`. -/
def twistBands (e : ℝ) : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun _ => torusChart ∘ twistCore e

/-- The twisted band is a family of bands. -/
theorem isBandFamily_twistBands {e : ℝ} (he : e ≠ 0) :
    IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (twistBands e) := by
  refine isBandFamily_torusChart_comp (fun _ => twistCore e) (fun _ => contDiff_twistCore e)
    (fun _ τ s => ?_) (fun _ τ s => injective_fderiv_twistCore e _)
    (fun i j τ s τ' s' hs hs' h => ?_)
  · have hz : zig (20 * (τ + 1) + 5) = zig (20 * τ + 5) := by
      rw [← zig_add_twenty (20 * τ + 5)]
      congr 1
      ring
    have ht : twist (20 * (τ + 1) + 5) = twist (20 * τ + 5) := by
      have := twist_add_int (20 * τ + 5) 1
      rw [← this]
      congr 1
      push_cast
      ring
    refine torusChart_eq_of_lattice (m := 1) (n := 1) ?_ ?_ ?_
    · simp only [twistCore_apply_zero, hz, ht]
      push_cast
      ring
    · simp only [twistCore_apply_one, hz, ht]
      push_cast
      ring
    · simp only [twistCore_apply_two, ht]
  · obtain ⟨h1, h2⟩ := torusChart_twistCore_eq he hs hs' h
    exact ⟨Subsingleton.elim _ _, h1, h2⟩

/-- The periodic picture of the twisted knot: the point `torusChart q` lies on it exactly when
`q` lies within `1/2` in the direction `y - x` of a translate of the twisted zigzag
`y - x = zig (x + y) + (twist (x + y)).1`, at the height `e (twist (x + y)).2`, or of a
translate of its opposite, at the opposite height. -/
theorem torusChart_mem_bandSet_twistBands {e : ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    torusChart q ∈ bandSet (twistBands e) ↔
      ∃ k : ℤ,
        (|q 1 - q 0 - (zig (q 0 + q 1) + (twist (q 0 + q 1)).1) + 20 * k| ≤ 1 / 2 ∧
          q 2 = e * (twist (q 0 + q 1)).2) ∨
        (|q 1 - q 0 + (zig (q 0 + q 1) + (twist (q 0 + q 1)).1) + 20 * k| ≤ 1 / 2 ∧
          q 2 = -(e * (twist (q 0 + q 1)).2)) := by
  constructor
  · rintro ⟨i, τ, s, hs, h⟩
    rw [abs_le] at hs
    change torusChart (twistCore e (τ, s)) = torusChart q at h
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, h2⟩ := torusChart_eq_iff.1 h
    simp only [twistCore_apply_zero, twistCore_apply_one, twistCore_apply_two] at hm hn h2
    have hU : 20 * τ + 5 = q 0 + q 1 + 10 * ((-(m + n) : ℤ) : ℝ) := by
      push_cast
      linarith
    have hV : zig (20 * τ + 5) + (twist (20 * τ + 5)).1 + s / 2 =
        q 1 - q 0 - 10 * ((n - m : ℤ) : ℝ) := by
      push_cast
      linarith
    rw [hU, zig_add_ten_mul, twist_add_ten_mul] at hV
    rw [hU, twist_add_ten_mul] at h2
    by_cases hev : Even (-(m + n))
    · rw [if_pos hev, if_pos hev] at hV
      rw [if_pos hev] at h2
      obtain ⟨j, hj⟩ := hev
      have hnm : n - m = 2 * (j + n) := by omega
      rw [hnm] at hV
      push_cast at hV
      refine ⟨-(j + n), Or.inl ⟨?_, h2⟩⟩
      rw [abs_le]
      push_cast
      constructor <;> linarith
    · rw [if_neg hev, if_neg hev] at hV
      rw [if_neg hev] at h2
      obtain ⟨j, hj⟩ := Int.not_even_iff_odd.1 hev
      have hnm : n - m = 2 * (j + n) + 1 := by omega
      rw [hnm, Prod.fst_neg] at hV
      rw [Prod.snd_neg, mul_neg] at h2
      push_cast at hV
      refine ⟨-(j + n + 1), Or.inr ⟨?_, h2⟩⟩
      rw [abs_le]
      push_cast
      constructor <;> linarith
  · rintro ⟨k, ⟨hk, h2⟩ | ⟨hk, h2⟩⟩
    · refine ⟨0, (q 0 + q 1 - 5) / 20,
        2 * (q 1 - q 0 - (zig (q 0 + q 1) + (twist (q 0 + q 1)).1) + 20 * k), ?_, ?_⟩
      · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      · change torusChart (twistCore e ((q 0 + q 1 - 5) / 20,
          2 * (q 1 - q 0 - (zig (q 0 + q 1) + (twist (q 0 + q 1)).1) + 20 * k))) = torusChart q
        have hU : 20 * ((q 0 + q 1 - 5) / 20) + 5 = q 0 + q 1 := by ring
        refine torusChart_eq_of_lattice (m := -k) (n := k) ?_ ?_ ?_
        · simp only [twistCore_apply_zero, hU]
          push_cast
          ring
        · simp only [twistCore_apply_one, hU]
          ring
        · simp only [twistCore_apply_two, hU]
          exact h2.symm
    · refine ⟨0, (q 0 + q 1 + 5) / 20,
        2 * (q 1 - q 0 + (zig (q 0 + q 1) + (twist (q 0 + q 1)).1) + 20 * k), ?_, ?_⟩
      · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      · change torusChart (twistCore e ((q 0 + q 1 + 5) / 20,
          2 * (q 1 - q 0 + (zig (q 0 + q 1) + (twist (q 0 + q 1)).1) + 20 * k))) = torusChart q
        have hU : 20 * ((q 0 + q 1 + 5) / 20) + 5 = q 0 + q 1 + 10 := by ring
        refine torusChart_eq_of_lattice (m := -k) (n := k + 1) ?_ ?_ ?_
        · simp only [twistCore_apply_zero, hU, zig_add_ten, twist_add_ten, Prod.fst_neg]
          push_cast
          ring
        · simp only [twistCore_apply_one, hU, zig_add_ten, twist_add_ten, Prod.fst_neg]
          push_cast
          ring
        · simp only [twistCore_apply_two, hU, twist_add_ten, Prod.snd_neg, mul_neg]
          exact h2.symm

/-! ### The pictures in one cell of the chart -/

/-- In the part of the cell `[-5, 5] × [-5, 5] × ℝ` where `|x + y| ≤ 17/2` the twisted knot is
the `0`-smoothing with its two arcs turned about each other. -/
theorem torusChart_mem_twistBands_iff {e : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (h0 : |q 0| ≤ 5)
    (h1 : |q 1| ≤ 5) (hu : |q 0 + q 1| ≤ 17 / 2) :
    torusChart q ∈ bandSet (twistBands e) ↔
      (|q 1 - q 0 - smoothAbs (q 0 + q 1) * Real.cos (twistAngle (q 0 + q 1))| ≤ 1 / 2 ∧
        q 2 = e * (smoothAbs (q 0 + q 1) * Real.sin (twistAngle (q 0 + q 1)))) ∨
      (|q 1 - q 0 + smoothAbs (q 0 + q 1) * Real.cos (twistAngle (q 0 + q 1))| ≤ 1 / 2 ∧
        q 2 = -(e * (smoothAbs (q 0 + q 1) * Real.sin (twistAngle (q 0 + q 1))))) := by
  have ha1 := one_le_smoothAbs (q 0 + q 1)
  have ha2 := smoothAbs_le (q 0 + q 1)
  have hc1 := Real.neg_one_le_cos (twistAngle (q 0 + q 1))
  have hc2 := Real.cos_le_one (twistAngle (q 0 + q 1))
  have hwu := abs_sub_add_abs_add_le h0 h1
  have hw1 := le_abs_self (q 1 - q 0)
  have hw2 := neg_abs_le (q 1 - q 0)
  have hsum : zig (q 0 + q 1) + (twist (q 0 + q 1)).1 =
      smoothAbs (q 0 + q 1) * Real.cos (twistAngle (q 0 + q 1)) := by
    rw [zig_of_abs_le hu, twist_of_abs_le hu]
    show smoothAbs (q 0 + q 1) +
      smoothAbs (q 0 + q 1) * (Real.cos (twistAngle (q 0 + q 1)) - 1) = _
    ring
  have hsnd : (twist (q 0 + q 1)).2 =
      smoothAbs (q 0 + q 1) * Real.sin (twistAngle (q 0 + q 1)) := by
    rw [twist_of_abs_le hu]
    rfl
  have hb1 : smoothAbs (q 0 + q 1) * Real.cos (twistAngle (q 0 + q 1)) ≤ |q 0 + q 1| + 1 := by
    nlinarith
  have hb2 : -(|q 0 + q 1| + 1) ≤
      smoothAbs (q 0 + q 1) * Real.cos (twistAngle (q 0 + q 1)) := by
    nlinarith
  rw [torusChart_mem_bandSet_twistBands, hsum, hsnd]
  constructor
  · rintro ⟨k, hk⟩
    have hk0 : k = 0 := by
      rcases hk with ⟨hk, -⟩ | ⟨hk, -⟩ <;> rw [abs_le] at hk <;> refine int_eq_zero ?_ ?_ <;>
        linarith
    rw [hk0] at hk
    simpa using hk
  · intro h
    exact ⟨0, by simpa using h⟩

/-- The part of the cell `[-5, 5] × [-5, 5] × ℝ` where `|x + y| > 17/2` does not meet the
twisted knot. -/
theorem torusChart_notMem_twistBands {e : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (h0 : |q 0| ≤ 5)
    (h1 : |q 1| ≤ 5) (hu : 17 / 2 < |q 0 + q 1|) : torusChart q ∉ bandSet (twistBands e) := by
  rw [torusChart_mem_bandSet_twistBands]
  rintro ⟨k, hk⟩
  have hwu := abs_sub_add_abs_add_le h0 h1
  have hw1 := le_abs_self (q 1 - q 0)
  have hw2 := neg_abs_le (q 1 - q 0)
  have hz1 := abs_sub_one_le_zig (u := q 0 + q 1) (by linarith [abs_nonneg (q 1 - q 0)])
  have hz2 := zig_le_nine (q 0 + q 1)
  have ht := abs_le.1 (abs_twist_fst_le (q 0 + q 1))
  rcases hk with ⟨hk, -⟩ | ⟨hk, -⟩ <;> rw [abs_le] at hk
  · have hk1 : (0 : ℝ) < k := by linarith [ht.1, ht.2]
    have hk2 : (k : ℝ) < 1 := by linarith [ht.1, ht.2]
    have hk1' : 0 < k := by exact_mod_cast hk1
    have hk2' : k < 1 := by exact_mod_cast hk2
    omega
  · have hk1 : (-1 : ℝ) < k := by linarith [ht.1, ht.2]
    have hk2 : (k : ℝ) < 0 := by linarith [ht.1, ht.2]
    have hk1' : -1 < k := by exact_mod_cast hk1
    have hk2' : k < 0 := by exact_mod_cast hk2
    omega

/-- In the cell `[-5, 5] × [-5, 5] × ℝ`, outside the cube `[-3, 3]³`, the twisted knot consists
of the two flat bands around the coordinate axes. -/
theorem torusChart_mem_twistBands_iff_axis {e : ℝ} (he : |e| ≤ 1)
    {q : EuclideanSpace ℝ (Fin 3)} (h0 : |q 0| ≤ 5) (h1 : |q 1| ≤ 5) (hq : ¬∀ k, |q k| ≤ 3) :
    torusChart q ∈ bandSet (twistBands e) ↔ q 2 = 0 ∧ (|q 1| ≤ 1 / 4 ∨ |q 0| ≤ 1 / 4) := by
  rcases le_or_gt |q 0 + q 1| (17 / 2) with hu | hu
  · rcases le_or_gt 1 |q 0 + q 1| with hu1 | hu1
    · obtain ⟨hc, hs⟩ := cos_sin_twistAngle_of_one_le hu1
      rw [torusChart_mem_twistBands_iff h0 h1 hu, hc, hs,
        ← torusChart_mem_zeroBands_iff_axis h0 h1 hq, torusChart_mem_zeroBands_iff h0 h1 hu,
        abs_abs_sub_le_iff (Real.one_le_sqrt_mul_self_add_smoothTransition (q 0 + q 1))]
      simp only [mul_one, mul_zero, neg_zero]
      constructor
      · rintro (⟨h, h2⟩ | ⟨h, h2⟩)
        · exact ⟨h2, Or.inl h⟩
        · exact ⟨h2, Or.inr h⟩
      · rintro ⟨h2, h | h⟩
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr ⟨h, h2⟩
    · have hr1 := one_le_smoothAbs (q 0 + q 1)
      have hr2 := smoothAbs_le (q 0 + q 1)
      have hu' := abs_lt.1 hu1
      refine iff_of_false (fun h => hq ?_) (fun h => hq ?_)
      · rw [torusChart_mem_twistBands_iff h0 h1 hu] at h
        have hc1 := Real.neg_one_le_cos (twistAngle (q 0 + q 1))
        have hc2 := Real.cos_le_one (twistAngle (q 0 + q 1))
        have hs1 := Real.abs_sin_le_one (twistAngle (q 0 + q 1))
        have hb1 : smoothAbs (q 0 + q 1) * Real.cos (twistAngle (q 0 + q 1)) ≤ 2 := by
          nlinarith
        have hb2 : -2 ≤ smoothAbs (q 0 + q 1) * Real.cos (twistAngle (q 0 + q 1)) := by
          nlinarith
        have hz : |e * (smoothAbs (q 0 + q 1) * Real.sin (twistAngle (q 0 + q 1)))| ≤ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < smoothAbs (q 0 + q 1))]
          have := mul_le_mul he (mul_le_mul_of_nonneg_left hs1
            (by linarith : 0 ≤ smoothAbs (q 0 + q 1))) (by positivity) zero_le_one
          linarith
        refine forall_abs_le_iff.2 ?_
        rcases h with ⟨h, h2⟩ | ⟨h, h2⟩ <;> rw [abs_le] at h
        · refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
          rw [h2]
          linarith
        · refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
          rw [h2, abs_neg]
          linarith
      · obtain ⟨h2, h | h⟩ := h <;> rw [abs_le] at h <;>
          exact forall_abs_le_iff.2 ⟨abs_le.2 ⟨by linarith, by linarith⟩,
            abs_le.2 ⟨by linarith, by linarith⟩, by rw [h2, abs_zero]; norm_num⟩
  · refine iff_of_false (torusChart_notMem_twistBands h0 h1 hu) ?_
    have := abs_add_le (q 0) (q 1)
    rintro ⟨-, h | h⟩ <;> linarith

/-- Inside the image of the cube `[-3, 3]³` the twisted knot is the image of the `0`-smoothing
with its two arcs turned about each other. -/
theorem bandSet_twistBands_inter (e : ℝ) :
    bandSet (twistBands e) ∩ torusChart '' {p | ∀ k, |p k| ≤ 3} =
      torusChart '' (({p |
          |p 1 - p 0 - smoothAbs (p 0 + p 1) * Real.cos (twistAngle (p 0 + p 1))| ≤ 1 / 2 ∧
            p 2 = e * (smoothAbs (p 0 + p 1) * Real.sin (twistAngle (p 0 + p 1)))} ∪
        {p | |p 1 - p 0 + smoothAbs (p 0 + p 1) * Real.cos (twistAngle (p 0 + p 1))| ≤ 1 / 2 ∧
            p 2 = -(e * (smoothAbs (p 0 + p 1) * Real.sin (twistAngle (p 0 + p 1))))}) ∩
          {p | ∀ k, |p k| ≤ 3}) := by
  have key : ∀ c : EuclideanSpace ℝ (Fin 3), (∀ k, |c k| ≤ 3) →
      (torusChart c ∈ bandSet (twistBands e) ↔
        (|c 1 - c 0 - smoothAbs (c 0 + c 1) * Real.cos (twistAngle (c 0 + c 1))| ≤ 1 / 2 ∧
          c 2 = e * (smoothAbs (c 0 + c 1) * Real.sin (twistAngle (c 0 + c 1)))) ∨
        (|c 1 - c 0 + smoothAbs (c 0 + c 1) * Real.cos (twistAngle (c 0 + c 1))| ≤ 1 / 2 ∧
          c 2 = -(e * (smoothAbs (c 0 + c 1) * Real.sin (twistAngle (c 0 + c 1)))))) := by
    intro c hc
    obtain ⟨hc0, hc1, -⟩ := forall_abs_le_iff.1 hc
    have := abs_add_le (c 0) (c 1)
    exact torusChart_mem_twistBands_iff (by linarith) (by linarith) (by linarith)
  ext x
  constructor
  · rintro ⟨hx, c, hc, rfl⟩
    exact ⟨c, ⟨(key c hc).1 hx, hc⟩, rfl⟩
  · rintro ⟨c, ⟨hc', hc⟩, rfl⟩
    exact ⟨(key c hc).2 hc', c, hc, rfl⟩

/-- The twisted band lies in the image of the torus chart. -/
theorem bandSet_twistBands_subset_range (e : ℝ) :
    bandSet (twistBands e) ⊆ Set.range torusChart := by
  rintro x ⟨i, s, t, -, rfl⟩
  exact ⟨twistCore e (s, t), rfl⟩

/-- Outside the image of the cube `[-3, 3]³` the link `L₊` and the twisted knot coincide. -/
theorem bandSet_plusBands_diff_eq_twistBands {e : ℝ} (he : |e| ≤ 1) :
    bandSet plusBands \ torusChart '' {p | ∀ k, |p k| ≤ 3} =
      bandSet (twistBands e) \ torusChart '' {p | ∀ k, |p k| ≤ 3} :=
  diff_image_cube_eq bandSet_plusBands_subset_range (bandSet_twistBands_subset_range e)
    fun _ h0 h1 hq => (torusChart_mem_plusBands_iff_axis h0 h1 hq).trans
      (torusChart_mem_twistBands_iff_axis he h0 h1 hq).symm

/-! ### The mirror image -/

/-- The mirror image of the twisted band: the band of the knot `L∞` with its two arcs in the
cube turned about each other by a full turn. -/
def halfBands (e : ℝ) : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun i => mirror ∘ twistBands e i

/-- The mirror image of the twisted band is a family of bands. -/
theorem isBandFamily_halfBands {e : ℝ} (he : e ≠ 0) :
    IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (halfBands e) :=
  isBandFamily_mirror_comp (isBandFamily_twistBands he)

/-- The mirror image of the twisted knot, in the chart. -/
theorem torusChart_mem_bandSet_halfBands {e : ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    torusChart q ∈ bandSet (halfBands e) ↔ torusChart (mirror q) ∈ bandSet (twistBands e) := by
  unfold halfBands
  rw [bandSet_mirror_comp, torusChart_mirror]
  constructor
  · rintro ⟨y, hy, h⟩
    rw [← h, mirror_mirror]
    exact hy
  · intro h
    exact ⟨_, h, mirror_mirror _⟩

/-- In the cell `[-5, 5] × [-5, 5] × ℝ`, outside the cube `[-3, 3]³`, the mirror image of the
twisted knot consists of the two flat bands around the coordinate axes. -/
theorem torusChart_mem_halfBands_iff_axis {e : ℝ} (he : |e| ≤ 1)
    {q : EuclideanSpace ℝ (Fin 3)} (h0 : |q 0| ≤ 5) (h1 : |q 1| ≤ 5) (hq : ¬∀ k, |q k| ≤ 3) :
    torusChart q ∈ bandSet (halfBands e) ↔ q 2 = 0 ∧ (|q 1| ≤ 1 / 4 ∨ |q 0| ≤ 1 / 4) := by
  have hq' : ¬∀ k, |mirror q k| ≤ 3 := by
    rw [forall_abs_le_iff] at hq ⊢
    simpa using hq
  rw [torusChart_mem_bandSet_halfBands, torusChart_mem_twistBands_iff_axis he (q := mirror q)
    (by simpa using h0) (by simpa using h1) hq']
  simp

/-- Inside the image of the cube `[-3, 3]³` the mirror image of the twisted knot is the image
of the `∞`-smoothing with its two arcs turned about each other. -/
theorem bandSet_halfBands_inter (e : ℝ) :
    bandSet (halfBands e) ∩ torusChart '' {p | ∀ k, |p k| ≤ 3} =
      torusChart '' (({p |
          |p 0 + p 1 - smoothAbs (p 1 - p 0) * Real.cos (twistAngle (p 1 - p 0))| ≤ 1 / 2 ∧
            p 2 = e * (smoothAbs (p 1 - p 0) * Real.sin (twistAngle (p 1 - p 0)))} ∪
        {p | |p 0 + p 1 + smoothAbs (p 1 - p 0) * Real.cos (twistAngle (p 1 - p 0))| ≤ 1 / 2 ∧
            p 2 = -(e * (smoothAbs (p 1 - p 0) * Real.sin (twistAngle (p 1 - p 0))))}) ∩
          {p | ∀ k, |p k| ≤ 3}) := by
  have key : ∀ c : EuclideanSpace ℝ (Fin 3), (∀ k, |c k| ≤ 3) →
      (torusChart c ∈ bandSet (halfBands e) ↔
        (|c 0 + c 1 - smoothAbs (c 1 - c 0) * Real.cos (twistAngle (c 1 - c 0))| ≤ 1 / 2 ∧
          c 2 = e * (smoothAbs (c 1 - c 0) * Real.sin (twistAngle (c 1 - c 0)))) ∨
        (|c 0 + c 1 + smoothAbs (c 1 - c 0) * Real.cos (twistAngle (c 1 - c 0))| ≤ 1 / 2 ∧
          c 2 = -(e * (smoothAbs (c 1 - c 0) * Real.sin (twistAngle (c 1 - c 0)))))) := by
    intro c hc
    obtain ⟨hc0, hc1, -⟩ := forall_abs_le_iff.1 hc
    have h := abs_add_le (mirror c 0) (mirror c 1)
    rw [torusChart_mem_bandSet_halfBands, torusChart_mem_twistBands_iff (q := mirror c)
      (by simpa using by linarith) (by simpa using by linarith)
      (by simp only [mirror_apply_zero, mirror_apply_one, abs_neg] at h ⊢; linarith)]
    simp only [mirror_apply_zero, mirror_apply_one, mirror_apply_two, sub_neg_eq_add,
      neg_add_eq_sub, add_comm (c 1) (c 0)]
  ext x
  constructor
  · rintro ⟨hx, c, hc, rfl⟩
    exact ⟨c, ⟨(key c hc).1 hx, hc⟩, rfl⟩
  · rintro ⟨c, ⟨hc', hc⟩, rfl⟩
    exact ⟨(key c hc).2 hc', c, hc, rfl⟩

/-- The mirror image of the twisted band lies in the image of the torus chart. -/
theorem bandSet_halfBands_subset_range (e : ℝ) :
    bandSet (halfBands e) ⊆ Set.range torusChart := by
  rintro x ⟨i, s, t, -, rfl⟩
  exact ⟨mirror (twistCore e (s, t)), torusChart_mirror _⟩

/-- Outside the image of the cube `[-3, 3]³` the link `L₊` and the mirror image of the twisted
knot coincide. -/
theorem bandSet_plusBands_diff_eq_halfBands {e : ℝ} (he : |e| ≤ 1) :
    bandSet plusBands \ torusChart '' {p | ∀ k, |p k| ≤ 3} =
      bandSet (halfBands e) \ torusChart '' {p | ∀ k, |p k| ≤ 3} :=
  diff_image_cube_eq bandSet_plusBands_subset_range (bandSet_halfBands_subset_range e)
    fun _ h0 h1 hq => (torusChart_mem_plusBands_iff_axis h0 h1 hq).trans
      (torusChart_mem_halfBands_iff_axis he h0 h1 hq).symm

end Skein.HopfTriple
