/-
The two standard discs at the middle level of the height on Seifert blocks.
-/
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Model.Sheet
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.Euler

/-!
# The standard discs of the middle level

In the coordinate `s` about the saddle of the pants, the points of the bottom side with real `s` in
`(-1, 1)` form a disc, the meridian disc of the tunnel through the lower saddle, and so do the
points of the top side with imaginary `s`, which part the two upper cores. Both meet the middle
level in their boundary circles.

## Main definitions

* `Manifold3.SeifertBlocks.middlePoint`
* `Manifold3.SeifertBlocks.bottomDisc`, `Manifold3.SeifertBlocks.topDisc`

## Main results

* `Manifold3.SeifertBlocks.height_middlePoint_le_iff`
* `Manifold3.SeifertBlocks.mem_bottomDisc_iff`, `Manifold3.SeifertBlocks.mem_topDisc_iff`
* `Manifold3.SeifertBlocks.isProperDiscRel_bottomDisc`,
  `Manifold3.SeifertBlocks.isProperDiscRel_topDisc`
-/

open Set Function Filter Topology Metric Real
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- The region under the graph of a function over an interval gives a proper disc. -/
theorem isProperDiscRel_lens {M : Type*} [TopologicalSpace M] [T2Space M] {S : Set M} {m h : ℝ}
    (hh : 0 < h) {f : ℝ → ℝ} (hf : Continuous f) (hl : f (m - h) = 0) (hr : f (m + h) = 0)
    (hpos : ∀ x ∈ Ioo (m - h) (m + h), 0 < f x) {G : ℝ × ℝ → M}
    (hG : ContinuousOn G {q | q.1 ∈ Icc (m - h) (m + h) ∧ |q.2| ≤ f q.1})
    (hinj : InjOn G {q | q.1 ∈ Icc (m - h) (m + h) ∧ |q.2| ≤ f q.1})
    (hS : ∀ q : ℝ × ℝ, q.1 ∈ Icc (m - h) (m + h) → |q.2| ≤ f q.1 →
      (G q ∈ S ↔ |q.2| = f q.1)) :
    IsProperDiscRel S (G '' {q | q.1 ∈ Icc (m - h) (m + h) ∧ |q.2| ≤ f q.1}) := by
  set R : Set (ℝ × ℝ) := {q | q.1 ∈ Icc (m - h) (m + h) ∧ |q.2| ≤ f q.1}
  set ρ : closedBall (0 : ℂ) 1 → ℝ := fun w => √(1 - (w : ℂ).re ^ 2)
  set P : closedBall (0 : ℂ) 1 → ℝ × ℝ := fun w =>
    (m + h * (w : ℂ).re, f (m + h * (w : ℂ).re) * ((w : ℂ).im / ρ w))
  have hw : ∀ w : closedBall (0 : ℂ) 1, |(w : ℂ).re| ≤ 1 ∧ |(w : ℂ).im| ≤ ρ w ∧
      (‖(w : ℂ)‖ = 1 ↔ |(w : ℂ).im| = ρ w) := fun w => by
    have hn := mem_closedBall_zero_iff.1 w.2
    have hsq := Complex.sq_norm (w : ℂ)
    rw [Complex.normSq_apply] at hsq
    have h1 : 0 ≤ 1 - (w : ℂ).re ^ 2 := by nlinarith [norm_nonneg (w : ℂ)]
    refine ⟨(Complex.abs_re_le_norm _).trans hn, ?_, ?_⟩
    · rw [← sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (by nlinarith [norm_nonneg (w : ℂ)])
    · rw [← sqrt_sq_eq_abs, sqrt_inj (sq_nonneg _) h1]
      constructor
      · intro he
        rw [he] at hsq
        linarith
      · intro he
        nlinarith [norm_nonneg (w : ℂ)]
  have hend : ∀ x, x ∈ Icc (m - h) (m + h) → (f x = 0 ↔ x = m - h ∨ x = m + h) := fun x hx => by
    refine ⟨fun h0 => ?_, fun he => by rcases he with rfl | rfl <;> assumption⟩
    by_contra hne
    simp only [not_or] at hne
    exact (hpos x ⟨lt_of_le_of_ne hx.1 (Ne.symm hne.1), lt_of_le_of_ne hx.2 hne.2⟩).ne' h0
  have hnn : ∀ x ∈ Icc (m - h) (m + h), 0 ≤ f x := fun x hx => by
    rcases em (f x = 0) with h0 | h0
    · exact h0.ge
    · rw [hend x hx, not_or] at h0
      exact (hpos x ⟨lt_of_le_of_ne hx.1 (Ne.symm h0.1), lt_of_le_of_ne hx.2 h0.2⟩).le
  have hρ0 : ∀ w : closedBall (0 : ℂ) 1, ρ w = 0 ↔ (w : ℂ).re = 1 ∨ (w : ℂ).re = -1 := fun w => by
    have := abs_le.1 (hw w).1
    simp only [ρ]
    rw [sqrt_eq_zero (by nlinarith)]
    exact ⟨fun he => sq_eq_one_iff.1 (by linarith), fun he => by
      rcases he with he | he <;> rw [he] <;> norm_num⟩
  have hP1 : ∀ w : closedBall (0 : ℂ) 1, m + h * (w : ℂ).re ∈ Icc (m - h) (m + h) := fun w => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hw w).1
    constructor <;> nlinarith
  have hPR : ∀ w : closedBall (0 : ℂ) 1, P w ∈ R := fun w => by
    refine ⟨hP1 w, ?_⟩
    show |f _ * _| ≤ f _
    rw [abs_mul, abs_div, abs_of_nonneg (hnn _ (hP1 w)),
      abs_of_nonneg (show (0 : ℝ) ≤ ρ w from sqrt_nonneg _)]
    exact mul_le_of_le_one_right (hnn _ (hP1 w))
      (div_le_one_of_le₀ (hw w).2.1 (sqrt_nonneg _))
  have hPc : Continuous P := by
    refine Continuous.prodMk (by fun_prop) (continuous_iff_continuousAt.2 fun w => ?_)
    by_cases h0 : ρ w = 0
    · have hf0 : f (m + h * (w : ℂ).re) = 0 := by
        rcases (hρ0 w).1 h0 with he | he <;> rw [he]
        · simpa using hr
        · simpa [sub_eq_add_neg] using hl
      rw [ContinuousAt, hf0, zero_mul]
      refine squeeze_zero_norm (a := fun v : closedBall (0 : ℂ) 1 => |f (m + h * (v : ℂ).re)|)
        (fun v => ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_div,
          abs_of_nonneg (show (0 : ℝ) ≤ ρ v from sqrt_nonneg _)]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (div_le_one_of_le₀ (hw v).2.1 (sqrt_nonneg _))
      · have : Continuous fun v : closedBall (0 : ℂ) 1 => |f (m + h * (v : ℂ).re)| :=
          (hf.comp (by fun_prop)).abs
        simpa [hf0] using this.tendsto w
    · exact (hf.comp (by fun_prop)).continuousAt.mul
        ((by fun_prop : Continuous fun v : closedBall (0 : ℂ) 1 => (v : ℂ).im).continuousAt.div
          (by fun_prop : Continuous ρ).continuousAt h0)
  have hPinj : Injective P := fun v w he => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    have hre : (v : ℂ).re = (w : ℂ).re := mul_left_cancel₀ hh.ne' (add_left_cancel h1)
    have hρe : ρ v = ρ w := by simp only [ρ, hre]
    refine Subtype.ext (Complex.ext hre ?_)
    by_cases h0 : ρ w = 0
    · have a1 := (hw v).2.1
      have a2 := (hw w).2.1
      rw [hρe, h0] at a1
      rw [h0] at a2
      rw [abs_nonpos_iff.1 a1, abs_nonpos_iff.1 a2]
    · have hfne : f (m + h * (w : ℂ).re) ≠ 0 := fun hz => by
        rcases (hend _ (hP1 w)).1 hz with hx | hx
        · exact h0 ((hρ0 w).2 (Or.inr (mul_left_cancel₀ hh.ne' (by linarith))))
        · exact h0 ((hρ0 w).2 (Or.inl (mul_left_cancel₀ hh.ne' (by linarith))))
      simp only [P] at h2
      rw [hre, hρe] at h2
      exact (div_left_inj' h0).1 (mul_left_cancel₀ hfne h2)
  have hsurj : ∀ q ∈ R, ∃ w, P w = q := fun q ⟨hq1, hq2⟩ => by
    set u := (q.1 - m) / h
    have hu : |u| ≤ 1 := by
      rw [abs_div, abs_of_pos hh, div_le_one hh, abs_le]
      constructor <;> linarith [hq1.1, hq1.2]
    have hqu : m + h * u = q.1 := by simp only [u]; field_simp; ring
    have hu2 : 0 ≤ 1 - u ^ 2 := by nlinarith [abs_le.1 hu]
    set v := q.2 / f q.1 * √(1 - u ^ 2)
    have hv : u ^ 2 + v ^ 2 ≤ 1 := by
      have : |q.2 / f q.1| ≤ 1 := by
        rw [abs_div, abs_of_nonneg (hnn _ hq1)]
        exact div_le_one_of_le₀ hq2 (hnn _ hq1)
      have : v ^ 2 ≤ 1 - u ^ 2 := by
        simp only [v, mul_pow, sq_sqrt hu2]
        exact mul_le_of_le_one_left hu2 (by nlinarith [abs_le.1 this])
      linarith
    refine ⟨⟨⟨u, v⟩, mem_closedBall_zero_iff.2 ?_⟩, Prod.ext hqu ?_⟩
    · rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
      linarith
    · show f (m + h * u) * (v / √(1 - u ^ 2)) = q.2
      rw [hqu]
      by_cases hf0 : f q.1 = 0
      · rw [hf0] at hq2 ⊢
        rw [abs_nonpos_iff.1 hq2, zero_mul]
      · have : √(1 - u ^ 2) ≠ 0 := fun hs => hf0 ((hend _ hq1).2 (by
          rcases sq_eq_one_iff.1 (by linarith [(sqrt_eq_zero hu2).1 hs] : u ^ 2 = 1) with hu1 | hu1
          · exact Or.inr (by rw [← hqu, hu1, mul_one])
          · exact Or.inl (by rw [← hqu, hu1]; ring)))
        simp only [v]
        field_simp
  refine ⟨G ∘ P, Continuous.isClosedEmbedding (hG.comp_continuous hPc hPR)
    (fun v w he => hPinj (hinj (hPR v) (hPR w) he)) |>.isEmbedding, ?_, ?_⟩
  · rw [range_comp]
    exact congrArg (G '' ·) (Subset.antisymm (range_subset_iff.2 hPR) fun q hq => hsurj q hq)
  · ext w
    rw [mem_preimage, comp_apply, hS _ (hP1 w) (hPR w).2, mem_ofPred_eq, (hw w).2.2]
    show |f _ * _| = f _ ↔ _
    by_cases h0 : ρ w = 0
    · have := (hw w).2.1
      rw [h0] at this ⊢
      rcases (hρ0 w).1 h0 with he | he <;>
        simp [P, abs_nonpos_iff.1 this, he, hr, ← sub_eq_add_neg, hl]
    · have hfpos : 0 < f (m + h * (w : ℂ).re) := lt_of_le_of_ne (hnn _ (hP1 w)) fun hz => h0 <| by
        rcases (hend _ (hP1 w)).1 hz.symm with hx | hx
        · exact (hρ0 w).2 (Or.inr (mul_left_cancel₀ hh.ne' (by linarith)))
        · exact (hρ0 w).2 (Or.inl (mul_left_cancel₀ hh.ne' (by linarith)))
      rw [abs_mul, abs_div, abs_of_pos hfpos,
        abs_of_nonneg (show (0 : ℝ) ≤ ρ w from sqrt_nonneg _), mul_right_eq_self₀,
        div_eq_one_iff_eq h0]
      simp [hfpos.ne']

namespace SeifertBlocks

open SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {ε : ℝ}

/-- The point of the pants with fibre coordinate `2π ψ` over the point `s` about the saddle. -/
def middlePoint (ψ : ℝ) (s : ℂ) : M :=
  B.pants (2 * π * ψ, Sweep.saddlePoint s)

/-- The middle value of the height. -/
abbrev midValue : ℝ :=
  Sweep.potential Sweep.saddle

/-- The points of the pants over `s` lie in the domain. -/
abbrev InPants (s : ℂ) : Prop :=
  Sweep.saddlePoint s ∈ domain

theorem injective_saddlePoint : Injective Sweep.saddlePoint := fun s t h => by
  simpa [Sweep.saddlePoint] using h

theorem middlePoint_eq_iff {ψ ψ' : ℝ} {s s' : ℂ} (hs : InPants s) (hs' : InPants s') :
    B.middlePoint ψ s = B.middlePoint ψ' s' ↔ s = s' ∧ ∃ k : ℤ, ψ - ψ' = k := by
  rw [middlePoint, middlePoint, B.pants_eq_iff _ _ _ _ hs hs', injective_saddlePoint.eq_iff]
  refine and_congr_right fun _ => exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩
  · nlinarith [pi_pos]
  · rw [← mul_sub, h]; ring

theorem middlePoint_add_int (ψ : ℝ) {s : ℂ} (hs : InPants s) (k : ℤ) :
    B.middlePoint (ψ + k) s = B.middlePoint ψ s :=
  (B.middlePoint_eq_iff hs hs).2 ⟨rfl, k, by ring⟩

theorem exists_middlePoint {φ : ℝ} (z : ℂ) :
    ∃ ψ s, B.middlePoint ψ s = B.pants (φ, z) ∧ Sweep.saddlePoint s = z ∧ 2 * π * ψ = φ := by
  have hs : Sweep.saddlePoint ((z - Sweep.saddle) / ((3 / 8 : ℝ) : ℂ)) = z := by
    rw [Sweep.saddlePoint, mul_div_cancel₀ _ (by norm_num), add_sub_cancel]
  refine ⟨φ / (2 * π), _, ?_, hs, by field_simp⟩
  rw [middlePoint, hs]
  congr 2
  field_simp

/-- On the real and the imaginary axis the coordinate about the saddle is simple. -/
theorem saddlePoint_re (s : ℂ) : (Sweep.saddlePoint s).re = 3 / 8 + 3 / 8 * s.re := by
  simp [Sweep.saddlePoint, Sweep.saddle]

variable (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (hg : IsSaddleProfile (Sweep.profile ε))

/-- The triangle inequality at the two holes. -/
theorem saddlePoint_triangle (s : ℂ) :
    ‖Sweep.saddlePoint s‖ ≤ 3 / 4 + ‖Sweep.saddlePoint s - Sweep.hole‖ ∧
      ‖Sweep.saddlePoint s - Sweep.hole‖ ≤ 3 / 4 + ‖Sweep.saddlePoint s‖ := by
  have h1 := norm_add_le (Sweep.saddlePoint s - Sweep.hole) Sweep.hole
  have h2 := norm_sub_le (Sweep.saddlePoint s) Sweep.hole
  rw [sub_add_cancel, Sweep.norm_hole] at h1
  rw [Sweep.norm_hole] at h2
  exact ⟨by linarith, by linarith⟩

/-- The point `1 - s²` vanishes only over the two holes. -/
theorem one_sub_sq_ne_zero {s : ℂ} (hd : InPants s) : 1 - s ^ 2 ≠ 0 := fun h => by
  obtain ⟨h0, h1, -⟩ := Sweep.pos_of_mem_domain hd
  have := Sweep.norm_mul_saddlePoint s
  rw [h, norm_zero, mul_zero] at this
  exact (mul_pos h0 h1).ne' this

include hε hε' in
/-- **The height against the middle value** everywhere in the pants. -/
theorem height_middlePoint_le_log_iff {ψ : ℝ} {s : ℂ} (hd : InPants s) :
    (B.height ε (B.middlePoint ψ s) ≤ midValue ↔
        Sweep.profile ε (s ^ 2) * cos (2 * π * ψ) ≤ Real.log ‖1 - s ^ 2‖) ∧
      (midValue ≤ B.height ε (B.middlePoint ψ s) ↔
        Real.log ‖1 - s ^ 2‖ ≤ Sweep.profile ε (s ^ 2) * cos (2 * π * ψ)) := by
  have hne := one_sub_sq_ne_zero hd
  have hpos := norm_pos_iff.2 hne
  have hprod := Sweep.norm_mul_saddlePoint s
  obtain ⟨ht0, ht1⟩ := saddlePoint_triangle s
  have hsmall : |Sweep.profile ε (s ^ 2) * cos (2 * π * ψ)| ≤ 1 / 8 := by
    rw [abs_mul, Sweep.profile, abs_mul, abs_of_pos hε,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc _ ≤ 1 / 8 * 1 * (1 : ℝ) := mul_le_mul (mul_le_mul hε' (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) (by norm_num)) (abs_cos_le_one _) (abs_nonneg _)
          (by norm_num)
      _ = 1 / 8 := by norm_num
  obtain ⟨hb1, hb2⟩ := abs_le.1 hsmall
  obtain ⟨hin, hout⟩ := Sweep.height_off_middle (ε := ε) (φ := 2 * π * ψ) hd
  rw [← B.height_pants ε _ hd] at hin hout
  change _ → midValue < B.height ε (B.middlePoint ψ s) at hin
  change _ → B.height ε (B.middlePoint ψ s) < midValue at hout
  by_cases hnear : ‖Sweep.saddlePoint s‖ ≤ 1 / 8 ∨ ‖Sweep.saddlePoint s - Sweep.hole‖ ≤ 1 / 8
  · have hlt : Real.log ‖1 - s ^ 2‖ < -(1 / 8) := by
      rw [Real.log_lt_iff_lt_exp hpos]
      have := Real.add_one_le_exp (-(1 / 8) : ℝ)
      rcases hnear with hz | hz <;> nlinarith [norm_nonneg (Sweep.saddlePoint s),
        norm_nonneg (Sweep.saddlePoint s - Sweep.hole)]
    exact ⟨iff_of_false (hin hnear).not_ge (by linarith), iff_of_true (hin hnear).le (by linarith)⟩
  rcases le_or_gt 3 ‖Sweep.saddlePoint s‖ with hz3 | hz3
  · have hlt : 1 / 8 < Real.log ‖1 - s ^ 2‖ := by
      rw [Real.lt_log_iff_exp_lt hpos]
      have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 8) (by norm_num) (by norm_num)
      nlinarith
    exact ⟨iff_of_true (hout hz3).le (by linarith), iff_of_false (hout hz3).not_ge (by linarith)⟩
  push Not at hnear
  rw [middlePoint, B.height_pants_saddlePoint ε _ ⟨hnear.1, hnear.2, hz3⟩ hne]
  constructor <;> constructor <;> intro h <;> linarith

include hε hε' hg in
/-- The height against the middle value: the comparison of `log ‖1 - s²‖` with the radius of the
saddle surface. -/
theorem height_middlePoint_le_iff {ψ θ : ℝ} {s : ℂ} (hd : InPants s)
    (hθ : 1 - s ^ 2 = ‖1 - s ^ 2‖ * Complex.exp (θ * Complex.I)) :
    (B.height ε (B.middlePoint ψ s) ≤ midValue ↔
        hg.radius (Circle.exp (2 * π * ψ)) θ ≤ Real.log ‖1 - s ^ 2‖) ∧
      (midValue ≤ B.height ε (B.middlePoint ψ s) ↔
        Real.log ‖1 - s ^ 2‖ ≤ hg.radius (Circle.exp (2 * π * ψ)) θ) := by
  have hne := one_sub_sq_ne_zero hd
  set c := Circle.exp (2 * π * ψ) with hc
  have hre : (c : ℂ).re = cos (2 * π * ψ) := by
    rw [hc, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  obtain ⟨hA, hB⟩ := B.height_middlePoint_le_log_iff hε hε' (ψ := ψ) hd
  set l := Real.log ‖1 - s ^ 2‖ with hl
  set F : ℝ → ℝ := fun l => l - (c : ℂ).re * Sweep.profile ε (1 - Complex.exp (l + θ * Complex.I))
  have hs : (1 : ℂ) - Complex.exp (l + θ * Complex.I) = s ^ 2 := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, hl, Real.exp_log (norm_pos_iff.2 hne), ← hθ,
      sub_sub_cancel]
  have hFl : F l = l - Sweep.profile ε (s ^ 2) * cos (2 * π * ψ) := by
    simp only [F, hs, hre]
    ring
  have hroot : F (hg.radius c θ) = 0 := sub_eq_zero.2 (hg.radius_spec c θ).2
  obtain ⟨hr1, hr2⟩ := (hg.radius_spec c θ).1
  have hb : ∀ u, |(c : ℂ).re * Sweep.profile ε u| ≤ 1 / 4 := fun u => by
    rw [abs_mul, abs_of_nonneg (hg.nonneg u)]
    calc _ ≤ 1 * (1 / 4 : ℝ) := mul_le_mul
          ((Complex.abs_re_le_norm _).trans (le_of_eq (Circle.norm_coe c)))
          (hg.le u) (hg.nonneg u) zero_le_one
      _ = _ := one_mul _
  have key : ∀ {x : ℝ}, (F x ≤ 0 ↔ x ≤ hg.radius c θ) ∧ (0 ≤ F x ↔ hg.radius c θ ≤ x) := by
    intro x
    have hbx := abs_le.1 (hb (1 - Complex.exp (x + θ * Complex.I)))
    rcases lt_or_ge x (-1) with h1 | h1
    · exact ⟨iff_of_true (by simp only [F]; linarith) (by linarith),
        iff_of_false (by simp only [F]; linarith) (by linarith)⟩
    rcases lt_or_ge 1 x with h2 | h2
    · exact ⟨iff_of_false (by simp only [F]; linarith) (by linarith),
        iff_of_true (by simp only [F]; linarith) (by linarith)⟩
    · have hm := hg.radial_strictMono c θ
      have hx : x ∈ Icc (-1 : ℝ) 1 := ⟨h1, h2⟩
      have hr : hg.radius c θ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine ⟨?_, ?_⟩
      · rw [← hroot]
        exact hm.le_iff_le hx hr
      · rw [← hroot]
        exact hm.le_iff_le hr hx
  rw [hA, hB]
  exact ⟨⟨fun h => key.2.1 (by linarith), fun h => by linarith [key.2.2 h]⟩,
    ⟨fun h => key.1.1 (by linarith), fun h => by linarith [key.1.2 h]⟩⟩

/-- The width of the bottom disc over the fibre coordinate. -/
def bottomWidth (ψ : ℝ) : ℝ :=
  √(1 - exp (hg.radius (Circle.exp (2 * π * ψ)) 0))

/-- The width of the top disc over the fibre coordinate. -/
def topWidth (ψ : ℝ) : ℝ :=
  √(exp (hg.radius (Circle.exp (2 * π * ψ)) 0) - 1)

/-- The meridian disc of the tunnel through the lower saddle. -/
def bottomDisc : Set M :=
  (fun q : ℝ × ℝ => B.middlePoint q.1 (q.2 : ℂ)) ''
    {q | q.1 ∈ Icc (1 / 2 - 1 / 4 : ℝ) (1 / 2 + 1 / 4) ∧ |q.2| ≤ bottomWidth hg q.1}

/-- The disc that parts the two upper cores. -/
def topDisc : Set M :=
  (fun q : ℝ × ℝ => B.middlePoint q.1 (q.2 * Complex.I)) ''
    {q | q.1 ∈ Icc (0 - 1 / 4 : ℝ) (0 + 1 / 4) ∧ |q.2| ≤ topWidth hg q.1}

theorem radius_zero_sign (ψ : ℝ) :
    (0 ≤ cos (2 * π * ψ) → 0 ≤ hg.radius (Circle.exp (2 * π * ψ)) 0) ∧
      (cos (2 * π * ψ) ≤ 0 → hg.radius (Circle.exp (2 * π * ψ)) 0 ≤ 0) ∧
      (0 < cos (2 * π * ψ) → 0 < hg.radius (Circle.exp (2 * π * ψ)) 0) ∧
      (cos (2 * π * ψ) < 0 → hg.radius (Circle.exp (2 * π * ψ)) 0 < 0) := by
  have hre : ((Circle.exp (2 * π * ψ) : Circle) : ℂ).re = cos (2 * π * ψ) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  rcases lt_trichotomy (cos (2 * π * ψ)) 0 with h | h | h
  · have := (hg.radius_sign (hre.trans_ne h.ne)).2 (hre ▸ h)
    exact ⟨fun h' => absurd h' h.not_ge, fun _ => this.le, fun h' => absurd h' h.not_gt,
      fun _ => this⟩
  · have := (hg.radius_spec (Circle.exp (2 * π * ψ)) 0).2
    rw [hre, h, zero_mul] at this
    exact ⟨fun _ => this.ge, fun _ => this.le, fun h' => absurd h' h.le.not_gt,
      fun h' => absurd h' h.ge.not_gt⟩
  · have := (hg.radius_sign (hre.trans_ne h.ne')).1 (hre ▸ h)
    exact ⟨fun _ => this.le, fun h' => absurd h' h.not_ge, fun _ => this,
      fun h' => absurd h' h.not_gt⟩

theorem continuous_bottomWidth : Continuous (bottomWidth hg) :=
  (continuous_const.sub (Real.continuous_exp.comp (hg.continuous_radius.comp
    (f := fun ψ : ℝ => (Circle.exp (2 * π * ψ), (0 : ℝ))) (by fun_prop)))).sqrt

theorem continuous_topWidth : Continuous (topWidth hg) :=
  ((Real.continuous_exp.comp (hg.continuous_radius.comp
    (f := fun ψ : ℝ => (Circle.exp (2 * π * ψ), (0 : ℝ))) (by fun_prop))).sub
    continuous_const).sqrt

theorem one_sub_sq_real (a : ℝ) : (1 : ℂ) - (a : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) := by
  push_cast; ring

theorem one_sub_sq_imag (a : ℝ) :
    (1 : ℂ) - ((a : ℂ) * Complex.I) ^ 2 = ((1 + a ^ 2 : ℝ) : ℂ) := by
  rw [mul_pow, Complex.I_sq]; push_cast; ring

/-- The real points of `(-1, 1)` lie in the pants. -/
theorem inPants_real {a : ℝ} (ha : |a| < 1) : InPants (a : ℂ) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ha
  have he : Sweep.saddlePoint (a : ℂ) = ((3 / 8 + 3 / 8 * a : ℝ) : ℂ) := by
    simp [Sweep.saddlePoint, Sweep.saddle]
  rw [InPants, he]
  refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  · rintro (h | h)
    · exact absurd (Complex.ofReal_eq_zero.1 h) (by linarith)
    · exact absurd (Complex.ofReal_inj.1 h) (by linarith)

include hε hε' in
/-- The radius of the middle level is small. -/
theorem abs_radius_le (c : Circle) (θ : ℝ) : |hg.radius c θ| ≤ 1 / 8 := by
  rw [(hg.radius_spec c θ).2, abs_mul, Sweep.profile, abs_mul, abs_of_pos hε,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  calc _ ≤ (1 : ℝ) * (1 / 8 * 1) := mul_le_mul
        ((Complex.abs_re_le_norm _).trans (le_of_eq (Circle.norm_coe c)))
        (mul_le_mul hε' (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
          (by norm_num)) (mul_nonneg hε.le (Real.smoothTransition.nonneg _)) zero_le_one
    _ = _ := by norm_num

include hε hε' hg in
/-- A point of a disc and its side of the middle level. -/
theorem height_bottom_iff {ψ a : ℝ} (ha : |a| < 1) :
    (B.height ε (B.middlePoint ψ (a : ℂ)) ≤ midValue ↔
        exp (hg.radius (Circle.exp (2 * π * ψ)) 0) ≤ 1 - a ^ 2) ∧
      (midValue ≤ B.height ε (B.middlePoint ψ (a : ℂ)) ↔
        1 - a ^ 2 ≤ exp (hg.radius (Circle.exp (2 * π * ψ)) 0)) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ha
  have hpos : 0 < 1 - a ^ 2 := by nlinarith
  have hn : ‖(1 : ℂ) - (a : ℂ) ^ 2‖ = 1 - a ^ 2 := by
    rw [one_sub_sq_real, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  obtain ⟨hA, hB⟩ := B.height_middlePoint_le_iff hε hε' hg (ψ := ψ) (θ := 0) (inPants_real ha)
    (by rw [hn, one_sub_sq_real]; simp)
  rw [hA, hB, hn, Real.le_log_iff_exp_le hpos, Real.log_le_iff_le_exp hpos]
  exact ⟨Iff.rfl, Iff.rfl⟩

include hε hε' hg in
/-- A point over the vertical line through the saddle and its side of the middle level. -/
theorem height_top_iff {ψ a : ℝ} (hd : InPants ((a : ℂ) * Complex.I)) :
    (B.height ε (B.middlePoint ψ ((a : ℂ) * Complex.I)) ≤ midValue ↔
        exp (hg.radius (Circle.exp (2 * π * ψ)) 0) ≤ 1 + a ^ 2) ∧
      (midValue ≤ B.height ε (B.middlePoint ψ ((a : ℂ) * Complex.I)) ↔
        1 + a ^ 2 ≤ exp (hg.radius (Circle.exp (2 * π * ψ)) 0)) := by
  have hpos : 0 < 1 + a ^ 2 := by positivity
  have hn : ‖(1 : ℂ) - ((a : ℂ) * Complex.I) ^ 2‖ = 1 + a ^ 2 := by
    rw [one_sub_sq_imag, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  obtain ⟨hA, hB⟩ := B.height_middlePoint_le_iff hε hε' hg (ψ := ψ) (θ := 0) hd
    (by rw [hn, one_sub_sq_imag]; simp)
  rw [hA, hB, hn, Real.le_log_iff_exp_le hpos, Real.log_le_iff_le_exp hpos]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- The interval of a bottom disc up to periods. -/
theorem cos_nonpos_of_mem {ψ : ℝ} (h : ψ ∈ Icc (1 / 2 - 1 / 4 : ℝ) (1 / 2 + 1 / 4)) :
    cos (2 * π * ψ) ≤ 0 :=
  cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [pi_pos, h.1]) (by nlinarith [pi_pos, h.2])

/-- The interval of a top disc up to periods. -/
theorem cos_nonneg_of_mem {ψ : ℝ} (h : ψ ∈ Icc (0 - 1 / 4 : ℝ) (0 + 1 / 4)) :
    0 ≤ cos (2 * π * ψ) :=
  cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos, h.1], by nlinarith [pi_pos, h.2]⟩

theorem bottomWidth_lt_one (ψ : ℝ) : bottomWidth hg ψ < 1 := by
  rw [bottomWidth, sqrt_lt' one_pos]
  linarith [exp_pos (hg.radius (Circle.exp (2 * π * ψ)) 0)]

include hε hε' in
/-- The points over the top disc lie in the middle of the pants. -/
theorem inPants_of_le_topWidth {ψ a : ℝ} (h : |a| ≤ topWidth hg ψ) :
    InPants ((a : ℂ) * Complex.I) := by
  have hr := (abs_le.1 (abs_radius_le hε hε' hg (Circle.exp (2 * π * ψ)) 0)).2
  have hn : ‖(1 : ℂ) - ((a : ℂ) * Complex.I) ^ 2‖ = 1 + a ^ 2 := by
    rw [one_sub_sq_imag, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine Sweep.mem_domain_of_middle (Sweep.middle_saddlePoint ?_ ?_) <;> rw [hn]
  · nlinarith
  · have he : exp (hg.radius (Circle.exp (2 * π * ψ)) 0) ≤ 8 / 7 := by
      refine (Real.exp_le_exp.2 hr).trans ?_
      exact (Real.exp_bound_div_one_sub_of_interval (x := 1 / 8) (by norm_num)
        (by norm_num)).trans (by norm_num)
    rcases le_or_gt 1 (exp (hg.radius (Circle.exp (2 * π * ψ)) 0)) with h1 | h1
    · rw [topWidth, ← sqrt_sq_eq_abs, sqrt_le_sqrt_iff (by linarith)] at h
      linarith
    · rw [topWidth, sqrt_eq_zero'.2 (by linarith), abs_nonpos_iff] at h
      rw [h]
      norm_num

include hε hε' in
/-- **The bottom disc** consists of the points of the bottom side over the real `s` in `(-1, 1)`. -/
theorem mem_bottomDisc_iff {ψ : ℝ} {s : ℂ} (hd : InPants s) :
    B.middlePoint ψ s ∈ B.bottomDisc hg ↔
      s.im = 0 ∧ |s.re| < 1 ∧ B.height ε (B.middlePoint ψ s) ≤ midValue := by
  constructor
  · rintro ⟨⟨x, a⟩, ⟨hx, ha⟩, he⟩
    have ha1 : |a| < 1 := ha.trans_lt (bottomWidth_lt_one hg x)
    obtain ⟨rfl, k, hk⟩ := (B.middlePoint_eq_iff (inPants_real ha1) hd).1 he
    refine ⟨by simp, by simpa using ha1, ?_⟩
    rw [← he, (B.height_bottom_iff hε hε' hg ha1).1]
    rw [bottomWidth, ← sqrt_sq_eq_abs, sqrt_le_sqrt_iff] at ha
    · linarith
    · rw [sub_nonneg, exp_le_one_iff]
      exact (radius_zero_sign hg x).2.1 (cos_nonpos_of_mem hx)
  · rintro ⟨hi, hr, hh⟩
    obtain ⟨a, rfl⟩ : ∃ a : ℝ, (a : ℂ) = s := ⟨s.re, Complex.ext rfl (by simp [hi])⟩
    simp only [Complex.ofReal_re] at hr
    rw [(B.height_bottom_iff hε hε' hg hr).1] at hh
    have hcos : cos (2 * π * ψ) ≤ 0 := not_lt.1 fun hpos => by
      nlinarith [one_lt_exp_iff.2 ((radius_zero_sign hg ψ).2.2.1 hpos)]
    have hfr := abs_le.1 ((Blowup.cos_nonpos_iff ψ).1 hcos)
    refine ⟨(Int.fract ψ, a), ⟨⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
    · show |a| ≤ bottomWidth hg (Int.fract ψ)
      rw [bottomWidth, show Circle.exp (2 * π * Int.fract ψ) = Circle.exp (2 * π * ψ) from
        Circle.exp_eq_exp.2 ⟨-⌊ψ⌋, by rw [Int.fract]; push_cast; ring⟩, ← sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (by linarith)
    · show B.middlePoint (Int.fract ψ) (a : ℂ) = _
      rw [← B.middlePoint_add_int (Int.fract ψ) hd ⌊ψ⌋, Int.fract_add_floor]

include hε hε' in
/-- **The top disc** consists of the points of the top side over the imaginary `s`. -/
theorem mem_topDisc_iff {ψ : ℝ} {s : ℂ} (hd : InPants s) :
    B.middlePoint ψ s ∈ B.topDisc hg ↔
      s.re = 0 ∧ midValue ≤ B.height ε (B.middlePoint ψ s) := by
  constructor
  · rintro ⟨⟨x, a⟩, ⟨hx, ha⟩, he⟩
    have hd' := inPants_of_le_topWidth hε hε' hg ha
    obtain ⟨rfl, k, hk⟩ := (B.middlePoint_eq_iff hd' hd).1 he
    refine ⟨by simp, ?_⟩
    rw [← he, (B.height_top_iff hε hε' hg hd').2]
    rw [topWidth, ← sqrt_sq_eq_abs, sqrt_le_sqrt_iff] at ha
    · linarith
    · rw [sub_nonneg, one_le_exp_iff]
      exact (radius_zero_sign hg x).1 (cos_nonneg_of_mem hx)
  · rintro ⟨hr, hh⟩
    obtain ⟨a, rfl⟩ : ∃ a : ℝ, (a : ℂ) * Complex.I = s :=
      ⟨s.im, Complex.ext (by simp [hr]) (by simp)⟩
    rw [(B.height_top_iff hε hε' hg hd).2] at hh
    have hcos : 0 ≤ cos (2 * π * ψ) := not_lt.1 fun hneg => by
      nlinarith [exp_lt_one_iff.2 ((radius_zero_sign hg ψ).2.2.2 hneg)]
    have hper : cos (2 * π * (ψ + 1 / 2)) ≤ 0 := by
      rw [mul_add, show 2 * π * (1 / 2) = π by ring, cos_add_pi]
      linarith
    obtain ⟨k, hk⟩ : ∃ k : ℤ, ψ - k ∈ Icc (0 - 1 / 4 : ℝ) (0 + 1 / 4) := by
      have hfr := abs_le.1 ((Blowup.cos_nonpos_iff _).1 hper)
      refine ⟨⌊ψ + 1 / 2⌋, ?_, ?_⟩ <;> rw [Int.fract] at hfr <;> linarith
    refine ⟨(ψ - k, a), ⟨hk, ?_⟩, ?_⟩
    · show |a| ≤ topWidth hg (ψ - k)
      rw [topWidth, show Circle.exp (2 * π * (ψ - k)) = Circle.exp (2 * π * ψ) from
        Circle.exp_eq_exp.2 ⟨-k, by push_cast; ring⟩, ← sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (by linarith)
    · show B.middlePoint (ψ - k) ((a : ℂ) * Complex.I) = _
      rw [← B.middlePoint_add_int (ψ - k) hd k, sub_add_cancel]

theorem continuousOn_middlePoint {R : Set (ℝ × ℝ)} {σ : ℝ → ℂ} (hσ : Continuous σ)
    (hd : ∀ q ∈ R, InPants (σ q.2)) :
    ContinuousOn (fun q : ℝ × ℝ => B.middlePoint q.1 (σ q.2)) R := fun q hq =>
  (ContinuousAt.comp (g := B.pants) (B.continuousAt_pants (x := (2 * π * q.1, _)) (hd q hq))
    (f := fun q : ℝ × ℝ => (2 * π * q.1, Sweep.saddlePoint (σ q.2)))
    (by unfold Sweep.saddlePoint; fun_prop)).continuousWithinAt

theorem injOn_middlePoint {R : Set (ℝ × ℝ)} {σ : ℝ → ℂ} (hσ : Injective σ) {m : ℝ}
    (hd : ∀ q ∈ R, InPants (σ q.2)) (hm : ∀ q ∈ R, |q.1 - m| ≤ 1 / 4) :
    InjOn (fun q : ℝ × ℝ => B.middlePoint q.1 (σ q.2)) R := by
  rintro q hq r hr he
  obtain ⟨hs, k, hk⟩ := (B.middlePoint_eq_iff (hd q hq) (hd r hr)).1 he
  have h1 := abs_le.1 (hm q hq)
  have h2 := abs_le.1 (hm r hr)
  have hk0 : k = 0 := by
    have hlt : (k : ℝ) < 1 ∧ -1 < (k : ℝ) := ⟨by linarith, by linarith⟩
    have : k < 1 ∧ -1 < k := ⟨by exact_mod_cast hlt.1, by exact_mod_cast hlt.2⟩
    omega
  subst hk0
  exact Prod.ext (by simpa [sub_eq_zero] using hk) (hσ hs)

variable [T2Space M]

include hε hε' in
/-- The bottom disc is properly embedded at the middle level. -/
theorem isProperDiscRel_bottomDisc :
    IsProperDiscRel (B.height ε ⁻¹' {midValue}) (B.bottomDisc hg) := by
  have hend : ∀ ψ : ℝ, cos (2 * π * ψ) = 0 → bottomWidth hg ψ = 0 := fun ψ h => by
    obtain ⟨h1, h2, -⟩ := radius_zero_sign hg ψ
    rw [bottomWidth, le_antisymm (h2 h.le) (h1 h.ge)]
    simp
  refine isProperDiscRel_lens (by norm_num) (continuous_bottomWidth hg) (hend _ ?_) (hend _ ?_)
    (fun x hx => ?_) (B.continuousOn_middlePoint Complex.continuous_ofReal fun q hq =>
      inPants_real (hq.2.trans_lt (bottomWidth_lt_one hg _)))
    (B.injOn_middlePoint (m := 1 / 2) Complex.ofReal_injective (fun q hq =>
      inPants_real (hq.2.trans_lt (bottomWidth_lt_one hg _)))
      fun q hq => abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩)
    fun q hq1 hq2 => ?_
  · rw [show 2 * π * (1 / 2 - 1 / 4) = π / 2 by ring, cos_pi_div_two]
  · rw [show 2 * π * (1 / 2 + 1 / 4) = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
  · rw [bottomWidth, sqrt_pos, sub_pos, exp_lt_one_iff]
    exact (radius_zero_sign hg x).2.2.2 (cos_neg_of_pi_div_two_lt_of_lt
      (by nlinarith [pi_pos, hx.1]) (by nlinarith [pi_pos, hx.2]))
  · have ha : |q.2| < 1 := hq2.trans_lt (bottomWidth_lt_one hg _)
    obtain ⟨hA, hB⟩ := B.height_bottom_iff hε hε' hg (ψ := q.1) ha
    have hle : 0 ≤ 1 - exp (hg.radius (Circle.exp (2 * π * q.1)) 0) := sub_nonneg.2
      (exp_le_one_iff.2 ((radius_zero_sign hg q.1).2.1 (cos_nonpos_of_mem hq1)))
    rw [bottomWidth, ← sqrt_sq_eq_abs] at hq2 ⊢
    rw [sqrt_le_sqrt_iff hle] at hq2
    rw [sqrt_inj (sq_nonneg _) hle, mem_preimage, mem_singleton_iff]
    exact ⟨fun he => le_antisymm hq2 (by linarith [hB.1 he.ge]),
      fun he => le_antisymm (hA.2 (by linarith)) (hB.2 (by linarith))⟩

include hε hε' in
/-- The top disc is properly embedded at the middle level. -/
theorem isProperDiscRel_topDisc :
    IsProperDiscRel (B.height ε ⁻¹' {midValue}) (B.topDisc hg) := by
  have hend : ∀ ψ : ℝ, cos (2 * π * ψ) = 0 → topWidth hg ψ = 0 := fun ψ h => by
    obtain ⟨h1, h2, -⟩ := radius_zero_sign hg ψ
    rw [topWidth, le_antisymm (h2 h.le) (h1 h.ge)]
    simp
  have hσ : Injective fun a : ℝ => (a : ℂ) * Complex.I := fun x y h => by
    simpa [Complex.I_ne_zero] using h
  refine isProperDiscRel_lens (by norm_num) (continuous_topWidth hg) (hend _ ?_) (hend _ ?_)
    (fun x hx => ?_) (B.continuousOn_middlePoint (σ := fun a : ℝ => (a : ℂ) * Complex.I)
      (by fun_prop) fun q hq => inPants_of_le_topWidth hε hε' hg hq.2)
    (B.injOn_middlePoint (m := 0) (σ := fun a : ℝ => (a : ℂ) * Complex.I) hσ
      (fun q hq => inPants_of_le_topWidth hε hε' hg hq.2)
      fun q hq => abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩)
    fun q hq1 hq2 => ?_
  · rw [show 2 * π * (0 - 1 / 4) = -(π / 2) by ring, cos_neg, cos_pi_div_two]
  · rw [show 2 * π * (0 + 1 / 4) = π / 2 by ring, cos_pi_div_two]
  · rw [topWidth, sqrt_pos, sub_pos, one_lt_exp_iff]
    exact (radius_zero_sign hg x).2.2.1 (cos_pos_of_mem_Ioo
      ⟨by nlinarith [pi_pos, hx.1], by nlinarith [pi_pos, hx.2]⟩)
  · obtain ⟨hA, hB⟩ := B.height_top_iff hε hε' hg (ψ := q.1)
      (inPants_of_le_topWidth hε hε' hg hq2)
    have hle : 0 ≤ exp (hg.radius (Circle.exp (2 * π * q.1)) 0) - 1 := sub_nonneg.2
      (one_le_exp_iff.2 ((radius_zero_sign hg q.1).1 (cos_nonneg_of_mem hq1)))
    rw [topWidth, ← sqrt_sq_eq_abs] at hq2 ⊢
    rw [sqrt_le_sqrt_iff hle] at hq2
    rw [sqrt_inj (sq_nonneg _) hle, mem_preimage, mem_singleton_iff]
    exact ⟨fun he => le_antisymm hq2 (by linarith [hA.1 he.le]),
      fun he => le_antisymm (hA.2 (by linarith)) (hB.2 (by linarith))⟩

end SeifertBlocks

end Manifold3
