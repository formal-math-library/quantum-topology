/-
Two fans of crosscuts with the same ends differ by an isotopy inside the Jordan curve.
-/
import Canon.Lemmas.Jordan.DiscChords
import Canon.Lemmas.Jordan.PushAcross

/-!
# Fans of crosscuts

A fan is a finite family of crosscuts of a Jordan curve from one point to different other points,
meeting only there.  In the disc it is straightened onto the chords, and a map which moves the
points only along the chords makes the parameters affine.  So two fans with the same ends are
carried onto each other, parameters included, by the end of an isotopy which moves only points
inside the curve.

## Main definitions

* `ShortProofs.TuraevViroExtended.IsFan`: a fan of crosscuts.

## Main results

* `ShortProofs.TuraevViroExtended.exists_isotopy_fan`: two fans with the same ends are isotopic.
-/

open Set Function Metric Topology Filter Jordan ComplexConjugate
open scoped unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {n : ℕ} {J : Set ℂ} {O : ℂ} {x : Fin n → ℂ} {α β : Fin n → ℝ → ℂ}

/-- The arcs `α i` run from `O` to `x i`, otherwise inside `J`, and meet only at `O`. -/
structure IsFan (J : Set ℂ) (O : ℂ) (x : Fin n → ℂ) (α : Fin n → ℝ → ℂ) : Prop where
  /-- The parametrisations are continuous. -/
  continuousOn : ∀ i, ContinuousOn (α i) (Icc 0 1)
  /-- Each arc is simple. -/
  injOn : ∀ i, InjOn (α i) (Icc 0 1)
  /-- All arcs start at `O`. -/
  left : ∀ i, α i 0 = O
  /-- The other end. -/
  right : ∀ i, α i 1 = x i
  /-- The inner points lie inside the curve. -/
  inner : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, α i t ∈ inside J
  /-- An inner point lies on one arc only. -/
  apart : ∀ i j, i ≠ j → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α i s ≠ α j t

/-- A homeomorphism of the plane carries fans to fans. -/
theorem IsFan.image (h : IsFan J O x α) (e : ℂ ≃ₜ ℂ) :
    IsFan (e '' J) (e O) (fun i => e (x i)) fun i t => e (α i t) where
  continuousOn i := e.continuous.comp_continuousOn (h.continuousOn i)
  injOn i := fun _ hs _ ht he => h.injOn i hs ht (e.injective he)
  left i := congrArg e (h.left i)
  right i := congrArg e (h.right i)
  inner i t ht := by
    rw [inside_image]
    exact mem_image_of_mem e (h.inner i t ht)
  apart i j hij s hs t ht he := h.apart i j hij s hs t ht (e.injective he)

/-- The fraction of the chord from `O` through `z` at which `z` lies. -/
private def chordFraction (O z : ℂ) : ℝ :=
  ‖z - O‖ ^ 2 / (2 * (1 - (conj O * z).re))

/-- The other end of the chord from `O` through `z`. -/
private def chordEnd (O z : ℂ) : ℂ :=
  O + (chordFraction O z)⁻¹ • (z - O)

variable (hO : ‖O‖ = 1)
include hO

private theorem sq_norm_sub (z : ℂ) : ‖z - O‖ ^ 2 = ‖z‖ ^ 2 + 1 - 2 * (conj O * z).re := by
  have h1 : ‖O‖ ^ 2 = 1 := by rw [hO, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply] at h1
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp [Complex.mul_re]
  linarith

private theorem fraction_spec {z : ℂ} (hz : ‖z‖ ≤ 1) (hzO : z ≠ O) :
    0 < 1 - (conj O * z).re ∧ 0 < chordFraction O z ∧ chordFraction O z ≤ 1 ∧
      (chordFraction O z = 1 → ‖z‖ = 1) ∧ ‖chordEnd O z‖ = 1 ∧ chordEnd O z ≠ O ∧
      O + chordFraction O z • (chordEnd O z - O) = z := by
  have h2 := sq_norm_sub hO z
  have hp : 0 < ‖z - O‖ := norm_pos_iff.2 (sub_ne_zero.2 hzO)
  have hd : 0 < 1 - (conj O * z).re := by nlinarith [norm_nonneg z]
  have hs : 0 < chordFraction O z := div_pos (pow_pos hp 2) (by linarith)
  have he : chordEnd O z - O = (chordFraction O z)⁻¹ • (z - O) := add_sub_cancel_left _ _
  have hne : chordEnd O z ≠ O := fun h => by
    rw [h, sub_self, eq_comm, smul_eq_zero, inv_eq_zero, sub_eq_zero] at he
    exact he.elim hs.ne' hzO
  refine ⟨hd, hs, ?_, fun h => ?_, ?_, hne, ?_⟩
  · rw [chordFraction, div_le_one (by linarith)]
    nlinarith [norm_nonneg z]
  · rw [chordFraction, div_eq_one_iff_eq (by linarith)] at h
    nlinarith [norm_nonneg z]
  · set w := chordEnd O z with hw
    have hre : (conj O * w).re = 1 - (1 - (conj O * z).re) / chordFraction O z := by
      have h1 : ‖O‖ ^ 2 = 1 := by rw [hO, one_pow]
      rw [Complex.sq_norm, Complex.normSq_apply] at h1
      rw [hw, chordEnd]
      simp [Complex.mul_re, Complex.real_smul]
      field_simp
      linear_combination (chordFraction O z - 1) * h1
    have hn : ‖w - O‖ ^ 2 = ‖z - O‖ ^ 2 / chordFraction O z ^ 2 := by
      rw [he, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg hs.le, inv_pow, inv_mul_eq_div]
    have h3 := sq_norm_sub hO w
    rw [hre, hn] at h3
    have h4 : ‖z - O‖ ^ 2 = chordFraction O z * (2 * (1 - (conj O * z).re)) := by
      rw [chordFraction, div_mul_cancel₀ _ (by linarith)]
    rw [h4] at h3
    field_simp at h3
    have h5 : chordFraction O z * (‖w‖ ^ 2 - 1) = 0 := by linear_combination -h3
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).1
      (sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left hs.ne'))
  · rw [he, smul_inv_smul₀ hs.ne', add_sub_cancel]

private theorem fraction_smul {e : ℂ} (he : ‖e‖ = 1) (heO : e ≠ O) {s : ℝ} (hs : 0 < s) :
    chordFraction O (O + s • (e - O)) = s ∧ chordEnd O (O + s • (e - O)) = e := by
  have h2 := sq_norm_sub hO e
  have hp : 0 < ‖e - O‖ := norm_pos_iff.2 (sub_ne_zero.2 heO)
  have hd : 0 < 1 - (conj O * e).re := by nlinarith
  have hre : (conj O * (O + s • (e - O))).re = 1 - s * (1 - (conj O * e).re) := by
    have h1 : ‖O‖ ^ 2 = 1 := by rw [hO, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    simp [Complex.mul_re, Complex.real_smul]
    linear_combination (1 - s) * h1
  have hfr : chordFraction O (O + s • (e - O)) = s := by
    rw [chordFraction, add_sub_cancel_left, norm_smul, mul_pow, Real.norm_of_nonneg hs.le, hre,
      h2, he, div_eq_iff (by nlinarith)]
    ring
  refine ⟨hfr, ?_⟩
  rw [chordEnd, hfr, add_sub_cancel_left, inv_smul_smul₀ hs.ne', add_sub_cancel]

/-- Increasing changes of the parameters of chords from one point of the circle are made at once
by a homeomorphism of the plane which moves only points of the open disc. -/
private theorem exists_homeomorph_along_chords (hx : ∀ i, ‖x i‖ = 1) (hxO : ∀ i, x i ≠ O)
    (hxi : Injective x) (h : Fin n → ℝ → ℝ) (hc : ∀ i, ContinuousOn (h i) (Icc 0 1))
    (hm : ∀ i, StrictMonoOn (h i) (Icc 0 1)) (h0 : ∀ i, h i 0 = 0) (h1 : ∀ i, h i 1 = 1) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, z ∉ ball (0 : ℂ) 1 → g z = z) ∧
      ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, g (O + s • (x i - O)) = O + h i s • (x i - O) := by
  classical
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  let H : Fin n → ℝ → ℝ := fun i => IccExtend h01 ((Icc 0 1).domRestrict (h i))
  have hH : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, H i s = h i s := fun i s hs =>
    IccExtend_of_mem h01 _ hs
  have hHc : ∀ i, Continuous (H i) := fun i =>
    continuous_IccExtend_iff.2 (hc i).domRestrict
  obtain ⟨δ, hδ, hδO, hδx⟩ : ∃ δ : ℝ, 0 < δ ∧ (∀ i, 2 * δ ≤ ‖O - x i‖) ∧
      ∀ i j, i ≠ j → 2 * δ ≤ ‖x i - x j‖ := by
    have hfin : ({O} ∪ range x : Set ℂ).Finite := (finite_singleton O).union (finite_range x)
    obtain ⟨δ, hδ, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ ({O} ∪ range x : Set ℂ),
        ∀ q ∈ ({O} ∪ range x : Set ℂ), p ≠ q → 2 * δ ≤ ‖p - q‖ := by
      by_cases hne : ({pq ∈ hfin.toFinset ×ˢ hfin.toFinset | pq.1 ≠ pq.2}).Nonempty
      · obtain ⟨m, hm', hmin⟩ := Finset.exists_min_image _ (fun pq : ℂ × ℂ => ‖pq.1 - pq.2‖) hne
        simp only [Finset.mem_filter] at hm'
        refine ⟨‖m.1 - m.2‖ / 2, half_pos (norm_pos_iff.2 (sub_ne_zero.2 hm'.2)),
          fun p hp q hq hpq => le_of_eq_of_le (by ring) (hmin (p, q) ?_)⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finite.mem_toFinset]
        exact ⟨⟨hp, hq⟩, hpq⟩
      · refine ⟨1, one_pos, fun p hp q hq hpq => absurd ⟨(p, q), ?_⟩ hne⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finite.mem_toFinset]
        exact ⟨⟨hp, hq⟩, hpq⟩
    exact ⟨δ, hδ, fun i => hδle _ (Or.inl rfl) _ (Or.inr ⟨i, rfl⟩) (hxO i).symm,
      fun i j hij => hδle _ (Or.inr ⟨i, rfl⟩) _ (Or.inr ⟨j, rfl⟩) (hxi.ne hij)⟩
  let w : Fin n → ℂ → ℝ := fun i e => max 0 (1 - ‖e - x i‖ / δ)
  have hw1 : ∀ i, w i (x i) = 1 := fun i => by simp [w]
  have hw0 : ∀ i e, δ ≤ ‖e - x i‖ → w i e = 0 := fun i e he =>
    max_eq_left (by rw [sub_nonpos, le_div_iff₀ hδ]; linarith)
  have hwI : ∀ i e, w i e ∈ Icc (0 : ℝ) 1 := fun i e =>
    ⟨le_max_left _ _, max_le h01 (sub_le_self _ (div_nonneg (norm_nonneg _) hδ.le))⟩
  let k : ℝ → ℂ → ℝ := fun s e => s + ∑ i, w i e * (H i s - s)
  have hone : ∀ i j e, i ≠ j → ‖e - x i‖ < δ → w j e = 0 := fun i j e hij hi => hw0 j e (by
    have := norm_sub_le_norm_sub_add_norm_sub (x i) e (x j)
    rw [norm_sub_rev (x i) e] at this
    linarith [hδx i j hij])
  -- on each chord the new parameter is increasing
  have hk : ∀ e, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a < b → k a e < k b e := by
    intro e a ha b hb hab
    by_cases hex : ∃ i, ‖e - x i‖ < δ
    · obtain ⟨i, hi⟩ := hex
      have hk' : ∀ s, k s e = (1 - w i e) * s + w i e * H i s := fun s => by
        simp only [k]
        rw [Finset.sum_eq_single i (fun j _ hji => by rw [hone i j e (Ne.symm hji) hi, zero_mul])
          (by simp)]
        ring
      rw [hk', hk', hH i a ha, hH i b hb]
      have hlt := hm i ha hb hab
      obtain ⟨hw₀, hw₁⟩ := hwI i e
      rcases hw₀.eq_or_lt with e0 | e0
      · rw [← e0]; linarith
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hab.le (by linarith))
          (mul_lt_mul_of_pos_left hlt e0)
    · push Not at hex
      simp only [k]
      simp [fun i => hw0 i e (hex i), hab]
  have hkends : ∀ e, k 0 e = 0 ∧ k 1 e = 1 := fun e => by
    constructor <;> simp only [k]
    · simp [fun i => (hH i 0 ⟨le_rfl, h01⟩).trans (h0 i)]
    · simp [fun i => (hH i 1 ⟨h01, le_rfl⟩).trans (h1 i)]
  let f : ℂ → ℂ := fun z =>
    if z = O then O else O + k (chordFraction O z) (chordEnd O z) • (chordEnd O z - O)
  let g : ℂ → ℂ := (closedBall (0 : ℂ) 1).piecewise f id
  have hfS : ∀ z ∈ sphere (0 : ℂ) 1, f z = z := fun z hz => by
    have hz1 := mem_sphere_zero_iff_norm.1 hz
    by_cases hzO : z = O
    · simp [f, hzO]
    obtain ⟨hd, -, -, -, -, -, hrec⟩ := fraction_spec hO hz1.le hzO
    have hs1 : chordFraction O z = 1 := by
      rw [chordFraction, sq_norm_sub hO, hz1, div_eq_one_iff_eq (by linarith)]; ring
    simp only [f, if_neg hzO, hs1, (hkends _).2]
    rwa [hs1] at hrec
  have hfB : ContinuousOn f (closedBall 0 1) := by
    intro z hz
    by_cases hzO : z = O
    · rw [hzO]
      have hfO : f O = O := if_pos rfl
      rw [ContinuousWithinAt, hfO, tendsto_iff_norm_sub_tendsto_zero]
      let B : ℂ → ℝ := fun y => ‖y - O‖ + 2 * ∑ i, |H i (min 1 (‖y - O‖ / δ))|
      have hB : Tendsto B (𝓝[closedBall 0 1] O) (𝓝 0) := by
        have hc' : Continuous B := by
          have := fun i => hHc i
          fun_prop
        have hBO : B O = 0 := by simp [B, fun i => (hH i 0 ⟨le_rfl, h01⟩).trans (h0 i)]
        simpa [hBO] using (hc'.tendsto O).mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hB
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy1 := mem_closedBall_zero_iff.1 hy
      by_cases hyO : y = O
      · simp [f, B, hyO]
        positivity
      obtain ⟨-, hs, hs1, -, he, heO, hrec⟩ := fraction_spec hO hy1 hyO
      simp only [f, if_neg hyO, add_sub_cancel_left]
      set s := chordFraction O y
      set e := chordEnd O y
      have hys : ‖y - O‖ = s * ‖e - O‖ := by
        rw [← hrec, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
      have hsum : 0 ≤ ∑ i, |H i (min 1 (‖y - O‖ / δ))| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      rw [norm_smul]
      by_cases hex : ∃ i, ‖e - x i‖ < δ
      · obtain ⟨i, hi⟩ := hex
        have he2 : δ ≤ ‖e - O‖ := by
          have := norm_sub_le_norm_sub_add_norm_sub O e (x i)
          rw [norm_sub_rev O e] at this
          linarith [hδO i]
        have hsle : s ≤ min 1 (‖y - O‖ / δ) :=
          le_min hs1 (by rw [le_div_iff₀ hδ, hys]; exact mul_le_mul_of_nonneg_left he2 hs.le)
        have hk' : k s e = (1 - w i e) * s + w i e * H i s := by
          simp only [k]
          rw [Finset.sum_eq_single i (fun j _ hji => by rw [hone i j e (Ne.symm hji) hi, zero_mul])
            (by simp)]
          ring
        have hH0 : 0 ≤ H i s ∧ H i s ≤ |H i (min 1 (‖y - O‖ / δ))| := by
          have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.le, hs1⟩
          refine ⟨?_, ?_⟩
          · rw [hH i s hs', ← h0 i]
            exact (hm i).monotoneOn ⟨le_rfl, h01⟩ hs' hs.le
          · have hm' : min 1 (‖y - O‖ / δ) ∈ Icc (0 : ℝ) 1 :=
              ⟨le_min h01 (by positivity), min_le_left _ _⟩
            rw [hH i s hs', hH i _ hm']
            exact ((hm i).monotoneOn hs' hm' hsle).trans (le_abs_self _)
        obtain ⟨hw₀, hw₁⟩ := hwI i e
        have hkle : |k s e| ≤ s + |H i (min 1 (‖y - O‖ / δ))| := by
          rw [hk', abs_le]
          constructor <;> nlinarith [hH0.1, hH0.2]
        have he3 : ‖e - O‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [he, hO]; norm_num)
        have hsingle := Finset.single_le_sum (f := fun j => |H j (min 1 (‖y - O‖ / δ))|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ i)
        rw [Real.norm_eq_abs]
        calc |k s e| * ‖e - O‖ ≤ (s + |H i (min 1 (‖y - O‖ / δ))|) * ‖e - O‖ :=
              mul_le_mul_of_nonneg_right hkle (norm_nonneg _)
          _ ≤ ‖y - O‖ + 2 * ∑ j, |H j (min 1 (‖y - O‖ / δ))| := by
              rw [add_mul, ← hys]
              nlinarith [norm_nonneg (e - O), abs_nonneg (H i (min 1 (‖y - O‖ / δ)))]
      · push Not at hex
        have hk' : k s e = s := by simp [k, fun i => hw0 i e (hex i)]
        rw [hk', Real.norm_of_nonneg hs.le, ← hys]
        simp only [B]
        linarith
    · obtain ⟨hd, hs, -⟩ := fraction_spec hO (mem_closedBall_zero_iff.1 hz) hzO
      have hfc : ContinuousAt (chordFraction O) z := by
        unfold chordFraction
        exact (by fun_prop : ContinuousAt (fun y : ℂ => ‖y - O‖ ^ 2) z).div (by fun_prop)
          (by linarith)
      have hec : ContinuousAt (chordEnd O) z := by
        unfold chordEnd
        exact continuousAt_const.add ((hfc.inv₀ hs.ne').smul (by fun_prop))
      have hwc : ∀ i, Continuous (w i) := fun i => by
        simp only [w]
        fun_prop
      have hkc : ContinuousAt (fun y => k (chordFraction O y) (chordEnd O y)) z :=
        hfc.add (tendsto_finsetSum _ fun i _ =>
          ((hwc i).continuousAt.comp hec).mul (((hHc i).continuousAt.comp hfc).sub hfc))
      refine (ContinuousAt.congr ((continuousAt_const (y := O)).add
        (hkc.smul (hec.sub (continuousAt_const (y := O))))) ?_).continuousWithinAt
      filter_upwards [isOpen_compl_singleton.mem_nhds hzO] with y hy
      exact (if_neg hy).symm
  have hgc : Continuous g := by
    refine continuous_piecewise (fun z hz => ?_) ?_ continuousOn_id
    · rw [frontier_closedBall (0 : ℂ) one_ne_zero] at hz
      exact hfS z hz
    · rwa [isClosed_closedBall.closure_eq]
  have hgout : ∀ z, z ∉ ball (0 : ℂ) 1 → g z = z := fun z hz => by
    by_cases hB : z ∈ closedBall (0 : ℂ) 1
    · exact (piecewise_eq_of_mem _ _ _ hB).trans (hfS z (mem_sphere.2 (le_antisymm
        (mem_closedBall.1 hB) (not_lt.1 fun h => hz (mem_ball.2 h)))))
    · exact piecewise_eq_of_notMem _ _ _ hB
  have hgin : ∀ z ∈ ball (0 : ℂ) 1, ∃ e s, ‖e‖ = 1 ∧ e ≠ O ∧ s ∈ Ioo (0 : ℝ) 1 ∧
      z = O + s • (e - O) ∧ g z = O + k s e • (e - O) := fun z hz => by
    have hz1 := mem_ball_zero_iff.1 hz
    have hzO : z ≠ O := fun h => hz1.ne (h ▸ hO)
    obtain ⟨-, hs, hs1, hs2, he, heO, hrec⟩ := fraction_spec hO hz1.le hzO
    exact ⟨_, _, he, heO, ⟨hs, hs1.lt_of_ne fun h => hz1.ne (hs2 h)⟩, hrec.symm,
      (piecewise_eq_of_mem _ _ _ (ball_subset_closedBall hz)).trans (if_neg hzO)⟩
  have hchord : ∀ {e : ℂ}, ‖e‖ = 1 → e ≠ O → ∀ s ∈ Ioo (0 : ℝ) 1,
      O + s • (e - O) ∈ ball (0 : ℂ) 1 ∧ g (O + s • (e - O)) = O + k s e • (e - O) := by
    intro e he heO s hs
    have hb : O + s • (e - O) ∈ ball (0 : ℂ) 1 := openSegment_subset_unit_ball hO he (Ne.symm heO)
      ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, by module⟩
    obtain ⟨e', s', he', heO', hs', hz, hgz⟩ := hgin _ hb
    have h1 := fraction_smul hO he heO hs.1
    have h2 := fraction_smul hO he' heO' hs'.1
    rw [← hz, h1.1, h1.2] at h2
    exact ⟨hb, by rw [hgz, h2.1, h2.2]⟩
  have hkI : ∀ e, ∀ s ∈ Ioo (0 : ℝ) 1, k s e ∈ Ioo (0 : ℝ) 1 := fun e s hs =>
    ⟨(hkends e).1 ▸ hk e 0 ⟨le_rfl, h01⟩ s (Ioo_subset_Icc_self hs) hs.1,
      (hkends e).2 ▸ hk e s (Ioo_subset_Icc_self hs) 1 ⟨h01, le_rfl⟩ hs.2⟩
  have hmaps : ∀ z, g z ∈ ball (0 : ℂ) 1 ↔ z ∈ ball (0 : ℂ) 1 := fun z => by
    refine ⟨fun h => by_contra fun hz => hz (hgout z hz ▸ h), fun hz => ?_⟩
    obtain ⟨e, s, he, heO, hs, -, hgz⟩ := hgin z hz
    rw [hgz]
    exact (hchord he heO _ (hkI e s hs)).1
  have hgb : Bijective g := by
    refine ⟨fun z z' hzz => ?_, fun z => ?_⟩
    · by_cases hz : z ∈ ball (0 : ℂ) 1
      · have hz' : z' ∈ ball (0 : ℂ) 1 := (hmaps z').1 (hzz ▸ (hmaps z).2 hz)
        obtain ⟨e, s, he, heO, hs, rfl, hgz⟩ := hgin z hz
        obtain ⟨e', s', he', heO', hs', rfl, hgz'⟩ := hgin z' hz'
        rw [hgz, hgz'] at hzz
        have h1 := fraction_smul hO he heO (hkI e s hs).1
        have h2 := fraction_smul hO he' heO' (hkI e' s' hs').1
        rw [← hzz, h1.1, h1.2] at h2
        obtain ⟨hks, rfl⟩ := h2
        rcases lt_trichotomy s s' with hlt | rfl | hlt
        · exact absurd hks (hk e s (Ioo_subset_Icc_self hs) s' (Ioo_subset_Icc_self hs') hlt).ne
        · rfl
        · exact absurd hks (hk e s' (Ioo_subset_Icc_self hs') s (Ioo_subset_Icc_self hs) hlt).ne'
      · have hz' : z' ∉ ball (0 : ℂ) 1 := fun h => hz ((hmaps z).1 (hzz ▸ (hmaps z').2 h))
        rwa [hgout z hz, hgout z' hz'] at hzz
    · by_cases hz : z ∈ ball (0 : ℂ) 1
      · obtain ⟨e, t, he, heO, ht, rfl, -⟩ := hgin z hz
        have hkc : ContinuousOn (fun s => k s e) (Icc 0 1) :=
          (continuous_id.add (continuous_finsetSum _ fun i _ =>
            continuous_const.mul ((hHc i).sub continuous_id))).continuousOn
        obtain ⟨s, hs, hst⟩ := intermediate_value_Ioo h01 hkc (show t ∈ Ioo (k 0 e) (k 1 e) by
          rwa [(hkends e).1, (hkends e).2])
        exact ⟨_, (hchord he heO s hs).2.trans (congrArg (fun r : ℝ => O + r • (e - O)) hst)⟩
      · exact ⟨z, hgout z hz⟩
  obtain ⟨G, hG⟩ := exists_homeomorph_of_bijective hgc hgb
  refine ⟨G, fun z hz => (hG z).trans (hgout z hz), fun i s hs => ?_⟩
  rw [hG]
  have hout : ∀ z : ℂ, ‖z‖ = 1 → g z = z := fun z hz =>
    hgout z fun h => (mem_ball_zero_iff.1 h).ne hz
  rcases hs.1.eq_or_lt with rfl | hs0
  · simp [h0 i, hout O hO]
  rcases hs.2.eq_or_lt with rfl | hs1
  · simp [h1 i, hout (x i) (hx i)]
  rw [(hchord (hx i) (hxO i) s ⟨hs0, hs1⟩).2]
  congr 2
  simp only [k]
  rw [Finset.sum_eq_single i
    (fun j _ hji => by rw [hone i j (x i) (Ne.symm hji) (by simpa using hδ), zero_mul]) (by simp),
    hw1, hH i s hs]
  ring

/-- A fan of the disc is carried to by the chords, affinely parametrised. -/
private theorem IsFan.exists_homeomorph_chords (h : IsFan (sphere (0 : ℂ) 1) O x α)
    (hx : ∀ i, ‖x i‖ = 1) (hxO : ∀ i, x i ≠ O) (hxi : Injective x) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, z ∉ ball (0 : ℂ) 1 → g z = z) ∧
      ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, g (O + s • (x i - O)) = α i s := by
  have hint : interior (closedBall (0 : ℂ) 1) = ball 0 1 := interior_closedBall _ one_ne_zero
  have hin : inside (sphere (0 : ℂ) 1) = ball 0 1 := inside_sphere one_pos
  have hnot : ∀ z : ℂ, ‖z‖ = 1 → z ∉ ball (0 : ℂ) 1 := fun z hz hb =>
    (mem_ball_zero_iff.1 hb).ne hz
  have hinner : ∀ i, ∀ z ∈ α i '' Icc 0 1, z ∈ ball (0 : ℂ) 1 →
      ∃ t ∈ Ioo (0 : ℝ) 1, α i t = z := fun i z ⟨t, ht, htz⟩ hz => by
    refine ⟨t, ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩, htz⟩
    · rintro rfl
      exact hnot O hO (by rwa [← htz, h.left] at hz)
    · rintro rfl
      exact hnot _ (hx i) (by rwa [← htz, h.right] at hz)
  obtain ⟨g, hg, hgL⟩ := exists_homeomorph_straighten_chords (Finset.univ : Finset (Fin n))
    (fun _ => O) x (A := closedBall (0 : ℂ) 1) (fun i => α i '' Icc 0 1)
    (convex_closedBall 0 1) (isCompact_closedBall 0 1)
    (fun i _ => ⟨⟨α i, h.continuousOn i, h.injOn i, rfl, h.left i, h.right i⟩,
      mem_closedBall_zero_iff.2 hO.le, mem_closedBall_zero_iff.2 (hx i).le,
      hint ▸ hnot O hO, hint ▸ hnot _ (hx i), fun z hz => by
        obtain ⟨t, ht, rfl⟩ := hz
        rcases ht.1.eq_or_lt with rfl | ht0
        · exact Or.inr (Or.inl (h.left i))
        rcases ht.2.eq_or_lt with rfl | ht1
        · exact Or.inr (Or.inr (h.right i))
        exact Or.inl (hint.symm ▸ hin ▸ h.inner i t ⟨ht0, ht1⟩),
      hint.symm ▸ openSegment_subset_unit_ball hO (hx i) (hxO i).symm⟩)
    (fun i _ j _ hij z hz hzi hzj => by
      obtain ⟨s, hs, hsz⟩ := hinner i z hzi (hint ▸ hz)
      obtain ⟨t, ht, htz⟩ := hzj
      exact h.apart i j hij s hs t ht (hsz.trans htz.symm))
    fun i _ j _ hij he => by
      have : x i ∈ ({O, x j} : Set ℂ) := he ▸ Or.inr rfl
      exact this.elim (hxO i) fun h' => hij (hxi h')
  simp only [hint] at hg
  -- the parameter of the straightened arcs
  let coord : Fin n → ℂ → ℝ := fun i z => ((z - O) * conj (x i - O)).re / ‖x i - O‖ ^ 2
  have hcoord : ∀ i (s : ℝ), coord i (O + s • (x i - O)) = s := fun i s => by
    have hne : ‖x i - O‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (hxO i)))
    simp only [coord, add_sub_cancel_left, smul_mul_assoc, Complex.smul_re, Complex.mul_conj,
      Complex.ofReal_re, smul_eq_mul, ← Complex.sq_norm]
    exact mul_div_cancel_right₀ s hne
  have hseg : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1,
      g.symm (α i t) = O + s • (x i - O) := fun i t ht => by
    have hmem : α i t ∈ g '' segment ℝ O (x i) := by
      rw [hgL i (Finset.mem_univ i)]
      exact mem_image_of_mem _ ht
    obtain ⟨z, hz, hze⟩ := hmem
    rw [segment_eq_image'] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    exact ⟨s, hs, by rw [← hze, g.symm_apply_apply]⟩
  let f : Fin n → ℝ → ℝ := fun i t => coord i (g.symm (α i t))
  have hfe : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, g (O + f i t • (x i - O)) = α i t := fun i t ht => by
    obtain ⟨s, -, he⟩ := hseg i t ht
    simp only [f, he, hcoord]
    rw [← he, g.apply_symm_apply]
  have hfc : ∀ i, ContinuousOn (f i) (Icc 0 1) := fun i =>
    (by fun_prop : Continuous (coord i)).comp_continuousOn
      (g.symm.continuous.comp_continuousOn (h.continuousOn i))
  have hf0 : ∀ i, f i 0 = 0 := fun i => by
    have h' := hcoord i 0
    rw [zero_smul, add_zero] at h'
    simp only [f, h.left]
    rwa [g.symm_apply_eq.2 (hg O (hnot O hO)).symm]
  have hf1 : ∀ i, f i 1 = 1 := fun i => by
    have h' := hcoord i 1
    rw [one_smul, add_sub_cancel] at h'
    simp only [f, h.right]
    rwa [g.symm_apply_eq.2 (hg _ (hnot _ (hx i))).symm]
  have hfm : ∀ i, StrictMonoOn (f i) (Icc 0 1) := fun i =>
    (hfc i).strictMonoOn_of_injOn_Icc zero_le_one (by rw [hf0, hf1]; exact zero_le_one)
      fun s hs t ht e => h.injOn i hs ht (by rw [← hfe i s hs, e, hfe i t ht])
  obtain ⟨R, hR, hRx⟩ := exists_homeomorph_along_chords hO hx hxO hxi f hfc hfm hf0 hf1
  exact ⟨R.trans g, fun z hz => by rw [Homeomorph.trans_apply, hR z hz, hg z hz],
    fun i s hs => by rw [Homeomorph.trans_apply, hRx i s hs, hfe i s hs]⟩

omit hO in
/-- **Two fans with the same ends are isotopic.**  Some isotopy of the plane which moves only
points inside the curve carries one to the other, point by point of the parameters. -/
theorem exists_isotopy_fan (hJ : IsJordanCurve J) (hOJ : O ∈ J) (hxJ : ∀ i, x i ∈ J)
    (hxO : ∀ i, x i ≠ O) (hxi : Injective x) (hα : IsFan J O x α) (hβ : IsFan J O x β) :
    ∃ Ψ : I → ℂ ≃ₜ ℂ, Continuous (fun p : I × ℂ => Ψ p.1 p.2) ∧ Ψ 0 = Homeomorph.refl ℂ ∧
      (∀ t z, z ∉ inside J → Ψ t z = z) ∧
      ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, Ψ 1 (α i s) = β i s := by
  obtain ⟨Θ, hΘ⟩ := hJ.exists_homeomorph_image_eq_sphere
  have hn : ∀ z ∈ J, ‖Θ z‖ = 1 := fun z hz =>
    mem_sphere_zero_iff_norm.1 (hΘ ▸ mem_image_of_mem Θ hz)
  have hball : ∀ z, Θ z ∈ ball (0 : ℂ) 1 ↔ z ∈ inside J := fun z => by
    rw [← inside_sphere one_pos, ← hΘ, inside_image, Θ.injective.mem_set_image]
  obtain ⟨gα, hgα, hα'⟩ := IsFan.exists_homeomorph_chords (hn O hOJ) (hΘ ▸ hα.image Θ)
    (fun i => hn _ (hxJ i)) (fun i => Θ.injective.ne (hxO i)) (Θ.injective.comp hxi)
  obtain ⟨gβ, hgβ, hβ'⟩ := IsFan.exists_homeomorph_chords (hn O hOJ) (hΘ ▸ hβ.image Θ)
    (fun i => hn _ (hxJ i)) (fun i => Θ.injective.ne (hxO i)) (Θ.injective.comp hxi)
  let g : ℂ ≃ₜ ℂ := ((Θ.trans gα.symm).trans gβ).trans Θ.symm
  obtain ⟨Ψ, hc, h0, h1, hfix⟩ := exists_isotopy_of_forall_notMem_inside hJ g fun z hz => by
    have hz' : Θ z ∉ ball (0 : ℂ) 1 := fun h => hz ((hball z).1 h)
    simp only [g, Homeomorph.trans_apply]
    rw [gα.symm_apply_eq.2 (hgα _ hz').symm, hgβ _ hz', Θ.symm_apply_apply]
  refine ⟨Ψ, hc, h0, hfix, fun i s hs => ?_⟩
  simp only [h1, g, Homeomorph.trans_apply]
  rw [gα.symm_apply_eq.2 (hα' i s hs).symm, hβ' i s hs, Θ.symm_apply_apply]

end ShortProofs.TuraevViroExtended
