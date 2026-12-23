/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BallStandard

/-!
# Freeing the column over the standard ball

Let a family of closed bands of `ℝ³` be given.  The shadows of its cores under the vertical
projection form a compact null set of the plane, so some vertical line near the origin misses
the cores.  A slide which fixes a flat box around the standard ball and is, far away, a large
homothety about a point `c` of this line then moves every point of a core which lies outside
the standard ball off the vertical column over the square `|x₀|, |x₁| ≤ 3`.

## Main results

* `Skein.BallStandard.isSlide_diagL`, `Skein.BallStandard.isSlide_homothety`: diagonal maps with
  positive entries and homotheties of positive ratio are slides.
* `Skein.BallStandard.exists_isSlide_zoom`: a slide fixing a flat box which is a homothety of
  ratio `r⁻¹` outside a slab.
* `Skein.BallStandard.exists_centre`: a vertical line near the origin at a positive horizontal
  distance from the cores of a family of bands.
* `Skein.BallStandard.exists_isSlide_column`: a slide which frees the column over the standard
  ball.
-/

open Set Function Metric
open scoped ContDiff Manifold Topology NNReal

noncomputable section

namespace Skein

namespace BallStandard

/-- The diagonal linear map `x ↦ (d₀ x₀, d₁ x₁, d₂ x₂)` of `ℝ³`. -/
def diagL (d : Fin 3 → ℝ) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun k => d k * x k
      map_add' := fun x y => by
        ext k
        simp [mul_add]
      map_smul' := fun c x => by
        ext k
        simp [mul_left_comm] }

theorem diagL_apply (d : Fin 3 → ℝ) (x : E3) (k : Fin 3) : diagL d x k = d k * x k := rfl

/-- A diagonal linear map of `ℝ³` with positive entries is a slide. -/
theorem isSlide_diagL {d : Fin 3 → ℝ} (hd : ∀ k, 0 < d k) : IsSlide (diagL d) := by
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, 0 < 1 + u * (d k - 1) := by
    intro u hu k
    have h1 := mul_nonneg hu.1 (hd k).le
    rcases hu.2.lt_or_eq with h | h
    · linarith
    · rw [h]
      linarith [hd k]
  have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y : E3, y + u • (diagL d y - y) = 0 → y = 0 := by
    intro u hu y hy
    ext k
    have h1 := congrArg (fun z : E3 => z k) hy
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, diagL_apply, smul_eq_mul,
      PiLp.zero_apply] at h1
    have h2 : (1 + u * (d k - 1)) * y k = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (hpos u hu k).ne'
    · simpa using h3
  have h := isSlide_of_family (G := fun p : ℝ × E3 => p.2 + p.1 • (diagL d p.2 - p.2))
    (by
      have h1 : ContDiff ℝ ∞ fun p : ℝ × E3 => diagL d p.2 := (diagL d).contDiff.comp contDiff_snd
      fun_prop)
    (fun x => by simp)
    (fun u hu y y' hyy' => by
      have h1 : (y - y') + u • (diagL d (y - y') - (y - y')) = 0 := by
        have h2 : y + u • (diagL d y - y) = y' + u • (diagL d y' - y') := hyy'
        rw [map_sub]
        have h3 := sub_eq_zero.2 h2
        rw [← h3]
        simp only [smul_sub]
        abel
      exact sub_eq_zero.1 (key u hu _ h1))
    (fun u hu x => by
      have hf : fderiv ℝ (fun y : E3 => y + u • (diagL d y - y)) x =
          ContinuousLinearMap.id ℝ E3 + u • (diagL d - ContinuousLinearMap.id ℝ E3) :=
        ((hasFDerivAt_id x).add
          (((diagL d).hasFDerivAt.sub (hasFDerivAt_id x)).const_smul u)).fderiv
      rw [hf]
      refine (injective_iff_map_eq_zero _).2 fun w hw => key u hu w ?_
      simpa using hw)
  have e : (fun y : E3 => y + (1 : ℝ) • (diagL d y - y)) = diagL d := by
    funext y
    simp
  rw [e] at h
  exact h

/-- The homothety of ratio `ρ > 0` and centre `c` is a slide. -/
theorem isSlide_homothety (c : E3) {ρ : ℝ} (hρ : 0 < ρ) :
    IsSlide fun x : E3 => c + ρ • (x - c) := by
  have h := ((isSlide_add_const c).comp (isSlide_diagL (d := fun _ => ρ) fun _ => hρ)).comp
    (isSlide_add_const (-c))
  have e : ((fun y : E3 => y + c) ∘ diagL fun _ => ρ) ∘ (fun y : E3 => y + -c) =
      fun x : E3 => c + ρ • (x - c) := by
    funext x
    ext k
    simp [diagL_apply]
    ring
  rw [e] at h
  exact h

/-- **Blowing the outside away.**  For a centre `c` near the origin and a ratio `r ≤ 1` there is
a slide which moves every point `x` along the ray from `c` through `x`, away from `c`; it fixes
the points of the flat box `|x₀|, |x₁| ≤ 3`, `|x₂| ≤ 3/2`, and outside the slab `|x₂| < 5/2`
it is the homothety of ratio `r⁻¹` about `c`. -/
theorem exists_isSlide_zoom {c : E3} (hc : ∀ k, |c k| ≤ 1 / 10) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ 1) :
    ∃ Z : E3 → E3, IsSlide Z ∧ (∀ x, ∃ τ : ℝ, 1 ≤ τ ∧ Z x = c + τ • (x - c)) ∧
      (∀ x : E3, |x 0| ≤ 3 → |x 1| ≤ 3 → |x 2| ≤ 3 / 2 → Z x = x) ∧
      ∀ x : E3, Z x = c + r⁻¹ • (x - c) ∨ |x 2| < 5 / 2 := by
  -- the flat box in the coordinates `Λ`
  let dv : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]
  let dw : Fin 3 → ℝ := ![4, 4, 2]
  have hdv : ∀ k, 0 < dv k := by
    intro k
    fin_cases k <;> simp [dv]
  have hdw : ∀ k, 0 < dw k := by
    intro k
    fin_cases k <;> simp [dw]
  have hinv : ∀ y : E3, diagL dw (diagL dv y) = y := by
    intro y
    ext k
    rw [diagL_apply, diagL_apply]
    fin_cases k <;> simp [dv, dw]
  have hlin : ∀ (t : ℝ) (y : E3), diagL dw (t • diagL dv y) = t • y := by
    intro t y
    rw [map_smul, hinv]
  have hUo : IsOpen {y : E3 | ∀ k, |y k| < 6 / 5} := by
    have : {y : E3 | ∀ k, |y k| < 6 / 5} = ⋂ k : Fin 3, {y : E3 | |y k| < 6 / 5} := by
      ext y
      simp
    rw [this]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const
  obtain ⟨m, a, b, -, hab, hQa, hbU, -⟩ := exists_gauge_between (ρ := 1) one_pos hUo
    (fun y hy k => lt_of_le_of_lt (hy k) (by norm_num))
  have hS : IsSlide fun y : E3 => shrink m a b r (1, y) :=
    isSlide_of_family (contDiff_shrink m a b r) shrink_zero
      (fun s hs => injective_shrink hab hr0 hr hs)
      (fun s hs x => injective_fderiv_shrink hab hr0 hr hs x)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the slide
  have hZ := ((isSlide_homothety c (inv_pos.2 hr0)).comp (isSlide_add_const c)).comp
    (((isSlide_diagL hdw).comp hS).comp ((isSlide_diagL hdv).comp (isSlide_add_const (-c))))
  set Z : E3 → E3 := ((fun x : E3 => c + r⁻¹ • (x - c)) ∘ fun y : E3 => y + c) ∘
    ((diagL dw ∘ fun y : E3 => shrink m a b r (1, y)) ∘ (diagL dv ∘ fun y : E3 => y + -c))
    with hZdef
  have hZx : ∀ x : E3, Z x =
      c + (r⁻¹ * factor m a b r 1 (diagL dv (x - c))) • (x - c) := by
    intro x
    have e1 : Z x = c + r⁻¹ • (diagL dw (shrink m a b r (1, diagL dv (x + -c))) + c - c) := rfl
    rw [e1, add_sub_cancel_right, ← sub_eq_add_neg]
    show c + r⁻¹ • diagL dw (factor m a b r 1 (diagL dv (x - c)) • diagL dv (x - c)) = _
    rw [hlin, smul_smul]
  refine ⟨Z, hZ, fun x => ⟨r⁻¹ * factor m a b r 1 (diagL dv (x - c)), ?_, hZx x⟩,
    fun x h0 h1' h2 => ?_, fun x => ?_⟩
  · have := le_factor (m := m) (a := a) (b := b) hr h1 (diagL dv (x - c))
    rw [← div_eq_inv_mul, le_div_iff₀ hr0]
    linarith
  · have hg : gauge m (diagL dv (x - c)) ≤ a := by
      refine hQa _ fun k => ?_
      rw [diagL_apply]
      have hc0 := abs_le.1 (hc 0)
      have hc1 := abs_le.1 (hc 1)
      have hc2 := abs_le.1 (hc 2)
      have h0' := abs_le.1 h0
      have h1'' := abs_le.1 h1'
      have h2' := abs_le.1 h2
      fin_cases k
      · show |(1 / 4 : ℝ) * (x 0 - c 0)| ≤ 1
        rw [abs_le]
        constructor <;> linarith
      · show |(1 / 4 : ℝ) * (x 1 - c 1)| ≤ 1
        rw [abs_le]
        constructor <;> linarith
      · show |(1 / 2 : ℝ) * (x 2 - c 2)| ≤ 1
        rw [abs_le]
        constructor <;> linarith
    have hf : factor m a b r 1 (diagL dv (x - c)) = r := by
      unfold factor
      rw [profile_of_le hab hg]
      ring
    rw [hZx, hf, inv_mul_cancel₀ hr0.ne', one_smul]
    abel
  · rcases le_or_gt b (gauge m (diagL dv (x - c))) with hg | hg
    · left
      have hf : factor m a b r 1 (diagL dv (x - c)) = 1 := by
        unfold factor
        rw [profile_of_ge hab hg]
        ring
      rw [hZx, hf, mul_one]
    · right
      have hU : |(1 / 2 : ℝ) * (x 2 - c 2)| < 6 / 5 := hbU _ hg.le 2
      have hc2 := abs_le.1 (hc 2)
      have hU' := abs_lt.1 hU
      rw [abs_lt]
      constructor <;> linarith

/-! ### A generic centre -/

/-- The vertical line through some point near the origin stays at a positive horizontal distance
from the cores of a family of smooth closed bands: the shadows of the cores form a compact null
set of the plane. -/
theorem exists_centre {n : ℕ} {b : Fin n → ℝ × ℝ → E3} (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hper : ∀ i s t, b i (s + 1, t) = b i (s, t)) :
    ∃ c : E3, (∀ k, |c k| ≤ 1 / 10) ∧ ∃ d > 0, ∀ i s,
      d ≤ max |b i (s, 0) 0 - c 0| |b i (s, 0) 1 - c 1| := by
  -- the shadow of the `i`-th core, as a curve in the plane
  let g : Fin n → ℝ → EuclideanSpace ℝ (Fin 2) := fun i s => !₂[b i (s, 0) 0, b i (s, 0) 1]
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := by
    intro i
    have h1 : ContDiff ℝ ∞ fun s : ℝ => b i (s, 0) :=
      (hb i).comp (contDiff_id.prodMk contDiff_const)
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · exact (contDiff_euclidean.1 h1) 0
    · exact (contDiff_euclidean.1 h1) 1
  let f : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i q => g i (q 0)
  have hf : ∀ i, ContDiff ℝ ∞ (f i) := fun i =>
    (hg i).comp ((contDiff_euclidean.1 contDiff_id) 0)
  have hnull : ∀ i, MeasureTheory.volume (range (g i)) = 0 := by
    intro i
    have hsub : range (g i) ⊆ f i '' univ := by
      rintro _ ⟨s, rfl⟩
      exact ⟨!₂[s, 0], mem_univ _, by simp [f]⟩
    refine MeasureTheory.measure_mono_null hsub ?_
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.volume
      (f' := fun x => fderiv ℝ (f i) x)
      (fun x _ => ((hf i).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
      (fun x _ => ?_)
    by_contra hdet
    have hinj := (LinearMap.equivOfDetNeZero _ hdet).injective
    have h0 : fderiv ℝ (f i) x (EuclideanSpace.single 1 1) = 0 := by
      rw [← ((hf i).differentiable (by simp) x).lineDeriv_eq_fderiv]
      have hc : (fun t : ℝ => f i (x + t • EuclideanSpace.single 1 (1 : ℝ))) = fun _ => f i x := by
        funext t
        simp [f]
      unfold lineDeriv
      rw [hc]
      exact deriv_const _ _
    have h4 : (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) = 0 := by
      apply hinj
      simpa using h0
    have h5 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h4
    simp at h5
  set S : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ i, range (g i) with hS
  have hSnull : MeasureTheory.volume S = 0 := MeasureTheory.measure_iUnion_null hnull
  have hScl : IsClosed S := by
    have himg : ∀ i, range (g i) = g i '' Icc 0 1 := by
      intro i
      refine Subset.antisymm ?_ (image_subset_range _ _)
      rintro _ ⟨s, rfl⟩
      have hp : Function.Periodic (g i) 1 := fun s => by
        show !₂[b i (s + 1, 0) 0, b i (s + 1, 0) 1] = !₂[b i (s, 0) 0, b i (s, 0) 1]
        rw [hper]
      obtain ⟨y, hy, hy'⟩ := hp.exists_mem_Ico₀ one_pos s
      exact ⟨y, ⟨hy.1, hy.2.le⟩, hy'.symm⟩
    rw [hS]
    refine isClosed_iUnion_of_finite fun i => ?_
    rw [himg i]
    exact (isCompact_Icc.image (hg i).continuous).isClosed
  have hdense : Dense Sᶜ :=
    interior_eq_empty_iff_dense_compl.1 (MeasureTheory.Measure.interior_eq_empty_of_null hSnull)
  have hUo : IsOpen ({u : EuclideanSpace ℝ (Fin 2) | |u 0| < 1 / 10} ∩
      {u : EuclideanSpace ℝ (Fin 2) | |u 1| < 1 / 10}) :=
    (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
  obtain ⟨u, ⟨hu0, hu1⟩, huS⟩ := hdense.inter_open_nonempty _ hUo ⟨0, by simp⟩
  have hu0 : |u 0| < 1 / 10 := hu0
  have hu1 : |u 1| < 1 / 10 := hu1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hScl.isOpen_compl u huS
  refine ⟨!₂[u 0, u 1, 0], fun k => ?_, δ / 2, by positivity, fun i s => ?_⟩
  · fin_cases k
    · simpa using hu0.le
    · simpa using hu1.le
    · simp
  · have hmem : g i s ∈ S := mem_iUnion.2 ⟨i, mem_range_self s⟩
    have hdist : δ ≤ dist (g i s) u := by
      by_contra hlt
      rw [not_le] at hlt
      exact hball (mem_ball.2 hlt) hmem
    have hnorm : dist (g i s) u ≤ |b i (s, 0) 0 - u 0| + |b i (s, 0) 1 - u 1| := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have e0 : (g i s - u) 0 = b i (s, 0) 0 - u 0 := by simp [g]
      have e1 : (g i s - u) 1 = b i (s, 0) 1 - u 1 := by simp [g]
      rw [e0, e1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith [abs_nonneg (b i (s, 0) 0 - u 0), abs_nonneg (b i (s, 0) 1 - u 1),
        sq_abs (b i (s, 0) 0 - u 0), sq_abs (b i (s, 0) 1 - u 1)]
    have hmax0 : |b i (s, 0) 0 - u 0| ≤ max |b i (s, 0) 0 - u 0| |b i (s, 0) 1 - u 1| :=
      le_max_left _ _
    have hmax1 : |b i (s, 0) 1 - u 1| ≤ max |b i (s, 0) 0 - u 0| |b i (s, 0) 1 - u 1| :=
      le_max_right _ _
    have e : max |b i (s, 0) 0 - (!₂[u 0, u 1, 0] : E3) 0| |b i (s, 0) 1 - (!₂[u 0, u 1, 0] : E3) 1|
        = max |b i (s, 0) 0 - u 0| |b i (s, 0) 1 - u 1| := by
      simp
    rw [e]
    linarith

/-- On a ray from a point `c` near the origin, a coordinate which is larger than `3` in absolute
value does not decrease in absolute value away from `c`. -/
theorem abs_le_abs_ray {ck xk τ : ℝ} (hc : |ck| ≤ 1 / 10) (hτ : 1 ≤ τ) (hx : 3 < |xk|) :
    |xk| ≤ |ck + τ * (xk - ck)| := by
  have hc' := abs_le.1 hc
  rcases lt_abs.1 hx with h | h
  · have h1 : xk ≤ ck + τ * (xk - ck) := by nlinarith
    rw [abs_of_pos (by linarith : (0 : ℝ) < xk)]
    exact h1.trans (le_abs_self _)
  · have h1 : ck + τ * (xk - ck) ≤ xk := by nlinarith
    rw [abs_of_neg (by linarith : xk < 0)]
    exact (neg_le_neg h1).trans (neg_le_abs _)

/-- **Freeing the column over the standard ball.**  Let `b` be a family of smooth closed bands
of `ℝ³` whose cores are low inside the standard ball.  Some slide fixes the flat box
`|x₀|, |x₁| ≤ 3`, `|x₂| ≤ 3/2`, keeps the complement of the standard ball outside it, and
moves every point of a core which is not in the standard ball off the vertical column over the
square `|x₀|, |x₁| ≤ 3`. -/
theorem exists_isSlide_column {n : ℕ} {b : Fin n → ℝ × ℝ → E3} (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hper : ∀ i s t, b i (s + 1, t) = b i (s, t)) :
    ∃ Z : E3 → E3, IsSlide Z ∧
      (∀ x : E3, |x 0| ≤ 3 → |x 1| ≤ 3 → |x 2| ≤ 3 / 2 → Z x = x) ∧
      (∀ x : E3, x ∉ standardBall → Z x ∉ standardBall) ∧
      ∀ i s, b i (s, 0) ∈ standardBall ∨ 3 < |Z (b i (s, 0)) 0| ∨ 3 < |Z (b i (s, 0)) 1| := by
  obtain ⟨c, hc, d, hd, hcd⟩ := exists_centre hb hper
  have hr0 : 0 < min 1 (d / 4) := lt_min one_pos (by positivity)
  obtain ⟨Z, hZ, hray, hfix, hfar⟩ := exists_isSlide_zoom hc hr0 (min_le_left _ _)
  have hcoord : ∀ (x : E3) (k : Fin 3), 3 < |x k| → 3 < |Z x k| := by
    intro x k hk
    obtain ⟨τ, hτ, hZx⟩ := hray x
    have e : Z x k = c k + τ * (x k - c k) := by
      rw [hZx]
      simp
    rw [e]
    exact hk.trans_le (abs_le_abs_ray (hc k) hτ hk)
  refine ⟨Z, hZ, hfix, fun x hx hZx => ?_, fun i s => ?_⟩
  · have hx' : ¬ ∀ k, |x k| ≤ 3 := hx
    push Not at hx'
    obtain ⟨k, hk⟩ := hx'
    exact absurd (hZx k) (not_le.2 (hcoord x k hk))
  · by_cases hin : b i (s, 0) ∈ standardBall
    · exact Or.inl hin
    · right
      have hx' : ¬ ∀ k, |b i (s, 0) k| ≤ 3 := hin
      push Not at hx'
      obtain ⟨k, hk⟩ := hx'
      rcases hfar (b i (s, 0)) with hZx | hlow
      · -- far away: the homothety
        have hmax := hcd i s
        have hr4 : min 1 (d / 4) ≤ d / 4 := min_le_right _ _
        have key : ∀ j : Fin 3, d ≤ |b i (s, 0) j - c j| → 3 < |Z (b i (s, 0)) j| := by
          intro j hj
          have e : Z (b i (s, 0)) j = c j + (min 1 (d / 4))⁻¹ * (b i (s, 0) j - c j) := by
            rw [hZx]
            simp
          have h4 : 4 ≤ |(min 1 (d / 4))⁻¹ * (b i (s, 0) j - c j)| := by
            rw [abs_mul, abs_of_pos (inv_pos.2 hr0), ← div_eq_inv_mul, le_div_iff₀ hr0]
            linarith
          have hcj := abs_le.1 (hc j)
          rw [e]
          rcases le_abs.1 h4 with h5 | h5
          · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
          · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
        rcases le_max_iff.1 hmax with h | h
        · exact Or.inl (key 0 h)
        · exact Or.inr (key 1 h)
      · -- near the slab: a horizontal coordinate is large
        have hk2 : k ≠ 2 := by
          rintro rfl
          linarith
        have : k = 0 ∨ k = 1 := by
          fin_cases k
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl hk2
        rcases this with rfl | rfl
        · exact Or.inl (hcoord _ 0 hk)
        · exact Or.inr (hcoord _ 1 hk)

end BallStandard

end Skein
