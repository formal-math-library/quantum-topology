/-
Forms on quadrants of heights squashed at the diagonal of a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SquashVelocity
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.BandReadings
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CollarReading
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.DiagonalTame

/-!
# The trace of a form given on quadrants

Let a form over pairs of feet and two heights be continuous up to the diagonal on the two
quadrants of equal signs, zero on that of a positive first and a negative second height, and on
the remaining one continuous up to a part which tends to zero on velocities scaling the pair.  If
its values on velocities along each axis are continuous across it, all traces at the diagonal are
zero, and so is that of the form at the squashed heights.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.IsAxisContinuous`: continuity across the axes.
* `QuantisationTheory.BVBFV.SeamRegularisation.IsCrossSmallRemainder`: the part which tends to zero.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.exists_hasPairTrace_of_quadrants`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Metric
open scoped ContDiff Topology
open QuantisationTheory.BVBFV.ClusterLimit (exists_deriv_signedSquash_le hasFDerivAt_signedSquash
  signedSquash_eq_mul contDiff_signedSquash_one)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

/-- Two feet in charts of the seam and two heights. -/
abbrev SquashedCoordinates (k : ℕ) : Type :=
  (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ)

variable {k q : ℕ}

/-- **Continuous across the axes**: on velocities which keep a height zero, continuous where the
other height is nonzero. -/
def IsAxisContinuous (W : Set (SquashedCoordinates k))
    (f : SquashedCoordinates k → (SquashedCoordinates k) [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ∀ (v : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) (c : ℝ)
    (u : Fin q → SquashedCoordinates k), c ≠ 0 →
    ((v, (0, c)) ∈ W → (∀ i, (u i).2.1 = 0) → ContinuousAt (fun a => f (v, (a, c)) u) 0) ∧
      ((v, (c, 0)) ∈ W → (∀ i, (u i).2.2 = 0) → ContinuousAt (fun b => f (v, (c, b)) u) 0)

/-- **A remainder small at the corner**: where the first height is negative and the second
positive, the forms differ by at most any given number at small sizes, on velocities which scale
the pair. -/
def IsCrossSmallRemainder (W : Set (SquashedCoordinates k))
    (f g : SquashedCoordinates k → (SquashedCoordinates k) [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ∀ C ε : ℝ, 0 < ε → ∃ r > (0 : ℝ), ∀ v a b, (v, (a, b)) ∈ W → a < 0 → 0 < b →
    ‖v.1 - v.2‖ + ‖((a, b, 0) : ℝ × ℝ × ℝ)‖ ≤ r →
      ∀ u : Fin q → SquashedCoordinates k,
        IsPairTame C v (a, b, 0) (fun i => ((u i).1, ((u i).2.1, (u i).2.2, 0))) →
          |f (v, (a, b)) u - g (v, (a, b)) u| ≤ ε

variable {f g₁ g₂ g₃ : SquashedCoordinates k → (SquashedCoordinates k) [⋀^Fin q]→L[ℝ] ℝ}

/-- A squashed height on velocities scaling height and width. -/
theorem exists_fderiv_signedSquash_sub_le : ∃ A : ℝ, 1 ≤ A ∧ ∀ a w : ℝ, 0 < w →
    ∀ α β lam : ℝ,
      |fderiv ℝ (fun z : ℝ × ℝ => signedSquash z.2 z.1) (a, w) (α, β) - lam * signedSquash w a| ≤
          A * (|α - lam * a| + |β - lam * w|) ∧
        (signedSquash w a = 0 →
          fderiv ℝ (fun z : ℝ × ℝ => signedSquash z.2 z.1) (a, w) (α, β) = 0) := by
  obtain ⟨K, hK0, hK⟩ := exists_deriv_signedSquash_le
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-4 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    contDiff_signedSquash_one.continuous.continuousOn
  have hle : (1 : ℝ) ≤ K * √M + 1 := le_add_of_nonneg_left (by positivity)
  refine ⟨K * √M + 1, hle, fun a w hw α β lam => ?_⟩
  set x := a / w with hxdef
  set φ := signedSquash 1 x
  set d := deriv (signedSquash 1) x
  have hval : fderiv ℝ (fun z : ℝ × ℝ => signedSquash z.2 z.1) (a, w) (α, β) =
      (φ - x * d) * β + d * α := by
    rw [show (fun z : ℝ × ℝ => signedSquash z.2 z.1) =
      fun z : ℝ × ℝ => signedSquash z.2 (ContinuousLinearMap.id ℝ ℝ z.1) from rfl,
      (hasFDerivAt_signedSquash (ContinuousLinearMap.id ℝ ℝ) hw.ne').fderiv]
    rfl
  obtain ⟨h1, h2, h3⟩ := hK x
  have hb : |φ - x * d| ≤ K * √M + 1 ∧ |d| ≤ K * √M + 1 := by
    rcases le_or_gt |x| 4 with h | h
    · have hφ : √|φ| ≤ √M := Real.sqrt_le_sqrt (hM x (abs_le.1 h))
      exact ⟨(h1.trans (mul_le_mul_of_nonneg_left hφ hK0)).trans (by linarith),
        ((h2 h).trans (mul_le_mul_of_nonneg_left hφ hK0)).trans (by linarith)⟩
    · refine ⟨?_, ?_⟩ <;> simp only [φ, d, h3 h]
      · rw [signedSquash_of_le_abs one_pos (by linarith), mul_one, sub_self, abs_zero]
        linarith
      · rw [abs_one]
        exact hle
  rw [hval, signedSquash_eq_mul w a]
  have hxw : x * w = a := by rw [hxdef, div_mul_cancel₀ a hw.ne']
  refine ⟨?_, fun h0 => ?_⟩
  · calc |(φ - x * d) * β + d * α - lam * (w * φ)|
        = |(φ - x * d) * (β - lam * w) + d * (α - lam * a)| := by rw [← hxw]; ring_nf
      _ ≤ |φ - x * d| * |β - lam * w| + |d| * |α - lam * a| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ (K * √M + 1) * (|α - lam * a| + |β - lam * w|) := by
          rw [mul_add, add_comm]
          exact add_le_add (mul_le_mul_of_nonneg_right hb.2 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hb.1 (abs_nonneg _))
  · have hφ : φ = 0 := (mul_eq_zero.1 h0).resolve_left hw.ne'
    have hx4 : |x| ≤ 4 := not_lt.1 fun h => by
      have : φ = x := signedSquash_of_le_abs one_pos (by linarith)
      rw [this] at hφ
      rw [hφ, abs_zero] at h
      norm_num at h
    have e2 : d = 0 := abs_nonpos_iff.1 ((h2 hx4).trans_eq (by
      rw [show signedSquash 1 x = 0 from hφ, abs_zero, Real.sqrt_zero, mul_zero]))
    rw [hφ, e2]
    ring

/-- **The squashing on velocities scaling heights and width**: it keeps the feet, scales the
squashed heights up to the same order, and keeps a squashed height zero. -/
theorem exists_squashHeights_velocity : ∃ A : ℝ, 1 ≤ A ∧
    ∀ (v : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) (h : ℝ × ℝ × ℝ), 0 < h.2.2 →
      ∀ (x : CornerCoordinates k) (lam : ℝ),
        (fderiv ℝ squashHeights (v, h) x).1 = x.1 ∧
          ‖(fderiv ℝ squashHeights (v, h) x).2 - lam • (squashHeights (v, h)).2‖ ≤
            A * ‖x.2 - lam • h‖ ∧
          ((squashHeights (v, h)).2.1 = 0 → (fderiv ℝ squashHeights (v, h) x).2.1 = 0) ∧
          ((squashHeights (v, h)).2.2 = 0 → (fderiv ℝ squashHeights (v, h) x).2.2 = 0) := by
  obtain ⟨A, hA, hsq⟩ := exists_fderiv_signedSquash_sub_le
  refine ⟨2 * A, by linarith, fun v h hw x lam => ?_⟩
  set L₁ : CornerCoordinates k →L[ℝ] ℝ × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).comp (ContinuousLinearMap.snd ℝ _ (ℝ × ℝ × ℝ))
  set L₂ : CornerCoordinates k →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ (ℝ × ℝ × ℝ))
  have hd : ∀ a, HasFDerivAt (fun z : ℝ × ℝ => signedSquash z.2 z.1)
      (fderiv ℝ (fun z : ℝ × ℝ => signedSquash z.2 z.1) (a, h.2.2)) (a, h.2.2) := fun a =>
    (hasFDerivAt_signedSquash (ContinuousLinearMap.id ℝ ℝ) (w := a)
      hw.ne').differentiableAt.hasFDerivAt
  have hD : HasFDerivAt squashHeights
      ((ContinuousLinearMap.fst ℝ _ _).prod
        (((fderiv ℝ (fun z : ℝ × ℝ => signedSquash z.2 z.1) (h.1, h.2.2)).comp L₁).prod
          ((fderiv ℝ (fun z : ℝ × ℝ => signedSquash z.2 z.1) (h.2.1, h.2.2)).comp L₂))) (v, h) :=
    hasFDerivAt_fst.prodMk (((hd h.1).comp (v, h) (f := fun z => L₁ z) L₁.hasFDerivAt).prodMk
      ((hd h.2.1).comp (v, h) (f := fun z => L₂ z) L₂.hasFDerivAt))
  rw [hD.fderiv]
  obtain ⟨b₁, z₁⟩ := hsq h.1 h.2.2 hw x.2.1 x.2.2.2 lam
  obtain ⟨b₂, z₂⟩ := hsq h.2.1 h.2.2 hw x.2.2.1 x.2.2.2 lam
  have n₁ : |x.2.1 - lam * h.1| ≤ ‖x.2 - lam • h‖ := norm_fst_le (x.2 - lam • h)
  have n₂ : |x.2.2.1 - lam * h.2.1| ≤ ‖x.2 - lam • h‖ :=
    (norm_fst_le (x.2 - lam • h).2).trans (norm_snd_le (x.2 - lam • h))
  have n₃ : |x.2.2.2 - lam * h.2.2| ≤ ‖x.2 - lam • h‖ :=
    (norm_snd_le (x.2 - lam • h).2).trans (norm_snd_le (x.2 - lam • h))
  refine ⟨rfl, ?_, z₁, z₂⟩
  refine norm_prod_le_iff.2 ⟨b₁.trans ?_, b₂.trans ?_⟩
  · nlinarith
  · nlinarith

/-- Values along a path where two forms agree tend to one value. -/
theorem apply_eq_of_tendsto {g : SquashedCoordinates k → (SquashedCoordinates k) [⋀^Fin q]→L[ℝ] ℝ}
    {γ : ℝ → SquashedCoordinates k} {l : Filter ℝ} [l.NeBot] {u : Fin q → SquashedCoordinates k}
    {s : Set (SquashedCoordinates k)} (hf : Tendsto (fun a => f (γ a) u) l (𝓝 (f (γ 0) u)))
    (hg : ContinuousWithinAt g s (γ 0)) (hγ : Tendsto γ l (𝓝[s] γ 0))
    (he : ∀ᶠ a in l, f (γ a) u = g (γ a) u) : f (γ 0) u = g (γ 0) u :=
  tendsto_nhds_unique hf ((((continuous_eval_const u).tendsto _).comp (hg.tendsto.comp hγ)).congr'
    (he.mono fun _ h => h.symm))

/-- Values along the axes: those of the quadrants of equal signs, and zero next to the quadrant
on which the form is zero. -/
theorem apply_axis_of_quadrants {c : EuclideanSpace ℝ (Fin k)} {r₀ : ℝ}
    (hg₁ : ContinuousOn g₁ (closedBall ((c, c), 0) r₀))
    (hg₂ : ContinuousOn g₂ (closedBall ((c, c), 0) r₀))
    (hpp : ∀ z ∈ closedBall ((c, c), 0) r₀, 0 < z.2.1 → 0 < z.2.2 → f z = g₁ z)
    (hmm : ∀ z ∈ closedBall ((c, c), 0) r₀, z.2.1 < 0 → z.2.2 < 0 → f z = g₂ z)
    (hpm : ∀ z ∈ closedBall ((c, c), 0) r₀, 0 < z.2.1 → z.2.2 < 0 → f z = 0)
    (haxis : IsAxisContinuous (closedBall ((c, c), 0) r₀) f)
    {v : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)} {a b : ℝ}
    (hz : (v, (a, b)) ∈ ball ((c, c), 0) r₀) (u : Fin q → SquashedCoordinates k) :
    (b = 0 → (∀ i, (u i).2.2 = 0) →
      (0 < a → f (v, (a, b)) u = 0 ∧ g₁ (v, (a, b)) u = 0) ∧
        (a < 0 → f (v, (a, b)) u = g₂ (v, (a, b)) u)) ∧
    (a = 0 → (∀ i, (u i).2.1 = 0) →
      (0 < b → f (v, (a, b)) u = g₁ (v, (a, b)) u) ∧
        (b < 0 → f (v, (a, b)) u = 0 ∧ g₂ (v, (a, b)) u = 0)) := by
  have hW := ball_subset_closedBall hz
  constructor
  · rintro rfl hu
    set γ : ℝ → SquashedCoordinates k := fun e => (v, (a, e))
    have hc : Continuous γ := by fun_prop
    have hnear : ∀ᶠ e in 𝓝 (0 : ℝ), γ e ∈ closedBall ((c, c), 0) r₀ :=
      eventually_of_mem (hc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hz))
        fun e he => ball_subset_closedBall he
    have hγ : ∀ {l : Filter ℝ}, l ≤ 𝓝 0 →
        Tendsto γ l (𝓝[closedBall ((c, c), 0) r₀] γ 0) := fun {l} hl =>
      tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto 0).mono_left hl, hl hnear⟩
    have hf : ∀ {a'}, a' = a → a' ≠ 0 → ∀ {l : Filter ℝ}, l ≤ 𝓝 0 →
        Tendsto (fun e => f (γ e) u) l (𝓝 (f (γ 0) u)) := fun {a'} h ha {l} hl =>
      ((haxis v a u (h ▸ ha)).2 hW hu).tendsto.mono_left hl
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · have e₁ : f (γ 0) u = g₁ (γ 0) u :=
        apply_eq_of_tendsto (l := 𝓝[>] 0) (hf rfl ha.ne' nhdsWithin_le_nhds)
          (hg₁ _ hW) (hγ nhdsWithin_le_nhds) (by
            filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with e he he0
            exact DFunLike.congr_fun (hpp _ he ha he0) u)
      have e₀ : f (γ 0) u = 0 :=
        apply_eq_of_tendsto (g := fun _ => 0) (l := 𝓝[<] 0) (hf rfl ha.ne' nhdsWithin_le_nhds)
          continuousWithinAt_const (hγ nhdsWithin_le_nhds) (by
            filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with e he he0
            exact DFunLike.congr_fun (hpm _ he ha he0) u)
      exact ⟨e₀, e₁.symm.trans e₀⟩
    · exact apply_eq_of_tendsto (l := 𝓝[<] 0) (hf rfl ha.ne nhdsWithin_le_nhds)
        (hg₂ _ hW) (hγ nhdsWithin_le_nhds) (by
          filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with e he he0
          exact DFunLike.congr_fun (hmm _ he ha he0) u)
  · rintro rfl hu
    set γ : ℝ → SquashedCoordinates k := fun e => (v, (e, b))
    have hc : Continuous γ := by fun_prop
    have hnear : ∀ᶠ e in 𝓝 (0 : ℝ), γ e ∈ closedBall ((c, c), 0) r₀ :=
      eventually_of_mem (hc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hz))
        fun e he => ball_subset_closedBall he
    have hγ : ∀ {l : Filter ℝ}, l ≤ 𝓝 0 →
        Tendsto γ l (𝓝[closedBall ((c, c), 0) r₀] γ 0) := fun {l} hl =>
      tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto 0).mono_left hl, hl hnear⟩
    have hf : b ≠ 0 → ∀ {l : Filter ℝ}, l ≤ 𝓝 0 →
        Tendsto (fun e => f (γ e) u) l (𝓝 (f (γ 0) u)) := fun hb {l} hl =>
      ((haxis v b u hb).1 hW hu).tendsto.mono_left hl
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · exact apply_eq_of_tendsto (l := 𝓝[>] 0) (hf hb.ne' nhdsWithin_le_nhds)
        (hg₁ _ hW) (hγ nhdsWithin_le_nhds) (by
          filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with e he he0
          exact DFunLike.congr_fun (hpp _ he he0 hb) u)
    · have e₂ : f (γ 0) u = g₂ (γ 0) u :=
        apply_eq_of_tendsto (l := 𝓝[<] 0) (hf hb.ne nhdsWithin_le_nhds)
          (hg₂ _ hW) (hγ nhdsWithin_le_nhds) (by
            filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with e he he0
            exact DFunLike.congr_fun (hmm _ he he0 hb) u)
      have e₀ : f (γ 0) u = 0 :=
        apply_eq_of_tendsto (g := fun _ => 0) (l := 𝓝[>] 0) (hf hb.ne nhdsWithin_le_nhds)
          continuousWithinAt_const (hγ nhdsWithin_le_nhds) (by
            filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with e he he0
            exact DFunLike.congr_fun (hpm _ he he0 hb) u)
      exact ⟨e₀, e₂.symm.trans e₀⟩

/-- **All traces are zero**: on pairs at the diagonal of zero heights and velocities of one foot
each of the three forms vanishes. -/
theorem eq_zero_of_quadrants {c : EuclideanSpace ℝ (Fin k)} {r₀ : ℝ}
    (hg₁ : ContinuousOn g₁ (closedBall ((c, c), 0) r₀))
    (hg₂ : ContinuousOn g₂ (closedBall ((c, c), 0) r₀))
    (hg₃ : ContinuousOn g₃ (closedBall ((c, c), 0) r₀ ∩ {z | z.2.1 ≤ 0 ∧ 0 ≤ z.2.2}))
    (hpp : ∀ z ∈ closedBall ((c, c), 0) r₀, 0 < z.2.1 → 0 < z.2.2 → f z = g₁ z)
    (hmm : ∀ z ∈ closedBall ((c, c), 0) r₀, z.2.1 < 0 → z.2.2 < 0 → f z = g₂ z)
    (hpm : ∀ z ∈ closedBall ((c, c), 0) r₀, 0 < z.2.1 → z.2.2 < 0 → f z = 0)
    (hcross : IsCrossSmallRemainder (closedBall ((c, c), 0) r₀) f g₃)
    (haxis : IsAxisContinuous (closedBall ((c, c), 0) r₀) f)
    {x : EuclideanSpace ℝ (Fin k)} (hx : dist x c < r₀) (y : Fin q → (EuclideanSpace ℝ (Fin k))) :
    g₁ ((x, x), 0) (fun i => ((y i, y i), 0)) = 0 ∧
      g₂ ((x, x), 0) (fun i => ((y i, y i), 0)) = 0 ∧
        g₃ ((x, x), 0) (fun i => ((y i, y i), 0)) = 0 := by
  set u : Fin q → SquashedCoordinates k := fun i => ((y i, y i), 0) with hu
  set W := closedBall (((c, c), 0) : SquashedCoordinates k) r₀
  have hball : ((x, x), ((0 : ℝ), (0 : ℝ))) ∈ ball (((c, c), 0) : SquashedCoordinates k) r₀ := by
    have hr : 0 < r₀ := dist_nonneg.trans_lt hx
    simpa [mem_ball, Prod.dist_eq, hr] using hx
  have hlim : ∀ (γ : ℝ → ℝ × ℝ), Continuous γ → γ 0 = 0 → ∀ {l : Filter ℝ}, l ≤ 𝓝 0 →
      (∀ᶠ e in l, ((x, x), γ e) ∈ ball (((c, c), 0) : SquashedCoordinates k) r₀) ∧
        Tendsto (fun e => (((x, x), γ e) : SquashedCoordinates k)) l (𝓝 ((x, x), 0)) :=
    fun γ hγ h0 {l} hl => by
      have hc : Continuous fun e => (((x, x), γ e) : SquashedCoordinates k) := by fun_prop
      have ht := (hc.tendsto 0).mono_left hl
      rw [h0] at ht
      exact ⟨ht.eventually (isOpen_ball.mem_nhds hball), ht⟩
  have hev : ∀ {g : SquashedCoordinates k → (SquashedCoordinates k) [⋀^Fin q]→L[ℝ] ℝ}
      {s : Set (SquashedCoordinates k)}, ContinuousOn g s → ((x, x), 0) ∈ s →
      ∀ {l : Filter ℝ} {γ : ℝ → SquashedCoordinates k}, Tendsto γ l (𝓝 ((x, x), 0)) →
      (∀ᶠ e in l, γ e ∈ s) → Tendsto (fun e => g (γ e) u) l (𝓝 (g ((x, x), 0) u)) :=
    fun {g s} hg hs {l γ} hγ hm => ((continuous_eval_const u).tendsto _).comp
      ((hg _ hs).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hγ, hm⟩))
  have hmem : (((x, x), 0) : SquashedCoordinates k) ∈ W := ball_subset_closedBall hball
  have h₁ : g₁ ((x, x), 0) u = 0 := by
    obtain ⟨hm, ht⟩ := hlim (fun e => (e, 0)) (by fun_prop) rfl
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine tendsto_nhds_unique (hev hg₁ hmem ht (hm.mono fun e he => ball_subset_closedBall he))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [hm, self_mem_nhdsWithin] with e he he0
    exact (((apply_axis_of_quadrants hg₁ hg₂ hpp hmm hpm haxis he u).1 rfl
      fun i => rfl).1 he0).2.symm
  have h₂ : g₂ ((x, x), 0) u = 0 := by
    obtain ⟨hm, ht⟩ := hlim (fun e => (0, e)) (by fun_prop) rfl
      (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
    refine tendsto_nhds_unique (hev hg₂ hmem ht (hm.mono fun e he => ball_subset_closedBall he))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [hm, self_mem_nhdsWithin] with e he he0
    exact (((apply_axis_of_quadrants hg₁ hg₂ hpp hmm hpm haxis he u).2 rfl
      fun i => rfl).2 he0).2.symm
  refine ⟨h₁, h₂, abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)⟩
  rw [zero_add]
  set C := ∑ i, ‖(y i, y i)‖
  obtain ⟨r, hr, hsmall⟩ := hcross C ε hε
  obtain ⟨hm, ht⟩ := hlim (fun e => (0, e)) (by fun_prop) rfl
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  -- next to the quadrant with the remainder the difference is small on the axis
  have key : ∀ᶠ b in 𝓝[>] (0 : ℝ), |g₁ ((x, x), (0, b)) u - g₃ ((x, x), (0, b)) u| ≤ ε := by
    filter_upwards [hm, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr)]
      with b hb (hb0 : 0 < b) (hbr : b < r)
    set γ : ℝ → SquashedCoordinates k := fun a => ((x, x), (a, b))
    have hγ : Continuous γ := by fun_prop
    have hnear : ∀ᶠ a in 𝓝[<] (0 : ℝ), γ a ∈ W :=
      nhdsWithin_le_nhds (eventually_of_mem (hγ.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds hb)) fun a ha => ball_subset_closedBall ha)
    have hneg : ∀ᶠ a in 𝓝[<] (0 : ℝ), a < 0 := self_mem_nhdsWithin
    have hg : Tendsto (fun a => g₃ (γ a) u) (𝓝[<] 0) (𝓝 (g₃ (γ 0) u)) :=
      ((continuous_eval_const u).tendsto _).comp ((hg₃ _ ⟨ball_subset_closedBall hb, le_rfl,
        hb0.le⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(hγ.tendsto 0).mono_left
          nhdsWithin_le_nhds, hnear.and (hneg.mono fun a ha => ⟨ha.le, hb0.le⟩)⟩))
    have hf : Tendsto (fun a => f (γ a) u) (𝓝[<] 0) (𝓝 (f (γ 0) u)) :=
      ((haxis (x, x) b u hb0.ne').1 (ball_subset_closedBall hb) fun i => rfl).tendsto.mono_left
        nhdsWithin_le_nhds
    rw [← ((apply_axis_of_quadrants hg₁ hg₂ hpp hmm hpm haxis hb u).2 rfl fun i => rfl).1 hb0]
    refine le_of_tendsto (hf.sub hg).abs ?_
    filter_upwards [hnear, hneg, nhdsWithin_le_nhds (Ioi_mem_nhds (neg_neg_iff_pos.2 hr))]
      with a ha ha0 (har : -r < a)
    refine hsmall (x, x) a b ha ha0 hb0 ?_ u fun i => ⟨?_, 0, ?_, ?_, ?_⟩
    · simp [Prod.norm_def, abs_of_neg ha0, abs_of_pos hb0, hbr.le, hr.le]
      linarith
    · exact Finset.single_le_sum (fun i _ => norm_nonneg (y i, y i)) (Finset.mem_univ i)
    · rw [abs_zero, zero_mul]
      exact Finset.sum_nonneg fun i _ => norm_nonneg _
    · simp [hu]
      positivity
    · simp [hu]
      positivity
  have t₁ := hev hg₁ hmem ht (hm.mono fun e he => ball_subset_closedBall he)
  have t₃ := hev hg₃ ⟨hmem, le_rfl, le_rfl⟩ ht
    ((hm.and self_mem_nhdsWithin).mono fun e he =>
      ⟨ball_subset_closedBall he.1, le_rfl, le_of_lt he.2⟩)
  have h := le_of_tendsto (t₁.sub t₃).abs key
  rwa [h₁, zero_sub, abs_neg] at h

/-- **A continuous form vanishing at the diagonal is small near it**, uniformly on velocities
bounded and close to those of the second foot. -/
theorem exists_abs_apply_le_near_diagonal {s : Set (SquashedCoordinates k)} (hs : IsCompact s)
    {g : SquashedCoordinates k → (SquashedCoordinates k) [⋀^Fin q]→L[ℝ] ℝ}
    (hg : ContinuousOn g s) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ z ∈ s, ((z.1.2, z.1.2), 0) ∈ s → ∀ u : Fin q → SquashedCoordinates k,
      (∀ i, ‖u i‖ ≤ R) → g ((z.1.2, z.1.2), 0) (fun i => (((u i).1.2, (u i).1.2), 0)) = 0 →
        ‖z - ((z.1.2, z.1.2), 0)‖ ≤ δ → (∀ i, ‖u i - (((u i).1.2, (u i).1.2), 0)‖ ≤ δ) →
          |g z u| ≤ ε := by
  have hK : IsCompact (s ×ˢ closedBall (0 : Fin q → SquashedCoordinates k) |R|) :=
    hs.prod (isCompact_closedBall _ _)
  have hc : ContinuousOn (fun p : SquashedCoordinates k × (Fin q → SquashedCoordinates k) =>
      g p.1 p.2) (s ×ˢ closedBall 0 |R|) :=
    continuous_eval.comp_continuousOn
      ((hg.comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨δ / 2, half_pos hδ, fun z hz hz0 u hR h0 hzd hud => ?_⟩
  have h : dist (g z u) (g ((z.1.2, z.1.2), 0) fun i => (((u i).1.2, (u i).1.2), 0)) < ε := by
    refine hu (z, u) ⟨hz, ?_⟩ (_, _) ⟨hz0, ?_⟩ ?_
    · exact mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (abs_nonneg R)).2
        fun i => (hR i).trans (le_abs_self R))
    · refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (abs_nonneg R)).2 fun i => ?_)
      refine le_trans ?_ ((hR i).trans (le_abs_self R))
      simp only [Prod.norm_def, norm_zero, max_self]
      exact max_le (le_max_of_le_left (le_max_right _ _))
        ((norm_nonneg _).trans (le_max_of_le_left (le_max_right _ _)))
    · rw [Prod.dist_eq]
      refine (max_le (le_of_eq_of_le (dist_eq_norm _ _) hzd)
        ((dist_pi_le_iff (half_pos hδ).le).2 fun i => ?_)).trans_lt (half_lt_self hδ)
      exact le_of_eq_of_le (dist_eq_norm _ _) (hud i)
  rw [h0, Real.dist_eq, sub_zero] at h
  exact h.le

/-- **A bound on quadrants and axes**: off the corner, on velocities which keep a height zero
with the point, the form is bounded if the forms of the quadrants are. -/
theorem abs_apply_le_of_quadrants {c : EuclideanSpace ℝ (Fin k)} {r₀ ε : ℝ}
    (hg₁ : ContinuousOn g₁ (closedBall ((c, c), 0) r₀))
    (hg₂ : ContinuousOn g₂ (closedBall ((c, c), 0) r₀))
    (hpp : ∀ z ∈ closedBall ((c, c), 0) r₀, 0 < z.2.1 → 0 < z.2.2 → f z = g₁ z)
    (hmm : ∀ z ∈ closedBall ((c, c), 0) r₀, z.2.1 < 0 → z.2.2 < 0 → f z = g₂ z)
    (hpm : ∀ z ∈ closedBall ((c, c), 0) r₀, 0 < z.2.1 → z.2.2 < 0 → f z = 0)
    (haxis : IsAxisContinuous (closedBall ((c, c), 0) r₀) f)
    {z : SquashedCoordinates k} (hz : z ∈ ball ((c, c), 0) r₀) (hne : z.2.1 ≠ 0 ∨ z.2.2 ≠ 0)
    {U : Fin q → SquashedCoordinates k} (h0 : z.2.1 = 0 → ∀ i, (U i).2.1 = 0)
    (h0' : z.2.2 = 0 → ∀ i, (U i).2.2 = 0) (b₁ : |g₁ z U| ≤ ε) (b₂ : |g₂ z U| ≤ ε)
    (b₃ : z.2.1 < 0 → 0 < z.2.2 → |f z U| ≤ ε) : |f z U| ≤ ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans b₁
  have hzmem := ball_subset_closedBall hz
  have h := apply_axis_of_quadrants hg₁ hg₂ hpp hmm hpm haxis (v := z.1) (a := z.2.1)
    (b := z.2.2) hz U
  rcases lt_trichotomy z.2.1 0 with ha | ha | ha
  · rcases lt_trichotomy z.2.2 0 with hb | hb | hb
    · rwa [hmm z hzmem ha hb]
    · rwa [show f z U = g₂ z U from (h.1 hb (h0' hb)).2 ha]
    · exact b₃ ha hb
  · rcases lt_trichotomy z.2.2 0 with hb | hb | hb
    · rwa [show f z U = 0 from ((h.2 ha (h0 ha)).2 hb).1, abs_zero]
    · exact absurd hb (hne.resolve_left fun h' => h' ha)
    · rwa [show f z U = g₁ z U from (h.2 ha (h0 ha)).1 hb]
  · rcases lt_trichotomy z.2.2 0 with hb | hb | hb
    · rwa [hpm z hzmem ha hb, show (0 : SquashedCoordinates k [⋀^Fin q]→L[ℝ] ℝ) U = 0 from rfl,
        abs_zero]
    · rwa [show f z U = 0 from ((h.1 hb (h0' hb)).1 ha).1, abs_zero]
    · rwa [hpp z hzmem ha hb]

/-- Velocities scaling a pair and its heights stay tame when squashed with bounded derivative. -/
theorem isPairTame_squashed {A B C : ℝ} (hA : 1 ≤ A) (hB : |C| ≤ B ∧ A * |C| ≤ B)
    {v : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)} {h : ℝ × ℝ × ℝ} {a : ℝ × ℝ}
    (hah : ‖a‖ ≤ A * ‖h‖) (hha : ‖h‖ ≤ ‖a‖) {u : Fin q → CornerCoordinates k}
    {U : Fin q → SquashedCoordinates k} {lam : Fin q → ℝ} (hU : ∀ i, (U i).1 = (u i).1)
    (hu1 : ∀ i, ‖(u i).1‖ ≤ C) (hlam : ∀ i, |lam i| * √(‖v.1 - v.2‖ + ‖h‖) ≤ C)
    (hud : ∀ i, ‖(u i).1.1 - (u i).1.2 - lam i • (v.1 - v.2)‖ ≤ C * (‖v.1 - v.2‖ + ‖h‖))
    (hUh : ∀ i, ‖(U i).2 - lam i • a‖ ≤ A * |C| * (‖v.1 - v.2‖ + ‖h‖)) :
    IsPairTame B v (a.1, a.2, 0) fun i => ((U i).1, ((U i).2.1, (U i).2.2, 0)) := fun i => by
  obtain ⟨hC, hAC⟩ := hB
  have hn : ‖((a.1, a.2, 0) : ℝ × ℝ × ℝ)‖ = ‖a‖ := by simp [Prod.norm_def]
  have hle : ‖v.1 - v.2‖ + ‖h‖ ≤ ‖v.1 - v.2‖ + ‖a‖ := add_le_add le_rfl hha
  have hB0 : 0 ≤ B := (abs_nonneg C).trans hC
  refine ⟨?_, lam i, ?_, ?_, ?_⟩
  · show ‖(U i).1‖ ≤ B
    rw [hU i]
    exact (hu1 i).trans ((le_abs_self C).trans hC)
  · rw [hn]
    have hsA : √A ≤ A := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    have hle' : ‖v.1 - v.2‖ + ‖a‖ ≤ A * (‖v.1 - v.2‖ + ‖h‖) := by
      nlinarith [norm_nonneg (v.1 - v.2)]
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle') (abs_nonneg _)).trans ?_
    rw [Real.sqrt_mul (by linarith), mul_left_comm]
    exact (mul_le_mul hsA ((hlam i).trans (le_abs_self C)) (by positivity) (by linarith)).trans hAC
  · show ‖(U i).1.1 - (U i).1.2 - lam i • (v.1 - v.2)‖ ≤ _
    rw [hn, hU i]
    exact (hud i).trans (mul_le_mul ((le_abs_self C).trans hC) hle (by positivity) hB0)
  · rw [hn]
    refine le_of_eq_of_le ?_ ((hUh i).trans (mul_le_mul hAC hle (by positivity) hB0))
    simp [Prod.norm_def]

/-- **The form at the squashed heights has the trace zero.** -/
theorem exists_hasPairTrace_of_quadrants {c : EuclideanSpace ℝ (Fin k)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hg₁ : ContinuousOn g₁ (closedBall ((c, c), 0) r₀))
    (hg₂ : ContinuousOn g₂ (closedBall ((c, c), 0) r₀))
    (hg₃ : ContinuousOn g₃ (closedBall ((c, c), 0) r₀ ∩ {z | z.2.1 ≤ 0 ∧ 0 ≤ z.2.2}))
    (hpp : ∀ z ∈ closedBall ((c, c), 0) r₀, 0 < z.2.1 → 0 < z.2.2 → f z = g₁ z)
    (hmm : ∀ z ∈ closedBall ((c, c), 0) r₀, z.2.1 < 0 → z.2.2 < 0 → f z = g₂ z)
    (hpm : ∀ z ∈ closedBall ((c, c), 0) r₀, 0 < z.2.1 → z.2.2 < 0 → f z = 0)
    (hcross : IsCrossSmallRemainder (closedBall ((c, c), 0) r₀) f g₃)
    (haxis : IsAxisContinuous (closedBall ((c, c), 0) r₀) f)
    {D : CornerCoordinates k → (CornerCoordinates k) [⋀^Fin q]→L[ℝ] ℝ}
    (hD : ∀ v h, 0 < h.2.2 → squashHeights (v, h) ∈ closedBall ((c, c), (0 : ℝ × ℝ)) r₀ →
      ∀ u, D (v, h) u =
        f (squashHeights (v, h)) fun i => fderiv ℝ squashHeights (v, h) (u i)) :
    ∃ O ∈ 𝓝 (c, c), HasPairTrace O sideHeights (fun _ => 0) D := by
  obtain ⟨A, hA, hvel⟩ := exists_squashHeights_velocity (k := k)
  refine ⟨ball (c, c) (r₀ / 2), ball_mem_nhds _ (half_pos hr₀), fun C ε hε => ?_⟩
  set B := A * (2 * |C| + 1) + 2 * |C| + A
  have hB : |C| ≤ B ∧ A * |C| ≤ B ∧ A ≤ B := by
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [abs_nonneg C]
  have hq : IsClosed {z : SquashedCoordinates k | z.2.1 ≤ 0 ∧ 0 ≤ z.2.2} :=
    (isClosed_le (continuous_fst.comp continuous_snd) continuous_const).inter
      (isClosed_le continuous_const (continuous_snd.comp continuous_snd))
  obtain ⟨δ₁, hδ₁, hn₁⟩ := exists_abs_apply_le_near_diagonal (isCompact_closedBall _ _) hg₁ B hε
  obtain ⟨δ₂, hδ₂, hn₂⟩ := exists_abs_apply_le_near_diagonal (isCompact_closedBall _ _) hg₂ B hε
  obtain ⟨δ₃, hδ₃, hn₃⟩ := exists_abs_apply_le_near_diagonal
    ((isCompact_closedBall _ _).inter_right hq) hg₃ B (half_pos hε)
  obtain ⟨r₁, hr₁, hsmall⟩ := hcross B (ε / 2) (half_pos hε)
  set δ := min (min δ₁ δ₂) δ₃
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hδ₃
  refine ⟨min (min 1 (r₁ / A)) (min (min (δ / A) (r₀ / (4 * A))) ((δ / B) ^ 2)), by positivity,
    fun v hv h hh hw hsize u hu => ?_⟩
  set ρ := ‖v.1 - v.2‖ + ‖h‖
  simp only [le_min_iff] at hsize
  obtain ⟨⟨hρ1, hρr⟩, ⟨hρδ, hρ0⟩, hρsq⟩ := hsize
  rw [le_div_iff₀ (by positivity)] at hρr hρδ hρ0
  have hρ : 0 ≤ ρ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsqrt : B * √ρ ≤ δ := by
    rw [← le_div_iff₀' (by positivity)]
    exact Real.sqrt_le_iff.2 ⟨by positivity, hρsq⟩
  have hρsqrt : ρ ≤ √ρ := Real.le_sqrt_of_sq_le (by nlinarith)
  -- the squashed pair
  set z := squashHeights (v, h)
  have hz1 : z.1 = v := rfl
  have hzsq : ‖z.2‖ ≤ A * ‖h‖ := by
    have h0 := (hvel v h hw 0 1).2.1
    rw [map_zero, one_smul, one_smul] at h0
    simpa using h0
  have hzρ : ‖z.2‖ ≤ A * ρ :=
    hzsq.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by linarith))
  have hzball : z ∈ ball (((c, c), 0) : SquashedCoordinates k) r₀ := by
    rw [mem_ball, Prod.dist_eq]
    refine max_lt ?_ ?_
    · exact lt_of_lt_of_le (mem_ball.1 hv) (by linarith)
    · rw [dist_zero_right]
      nlinarith
  have hzmem := ball_subset_closedBall hzball
  have hv2 : dist v.2 c < r₀ := by
    have := (le_max_right _ _).trans_lt (mem_ball.1 (show v ∈ ball (c, c) (r₀ / 2) from hv))
    linarith
  have hdiag : ((z.1.2, z.1.2), (0 : ℝ × ℝ)) ∈ closedBall (((c, c), 0) : SquashedCoordinates k)
      r₀ := by
    simp [hz1, Prod.dist_eq, hv2.le]
  have hzdist : ‖z - ((z.1.2, z.1.2), 0)‖ ≤ δ := by
    refine norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨?_, ?_⟩, ?_⟩
    · show ‖v.1 - v.2‖ ≤ δ
      nlinarith [norm_nonneg h]
    · simp [hδ.le]
    · show ‖z.2 - 0‖ ≤ δ
      rw [sub_zero]
      linarith
  -- the squashed velocities
  set U : Fin q → SquashedCoordinates k := fun i => fderiv ℝ squashHeights (v, h) (u i)
  have hU : ∀ i, (U i).1 = (u i).1 ∧ (z.2.1 = 0 → (U i).2.1 = 0) ∧ (z.2.2 = 0 → (U i).2.2 = 0) :=
    fun i => ⟨(hvel v h hw (u i) 0).1, (hvel v h hw (u i) 0).2.2⟩
  choose hu1 lam hlam hud huh using hu
  have hlamρ : ∀ i, |lam i| * ρ ≤ |C| * √ρ := fun i => by
    calc |lam i| * ρ = |lam i| * √ρ * √ρ := by rw [mul_assoc, Real.mul_self_sqrt hρ]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((hlam i).trans (le_abs_self C)) (Real.sqrt_nonneg _)
  have hUh : ∀ i, ‖(U i).2 - lam i • z.2‖ ≤ A * |C| * ρ := fun i =>
    ((hvel v h hw (u i) (lam i)).2.1).trans ((mul_le_mul_of_nonneg_left
      ((huh i).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hρ)) (by linarith)).trans_eq
        (mul_assoc _ _ _).symm)
  have hU2 : ∀ i, ‖(U i).2‖ ≤ B * √ρ := fun i => by
    refine (norm_le_norm_add_norm_sub' (U i).2 (lam i • z.2)).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    refine (add_le_add (mul_le_mul_of_nonneg_left hzρ (abs_nonneg _)) (hUh i)).trans ?_
    calc |lam i| * (A * ρ) + A * |C| * ρ = A * (|lam i| * ρ) + A * |C| * ρ := by ring
      _ ≤ A * (|C| * √ρ) + A * |C| * √ρ := add_le_add
          (mul_le_mul_of_nonneg_left (hlamρ i) (by linarith))
          (mul_le_mul_of_nonneg_left hρsqrt (by positivity))
      _ ≤ B * √ρ := by
          rw [← mul_assoc, ← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          simp only [B]
          nlinarith [abs_nonneg C]
  have hUd : ∀ i, ‖(U i).1.1 - (U i).1.2‖ ≤ B * √ρ := fun i => by
    rw [(hU i).1]
    refine (norm_le_norm_add_norm_sub' _ (lam i • (v.1 - v.2))).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    refine (add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg h))
      (abs_nonneg _)) (hud i)).trans ((add_le_add (hlamρ i) ((mul_le_mul_of_nonneg_right
        (le_abs_self C) hρ).trans (mul_le_mul_of_nonneg_left hρsqrt (abs_nonneg C)))).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by simp only [B]; nlinarith [abs_nonneg C])
      (Real.sqrt_nonneg _)
  have hUB : ∀ i, ‖U i‖ ≤ B := fun i => norm_prod_le_iff.2
    ⟨((hU i).1 ▸ hu1 i).trans ((le_abs_self C).trans hB.1), (hU2 i).trans
      (mul_le_of_le_one_right (by linarith [hB.2.2]) (Real.sqrt_le_one.2 hρ1))⟩
  have hUdist : ∀ i, ‖U i - (((U i).1.2, (U i).1.2), 0)‖ ≤ δ := fun i =>
    norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨(hUd i).trans hsqrt, by simp [hδ.le]⟩,
      by simpa using (hU2 i).trans hsqrt⟩
  obtain ⟨t₁, t₂, t₃⟩ := eq_zero_of_quadrants hg₁ hg₂ hg₃ hpp hmm hpm hcross haxis (x := v.2) hv2
    fun i => (U i).1.2
  have b₁ : |g₁ z U| ≤ ε := hn₁ z hzmem hdiag U hUB t₁
    (hzdist.trans ((min_le_left _ _).trans (min_le_left _ _)))
    fun i => (hUdist i).trans ((min_le_left _ _).trans (min_le_left _ _))
  have b₂ : |g₂ z U| ≤ ε := hn₂ z hzmem hdiag U hUB t₂
    (hzdist.trans ((min_le_left _ _).trans (min_le_right _ _)))
    fun i => (hUdist i).trans ((min_le_left _ _).trans (min_le_right _ _))
  rw [hD v h hw hzmem, show (0 : EuclideanSpace ℝ (Fin k) [⋀^Fin q]→L[ℝ] ℝ)
    (fun i => (u i).1.2) = 0 from rfl, sub_zero]
  show |f z U| ≤ ε
  -- one of the heights is kept
  have hne : (z.2.1 ≠ 0 ∨ z.2.2 ≠ 0) ∧ ‖h‖ ≤ ‖z.2‖ := by
    have hkeep : ∀ a, h.2.2 < |a| → signedSquash h.2.2 a = a := fun a ha =>
      signedSquash_of_le_abs hw ha.le
    have hmax : ‖h‖ ≤ max |h.1| |h.2.1| := by
      refine norm_prod_le_iff.2 ⟨le_max_left _ _, norm_prod_le_iff.2 ⟨le_max_right _ _, ?_⟩⟩
      rw [Real.norm_eq_abs, abs_of_pos hw]
      rcases hh with h' | h'
      · exact h'.le.trans (le_max_left _ _)
      · exact h'.le.trans (le_max_right _ _)
    rcases le_or_gt |h.1| |h.2.1| with hab | hab
    · have hb : h.2.2 < |h.2.1| := hh.elim (fun h' => h'.trans_le hab) id
      have e : z.2.2 = h.2.1 := hkeep _ hb
      refine ⟨Or.inr fun h0 => by rw [e] at h0; rw [h0, abs_zero] at hb; linarith, ?_⟩
      rw [max_eq_right hab, ← e] at hmax
      exact hmax.trans (norm_snd_le z.2)
    · have ha : h.2.2 < |h.1| := hh.elim id fun h' => h'.trans hab
      have e : z.2.1 = h.1 := hkeep _ ha
      refine ⟨Or.inl fun h0 => by rw [e] at h0; rw [h0, abs_zero] at ha; linarith, ?_⟩
      rw [max_eq_left hab.le, ← e] at hmax
      exact hmax.trans (norm_fst_le z.2)
  refine abs_apply_le_of_quadrants hg₁ hg₂ hpp hmm hpm haxis hzball hne.1
    (fun ha i => (hU i).2.1 ha) (fun hb i => (hU i).2.2 hb) b₁ b₂ fun ha hb => ?_
  have b₃ : |g₃ z U| ≤ ε / 2 := hn₃ z ⟨hzmem, ha.le, hb.le⟩ ⟨hdiag, le_rfl, le_rfl⟩ U hUB t₃
    (hzdist.trans (min_le_right _ _)) fun i => (hUdist i).trans (min_le_right _ _)
  have hn : ‖((z.2.1, z.2.2, 0) : ℝ × ℝ × ℝ)‖ = ‖z.2‖ := by simp [Prod.norm_def]
  have h' : |f z U - g₃ z U| ≤ ε / 2 := by
    refine hsmall v z.2.1 z.2.2 hzmem ha hb ?_ U (isPairTame_squashed hA ⟨hB.1, hB.2.1⟩ hzsq hne.2
      (fun i => (hU i).1) hu1 hlam hud hUh)
    rw [hn]
    refine le_trans ?_ hρr
    nlinarith [norm_nonneg (v.1 - v.2)]
  linarith [abs_sub_abs_le_abs_sub (f z U) (g₃ z U)]

end QuantisationTheory.BVBFV.SeamRegularisation

end
