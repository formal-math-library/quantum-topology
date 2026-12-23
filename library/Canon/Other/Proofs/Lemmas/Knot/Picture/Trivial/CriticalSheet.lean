import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.MorseData
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.SaddlePieces
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# The sheet through a critical point over a small disc

A small circle in Morse coordinates about a non-degenerate critical point lies over a small disc,
and a small hyperbola meets the disc in two arcs, provided the projection collapses neither
diagonal: the slices at times just beside the critical one. Where the projection keeps the
tangent plane they are injectively projected.

## Main results

* `exists_circleParam`;
* `LinkCobordism.MorseData.exists_saddleArcs`, `LinkCobordism.MorseData.eventually_circle`;
* `LinkCobordism.MorseData.exists_saddleSheet`;
* `LinkCobordism.MorseData.eventually_extremumSheet`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon

/-- A circle about zero as a loop that is in the lower half plane before it is in the upper. -/
theorem exists_circleParam {κ : ℝ} (hκ : 0 < κ) :
    ∃ c : ℝ → ℝ × ℝ, Continuous c ∧ (∀ s, (c s).1 ^ 2 + (c s).2 ^ 2 = κ) ∧ c 0 = c 1 ∧
      InjOn c (Ico 0 1) ∧ (∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 = κ → w ∈ c '' Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, (c s).2 < 0 → 0 < (c u).2 → s < u := by
  set c : ℝ → ℝ × ℝ := fun s =>
    (-(√κ * Real.cos (2 * Real.pi * s)), -(√κ * Real.sin (2 * Real.pi * s)))
  have hk : 0 < √κ := Real.sqrt_pos.2 hκ
  refine ⟨c, by fun_prop, fun s => ?_, by simp [c], fun a ha b hb hab => ?_, fun w hw => ?_,
    fun s hs u hu h₁ h₂ => ?_⟩
  · simp only [c, neg_sq, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, Real.sq_sqrt hκ.le, mul_one]
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hab
    simp only [c, neg_inj] at h₁ h₂
    have hang := Real.Angle.cos_sin_inj (mul_left_cancel₀ hk.ne' h₁) (mul_left_cancel₀ hk.ne' h₂)
    obtain ⟨k, hk'⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
    have hab : a - b = k := by
      have : 2 * Real.pi * (a - b) = 2 * Real.pi * k := by rw [← hk']; ring
      exact mul_left_cancel₀ (by positivity) this
    have h1 : |(k : ℝ)| < 1 := by
      rw [← hab, abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [this, Int.cast_zero, sub_eq_zero] at hab
    exact hab
  · obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, -w = (√κ * Real.cos θ, √κ * Real.sin θ) := by
      refine ⟨(⟨-w.1, -w.2⟩ : ℂ).arg, ?_⟩
      have hn : ‖(⟨-w.1, -w.2⟩ : ℂ)‖ = √κ := by
        rw [Complex.norm_def, Complex.normSq_mk, ← hw]; ring_nf
      rw [← hn, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
      rfl
    refine ⟨Int.fract (θ / (2 * Real.pi)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    rw [← neg_neg w, hθ]
    simp only [c, Int.fract, mul_sub, mul_div_cancel₀ θ (by positivity : 2 * Real.pi ≠ 0)]
    rw [mul_comm (2 * Real.pi) (⌊θ / (2 * Real.pi)⌋ : ℝ), Real.cos_sub_int_mul_two_pi,
      Real.sin_sub_int_mul_two_pi]
    rfl
  · -- the sine is positive only before one half and negative only after it
    simp only [c, neg_neg_iff_pos, neg_pos] at h₁ h₂
    replace h₁ := pos_of_mul_pos_right h₁ hk.le
    replace h₂ := neg_of_mul_neg_right h₂ hk.le
    by_contra! hus
    by_cases hs2 : s ≤ 1 / 2
    · exact absurd (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hu.1, Real.pi_pos])
        (by nlinarith [Real.pi_pos])) (not_le.2 h₂)
    · rw [← Real.sin_sub_two_pi] at h₁
      exact absurd (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [hs.2, Real.pi_pos])
        (by nlinarith [Real.pi_pos])) (not_le.2 h₁)

end Canon

namespace Canon.LinkCobordism.MorseData

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {p : SpaceTime} (D : T.MorseData p)

/-- Where the projection collapses neither diagonal a small hyperbola with real first axis in the
coordinates meets a small disc in two arcs, one on either side, each parametrised with increasing
second coordinate. -/
theorem exists_saddleArcs
    (hdir : ∀ e : ℝ, e = 1 ∨ e = -1 →
      (fderiv ℝ D.map 0 (1, e) 0, fderiv ℝ D.map 0 (1, e) 1) ≠ (0 : ℝ × ℝ))
    {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝 0) :
    ∃ W ∈ 𝓝 (0 : ℝ × ℝ), W ⊆ V ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      ∃ c : Bool → ℝ → ℝ × ℝ, (∀ b, Continuous (c b)) ∧
        (∀ w ∈ W, w.1 ^ 2 - w.2 ^ 2 = κ → shadowPoint (D.point w) ∈ roundDisc (shadowPoint p) r →
          w ∈ ⋃ b, c b '' Icc 0 1) ∧
        (∀ b, ∀ s ∈ Icc (0 : ℝ) 1, c b s ∈ V ∧ (c b s).1 ^ 2 - (c b s).2 ^ 2 = κ ∧
          shadowPoint (D.point (c b s)) ∈ roundDisc (shadowPoint p) r) ∧
        (∀ b, ∀ s ∈ ({0, 1} : Set ℝ), distSq (shadowPoint p) (D.map (c b s)) = r ^ 2) ∧
        (∀ s u, (c false s).1 < 0 ∧ 0 < (c true u).1) ∧
        (∀ b, StrictMono fun s => (c b s).2) ∧
        ∀ b, (c b 0).2 < 0 ∧ 0 < (c b 1).2 := by
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.mem_nhds_iff.1 hV
  set x := shadowPoint p
  have hx : ∀ {E : T.MorseData p}, (E.map 0 0, E.map 0 1) = x := fun {E} => by
    rw [E.map_apply_zero]; rfl
  have hflip : ∀ e : ℝ, e = 1 ∨ e = -1 →
      (fderiv ℝ D.flip.map 0 (1, e) 0, fderiv ℝ D.flip.map 0 (1, e) 1) ≠ (0 : ℝ × ℝ) := by
    intro e he h
    refine hdir (-e) (by rcases he with rfl | rfl <;> simp) ?_
    rw [fderiv_flip, show ((-1 : ℝ), e) = -((1 : ℝ), -e) by simp, map_neg] at h
    simpa using h
  have h2 : ∀ {E : T.MorseData p}, ContDiffAt ℝ 2 E.map 0 := fun {E} =>
    E.smooth.self_of_nhds.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨η₁, hη₁, harc₁⟩ := eventually_saddle_arc (h2 (E := D)) hx
    (hdir 1 (.inl rfl)) (hdir (-1) (.inr rfl)) (half_pos hρ₀)
  obtain ⟨η₂, hη₂, harc₂⟩ := eventually_saddle_arc (h2 (E := D.flip)) hx
    (hflip 1 (.inl rfl)) (hflip (-1) (.inr rfl)) (half_pos hρ₀)
  refine ⟨Metric.ball 0 ρ₀ ∩ {w | |w.2| ≤ min η₁ η₂}, inter_mem (Metric.ball_mem_nhds _ hρ₀) ?_,
    fun w hw => hball hw.1, ?_⟩
  · exact (continuous_snd.abs.tendsto' (0 : ℝ × ℝ) 0 (by simp)).eventually
      (Iic_mem_nhds (lt_min hη₁.1 hη₂.1))
  filter_upwards [harc₁, harc₂] with r hr₁ hr₂
  have hsmall : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ < (ρ₀ / 2) ^ 2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [hr₁, hr₂, hsmall, self_mem_nhdsWithin] with κ h₁ h₂ hκ₁ hκ
  replace hκ : 0 < κ := hκ
  obtain ⟨S₁, S₂, hS₁, hS₁0, hS₂0, hS₂, hr1, hr2, hset, -⟩ := h₁
  obtain ⟨R₁, R₂, hR₁, hR₁0, hR₂0, hR₂, hq1, hq2, hset', -⟩ := h₂
  -- the coordinates of the two arcs
  let lo : Bool → ℝ := fun b => if b then S₁ else R₁
  let hi : Bool → ℝ := fun b => if b then S₂ else R₂
  let par : Bool → ℝ → ℝ := fun b s => lo b + s * (hi b - lo b)
  let co : Bool → ℝ → ℝ × ℝ := fun b s =>
    ((if b then 1 else -1) * √(κ + par b s ^ 2), par b s)
  have hlt : ∀ b, lo b < hi b := fun b => by cases b <;> simp [lo, hi] <;> linarith
  have hpar : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, par b s ∈ Icc (lo b) (hi b) := fun b s hs => by
    constructor <;> simp only [par] <;> nlinarith [hs.1, hs.2, hlt b]
  have hparI : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, |par b s| ≤ ρ₀ / 2 := fun b s hs => by
    have h := hpar b s hs
    cases b <;> simp [lo, hi] at h <;> rw [abs_le] <;>
      constructor <;> linarith [hη₁.2, hη₂.2]
  have hco : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, co b s ∈ Metric.ball (0 : ℝ × ℝ) ρ₀ := fun b s hs => by
    have hp := hparI b s hs
    have hsq : √(κ + par b s ^ 2) < ρ₀ := by
      rw [Real.sqrt_lt (by positivity) hρ₀.le]
      have := sq_le_sq' (abs_le.1 hp).1 (abs_le.1 hp).2
      nlinarith
    rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_lt ?_ (hp.trans_lt (half_lt_self hρ₀))
    cases b <;> simp [co, abs_of_nonneg (Real.sqrt_nonneg _), hsq]
  have hquad : ∀ b s, (co b s).1 ^ 2 - (co b s).2 ^ 2 = κ := fun b s => by
    cases b <;> simp [co, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ κ + par _ s ^ 2)]
  have hdist : ∀ (b : Bool) (η : ℝ), distSq x (D.map ((if b then 1 else -1) * √(κ + η ^ 2), η)) =
      distSq x (if b then D.map (√(κ + η ^ 2), η) else D.flip.map (√(κ + η ^ 2), η)) :=
    fun b η => by
    cases b <;> simp
  have hpos : ∀ b s, 0 < √(κ + par b s ^ 2) := fun b s => Real.sqrt_pos.2 (by positivity)
  refine ⟨co, fun b => by fun_prop, ?_, fun b s hs => ⟨hball (hco b s hs), hquad b s, ?_⟩,
    fun b s hs => ?_, fun s u => ⟨by simpa [co] using hpos false s,
      by simpa [co] using hpos true u⟩, fun b s u hsu => by
    simp only [co, par]; nlinarith [hlt b], fun b => by
    cases b <;> simp [co, par, lo, hi] <;> constructor <;> linarith⟩
  · intro w hw hwκ hwd
    obtain ⟨-, hw2⟩ := hw
    replace hw2 : |w.2| ≤ min η₁ η₂ := hw2
    have hw1 : |w.1| = √(κ + w.2 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; congr 1; linarith
    have hmem : w.2 ∈ Icc (lo (decide (0 ≤ w.1))) (hi (decide (0 ≤ w.1))) := by
      by_cases h : 0 ≤ w.1
      · rw [abs_of_nonneg h] at hw1
        have hin : w.2 ∈ {η ∈ Icc (-η₁) η₁ | distSq x (D.map (√(κ + η ^ 2), η)) ≤ r ^ 2} :=
          ⟨abs_le.1 (hw2.trans (min_le_left _ _)), by rw [← hw1]; exact hwd⟩
        rw [hset] at hin
        simpa [lo, hi, h] using hin
      · rw [abs_of_neg (not_le.1 h)] at hw1
        have hin : w.2 ∈ {η ∈ Icc (-η₂) η₂ | distSq x (D.flip.map (√(κ + η ^ 2), η)) ≤ r ^ 2} :=
          ⟨abs_le.1 (hw2.trans (min_le_right _ _)), by
            rw [flip_map, show (-(√(κ + w.2 ^ 2)), w.2) = w from Prod.ext (by linarith) rfl]
            exact hwd⟩
        rw [hset'] at hin
        simpa [lo, hi, h] using hin
    set b := decide (0 ≤ w.1)
    have := hlt b
    refine mem_iUnion.2 ⟨b, (w.2 - lo b) / (hi b - lo b),
      ⟨div_nonneg (by linarith [hmem.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hmem.2])⟩, ?_⟩
    have hp : par b ((w.2 - lo b) / (hi b - lo b)) = w.2 := by
      simp only [par, div_mul_cancel₀ _ (by linarith : hi b - lo b ≠ 0)]; ring
    simp only [co, hp]
    refine Prod.ext ?_ rfl
    simp only [← hw1]
    by_cases h : 0 ≤ w.1
    · simp [b, h, abs_of_nonneg h]
    · simp [b, h, abs_of_neg (not_le.1 h)]
  · have h := hpar b s hs
    show distSq x (D.map (co b s)) ≤ r ^ 2
    simp only [co, hdist]
    cases b
    · exact (hset'.symm.subset h).2
    · exact (hset.symm.subset h).2
  · show distSq x (D.map (co b s)) = r ^ 2
    simp only [co, hdist]
    rcases hs with rfl | rfl <;> cases b <;> simp [par, lo, hi] <;> assumption

/-- A small circle in the coordinates lies over a small disc. -/
theorem eventually_circle {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 = κ →
      w ∈ V ∧ shadowPoint (D.point w) ∈ roundDisc (shadowPoint p) r := by
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hc : ContinuousAt (fun w => distSq (shadowPoint p) (D.map w)) 0 := by
    have := D.smooth.self_of_nhds.continuousAt
    unfold distSq
    fun_prop
  have hnear : ∀ᶠ w in 𝓝 (0 : ℝ × ℝ), w ∈ V ∧ distSq (shadowPoint p) (D.map w) ≤ r ^ 2 :=
    (eventually_mem_set.2 hV).and (hc.eventually (ge_mem_nhds
      (show distSq (shadowPoint p) (D.map 0) < r ^ 2 by
        rw [D.map_apply_zero]; simpa [distSq, shadowPoint] using by positivity)))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  filter_upwards [Ioo_mem_nhdsGT (pow_pos hρ 2)] with κ hκ w hw
  refine hball w ?_
  rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_lt (abs_lt_of_sq_lt_sq (by nlinarith [hκ.2, sq_nonneg w.2]) hρ.le)
    (abs_lt_of_sq_lt_sq (by nlinarith [hκ.2, sq_nonneg w.1]) hρ.le)

/-- A small hyperbola with real first axis in the coordinates meets a small disc in two arcs,
jointly injective in the projection. -/
theorem exists_saddleSheet
    (hv : ∀ u, (fderiv ℝ D.map 0 u 0, fderiv ℝ D.map 0 u 1) = (0 : ℝ × ℝ) → u = 0)
    {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝 0) :
    ∃ W ∈ 𝓝 (0 : ℝ × ℝ), W ⊆ V ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      ∃ γ : Bool → ℝ → EuclideanSpace ℝ (Fin 3),
        (∀ w ∈ W, w.1 ^ 2 - w.2 ^ 2 = κ → shadowPoint (D.point w) ∈ roundDisc (shadowPoint p) r →
          D.map w ∈ ⋃ b, γ b '' Icc 0 1) ∧
        (∀ b, ContinuousOn (γ b) (Icc 0 1)) ∧
        (∀ b, ∀ s ∈ Icc (0 : ℝ) 1, ∃ w ∈ V, w.1 ^ 2 - w.2 ^ 2 = κ ∧ γ b s = D.map w ∧
          shadowPoint (D.point w) ∈ roundDisc (shadowPoint p) r) ∧
        (∀ b, ∀ s ∈ ({0, 1} : Set ℝ),
          (γ b s 0 - p.1 0) ^ 2 + (γ b s 1 - p.1 1) ^ 2 = r ^ 2) ∧
        (∀ b b', ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
          (γ b s 0, γ b s 1) = (γ b' u 0, γ b' u 1) → b = b' ∧ s = u) ∧
        ∃ c : Bool → ℝ → ℝ × ℝ,
          (∀ b, ∀ s ∈ Icc (0 : ℝ) 1, γ b s = D.map (c b s) ∧ c b s ∈ V ∧
            (c b s).1 ^ 2 - (c b s).2 ^ 2 = κ) ∧
          (∀ s u, (c false s).1 < 0 ∧ 0 < (c true u).1) ∧
          ∀ b, (c b 0).2 < 0 ∧ 0 < (c b 1).2 := by
  obtain ⟨N, hN, hNinj, -⟩ := D.exists_projection_injective hv
  obtain ⟨W, hW, hWV, harcs⟩ := D.exists_saddleArcs (fun e _ h => by simpa using hv (1, e) h)
    (inter_mem (inter_mem hV hN) D.smooth)
  refine ⟨W, hW, fun w hw => (hWV hw).1.1, harcs.mono fun r hr => hr.mono ?_⟩
  rintro κ ⟨c, hc, hcov, hpt, hrim, hsgn, hmono, hends⟩
  refine ⟨fun b s => D.map (c b s), fun w hw hq hd => ?_, fun b s hs => ?_,
    fun b s hs => ⟨c b s, (hpt b s hs).1.1.1, (hpt b s hs).2.1, rfl, (hpt b s hs).2.2⟩, hrim,
    fun b b' s hs u hu he => ?_,
    c, fun b s hs => ⟨rfl, (hpt b s hs).1.1.1, (hpt b s hs).2.1⟩, hsgn, hends⟩
  · obtain ⟨b, s, hs, rfl⟩ := mem_iUnion.1 (hcov w hw hq hd)
    exact mem_iUnion.2 ⟨b, s, hs, rfl⟩
  · exact ((show ContDiffAt ℝ ∞ D.map (c b s) from (hpt b s hs).1.2).continuousAt.comp
      (hc b).continuousAt).continuousWithinAt
  · have h := hNinj (hpt b s hs).1.1.2 (hpt b' u hu).1.1.2 he
    obtain rfl : b = b' := by
      have h₁ := hsgn s u
      have h₂ := hsgn u s
      have := congrArg Prod.fst h
      cases b <;> cases b' <;> first | rfl | linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    exact ⟨rfl, (hmono b).injective (congrArg Prod.snd h)⟩

/-- A small circle in the coordinates lies over a small disc and projects injectively. -/
theorem eventually_extremumSheet
    (hv : ∀ u, (fderiv ℝ D.map 0 u 0, fderiv ℝ D.map 0 u 1) = (0 : ℝ × ℝ) → u = 0)
    {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 = κ → D.map w ∈ γ '' Icc 0 1) ∧
      ContinuousOn γ (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∃ w ∈ V, w.1 ^ 2 + w.2 ^ 2 = κ ∧ γ s = D.map w ∧
        shadowPoint (D.point w) ∈ roundDisc (shadowPoint p) r) ∧
      γ 0 = γ 1 ∧ InjOn (fun s => (γ s 0, γ s 1)) (Ico 0 1) := by
  obtain ⟨N, hN, hNinj, -⟩ := D.exists_projection_injective hv
  filter_upwards [D.eventually_circle (inter_mem (inter_mem hV hN) D.smooth)] with r hr
  filter_upwards [hr, self_mem_nhdsWithin] with κ hw (hκ : 0 < κ)
  obtain ⟨c, hc, hq, h01, hinj, hsurj, -⟩ := exists_circleParam hκ
  refine ⟨fun s => D.map (c s), fun w hwq => ?_, fun s _ =>
    ((show ContDiffAt ℝ ∞ D.map (c s) from (hw _ (hq s)).1.2).continuousAt.comp
      hc.continuousAt).continuousWithinAt,
    fun s _ => ⟨c s, (hw _ (hq s)).1.1.1, hq s, rfl, (hw _ (hq s)).2⟩, congrArg D.map h01,
    fun a ha b hb he => hinj ha hb (hNinj (hw _ (hq a)).1.1.2 (hw _ (hq b)).1.1.2 he)⟩
  obtain ⟨s, hs, rfl⟩ := hsurj w hwq
  exact ⟨s, hs, rfl⟩

end Canon.LinkCobordism.MorseData
