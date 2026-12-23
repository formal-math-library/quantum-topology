/-
A weight and its entropy bound through one surgery.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.LocalEntropySurgery.Extension
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.LocalEntropySurgery.Localisation

/-!
# The weight through a surgery

A weight `k` of age `t` before the surgery is kept where a coordinate `s` along the horns is at
most `2N + 1`, and is continued over the caps through `2√t √(-log k)`, which is `1`-Lipschitz.
The new weight has every smaller age, and a weighted bound below `-|C| - 8` loses at most
`(b R₀ + 2) Λ² R₀² h⁴` at every scale in `(0, b]`, once `R₀` is large against the age.

* `Riemannian.Surgery.Stage.WeightedEntropyGe`: the bound on a stage.
* `Riemannian.Surgery.IsHornCoordinate`: what is asked of the coordinate.
* `Riemannian.Surgery.exists_weight_of_isSurgery`: the step.
-/

open scoped Manifold ContDiff Topology
open Bundle Set MeasureTheory Filter Metric

noncomputable section

namespace Riemannian

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The chain rule for the squared gradient, at one point. -/
theorem gradInner_self_comp_of_hasDerivAt {F : ℝ → ℝ} {d : ℝ} {s : M → ℝ}
    (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ s) {x : M} (hF : HasDerivAt F d (s x)) :
    gradInner g (fun z => F (s z)) (fun z => F (s z)) x = d ^ 2 * gradInner g s s x := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hy : chartPt x ∈ c.target := c.map_source (mem_chart_source _ x)
  have hl : c.symm (chartPt x) = x := c.left_inv (mem_chart_source _ x)
  refine Coord.gradInner_of_pd_eq fun i => ?_
  exact Coord.pd_comp_hasDerivAt (φ := F) (Coord.differentiableAt_of_contDiffOn c.open_target
    (contDiffOn_comp_symm (chart_mem_atlas _ x) hs) hy) (by rwa [Function.comp_apply, hl]) i

variable {g}

/-- A weight of age `t` has `√(-log h)` Lipschitz with the constant `1 / (2√t)`. -/
theorem IsEntropyWeight.gradInner_sqrt_neg_log_le {t c : ℝ} {h : M → ℝ}
    (hh : IsEntropyWeight g t c h) (hc : 0 < c) (ht : 0 < t) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun z => √(-Real.log (h z))) ∧
      ∀ x, gradInner g (fun z => √(-Real.log (h z))) (fun z => √(-Real.log (h z))) x ≤
        (1 / (2 * √t)) ^ 2 := by
  have h0 : ∀ y, 0 < h y := fun y => hc.trans_le (hh.le_apply y)
  have hlog : ∀ y, 0 < -Real.log (h y) := fun y =>
    neg_pos.2 (Real.log_neg (h0 y) ((hh.apply_le y).trans_lt (by norm_num)))
  refine ⟨fun y => ((Real.contDiffAt_log.2 (h0 y).ne').neg.sqrt (hlog y).ne').comp_contMDiffAt
    (hh.contMDiff y), fun x => ?_⟩
  have hd : HasDerivAt (fun r => √(-Real.log r)) (-(h x)⁻¹ / (2 * √(-Real.log (h x)))) (h x) :=
    (Real.hasDerivAt_log (h0 x).ne').neg.sqrt (hlog x).ne'
  rw [gradInner_self_comp_of_hasDerivAt g hh.contMDiff hd]
  have e : (-(h x)⁻¹ / (2 * √(-Real.log (h x)))) ^ 2 =
      1 / (4 * (h x ^ 2 * -Real.log (h x))) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (hlog x).le]
    field_simp
    ring
  rw [e, div_pow, one_pow, mul_pow, Real.sq_sqrt ht.le, div_mul_eq_mul_div,
    div_le_div_iff₀ (mul_pos four_pos (mul_pos (pow_pos (h0 x) 2) (hlog x))) (by positivity)]
  linarith [hh.gradient x]

/-- A weight has every smaller age. -/
theorem IsEntropyWeight.of_age_le {t t' c : ℝ} {h : M → ℝ} (hh : IsEntropyWeight g t c h)
    (hle : t' ≤ t) : IsEntropyWeight g t' c h :=
  ⟨hh.contMDiff, hh.le_apply, hh.apply_le, fun x =>
    (mul_le_mul_of_nonneg_right hle (gradInner_self_nonneg g h x)).trans (hh.gradient x)⟩

end Global

namespace Surgery

open Coord (Space)

universe u

/-- A weighted bound of the entropy of the metric of a stage at the time `t`. -/
def Stage.WeightedEntropyGe (S : Stage.{u}) (t τ : ℝ) (h : S.space.carrier → ℝ) (μ : ℝ) : Prop :=
  ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier],
    Global.WeightedEntropyGe (S.metric t) τ h μ

/-- A smaller bound holds as well. -/
theorem Stage.WeightedEntropyGe.mono {S : Stage.{u}} {t τ μ μ' : ℝ} {h : S.space.carrier → ℝ}
    (hP : S.WeightedEntropyGe t τ h μ) (hle : μ' ≤ μ) : S.WeightedEntropyGe t τ h μ' :=
  Global.WeightedEntropyGe.mono hP hle

/-- A coordinate along the horns of a surgery at the scale `τ`: beyond the level `2j` the entropy
gains `τ R₀ ρ^j / 2 - C`, the level `2N + 1` is above the curvature `h⁻² / Λ`, below it are only
old points, all those of curvature below `R₀ ρ^N` among them, and the caps lie beyond it. -/
structure IsHornCoordinate (P : SurgeryParams) (A B : Stage.{u})
    (old : OpenPartialHomeomorph B.space.carrier A.space.carrier) (C Λ ρ R₀ τ : ℝ) (N : ℕ)
    (s : B.space.carrier → ℝ) : Prop where
  /-- The coordinate is smooth. -/
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s
  /-- Up to the level `2N + 1` there are only old points. -/
  subset_source : {x | s x ≤ 2 * N + 1} ⊆ old.source
  /-- The top is at the scale of the necks. -/
  top : (P.h ^ 2)⁻¹ ≤ Λ * (R₀ * ρ ^ N)
  /-- Its gradient is small against the curvature. -/
  gradient : ∀ j ≤ N, ∀ x, 2 * (j : ℝ) < s x → s x < 2 * j + 1 →
    32 * angleSpeed * Global.gradInner (B.metric B.start) s s x ≤ R₀ * ρ ^ j
  /-- The gain of the entropy. -/
  gain : ∀ [MeasurableSpace B.space.carrier] [BorelSpace B.space.carrier], ∀ j ≤ N,
    ∀ v : B.space.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v →
      (∀ x, s x ≤ 2 * (j : ℝ) → v x = 0) →
      (τ * R₀ * ρ ^ j / 2 - C) *
          (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure (B.metric B.start))) +
        Real.negMulLog (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure (B.metric B.start))) ≤
          Global.entropySq (B.metric B.start) τ v
  /-- Old points of curvature below the top stay below it. -/
  le_of_scal_lt : ∀ x ∈ old.source,
    Global.scal (B.metric B.start) x < R₀ * ρ ^ N → s x ≤ 2 * N + 1
  /-- The caps lie beyond it. -/
  lt_of_cap : ∀ (Q : ℝ) (ψ : Space 3 → B.space.carrier), (P.h ^ 2)⁻¹ / 2 ≤ Q →
    IsSurgeryCap (B.metric B.start) P.δ Q ψ →
      ∀ z ∈ closedBall (0 : Space 3) capRadius, 2 * (N : ℝ) + 1 < s (ψ z)

/-- The levels from `k` on are a coordinate at the foot `R₀ ρ^k`. -/
theorem IsHornCoordinate.shift {P : SurgeryParams} {A B : Stage.{u}}
    {old : OpenPartialHomeomorph B.space.carrier A.space.carrier} {C Λ ρ R₀ τ : ℝ} {N : ℕ}
    {s : B.space.carrier → ℝ} (hs : IsHornCoordinate P A B old C Λ ρ R₀ τ N s) {k : ℕ}
    (hk : k ≤ N) :
    IsHornCoordinate P A B old C Λ ρ (R₀ * ρ ^ k) τ (N - k) (fun x => s x - 2 * k) := by
  have hN : ((N - k : ℕ) : ℝ) = N - k := Nat.cast_sub hk
  have hρ : R₀ * ρ ^ k * ρ ^ (N - k) = R₀ * ρ ^ N := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
  refine ⟨hs.contMDiff.sub contMDiff_const, fun x hx => hs.subset_source ?_,
    by rw [hρ]; exact hs.top, fun j hj x h1 h2 => ?_, fun j hj v hv hv0 => ?_, fun x hx hR => ?_, fun Q ψ hQ hcap z hz => ?_⟩
  · simp only [mem_setOf_eq, hN] at hx ⊢
    linarith
  · have hd : HasDerivAt (fun r : ℝ => r - 2 * (k : ℝ)) 1 (s x) :=
      (hasDerivAt_id' (s x)).sub_const _
    rw [Global.gradInner_self_comp_of_hasDerivAt _ hs.contMDiff hd, one_pow, one_mul,
      mul_assoc R₀, ← pow_add]
    refine hs.gradient (k + j) (by omega) x ?_ ?_ <;> · push_cast; linarith
  · rw [show τ * (R₀ * ρ ^ k) * ρ ^ j = τ * R₀ * ρ ^ (k + j) by ring]
    exact hs.gain (k + j) (by omega) v hv fun x hx => hv0 x (by push_cast at hx; linarith)
  · rw [hρ] at hR
    rw [hN]
    linarith [hs.le_of_scal_lt x hx hR]
  · rw [hN]
    linarith [hs.lt_of_cap Q ψ hQ hcap z hz]

/-- **The weight through a surgery.** -/
theorem exists_weight_of_isSurgery : ∃ δ₀ > (0 : ℝ), ∀ {P : SurgeryParams} {A B : Stage.{u}}
    {old : OpenPartialHomeomorph B.space.carrier A.space.carrier}, IsSurgery P A B old →
    0 < P.h → 0 < P.δ → P.δ ≤ δ₀ →
    ∀ {C Λ ρ R₀ b τ μ c age age' : ℝ} {N : ℕ} {s : B.space.carrier → ℝ},
      1 ≤ ρ → ρ ^ 3 ≤ 2 → 0 ≤ R₀ → τ ∈ Ioc 0 b → μ ≤ -|C| - 8 → 0 < c → c ≤ 3 / 4 →
      0 < age' → age' < age → C + (b / age' + 1) / c + 4 ≤ age' * R₀ / 4 →
      IsHornCoordinate P A B old C Λ ρ R₀ τ N s →
      ∀ {k : A.space.carrier → ℝ}, Global.IsEntropyWeight (A.metric A.finish) age c k →
        A.WeightedEntropyGe A.finish τ k μ →
        ∃ h, Global.IsEntropyWeight (B.metric B.start) age' c h ∧
          (∀ x ∈ old.source, Global.scal (B.metric B.start) x < R₀ * ρ ^ N → h x = k (old x)) ∧
          B.WeightedEntropyGe B.start τ h (μ - (b * R₀ + 2) * Λ ^ 2 * R₀ ^ 2 * P.h ^ 4) := by
  obtain ⟨δ₀, hδ₀, hext⟩ := exists_contMDiff_extension_of_surgeryCaps
  refine ⟨δ₀, hδ₀, fun {P A B old} hsurg hh hδ hδ' {C Λ ρ R₀ b τ μ c age age' N s} hρ hρ3 hR₀ hτ
    hμ hc hc' ha' haa hbig hs {k} hk hP => ?_⟩
  have ha : 0 < age := ha'.trans haa
  have hk0 : ∀ y, 0 < k y := fun y => hc.trans_le (hk.le_apply y)
  have hlog : ∀ y, 0 < -Real.log (k y) := fun y =>
    neg_pos.2 (Real.log_neg (hk0 y) ((hk.apply_le y).trans_lt (by norm_num)))
  -- the slope one function before the surgery
  set V : A.space.carrier → ℝ := fun y => 2 * √age * √(-Real.log (k y)) with hVdef
  obtain ⟨hroot, hrootg⟩ := hk.gradInner_sqrt_neg_log_le hc ha
  have hVs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ V := contMDiff_const.mul hroot
  have hVg : ∀ y, Global.gradInner (A.metric A.finish) V V y ≤ 1 := fun y => by
    rw [hVdef, Global.gradInner_const_mul_self _ hroot]
    refine (mul_le_mul_of_nonneg_left (hrootg y) (sq_nonneg _)).trans_eq ?_
    rw [← mul_pow, mul_one_div_cancel (by positivity), one_pow]
  -- its extension over the caps
  set lo := 2 * √age * √(-Real.log (3 / 4)) with hlo_def
  set hi := 2 * √age * √(-Real.log c) with hhi_def
  have hlo0 : 0 ≤ lo := by positivity
  have hlh : lo ≤ hi := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (neg_le_neg (Real.log_le_log hc hc'))) (by positivity)
  have hVr : ∀ y, V y ∈ Icc lo hi := fun y =>
    ⟨mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (neg_le_neg
      (Real.log_le_log (hk0 y) (hk.apply_le y)))) (by positivity),
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (neg_le_neg
      (Real.log_le_log hc (hk.le_apply y)))) (by positivity)⟩
  set F : Set B.space.carrier := {x | s x ≤ 2 * N + 1} with hFdef
  have hF : IsClosed F := isClosed_le hs.contMDiff.continuous continuous_const
  have hζ : 0 < age / age' - 1 := by rw [sub_pos, one_lt_div ha']; exact haa
  obtain ⟨w, hw, hwv, hwr, hwg⟩ := hext (B.metric B.start) hδ hδ' old.source F old.open_source hF
    hs.subset_source (fun x hx => by
      obtain ⟨Q, ψ, φ, hQ, -, hcap, hxψ, -, -, hshell⟩ := hsurg.exists_cap x hx
      refine ⟨Q, ψ, lt_of_lt_of_le (by positivity) hQ, hcap, hxψ,
        fun z hz h1 => (hshell z hz h1).1, disjoint_right.2 ?_⟩
      rintro _ ⟨z, hz, rfl⟩ hzF
      exact absurd hzF (not_le.2 (hs.lt_of_cap Q ψ hQ hcap z hz)))
    (V ∘ old) lo hi hlh (hVs.comp_contMDiffOn hsurg.contMDiffOn_old)
    (fun x hx => by
      rw [Global.gradInner_comp_eq hsurg.contMDiffOn_old hsurg.isometry hx
        ((hVs _).of_le (WithTop.coe_le_coe.2 le_top)) (EventuallyEq.refl _ _)]
      exact hVg _)
    (fun x _ => hVr _) _ hζ
  -- the weight after the surgery
  set h : B.space.carrier → ℝ := fun x => Real.exp (-(w x ^ 2) / (4 * age)) with hhdef
  have hhs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h := fun x => by
    have h1 : ContDiff ℝ ∞ fun r : ℝ => Real.exp (-(r ^ 2) / (4 * age)) := by fun_prop
    exact h1.contDiffAt.comp_contMDiffAt (hw x)
  have hexp : ∀ q : ℝ, 0 < q → q ≤ 1 →
      Real.exp (-((2 * √age * √(-Real.log q)) ^ 2) / (4 * age)) = q := fun q hq hq1 => by
    rw [mul_pow, mul_pow, Real.sq_sqrt ha.le,
      Real.sq_sqrt (neg_nonneg.2 (Real.log_nonpos hq.le hq1))]
    rw [show -(2 ^ 2 * age * -Real.log q) / (4 * age) = Real.log q by field_simp; ring,
      Real.exp_log hq]
  have hhlow : ∀ x, c ≤ h x := fun x => by
    rw [← hexp c hc (hc'.trans (by norm_num))]
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity))
    exact pow_le_pow_left₀ (hlo0.trans (hwr x).1) (hwr x).2 2
  have hhup : ∀ x, h x ≤ 3 / 4 := fun x => by
    rw [← hexp (3 / 4) (by norm_num) (by norm_num)]
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity))
    exact pow_le_pow_left₀ hlo0 (hwr x).1 2
  have hh0 : ∀ x, 0 < h x := fun x => Real.exp_pos _
  have hwt : Global.IsEntropyWeight (B.metric B.start) age' c h := ⟨hhs, hhlow, hhup, fun x => by
    have hd : HasDerivAt (fun r : ℝ => Real.exp (-(r ^ 2) / (4 * age)))
        (h x * (-(2 * w x) / (4 * age))) (w x) := by
      simpa [hhdef] using (((hasDerivAt_pow 2 (w x)).neg).div_const (4 * age)).exp
    rw [hhdef, Global.gradInner_self_comp_of_hasDerivAt _ hw hd, Real.log_exp]
    have h2 : age' * Global.gradInner (B.metric B.start) w w x ≤ age := by
      have := mul_le_mul_of_nonneg_left (hwg x) ha'.le
      rwa [show age' * (1 + (age / age' - 1)) = age by field_simp; ring] at this
    have h3 : 0 ≤ h x ^ 2 * w x ^ 2 / (4 * age ^ 2) := by positivity
    have := mul_le_mul_of_nonneg_left h2 h3
    rw [show h x ^ 2 * w x ^ 2 / (4 * age ^ 2) * age = h x ^ 2 * w x ^ 2 / (4 * age) by
      field_simp] at this
    simp only [hhdef] at this ⊢
    linear_combination this⟩
  have hagree : ∀ x, s x ≤ 2 * N + 1 → h =ᶠ[𝓝 x] k ∘ old := fun x hx =>
    (hwv x hx).mono fun z hz => by
      simp only [hhdef, hz, Function.comp_apply, hVdef]
      exact hexp _ (hk0 _) ((hk.apply_le _).trans (by norm_num))
  refine ⟨h, hwt, fun x hx hR => (hagree x (hs.le_of_scal_lt x hx hR)).self_of_nhds, ?_⟩
  intro _ _
  let _ : MeasurableSpace A.space.carrier := borel _
  have : BorelSpace A.space.carrier := ⟨rfl⟩
  -- the loss at the top
  have hρN : 0 < ρ ^ N := pow_pos (one_pos.trans_le hρ) N
  have hb0 : 0 ≤ b * R₀ + 2 := add_nonneg (mul_nonneg (hτ.1.le.trans hτ.2) hR₀) zero_le_two
  have hloss : (τ * R₀ + 2) / ρ ^ (2 * N) ≤ (b * R₀ + 2) * Λ ^ 2 * R₀ ^ 2 * P.h ^ 4 := by
    have h1 : 1 ≤ P.h ^ 2 * (Λ * (R₀ * ρ ^ N)) := by
      rw [mul_comm]
      exact (inv_le_iff_one_le_mul₀ (pow_pos hh 2)).1 hs.top
    rw [mul_comm 2 N, pow_mul, div_le_iff₀ (pow_pos hρN 2)]
    calc τ * R₀ + 2 ≤ (b * R₀ + 2) * 1 ^ 2 := by
          rw [one_pow, mul_one]
          linarith [mul_le_mul_of_nonneg_right hτ.2 hR₀]
      _ ≤ (b * R₀ + 2) * (P.h ^ 2 * (Λ * (R₀ * ρ ^ N))) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one h1 2) hb0
      _ = _ := by ring
  have habs := le_abs_self C
  have hC0 := abs_nonneg C
  have key : ∀ Q Q' : ℝ, μ + Q' ≤ 0 → C + Q + Q' + 4 ≤ τ * R₀ / 4 - μ →
      (∀ x, Global.weightError (B.metric B.start) τ h x ≤ Q * h x + Q') →
      Global.WeightedEntropyGe (B.metric B.start) τ h (μ - (τ * R₀ + 2) / ρ ^ (2 * N)) :=
    fun Q Q' hQ hgain hQh => weightedEntropyGe_of_horn hτ.1.le hQ hρ hρ3 hR₀ hgain hs.contMDiff
      hsurg.contMDiffOn_old hsurg.contMDiffOn_old_symm hsurg.isometry hs.subset_source hhs hh0
      (fun x => (hhup x).trans (by norm_num)) hk.contMDiff hk0 hagree hQh hP hs.gradient
      fun j hj v hv hv0 => hs.gain j hj v hv hv0
  refine Global.WeightedEntropyGe.mono ?_ (sub_le_sub_left hloss μ)
  rcases le_or_gt τ age' with hcase | hcase
  · refine key 0 2 (by linarith) (by linarith [mul_nonneg hτ.1.le hR₀]) fun x => ?_
    have := hwt.weightError_le_add hc ha' hτ.1.le x
    linarith [(div_le_one ha').2 hcase]
  · refine key ((b / age' + 1) / c) 0 (by linarith) ?_ fun x => ?_
    · linarith [mul_le_mul_of_nonneg_right hcase.le hR₀]
    · rw [add_zero]
      refine (hwt.weightError_le hc ha' hτ.1.le x).trans (mul_le_mul_of_nonneg_right ?_ (hh0 x).le)
      gcongr
      exact hτ.2

end Surgery

end Riemannian
