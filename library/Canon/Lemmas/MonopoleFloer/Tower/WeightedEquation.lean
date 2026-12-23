/-
The linear equation with constant coefficients on paths with exponential weights.
-/
import Canon.Lemmas.MonopoleFloer.Tower.WeightedPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Onto

/-!
# Equations with constant coefficients and exponential weights

Let `L = Q - T` be a symmetric operator with a basis of eigenvectors, and let `a` and `b` be no
eigenvalues of it.  Then `v' = f - L v` has a solution of the order of `exp (-a t)` early and of
`exp (-b t)` late, if `f` is smaller than that and orthogonal to the eigenvectors with eigenvalues
between `a` and `b`.

## Main result

* `MonopoleFloer.exists_solvesPath_of_inner_eq_zero`
-/

open Set Module Filter Topology UniformSpace MeasureTheory
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SpectralFlow (SolvableOperator)
open scoped RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

universe v

variable {S : Type v} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} {Q : End ℝ S}

/-- A decaying solution of `x' = (m(-t) - c) x`, where `m` is the rate of the weight with the rates
`a` and `b`, is zero unless `c` lies between `a` and `b`. -/
private theorem eq_zero_of_hasDerivAt {x : ℝ → ℝ} {a b c : ℝ}
    (hx : ∀ t, HasDerivAt x ((deriv (weightExponent a b) (-t) - c) * x t) t)
    (h0 : Tendsto x atBot (𝓝 0)) (h1 : Tendsto x atTop (𝓝 0)) (hc : a < c → b ≤ c) (t : ℝ) :
    x t = 0 := by
  set E : ℝ → ℝ := fun t => c * t + weightExponent a b (-t) with hE
  have hd (t : ℝ) : HasDerivAt (fun t => x t * Real.exp (E t)) 0 t := by
    have h2 : HasDerivAt E (c - deriv (weightExponent a b) (-t)) t := by
      have h3 := ((hasDerivAt_id t).const_mul c).add
        ((hasDerivAt_weightExponent a b (-t)).scomp t (hasDerivAt_neg t))
      exact h3.congr_deriv (by simp [sub_eq_add_neg])
    exact ((hx t).mul h2.exp).congr_deriv (by ring)
  have hc' (s : ℝ) : x t * Real.exp (E t) = x s * Real.exp (E s) :=
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t s
  have key {l : Filter ℝ} [l.NeBot] {C : ℝ} (hl : Tendsto x l (𝓝 0)) (hC : ∀ᶠ s in l, E s ≤ C) :
      x t * Real.exp (E t) = 0 := by
    have h2 : Tendsto (fun s => |x s| * Real.exp C) l (𝓝 0) := by simpa using hl.abs.mul_const _
    refine abs_nonpos_iff.1 (ge_of_tendsto h2 ?_)
    filter_upwards [hC] with s hs
    rw [hc' s, abs_mul, Real.abs_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hs) (abs_nonneg _)
  refine (mul_eq_zero.1 ?_).resolve_right (Real.exp_ne_zero (E t))
  rcases lt_or_ge a c with h | h
  · refine key h0 (C := |b|) ?_
    filter_upwards [eventually_le_atBot 0] with s hs
    have h2 := (abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := a) (b := b)
      (neg_nonneg.2 hs))).2
    nlinarith [hc h]
  · refine key h1 (C := |a|) ?_
    filter_upwards [eventually_ge_atTop 0] with s hs
    have h2 := (abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := a) (b := b)
      (neg_nonpos.2 hs))).2
    nlinarith

/-- The rate of a weight along a vector. -/
private theorem isExponentialPath_deriv_weightExponent (a b : ℝ) (s : S) :
    IsExponentialPath hT (a • s) (b • s) fun t => deriv (weightExponent a b) t • s where
  isBddFieldPath n j := by
    simpa only [map_smul, ContinuousLinearMap.toSpanSingleton_apply] using
      (isBddSmooth_deriv_weightExponent a b j).map
        (ContinuousLinearMap.toSpanSingleton ℝ (hT.embed n s))
  tendsto_atBot n := by
    simpa only [map_smul] using (tendsto_deriv_weightExponent_atBot a b).smul_const (hT.embed n s)
  tendsto_atTop n := by
    simpa only [map_smul] using (tendsto_deriv_weightExponent_atTop a b).smul_const (hT.embed n s)
  exists_velocity := by
    set m := weightExponent a b
    have hm := (contDiff_infty_iff_deriv.1 (contDiff_weightExponent a b)).2
    have h0 (t : ℝ) (ht : 1 < |t|) : deriv (deriv m) t = 0 := by
      have h1 (c : ℝ) (h : m =ᶠ[𝓝 t] fun s => c * s) : deriv (deriv m) t = 0 := by
        simpa using h.deriv.deriv_eq
      rcases lt_abs.1 ht with h | h
      · exact h1 b (weightExponent_eventuallyEq_atTop a b t h)
      · exact h1 a (weightExponent_eventuallyEq_atBot a b t (by linarith))
    refine ⟨1, one_pos, fun t => deriv (deriv m) t • s, fun n j => ?_, fun n t => ?_⟩
    · have h2 : HasCompactSupport fun t => Real.exp (weightExponent (-1) 1 t) • deriv (deriv m) t :=
        .intro (K := Icc (-1) 1) isCompact_Icc fun t ht => by
          rw [h0 t (lt_of_not_ge fun h => ht (abs_le.1 h)), smul_zero]
      have h3 := (isBddSmooth_of_hasCompactSupport ((contDiff_weightExponent (-1) 1).exp.smul
        (contDiff_infty_iff_deriv.1 hm).2) h2 j).map
          (ContinuousLinearMap.toSpanSingleton ℝ (hT.embed n s))
      simpa only [map_smul, ContinuousLinearMap.toSpanSingleton_apply, Pi.smul_apply',
        smul_assoc] using h3
    · simpa only [map_smul] using (hm.differentiable (by simp) t).hasDerivAt.smul_const
        (hT.embed n s)

/-- Solutions with exponential weights for rates that are not eigenvalues. -/
private theorem exists_solvesPath_of_injective (hc : HasSmoothCore hT)
    (hQ : IsSmoothTerm hT fun _ => Q) {a b δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ v, Q v - T v = a • v → v = 0) (hb : ∀ v, Q v - T v = b • v → v = 0) {f : ℝ → S}
    (hf : f ∈ weightedPaths hT (a - δ) (b + δ))
    (h0 : ∀ v c, a < c → c < b → Q v - T v = c • v → ∀ t, ⟪f t, v⟫ = 0) :
    ∃ r > 0, ∃ v ∈ weightedPaths hT (a - r) (b + r), SolvesPath T (fun _ => Q) f v := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · refine ⟨1, one_pos, 0, zero_mem _, fun t => ?_⟩
    rw [Subsingleton.elim (f t + T _ - Q _) 0, Completion.coe_zero]
    exact hasDerivAt_const t (0 : Completion S)
  obtain ⟨s, hs⟩ := exists_norm_eq S (zero_le_one (α := ℝ))
  set K : S → End ℝ S := fun w => Q - ⟪s, w⟫ • LinearMap.id with hKdef
  have hK : IsSmoothTerm hT K :=
    { isSymmetric := fun w v v' => by
        simp only [hKdef, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          hQ.isSymmetric 0 v v']
      exists_lift := fun n hn => by
        obtain ⟨Λ, -, h⟩ := hQ.exists_lift n hn
        refine ⟨fun x => Λ 0 - ⟪(s : Completion S), (hT.inclusion ^ n) x⟫ • .id ℝ _,
          contDiff_const.sub ((contDiff_const.inner ℝ (hT.inclusion ^ n).contDiff).smul
            contDiff_const), fun w v => ?_⟩
        have h1 := h 0 v
        rw [map_zero] at h1
        rw [sub_apply, h1, inclusion_pow_embed_self, Completion.inner_coe]
        simp [hKdef] }
  set m := deriv (weightExponent a b) with hm
  have hKm (c : ℝ) : K (c • s) = Q - c • LinearMap.id := by
    simp [hKdef, real_inner_smul_right, hs]
  have hinj {c : ℝ} (h : ∀ v, Q v - T v = c • v → v = 0) : Function.Injective (T - K (c • s)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => h v ?_
    rw [hKm] at hv
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hv
    rw [← sub_eq_zero, ← neg_eq_zero, ← hv]
    abel
  have hp := isExponentialPath_deriv_weightExponent (hT := hT) a b s
  set M := weightExponent a b with hM
  have hadj : ∀ r > 0, ∀ g ∈ weightedPaths hT (-r) r,
      SolvesPath T (fun t => K (deriv M (-t) • s)) 0 g →
        ∫ t, ⟪Real.exp (M t) • f t, g (-t)⟫ = 0 := fun r hr g hg hgs => by
    obtain ⟨ι, b', ev, lam, hb', hev, -, -⟩ :=
      exists_endBasis hc (hK.isBoundedTerm (a • s)) (hK.isSymmetric (a • s)) (hinj ha)
    have hL (k : ι) : Q (ev k) - T (ev k) = (lam k + a) • ev k := by
      have h1 := hev k
      rw [← hb', toCompletion_apply, IsBoundedTerm.extension_coe, hKm, ← Completion.coe_smul] at h1
      have h2 : -T (ev k) + (Q (ev k) - a • ev k) = lam k • ev k := Completion.coe_injective S (by
        rw [← h1, Completion.coe_add, Completion.coe_neg]
        rfl)
      rw [add_smul, ← h2]
      abel
    have hx (k : ι) (t : ℝ) : HasDerivAt (fun t => ⟪g t, ev k⟫)
        ((deriv M (-t) - (lam k + a)) * ⟪g t, ev k⟫) t := by
      have h1 := (hgs t).inner ℝ (hasDerivAt_const t (ev k : Completion S))
      simp only [Completion.inner_coe, inner_zero_right, zero_add, hKm] at h1
      refine h1.congr_deriv ?_
      have h2 := congrArg (fun w => ⟪g t, w⟫) (hL k)
      simp only [inner_sub_right, real_inner_smul_right, ← hT.isSymmetric (g t),
        ← hQ.isSymmetric 0 (g t)] at h2
      simp only [Pi.zero_apply, zero_add, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, inner_sub_left, real_inner_smul_left]
      linarith
    obtain ⟨C, hC0, hC⟩ := exists_norm_embed_le_exp hr hg 0
    have hlim {l : Filter ℝ} (hl : Tendsto (fun t : ℝ => |t|) l atTop) (k : ι) :
        Tendsto (fun t => ⟪g t, ev k⟫) l (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => C * Real.exp (-r * |t|) * ‖ev k‖) l (𝓝 0) := by
        have h2 := (Real.tendsto_exp_atBot.comp
          (hl.const_mul_atTop_of_neg (neg_lt_zero.2 hr))).const_mul C |>.mul_const ‖ev k‖
        simpa using h2
      refine squeeze_zero_norm (fun t => (norm_inner_le_norm _ _).trans ?_) h1
      have h2 := hC t
      rw [hT.embed_zero, Completion.norm_coe] at h2
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    refine (integral_congr_ae (.of_forall fun t => ?_)).trans (integral_zero _ _)
    have h1 := b'.hasSum_inner_mul_inner (f t : Completion S) (g (-t) : Completion S)
    have h2 (k : ι) : ⟪(f t : Completion S), b' k⟫ * ⟪b' k, (g (-t) : Completion S)⟫ = 0 := by
      rw [← hb', toCompletion_apply, Completion.inner_coe, Completion.inner_coe]
      by_cases h3 : a < lam k + a ∧ lam k + a < b
      · rw [h0 _ _ h3.1 h3.2 (hL k) t, zero_mul]
      · rw [real_inner_comm (g (-t)), eq_zero_of_hasDerivAt (hx k) (hlim tendsto_abs_atBot_atTop k)
          (hlim tendsto_abs_atTop_atTop k) (fun h => not_lt.1 fun h' => h3 ⟨h, h'⟩), mul_zero]
    simp only [h2] at h1
    rw [real_inner_smul_left, ← Completion.inner_coe, h1.unique hasSum_zero, mul_zero]
  obtain ⟨r, hr, v, hv, hvs⟩ := hp.exists_solvesPath hK hc (hinj ha) (hinj hb) hδ
    (exp_smul_mem_weightedPaths.2 (by rwa [← sub_eq_add_neg])) hadj
  refine ⟨r, hr, fun t => Real.exp (-M t) • v t, ?_, fun t => ?_⟩
  · rw [sub_eq_add_neg, ← exp_smul_mem_weightedPaths]
    simpa [smul_smul, ← Real.exp_add, hM] using hv
  · have h1 := (hasDerivAt_weightExponent a b t).neg.exp.smul (hvs t)
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun s => Completion.coe_smul _ _)
    rw [← Completion.coe_smul, ← Completion.coe_smul, ← Completion.coe_add]
    refine congrArg _ ?_
    have h2 : Real.exp (-M t) • Real.exp (M t) • f t = f t := by
      rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    simp only [hKm, ← hM, Pi.neg_apply, smul_sub, smul_add, h2, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply]
    module

/-- The eigenvalues are isolated. -/
private theorem exists_pos_le_abs_sub (hc : HasSmoothCore hT) (hQ : IsSmoothTerm hT fun _ => Q)
    (c : ℝ) : ∃ m > 0, ∀ v c', Q v - T v = c' • v → |c' - c| < m → c' ≠ c → v = 0 := by
  have hreg : SolvableOperator (T - Q) := by
    rw [sub_eq_add_neg]
    exact (hQ.isBoundedTerm 0).neg.solvableOperator_add hc fun u v => by
      simp only [LinearMap.neg_apply, inner_neg_left, inner_neg_right, hQ.isSymmetric 0 u v]
  obtain ⟨m, hm, h⟩ := hreg.toRegularOperator.exists_pos_le_norm_sub_orthogonal (-c)
  refine ⟨m, hm, fun v c' hv hlt hne => ?_⟩
  have hv' : (T - Q) v = -c' • v := by
    rw [LinearMap.sub_apply, ← neg_sub, hv, neg_smul]
  have h1 := h v fun w hw => by
    have h2 := hreg.isSymmetric w v
    rw [LinearMap.mem_ker] at hw
    have h3 : (T - Q) w = -c • w := sub_eq_zero.1 hw
    rw [hv', h3, real_inner_smul_left, real_inner_smul_right, ← sub_eq_zero, ← sub_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left fun h => hne (by linarith)
  rw [hv', ← sub_smul, norm_smul, Real.norm_eq_abs, neg_sub_neg, abs_sub_comm] at h1
  by_contra h0
  exact hlt.not_ge (le_of_mul_le_mul_right h1 (norm_pos_iff.2 h0))

/-- **Solutions with exponential weights** for right hand sides that are orthogonal to the
eigenvectors whose eigenvalues lie between the rates. -/
theorem exists_solvesPath_of_inner_eq_zero (hc : HasSmoothCore hT)
    (hQ : IsSmoothTerm hT fun _ => Q) {a b δ : ℝ} (hδ : 0 < δ) {f : ℝ → S}
    (hf : f ∈ weightedPaths hT (a - δ) (b + δ))
    (h0 : ∀ v c, a ≤ c → c ≤ b → Q v - T v = c • v → ∀ t, ⟪f t, v⟫ = 0) :
    ∃ r > 0, ∃ v ∈ weightedPaths hT (a - r) (b + r), SolvesPath T (fun _ => Q) f v := by
  obtain ⟨m, hm, hma⟩ := exists_pos_le_abs_sub hc hQ a
  obtain ⟨m', hm', hmb⟩ := exists_pos_le_abs_sub hc hQ b
  set ε := min (δ / 2) (min (m / 2) (m' / 2)) with hε
  have hε0 : 0 < ε := by positivity
  have h1 : ε ≤ δ / 2 := min_le_left _ _
  have h2 : ε ≤ m / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : ε ≤ m' / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r, hr, v, hv, hs⟩ := exists_solvesPath_of_injective hc hQ (a := a - ε) (b := b + ε)
    (δ := δ - ε) (by linarith)
    (fun v hv => hma v _ hv (by rw [abs_lt]; constructor <;> linarith) (by linarith))
    (fun v hv => hmb v _ hv (by rw [abs_lt]; constructor <;> linarith) (by linarith)) (f := f)
    (by convert hf using 2 <;> ring) fun v c hc1 hc2 hv t => by
      by_cases h4 : a ≤ c
      · by_cases h5 : c ≤ b
        · exact h0 v c h4 h5 hv t
        · rw [hmb v c hv (by rw [abs_lt]; constructor <;> linarith) (by linarith), inner_zero_right]
      · rw [hma v c hv (by rw [abs_lt]; constructor <;> linarith) (by linarith), inner_zero_right]
  exact ⟨ε + r, by positivity, v, by convert hv using 2 <;> ring, hs⟩

end MonopoleFloer
