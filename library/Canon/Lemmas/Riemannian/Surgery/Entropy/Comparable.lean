/-
The logarithmic Sobolev bound in regions comparable with a fixed closed manifold.
-/
import Canon.Lemmas.Riemannian.Global.LocalComparison
import Canon.Lemmas.Riemannian.Surgery.Entropy.Transfer

/-!
# The entropy in regions comparable with a fixed model

Fix a closed manifold `(N, h)`, constants `0 < c₁`, `c₂`, a scale `τmax` and `R₀`. The functions
supported in any open set of any closed manifold `(M, g)` that has a diffeomorphism `Φ` onto an
open set of `N` with `c₁ g ≤ Φ^* h ≤ c₂ g`, and scalar curvature at least `-R₀` on the support,
have entropy at least `-C m + negMulLog m`, `m` their mass, with `C` independent of `M`, `g`, `Φ`.

* `Riemannian.Surgery.exists_le_entropySq_of_comparable`: the bound.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Set Filter
open Riemannian.Global

universe u

namespace Riemannian.Surgery

variable {n : ℕ}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
  (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace (𝓡 n) x))

/-- The transferred function has comparable `L^q` norm, energy and mass. -/
theorem exists_comparable_pushforward {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [CompactSpace M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M]
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)}
    {Φ : OpenPartialHomeomorph M N} {c₁ c₂ q : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hq : 0 < q)
    (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hΦ' : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ.symm Φ.target)
    (hlo : ∀ x ∈ Φ.source, ∀ v, c₁ * g.inner x v v ≤ comapForm h Φ x v v)
    (hhi : ∀ x ∈ Φ.source, ∀ v, comapForm h Φ x v v ≤ c₂ * g.inner x v v)
    {v : M → ℝ} (hv : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v) (hsupp : tsupport v ⊆ Φ.source) :
    ∃ v' : N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v' ∧
      √c₁ ^ n * ∫ x, |v x| ^ q ∂(Riemannian.volumeMeasure g) ≤
        ∫ y, |v' y| ^ q ∂(Riemannian.volumeMeasure h) ∧
      ∫ y, gradInner h v' v' y ∂(Riemannian.volumeMeasure h) ≤
        √c₂ ^ n / c₁ * ∫ x, gradInner g v v x ∂(Riemannian.volumeMeasure g) ∧
      ∫ y, v' y ^ 2 ∂(Riemannian.volumeMeasure h) ≤
        √c₂ ^ n * ∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g) := by
  obtain ⟨v', hs, hev, hev0⟩ := exists_pushforward hΦ' hv hsupp
  have h0 : ∀ x ∉ Φ.source, v =ᶠ[𝓝 x] fun _ => 0 := fun x hx =>
    notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hsupp h)
  refine ⟨v', hs, ?_, ?_, ?_⟩
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Φ.source) fun x hx => by
        simp [(h0 x hx).self_of_nhds, Real.zero_rpow hq.ne'],
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Φ.target)
        (μ := Riemannian.volumeMeasure h) fun y hy => by
        simp [(hev0 y hy).self_of_nhds, Real.zero_rpow hq.ne']]
    refine (mul_setIntegral_source_le hc₁.le hΦ hlo
      (hv.continuous.abs.rpow_const fun _ => Or.inr hq.le)
      fun x => Real.rpow_nonneg (abs_nonneg _) _).trans_eq ?_
    exact setIntegral_congr_fun Φ.open_target.measurableSet fun y hy => by
      simp [(hev y hy).self_of_nhds]
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Φ.source) fun x hx =>
        gradInner_eq_zero_of_eventuallyEq g (h0 x hx),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Φ.target)
        (μ := Riemannian.volumeMeasure h) fun y hy =>
        gradInner_eq_zero_of_eventuallyEq h (hev0 y hy)]
    have hF : Continuous fun x => gradInner g v v x / c₁ :=
      (contMDiff_gradInner g hv hv).continuous.div_const _
    refine le_trans ?_ ((setIntegral_target_le hc₂ hΦ hhi hF fun x =>
      div_nonneg (gradInner_self_nonneg g v x) hc₁.le).trans_eq ?_)
    · refine setIntegral_mono_on
        (integrable_of_continuous h (contMDiff_gradInner h hs hs).continuous).restrict
        ?_ Φ.open_target.measurableSet fun y hy => ?_
      · have : IsFiniteMeasure (Riemannian.volumeMeasure h) := isFiniteMeasure_volumeMeasure h
        obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
        exact Integrable.of_bound ((hF.comp_continuousOn Φ.continuousOn_symm).aestronglyMeasurable
          Φ.open_target.measurableSet) B (Eventually.of_forall fun y => hB _ (mem_univ _))
      · have hx := Φ.map_target hy
        have hcomp : v =ᶠ[𝓝 (Φ.symm y)] v' ∘ Φ := by
          filter_upwards [Φ.open_source.mem_nhds hx] with z hz
          rw [Function.comp_apply, (hev _ (Φ.map_source hz)).self_of_nhds, Function.comp_apply,
            Φ.left_inv hz]
        have := gradInner_comp_le hc₁ hΦ hlo hx
          ((hs _).of_le (WithTop.coe_le_coe.2 le_top)) hcomp
        rwa [Φ.right_inv hy] at this
    · rw [integral_div]
      ring
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Φ.source) fun x hx => by
        simp [(h0 x hx).self_of_nhds],
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Φ.target)
        (μ := Riemannian.volumeMeasure h) fun y hy => by simp [(hev0 y hy).self_of_nhds]]
    refine le_trans (le_of_eq ?_) (setIntegral_target_le hc₂ hΦ hhi
      (F := fun x => v x ^ 2) (hv.continuous.pow 2) fun x => sq_nonneg _)
    exact setIntegral_congr_fun Φ.open_target.measurableSet fun y hy => by
      simp [(hev y hy).self_of_nhds]

/-- **The logarithmic Sobolev bound in comparable regions.** -/
theorem exists_le_entropySq_of_comparable (hn : 1 ≤ n) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (τmax R₀ : ℝ) :
    ∃ C : ℝ, ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
      (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x))
      (Φ : OpenPartialHomeomorph M N), ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source →
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ.symm Φ.target →
      (∀ x ∈ Φ.source, ∀ v, c₁ * g.inner x v v ≤ comapForm h Φ x v v) →
      (∀ x ∈ Φ.source, ∀ v, comapForm h Φ x v v ≤ c₂ * g.inner x v v) →
      ∀ τ ∈ Ioc 0 τmax, ∀ v : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v → tsupport v ⊆ Φ.source →
        (∀ x, v x ≠ 0 → -R₀ ≤ scal g x) →
        -C * (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) +
          Real.negMulLog (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) ≤ entropySq g τ v := by
  obtain ⟨q, hq, hD⟩ := exists_integral_rpow_le h hn
  obtain ⟨D, hD0, hDb⟩ := hD τmax
  have hq0 : 0 < q := by linarith
  set k₂ := √c₂ ^ n with hk₂
  set K := k₂ * max 1 (1 / c₁) + 1 with hK
  have hk₁ : 0 < √c₁ ^ n := pow_pos (Real.sqrt_pos.2 hc₁) n
  have hk₂0 : 0 ≤ k₂ := pow_nonneg (Real.sqrt_nonneg _) n
  have hK0 : 0 < K := by positivity
  refine ⟨Entropy.logSobolevBound n q ((√c₁ ^ n)⁻¹ * (D * K ^ (q / 2))) (max R₀ 0) τmax,
    fun M _ _ _ _ _ _ _ g Φ hΦ hΦ' hlo hhi τ hτ v hv hsupp hR => ?_⟩
  set C := Entropy.logSobolevBound n q ((√c₁ ^ n)⁻¹ * (D * K ^ (q / 2))) (max R₀ 0) τmax
  set μ := Riemannian.volumeMeasure g
  set m := ∫ x, v x ^ 2 ∂μ with hm
  -- the bound for functions of mass one
  have key : ∀ w : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w → tsupport w ⊆ Φ.source →
      (∀ x, w x ≠ 0 → -R₀ ≤ scal g x) → ∫ x, w x ^ 2 ∂μ = 1 → -C ≤ entropySq g τ w := by
    intro w hw hws hwR hone
    obtain ⟨w', hw', hLq, hE, hM⟩ :=
      exists_comparable_pushforward h hc₁ hc₂ hq0 hΦ hΦ' hlo hhi hw hws
    set A := ∫ x, gradInner g w w x ∂μ with hA
    have hA0 : 0 ≤ A := integral_nonneg (gradInner_self_nonneg g w)
    have hS : ∫ x, |w x| ^ q ∂μ ≤ (√c₁ ^ n)⁻¹ * (D * K ^ (q / 2)) *
        (τ ^ (-((n : ℝ) * (1 / 2 - 1 / q))) * (τ * A + 1)) ^ (q / 2) := by
      have hle : τ * (∫ y, gradInner h w' w' y ∂(Riemannian.volumeMeasure h)) +
          ∫ y, w' y ^ 2 ∂(Riemannian.volumeMeasure h) ≤ K * (τ * A + 1) := by
        rw [hone, mul_one] at hM
        have h1 := mul_le_mul_of_nonneg_left hE hτ.1.le
        have h2 : k₂ / c₁ * (τ * A) ≤ K * (τ * A) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hτ.1.le hA0)
          rw [div_eq_mul_one_div, hK]
          linarith [mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) (1 / c₁)) hk₂0]
        have h3 : k₂ ≤ K := by
          rw [hK]
          linarith [mul_le_mul_of_nonneg_left (le_max_left (1 : ℝ) (1 / c₁)) hk₂0]
        linarith
      have hnn : 0 ≤ τ * (∫ y, gradInner h w' w' y ∂(Riemannian.volumeMeasure h)) +
          ∫ y, w' y ^ 2 ∂(Riemannian.volumeMeasure h) :=
        add_nonneg (mul_nonneg hτ.1.le (integral_nonneg (gradInner_self_nonneg h w')))
          (integral_nonneg fun y => sq_nonneg _)
      have hτp := Real.rpow_nonneg hτ.1.le (-((n : ℝ) * (1 / 2 - 1 / q)))
      have h4 := (le_inv_mul_iff₀ hk₁).2 (hLq.trans ((hDb τ hτ w' hw').trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hτp hnn)
          (mul_le_mul_of_nonneg_left hle hτp) (by positivity)) hD0.le)))
      refine h4.trans_eq ?_
      rw [show τ ^ (-((n : ℝ) * (1 / 2 - 1 / q))) * (K * (τ * A + 1)) =
          K * (τ ^ (-((n : ℝ) * (1 / 2 - 1 / q))) * (τ * A + 1)) by ring,
        Real.mul_rpow hK0.le (mul_nonneg hτp (add_nonneg (mul_nonneg hτ.1.le hA0) zero_le_one))]
      ring
    rw [entropySq_eq g τ hw, hone, mul_one]
    exact neg_logSobolevBound_le g hw hq (by positivity) (le_max_right _ _) hτ
      (fun x hx => (neg_le_neg (le_max_left _ _)).trans (hwR x hx)) hone hS
  -- normalisation of the mass
  have hm0 : 0 ≤ m := integral_nonneg fun x => sq_nonneg _
  rcases hm0.eq_or_lt with hm1 | hm1
  · have : IsFiniteMeasure μ := isFiniteMeasure_volumeMeasure g
    have : μ.IsOpenPosMeasure := ⟨fun U hU hne => (volumeMeasure_pos_of_isOpen g hU hne).ne'⟩
    have hz : (fun x => v x ^ 2) = fun _ => 0 := Continuous.ae_eq_iff_eq μ (hv.continuous.pow 2)
      continuous_const |>.1 ((integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
        (integrable_of_continuous g (hv.continuous.pow 2))).1 hm1.symm)
    have hv0 : v = fun x => 0 * v x := funext fun x => by
      simpa using congrFun hz x
    rw [← hm1, Real.negMulLog_zero, hv0, entropySq_const_mul g τ 0 hv, ← hm, ← hm1]
    simp
  · set a := (√m)⁻¹ with ha
    have ha2 : a ^ 2 = m⁻¹ := by rw [ha, inv_pow, Real.sq_sqrt hm1.le]
    have hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => a * v x :=
      ((contDiff_const (c := a)).mul contDiff_id).contMDiff.comp hv
    have h1 := key _ hw ((tsupport_mul_subset_right (f := fun _ => a) (g := v)).trans hsupp)
      (fun x hx => hR x (right_ne_zero_of_mul hx)) (by
        simp only [mul_pow, integral_const_mul, ha2]
        exact inv_mul_cancel₀ hm1.ne')
    rw [entropySq_const_mul g τ a hv, ha2, ← hm, Real.negMulLog, Real.log_inv] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hm1.le
    field_simp at h2
    rw [Real.negMulLog]
    linarith

end Riemannian.Surgery
