import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.StraightCap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Angles of the level

A straight angle with given values at the ends and at zero, a margin at the end of a band in which
a monotone angle has no level, and a squeeze of the level towards zero near the cylinder, kept to
a compact part of the box of a handle.

## Main results

* `Canon.Sutured.exists_straightAngle`
* `Canon.Sutured.exists_levelMargin`
* `Canon.Sutured.exists_levelSqueeze`
-/

noncomputable section

open Set Metric Function Filter Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- There is a straight angle with given values at `-1/2`, `0` and `1/2`, none of them a level. -/
theorem exists_straightAngle {a m b : ℝ} (ha : a < m) (hb : m < b) (ha1 : Circle.exp a ≠ 1)
    (hm1 : Circle.exp m ≠ 1) (hb1 : Circle.exp b ≠ 1) :
    ∃ θ : ℝ → ℝ, IsStraightAngle θ ∧ Monotone θ ∧
      θ (-(1 / 2)) = a ∧ θ 0 = m ∧ θ (1 / 2) = b ∧ ∀ t, θ t ∈ Icc a b := by
  set c : ℝ := (m - a) / (b - m)
  have hc : 0 < c := div_pos (sub_pos.2 ha) (sub_pos.2 hb)
  have hden : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 + (c - 1) * s := fun s hs => by
    rcases hs.2.eq_or_lt with rfl | h
    · linarith
    · nlinarith [mul_nonneg hc.le hs.1]
  set h : ℝ → ℝ := fun s => a + (b - a) * (c * s / (1 + (c - 1) * s))
  set σ : ℝ → ℝ := fun t => smoothTransition (t + 1 / 2)
  have hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hh : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt h ((b - a) * (c / (1 + (c - 1) * s) ^ 2)) s := by
    intro s hs
    have := (((hasDerivAt_id' s).const_mul c).div
      (((hasDerivAt_id' s).const_mul (c - 1)).const_add 1) (hden s hs).ne').const_mul (b - a)
    exact (this.congr_deriv (by field_simp; ring)).const_add a
  have hmono : MonotoneOn h (Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun s hs => (hh s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hh s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    fun s hs => by
      rw [(hh s (interior_subset hs)).deriv]
      exact mul_nonneg (by linarith) (div_nonneg hc.le (sq_nonneg _))
  have h0 : h 0 = a := by simp [h]
  have h1 : h 1 = b := by simp [h, hc.ne']
  have hσ0 : ∀ t ≤ -(1 / 2), σ t = 0 := fun t ht => smoothTransition.zero_of_nonpos (by linarith)
  have hσ1 : ∀ t, 1 / 2 ≤ t → σ t = 1 := fun t ht => smoothTransition.one_of_one_le (by linarith)
  have hσm : σ 0 = 1 / 2 := by
    simp only [σ, zero_add, smoothTransition]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← two_mul,
      div_mul_cancel_right₀ (expNegInvGlue.pos_of_pos (by norm_num)).ne', one_div]
  have hm : h (σ 0) = m := by
    have hbm : b - m ≠ 0 := (sub_pos.2 hb).ne'
    have hba : b - a ≠ 0 := by linarith
    have h2 : 1 + (c - 1) * (1 / 2) = (1 + c) / 2 := by ring
    have h3 : 1 + c = (b - a) / (b - m) := by
      simp only [c]; field_simp; ring
    simp only [hσm, h, h2, h3]
    simp only [c]
    field_simp
    ring
  have hhs : ContDiff ℝ ∞ (h ∘ σ) := by
    refine contDiff_const.add (contDiff_const.mul ?_)
    have hσs : ContDiff ℝ ∞ σ :=
      smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
    exact (contDiff_const.mul hσs).div (contDiff_const.add (contDiff_const.mul hσs))
      fun t => (hden _ (hσ t)).ne'
  have hval : ∀ t, (h ∘ σ) t ∈ Icc a b := fun t =>
    ⟨h0 ▸ hmono (left_mem_Icc.2 zero_le_one) (hσ t) (hσ t).1,
      h1 ▸ hmono (hσ t) (right_mem_Icc.2 zero_le_one) (hσ t).2⟩
  refine ⟨h ∘ σ, ⟨hhs, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩,
    fun s t hst => hmono (hσ s) (hσ t) (smoothTransition.monotone (by linarith)),
    ?_, hm, ?_, hval⟩
  · have hσd : HasDerivAt σ (deriv smoothTransition (t + 1 / 2)) t := by
      simpa [comp_def, σ] using ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        (t + 1 / 2)).hasDerivAt.comp t ((hasDerivAt_id' t).add_const (1 / 2))
    rw [((hh (σ t) (hσ t)).comp t hσd).deriv]
    exact mul_pos (mul_pos (by linarith) (div_pos hc (pow_pos (hden _ (hσ t)) 2)))
      (deriv_smoothTransition_pos (by linarith [ht.1]) (by linarith [ht.2]))
  · rw [comp_apply, comp_apply, hσ0 t ht, hσ0 _ le_rfl]
  · rw [comp_apply, comp_apply, hσ1 t ht, hσ1 _ le_rfl]
  · refine ⟨?_, ?_, ?_⟩
    · rwa [comp_apply, hσ0 _ le_rfl, h0]
    · rwa [comp_apply, hm]
    · rwa [comp_apply, hσ1 _ le_rfl, h1]
  · rw [comp_apply, hσ0 _ le_rfl, h0]
  · rw [comp_apply, hσ1 _ le_rfl, h1]

/-- A continuous angle without levels at the ends of an interval has none near them, in its values
and about them. -/
theorem exists_levelMargin {θ : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hθ : ContinuousOn θ (Icc (-r) r)) (hl : Circle.exp (θ (-r)) ≠ 1)
    (hu : Circle.exp (θ r) ≠ 1) :
    ∃ s ∈ Ioo 0 r, ∃ κ > (0 : ℝ),
      (∀ t ∈ Icc s r, |θ t - θ r| < κ) ∧ (∀ t ∈ Icc (-r) (-s), |θ t - θ (-r)| < κ) ∧
      (∀ y, |y - θ r| ≤ 2 * κ → Circle.exp y ≠ 1) ∧
      ∀ y, |y - θ (-r)| ≤ 2 * κ → Circle.exp y ≠ 1 := by
  have hopen : IsOpen {y : ℝ | Circle.exp y ≠ 1} :=
    isOpen_ne_fun Circle.exp.continuous continuous_const
  obtain ⟨ε₁, hε₁, h1⟩ := nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds hu)
  obtain ⟨ε₂, hε₂, h2⟩ := nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds hl)
  set κ := min ε₁ ε₂ / 2
  have hκ : 0 < κ := half_pos (lt_min hε₁ hε₂)
  obtain ⟨d₁, hd₁, hc₁⟩ := Metric.continuousWithinAt_iff.1
    (hθ r (right_mem_Icc.2 (by linarith))) κ hκ
  obtain ⟨d₂, hd₂, hc₂⟩ := Metric.continuousWithinAt_iff.1
    (hθ (-r) (left_mem_Icc.2 (by linarith))) κ hκ
  obtain ⟨s, hs1, hs2⟩ := exists_between
    (max_lt (sub_lt_self r (lt_min hd₁ hd₂)) hr : max (r - min d₁ d₂) 0 < r)
  obtain ⟨hsd, hs0⟩ := max_lt_iff.1 hs1
  have hκ' : ∀ {y ε}, min ε₁ ε₂ ≤ ε → |y| ≤ 2 * κ → |y| ≤ ε := fun h hy =>
    hy.trans (le_of_eq_of_le (by ring) h)
  refine ⟨s, ⟨hs0, hs2⟩, κ, hκ, fun t ht => ?_, fun t ht => ?_,
    fun y hy => h1 (hκ' (min_le_left _ _) hy), fun y hy => h2 (hκ' (min_le_right _ _) hy)⟩
  · refine hc₁ ⟨by linarith [ht.1], ht.2⟩ ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_left d₁ d₂]
  · refine hc₂ ⟨ht.1, by linarith [ht.2]⟩ ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_right d₁ d₂]

/-- A change of the level in each fibre over the plane, increasing in the level and the identity
off a compact set, is a diffeomorphism. -/
private theorem exists_diffeomorph_level {s : ℂ × ℝ → ℝ} (hs : ContDiff ℝ ∞ s)
    (hd : ∀ p : ℂ × ℝ, 0 < deriv (fun t => s (p.1, t)) p.2) {C : Set (ℂ × ℝ)}
    (hC : IsCompact C) (hfix : ∀ p ∉ C, s p = p.2) :
    ∃ g : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), ∀ p, g p = (p.1, s p) := by
  set f : ℂ × ℝ → ℂ × ℝ := fun p => (p.1, s p)
  have hfs : ContDiff ℝ ∞ f := contDiff_fst.prodMk hs
  have hmono : ∀ z, StrictMono fun t => s (z, t) := fun z =>
    strictMono_of_deriv_pos fun t => hd (z, t)
  have hinj : Injective f := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only [f] at h1 h2
    refine Prod.ext h1 ((hmono q.1).injective ?_)
    show s (q.1, p.2) = s (q.1, q.2)
    rw [← h1, Prod.mk.eta]
    exact h2.trans (by rw [h1])
  have hsurj : Surjective f := by
    rintro ⟨z, y⟩
    obtain ⟨B, hB⟩ := (hC.image continuous_snd).isBounded.subset_closedBall 0
    set K := max B |y| + 1
    have hout : ∀ t, B < |t| → s (z, t) = t := fun t ht => hfix _ fun h => by
      have := mem_closedBall_zero_iff.1 (hB (mem_image_of_mem _ h))
      rw [Real.norm_eq_abs] at this
      exact this.not_gt ht
    have hK : B < |K| ∧ B < |(-K)| := by
      rw [abs_neg]
      exact ⟨lt_of_lt_of_le (by linarith [le_max_left B |y|]) (le_abs_self K),
        lt_of_lt_of_le (by linarith [le_max_left B |y|]) (le_abs_self K)⟩
    have hKy : |y| ≤ K := by linarith [le_max_right B |y|]
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith [abs_nonneg y] : -K ≤ K)
      ((hs.continuous.comp (Continuous.prodMk continuous_const continuous_id)).continuousOn)
      (show y ∈ Icc (s (z, -K)) (s (z, K)) by
        rw [hout K hK.1, hout (-K) hK.2]
        exact abs_le.1 hKy)
    exact ⟨(z, t), Prod.ext rfl ht⟩
  have hdf : ∀ p, Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) f p) := fun p => by
    rw [mfderiv_eq_fderiv]
    have hi : Injective (fderiv ℝ f p) := (injective_iff_map_eq_zero _).2 fun v hv => by
      have hsd : DifferentiableAt ℝ s p := hs.differentiable (by simp) p
      rw [DifferentiableAt.fderiv_prodMk differentiableAt_fst hsd, fderiv_fst] at hv
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        Prod.mk_eq_zero] at hv
      obtain ⟨h1, h2⟩ := hv
      have hv' : v = v.2 • ((0 : ℂ), (1 : ℝ)) := Prod.ext (by simp [h1]) (by simp)
      rw [hv', map_smul, smul_eq_zero] at h2
      have hline : HasDerivAt (fun t => s (p.1, t)) (fderiv ℝ s p (0, 1)) p.2 :=
        hsd.hasFDerivAt.comp_hasDerivAt p.2
          ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
      refine Prod.ext h1 (h2.resolve_right ?_)
      rw [← hline.deriv]
      exact (hd p).ne'
    exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ f p).toLinearMap) hi⟩
  have hinv : ∀ y, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (invFunOn f univ) y := fun y => by
    obtain ⟨x, rfl⟩ := hsurj y
    exact (map_nhds_and_contMDiffAt_invFunOn isOpen_univ hfs.contMDiff.contMDiffOn hinj.injOn
      (mem_univ x) (hdf x)).2
  exact ⟨{ toFun := f
           invFun := invFunOn f univ
           left_inv := fun x => hinj.injOn.leftInvOn_invFunOn (mem_univ x)
           right_inv := fun y => invFunOn_eq (by simpa using hsurj y)
           contMDiff_toFun := hfs.contMDiff
           contMDiff_invFun := hinv }, fun _ => rfl⟩

/-- A diffeomorphism supported in the box near the cylinder that keeps the first coordinate and
the sign of the level and is `t ↦ lam * t` on the middle of a narrower collar. -/
theorem exists_levelSqueeze {lam ν ρ : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hν : ν ∈ Ioo (0 : ℝ) 1) (hρ : 0 < ρ) :
    ∃ (g : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (C : Set (ℂ × ℝ)), IsCompact C ∧
      C ⊆ {p | |‖p.1‖ ^ 2 - 1| ≤ ρ ∧ |p.2| ≤ 2 - ν} ∧ (∀ p ∉ C, g p = p) ∧
      (∀ p, (g p).1 = p.1 ∧ ((g p).2 = 0 ↔ p.2 = 0) ∧ (0 < (g p).2 ↔ 0 < p.2)) ∧
      ∀ p : ℂ × ℝ, |‖p.1‖ ^ 2 - 1| ≤ ρ / 2 → |p.2| ≤ 2 - 2 * ν →
        g p = (p.1, lam * p.2) := by
  obtain ⟨hlam0, hlam1⟩ := hlam
  obtain ⟨hν0, hν1⟩ := hν
  set c : ℂ → ℝ := fun z => smoothTransition (2 - 2 * ((‖z‖ ^ 2 - 1) / ρ) ^ 2)
  set k : ℝ := (2 - ν) ^ 2 - (2 - 2 * ν) ^ 2
  have hk : 0 < k := by nlinarith
  set w : ℝ → ℝ := fun t => smoothTransition (((2 - ν) ^ 2 - t ^ 2) / k)
  set s : ℂ × ℝ → ℝ := fun p => p.2 * (1 - (1 - lam) * (c p.1 * w p.2))
  have hws : ContDiff ℝ ∞ w :=
    smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const k)
  have hss : ContDiff ℝ ∞ s := by
    refine contDiff_snd.mul (contDiff_const.sub (contDiff_const.mul ?_))
    exact (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul
      (((((contDiff_norm_sq ℝ).comp contDiff_fst).sub contDiff_const).div_const ρ).pow 2)))).mul
      (hws.comp contDiff_snd)
  have hc : ∀ z, c z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hw : ∀ t, w t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hpos : ∀ p : ℂ × ℝ, 0 < 1 - (1 - lam) * (c p.1 * w p.2) := fun p => by
    nlinarith [mul_nonneg (hc p.1).1 (hw p.2).1,
      mul_le_one₀ (hc p.1).2 (hw p.2).1 (hw p.2).2]
  -- the cutoff falls away from zero
  have hwd : ∀ t, t * deriv w t ≤ 0 := fun t => by
    have hd : HasDerivAt w
        (deriv smoothTransition (((2 - ν) ^ 2 - t ^ 2) / k) * (-(2 * t) / k)) t := by
      simpa [comp_def, w] using ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        _).hasDerivAt.comp t (((hasDerivAt_pow 2 t).const_sub ((2 - ν) ^ 2)).div_const k)
    have : 0 ≤ deriv smoothTransition (((2 - ν) ^ 2 - t ^ 2) / k) :=
      smoothTransition.monotone.deriv_nonneg
    rw [hd.deriv, show ∀ d : ℝ, t * (d * (-(2 * t) / k)) = -(2 * (d * t ^ 2) / k) from
      fun d => by ring]
    exact neg_nonpos.2 (by positivity)
  have hd : ∀ p : ℂ × ℝ, 0 < deriv (fun t => s (p.1, t)) p.2 := fun p => by
    have hd' : HasDerivAt (fun t => s (p.1, t))
        (1 - (1 - lam) * (c p.1 * w p.2) - (1 - lam) * c p.1 * (p.2 * deriv w p.2)) p.2 := by
      refine ((hasDerivAt_id' p.2).mul ((((hws.differentiable (by simp) p.2).hasDerivAt.const_mul
        (c p.1)).const_mul (1 - lam)).const_sub 1)).congr_deriv ?_
      ring
    rw [hd'.deriv]
    have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.2 hlam1.le) (hc p.1).1)
      (hwd p.2)
    linarith [hpos p]
  set C : Set (ℂ × ℝ) := {p | |‖p.1‖ ^ 2 - 1| ≤ ρ ∧ |p.2| ≤ 2 - ν}
  have hCc : IsCompact C := by
    refine ((isCompact_closedBall (0 : ℂ) (Real.sqrt (1 + ρ))).prod
      (isCompact_Icc (a := -(2 - ν)) (b := 2 - ν))).of_isClosed_subset ?_ fun p hp =>
        ⟨mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le ?_), abs_le.1 hp.2⟩
    · exact (isClosed_le (f := fun p : ℂ × ℝ => |‖p.1‖ ^ 2 - 1|) (by fun_prop)
        continuous_const).inter
        (isClosed_le (f := fun p : ℂ × ℝ => |p.2|) (by fun_prop) continuous_const)
    · linarith [(abs_le.1 hp.1).2]
  have hfix : ∀ p ∉ C, s p = p.2 := fun p hp => by
    have h0 : c p.1 * w p.2 = 0 := by
      rcases not_and_or.1 hp with h | h
      · refine mul_eq_zero_of_left (smoothTransition.zero_of_nonpos ?_) _
        have : 1 ≤ ((‖p.1‖ ^ 2 - 1) / ρ) ^ 2 := by
          rw [← sq_abs, abs_div, abs_of_pos hρ]
          exact one_le_pow₀ ((one_le_div hρ).2 (not_le.1 h).le)
        linarith
      · refine mul_eq_zero_of_right _ (smoothTransition.zero_of_nonpos ?_)
        refine div_nonpos_of_nonpos_of_nonneg ?_ hk.le
        nlinarith [not_le.1 h, sq_abs p.2]
    simp only [s, h0, mul_zero, sub_zero, mul_one]
  obtain ⟨g, hg⟩ := exists_diffeomorph_level hss hd hCc hfix
  refine ⟨g, C, hCc, Subset.rfl, fun p hp => by rw [hg, hfix p hp],
    fun p => ⟨by rw [hg], ?_, ?_⟩, fun p h1 h2 => ?_⟩
  · rw [hg]
    exact mul_eq_zero_iff_right (hpos p).ne'
  · rw [hg]
    exact mul_pos_iff_of_pos_right (hpos p)
  · have hc1 : c p.1 = 1 := by
      refine smoothTransition.one_of_one_le ?_
      have : ((‖p.1‖ ^ 2 - 1) / ρ) ^ 2 ≤ (1 / 2) ^ 2 := by
        rw [← sq_abs, abs_div, abs_of_pos hρ]
        exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hρ).2 (by linarith)) 2
      linarith
    have hw1 : w p.2 = 1 := by
      refine smoothTransition.one_of_one_le ((one_le_div hk).2 ?_)
      nlinarith [sq_abs p.2, abs_nonneg p.2]
    rw [hg]
    refine Prod.ext rfl ?_
    simp only [s, hc1, hw1]
    ring

end Canon.Sutured

end
