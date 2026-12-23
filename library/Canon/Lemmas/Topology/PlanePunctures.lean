/-
The argument principle for chains of curves in a star-shaped plane domain.
-/
import Canon.Lemmas.HandleCalculus.LineField.PuncturedTube
import Canon.Lemmas.Topology.LocalTurning
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Turning along a chain round finitely many punctures

A function without zeros on a punctured neighbourhood whose logarithm comes back round a circle
extends over the disc without zeros.  Hence, on a star-shaped domain less finitely many points, the
change of the logarithm of a function without zeros along a chain of curves without boundary is
the sum of its local turnings times the windings of the chain about the points.

## Main results

* `Complex.exists_extension_of_logChange_eq_zero`: the extension over a disc.
* `Complex.sum_logChange_eq_sum_mul`: the argument principle for chains.
-/

open Set Metric Filter Topology
open scoped Real unitInterval

noncomputable section

namespace Complex

variable {p : ℂ} {r : ℝ}

/-- The circle of radius `r` is run through by `smallCircle`. -/
theorem smallCircle_mem_sphere (hr : 0 ≤ r) (t : I) : smallCircle p r t ∈ sphere p r :=
  mem_sphere_iff_norm.2 (norm_smallCircle_sub p hr t)

/-- A function without zeros on a circle has a logarithm there when it turns no times. -/
theorem exists_log_sphere {G : ℂ → ℂ} (hr : 0 < r) (hG : ContinuousOn G (sphere p r))
    (h0 : ∀ z ∈ sphere p r, G z ≠ 0)
    (hturn : logChange (fun t => G (smallCircle p r t)) = 0) :
    ∃ l : ℂ → ℂ, ContinuousOn l (sphere p r) ∧ ∀ z ∈ sphere p r, exp (l z) = G z := by
  have hm := smallCircle_mem_sphere (p := p) hr.le
  have hc : Continuous fun t : I => G (smallCircle p r t) :=
    hG.comp_continuous (by unfold smallCircle; fun_prop) hm
  obtain ⟨ℓ, hℓ, hexp⟩ := exists_continuous_log_of_ne_zero hc fun t => h0 _ (hm t)
  rw [logChange_eq hℓ hexp, sub_eq_zero] at hturn
  let f : ℝ → ℂ := fun x => ℓ (projIcc 0 1 zero_le_one x)
  have hlift : Continuous (AddCircle.liftIco 1 0 f) := AddCircle.liftIco_zero_continuous
    (by simp [f, hturn]) (hℓ.comp continuous_projIcc).continuousOn
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  classical
  let dir : ℂ → Circle := fun z =>
    if h : ((z - p) / r) ∈ Submonoid.unitSphere ℂ then ⟨(z - p) / r, h⟩ else 1
  have hdir : ∀ z ∈ sphere p r, ((dir z : Circle) : ℂ) = (z - p) / r := fun z hz => by
    have : ((z - p) / r) ∈ Submonoid.unitSphere ℂ :=
      mem_sphere_zero_iff_norm.2 (by
        simp [mem_sphere_iff_norm.1 hz, abs_of_pos hr, hr.ne'])
    rw [show dir z = ⟨(z - p) / r, this⟩ from dif_pos this]
  have hdc : ContinuousOn dir (sphere p r) := by
    refine (IsInducing.subtypeVal.continuousOn_iff).2 ?_
    exact ContinuousOn.congr (by fun_prop) hdir
  refine ⟨fun z => AddCircle.liftIco 1 0 f (e.symm (dir z)),
    (hlift.comp e.symm.continuous).comp_continuousOn hdc, fun z hz => ?_⟩
  obtain ⟨x, hx, hxe⟩ : ∃ x ∈ Ico (0 : ℝ) 1, (x : AddCircle (1 : ℝ)) = e.symm (dir z) :=
    ⟨AddCircle.equivIco 1 0 (e.symm (dir z)), by
      simpa using (AddCircle.equivIco (1 : ℝ) 0 (e.symm (dir z))).2, by simp⟩
  have h := congrArg (fun a => ((e a : Circle) : ℂ)) hxe
  simp only [Homeomorph.apply_symm_apply, hdir z hz] at h
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp] at h
  show exp (AddCircle.liftIco 1 0 f _) = _
  rw [← hxe, AddCircle.liftIco_zero_coe_apply hx]
  simp only [f]
  rw [hexp, projIcc_of_mem _ (Ico_subset_Icc_self hx)]
  congr 1
  rw [eq_div_iff (ofReal_ne_zero.2 hr.ne')] at h
  have hx' : 2 * π * Complex.I * (x : ℂ) = ((2 * π / 1 * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  show p + r * exp (2 * π * Complex.I * (x : ℂ)) = z
  rw [hx']
  linear_combination h

/-- A function without zeros on a punctured set that turns no times round a disc about the
puncture extends over the disc without zeros. -/
theorem exists_extension_of_logChange_eq_zero {U : Set ℂ} (hr : 0 < r)
    (hU : closedBall p r ⊆ U) {G : ℂ → ℂ} (hG : ContinuousOn G (U \ {p}))
    (h0 : ∀ z ∈ U \ {p}, G z ≠ 0)
    (hturn : logChange (fun t => G (smallCircle p r t)) = 0) :
    ∃ G' : ℂ → ℂ, ContinuousOn G' U ∧ (∀ z ∈ U, G' z ≠ 0) ∧ EqOn G' G (U \ ball p r) := by
  have hsub : sphere p r ⊆ U \ {p} := fun z hz => ⟨hU (sphere_subset_closedBall hz),
    fun e => hr.ne' (by rw [← mem_sphere_iff_norm.1 hz, mem_singleton_iff.1 e, sub_self, norm_zero])⟩
  obtain ⟨l, hl, hexp⟩ := exists_log_sphere hr (hG.mono hsub) (fun z hz => h0 z (hsub hz)) hturn
  obtain ⟨B, hB⟩ := ((isCompact_sphere p r).image_of_continuousOn hl).isBounded.exists_norm_le
  classical
  let ρ : ℂ → ℂ := fun z => p + (r / ‖z - p‖ : ℝ) * (z - p)
  let k : ℂ → ℂ := fun z => (‖z - p‖ / r : ℝ) * l (ρ z)
  let G' : ℂ → ℂ := fun z => if z ∈ closedBall p r then exp (k z) else G z
  have hρ : ∀ z, z ≠ p → ρ z ∈ sphere p r := fun z hz => by
    rw [mem_sphere_iff_norm]
    have : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
    simp [ρ, abs_of_pos hr, this.ne']
  have hk : ContinuousOn k (closedBall p r) := fun z hz => by
    rcases eq_or_ne z p with rfl | hzp
    · rw [ContinuousWithinAt, show k z = 0 by simp [k]]
      refine squeeze_zero_norm' (a := fun w => ‖w - z‖ / r * |B|)
        (Eventually.of_forall fun w => ?_) ?_
      · rcases eq_or_ne w z with rfl | hw
        · simp [k]
        · simp only [k, norm_mul, norm_real, Real.norm_eq_abs, abs_div, abs_norm, abs_of_pos hr]
          exact mul_le_mul_of_nonneg_left
            ((hB _ ⟨_, hρ w hw, rfl⟩).trans (le_abs_self B)) (by positivity)
      · have : Tendsto (fun w => ‖w - z‖ / r * |B|) (𝓝 z) (𝓝 (‖z - z‖ / r * |B|)) :=
          Continuous.tendsto (by fun_prop) z
        simpa using this.mono_left nhdsWithin_le_nhds
    · have hρc : ContinuousAt ρ z := by
        have : ‖z - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hzp)
        fun_prop (disch := assumption)
      refine (ContinuousWithinAt.mul (by fun_prop) ?_)
      exact (hl _ (hρ z hzp)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hρc.continuousWithinAt,
        nhdsWithin_le_nhds (mem_of_superset (isOpen_compl_singleton.mem_nhds hzp) hρ)⟩)
  have hk0 : ∀ z ∈ sphere p r, exp (k z) = G z := fun z hz => by
    have hz' := mem_sphere_iff_norm.1 hz
    simp [k, ρ, hz', hr.ne', hexp z hz]
  have hG'in : EqOn G' (fun z => exp (k z)) (closedBall p r) := fun z hz => if_pos hz
  have hG'out : EqOn G' G (U \ ball p r) := fun z hz => by
    by_cases h : z ∈ closedBall p r
    · rw [hG'in h]
      exact hk0 z (mem_sphere.2 (le_antisymm h (not_lt.1 hz.2)))
    · exact if_neg h
  refine ⟨G', fun z hz => ?_, fun z hz => ?_, hG'out⟩
  · have hUeq : U = closedBall p r ∪ (U \ ball p r) := by
      exact (union_sdiff_cancel' ball_subset_closedBall hU).symm
    rw [hUeq]
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases h : z ∈ closedBall p r
      · exact ((hk.cexp).congr hG'in) z h
      · exact continuousWithinAt_of_notMem_closure (by rwa [isClosed_closedBall.closure_eq])
    · by_cases h : z ∈ ball p r
      · exact continuousWithinAt_of_notMem_closure fun hc =>
          (closure_minimal (fun w hw => hw.2) isOpen_ball.isClosed_compl hc) h
      · refine ((hG.mono ?_).congr hG'out) z ⟨hz, h⟩
        exact fun w hw => ⟨hw.1, fun e => hw.2 (by simp [mem_singleton_iff.1 e, hr])⟩
  · by_cases h : z ∈ closedBall p r
    · rw [hG'in h]
      exact exp_ne_zero _
    · simp only [G', if_neg h]
      exact h0 z ⟨hz, fun e => h (by simp [mem_singleton_iff.1 e, hr.le])⟩

/-- Disjoint punctures are filled in one after another. -/
theorem exists_extension_of_finset {U : Set ℂ} (T : Finset ℂ) (hr : 0 < r)
    (hU : ∀ q ∈ T, closedBall q r ⊆ U)
    (hdisj : (T : Set ℂ).PairwiseDisjoint fun q => closedBall q r) {G : ℂ → ℂ}
    (hG : ContinuousOn G (U \ T)) (h0 : ∀ z ∈ U \ (T : Set ℂ), G z ≠ 0)
    (hturn : ∀ q ∈ T, logChange (fun t => G (smallCircle q r t)) = 0) :
    ∃ G' : ℂ → ℂ, ContinuousOn G' U ∧ (∀ z ∈ U, G' z ≠ 0) ∧
      EqOn G' G (U \ ⋃ q ∈ T, ball q r) := by
  classical
  induction T using Finset.induction_on generalizing G with
  | empty => exact ⟨G, by simpa using hG, by simpa using h0, fun z _ => rfl⟩
  | insert a T ha ih =>
    have hne : ∀ q ∈ T, a ≠ q := fun q hq e => ha (e ▸ hq)
    have haT : ∀ q ∈ T, Disjoint (closedBall a r) (closedBall q r) := fun q hq =>
      hdisj (by simp) (by simp [hq]) (hne q hq)
    obtain ⟨G₁, hG₁, h₁0, h₁⟩ := exists_extension_of_logChange_eq_zero (U := U \ T) hr
      (p := a) (fun z hz => ⟨hU a (Finset.mem_insert_self a T) hz, fun hzT =>
        disjoint_left.1 (haT z hzT) hz (mem_closedBall_self hr.le)⟩)
      (hG.mono fun z hz => by simpa [and_assoc, and_comm] using hz)
      (fun z hz => h0 z (by simpa [and_assoc, and_comm] using hz))
      (hturn a (Finset.mem_insert_self a T))
    obtain ⟨G', hG', h'0, h'⟩ := ih (fun q hq => hU q (Finset.mem_insert_of_mem hq))
      (hdisj.subset (by simp)) hG₁ h₁0 fun q hq => by
        rw [← hturn q (Finset.mem_insert_of_mem hq)]
        congr 1
        funext t
        have hm := sphere_subset_closedBall (smallCircle_mem_sphere (p := q) hr.le t)
        refine h₁ ⟨⟨hU q (Finset.mem_insert_of_mem hq) hm, fun hT => ?_⟩, fun hb => ?_⟩
        · rcases eq_or_ne (smallCircle q r t) q with e | e
          · have := norm_smallCircle_sub q hr.le t
            simp [e] at this
            exact hr.ne this
          · exact disjoint_left.1 (hdisj (by simp [hq]) (by simp [Finset.mem_coe.1 hT]) e.symm)
              hm (mem_closedBall_self hr.le)
        · exact disjoint_left.1 (haT q hq) (ball_subset_closedBall hb) hm
    refine ⟨G', hG', h'0, fun z hz => ?_⟩
    simp only [Finset.set_biUnion_insert, Set.mem_sdiff, mem_union, not_or] at hz
    rw [h' ⟨hz.1, hz.2.2⟩]
    exact h₁ ⟨⟨hz.1, fun hT => hz.2.2 (mem_biUnion hT (mem_ball_self hr))⟩, hz.2.1⟩

/-- On a small circle about a point the differences from another point turn no times. -/
theorem logChange_smallCircle_sub {q : ℂ} (hr : 0 ≤ r) (h : r < ‖p - q‖) :
    logChange (fun t => smallCircle p r t - q) = 0 :=
  logChange_eq_zero_of_norm_sub_lt (A := p - q) (by unfold smallCircle; fun_prop)
    (fun t => by rw [sub_sub_sub_cancel_right, norm_smallCircle_sub p hr t]; exact h)
    (by rw [smallCircle_zero_eq_one])

/-- A small circle turns once about its centre. -/
theorem logChange_smallCircle_self (hr : r ≠ 0) :
    logChange (fun t => smallCircle p r t - p) = 2 * π * Complex.I := by
  simp only [smallCircle, add_sub_cancel_left]
  rw [logChange_const_mul (ofReal_ne_zero.2 hr) (by fun_prop) fun t => exp_ne_zero _,
    logChange_exp_two_pi]

/-- **The argument principle for chains.** -/
theorem sum_logChange_eq_sum_mul {U : Set ℂ} {c : ℂ} (hstar : StarConvex ℝ c U) (hc : c ∈ U)
    (S : Finset ℂ) (hS : ∀ q ∈ S, U ∈ 𝓝 q) {F : ℂ → ℂ} (hF : ContinuousOn F (U \ S))
    (h0 : ∀ z ∈ U \ (S : Set ℂ), F z ≠ 0) (m : ℂ → ℤ)
    (hm : ∀ q ∈ S, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      logChange (fun t => F (smallCircle q δ t)) = m q * (2 * π * Complex.I))
    {ι : Type*} [Fintype ι] (γ : ι → I → ℂ) (hγ : ∀ i, Continuous (γ i))
    (hmem : ∀ i t, γ i t ∈ U \ (S : Set ℂ))
    (hbd : ∀ l : ℂ → ℂ, ∑ i, (l (γ i 1) - l (γ i 0)) = 0) :
    ∑ i, logChange (fun t => F (γ i t)) =
      ∑ q ∈ S, (m q : ℂ) * ∑ i, logChange (fun t => γ i t - q) := by
  classical
  -- one radius for all the punctures
  have hfar : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q ∈ S, logChange (fun t => F (smallCircle q δ t)) =
      m q * (2 * π * Complex.I) ∧ closedBall q δ ⊆ U ∧ (∀ q' ∈ S, q ≠ q' → 2 * δ < ‖q - q'‖) ∧
      ∀ i t, δ < ‖γ i t - q‖ := by
    rw [eventually_all_finset]
    intro q hq
    have hpos : ∀ {a : ℝ}, 0 < a → ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < a := fun ha =>
      nhdsWithin_le_nhds (Iio_mem_nhds ha)
    refine (hm q hq).and (Eventually.and ?_ (Eventually.and ?_ ?_))
    · obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hS q hq)
      exact (hpos hε).mono fun δ hδ => (closedBall_subset_closedBall hδ.le).trans hεU
    · rw [eventually_all_finset]
      intro q' _
      rcases eq_or_ne q q' with e | e
      · exact Eventually.of_forall fun _ h => absurd e h
      · exact (hpos (half_pos (norm_pos_iff.2 (sub_ne_zero.2 e)))).mono fun δ hδ _ => by linarith
    · rw [eventually_all]
      intro i
      obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
        ((hγ i).sub continuous_const).norm.continuousOn
      have hne : γ i t₀ - q ≠ 0 := sub_ne_zero.2 fun e => (hmem i t₀).2 (e ▸ hq)
      exact (hpos (norm_pos_iff.2 hne)).mono fun δ hδ t => hδ.trans_le (ht₀ (mem_univ t))
  obtain ⟨δ, hfar, hδ⟩ := (hfar.and self_mem_nhdsWithin).exists
  replace hδ : 0 < δ := hδ
  let P : ℂ → ℂ := fun z => ∏ q ∈ S, (z - q) ^ (-m q)
  have hP0 : ∀ z ∉ (S : Set ℂ), P z ≠ 0 := fun z hz => Finset.prod_ne_zero_iff.2 fun q hq =>
    zpow_ne_zero _ (sub_ne_zero.2 fun e => hz (e ▸ hq))
  have hPc : ContinuousOn P (S : Set ℂ)ᶜ := continuousOn_finsetProd _ fun q hq =>
    ((continuous_id.sub continuous_const).continuousOn).zpow₀ _ fun z hz =>
      .inl (sub_ne_zero.2 fun e => hz (show z ∈ S from (show z = q from e) ▸ hq))
  have hPlog : ∀ g : I → ℂ, Continuous g → (∀ t, g t ∉ (S : Set ℂ)) →
      logChange (fun t => P (g t)) = ∑ q ∈ S, -(m q : ℂ) * logChange (fun t => g t - q) := by
    intro g hg hgS
    have hne : ∀ q ∈ S, ∀ t, g t - q ≠ 0 := fun q hq t => sub_ne_zero.2 fun e => hgS t (e ▸ hq)
    rw [logChange_prod S (fun q t => (g t - q) ^ (-m q))
      (fun q hq => (hg.sub continuous_const).zpow₀ _ fun t => .inl (hne q hq t))
      fun q hq t => zpow_ne_zero _ (hne q hq t)]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← Int.cast_neg]
    exact logChange_zpow (hg.sub continuous_const) (hne q hq) _
  have hcirc : ∀ q ∈ S, ∀ t, smallCircle q δ t ∈ U \ (S : Set ℂ) := fun q hq t => by
    refine ⟨(hfar q hq).2.1 (sphere_subset_closedBall (smallCircle_mem_sphere hδ.le t)), fun h => ?_⟩
    have hn := norm_smallCircle_sub q hδ.le t
    rcases eq_or_ne q (smallCircle q δ t) with e | e
    · rw [← e, sub_self, norm_zero] at hn
      exact hδ.ne hn
    · have := (hfar q hq).2.2.1 _ h e
      rw [norm_sub_rev, hn] at this
      linarith
  obtain ⟨G', hG', h'0, h'⟩ := exists_extension_of_finset S hδ (fun q hq => (hfar q hq).2.1)
    (fun q hq q' hq' e => by
      rw [Function.onFun]
      exact closedBall_disjoint_closedBall (by
        rw [dist_eq_norm]; linarith [(hfar q hq).2.2.1 q' hq' e]))
    (hF.mul (hPc.mono fun z hz => hz.2))
    (fun z hz => mul_ne_zero (h0 z hz) (hP0 z hz.2)) fun q hq => by
      have hc : Continuous (smallCircle q δ) := by unfold smallCircle; fun_prop
      show logChange (fun t => F (smallCircle q δ t) * P (smallCircle q δ t)) = 0
      rw [logChange_mul (γ := fun t => F (smallCircle q δ t))
        (γ' := fun t => P (smallCircle q δ t))
        (hF.comp_continuous hc (hcirc q hq)) (fun t => h0 _ (hcirc q hq t))
        (hPc.comp_continuous hc fun t => (hcirc q hq t).2) (fun t => hP0 _ (hcirc q hq t).2),
        hPlog _ hc (fun t => (hcirc q hq t).2), (hfar q hq).1, Finset.sum_eq_single_of_mem q hq]
      · rw [logChange_smallCircle_self hδ.ne']
        ring
      · intro q' hq' e
        rw [logChange_smallCircle_sub hδ.le
          (by linarith [(hfar q hq).2.2.1 q' hq' e.symm]), mul_zero]
  obtain ⟨l, hl, hexp⟩ := exists_continuousOn_log_of_starConvex hstar hc hG' h'0
  have hsum : ∑ i, logChange (fun t => F (γ i t) * P (γ i t)) = 0 := by
    rw [← hbd l]
    refine Finset.sum_congr rfl fun i _ => logChange_eq
      (ℓ := fun t => l (γ i t)) (hl.comp_continuous (hγ i) fun t => (hmem i t).1) fun t => ?_
    rw [hexp _ (hmem i t).1, h' ⟨(hmem i t).1, by
      simp only [mem_iUnion, mem_ball, dist_eq_norm, not_exists, not_lt]
      exact fun q hq => ((hfar q hq).2.2.2 i t).le⟩]
    rfl
  have hsplit : ∀ i, logChange (fun t => F (γ i t) * P (γ i t)) =
      logChange (fun t => F (γ i t)) +
        ∑ q ∈ S, -(m q : ℂ) * logChange (fun t => γ i t - q) := fun i => by
    rw [logChange_mul (γ := fun t => F (γ i t)) (γ' := fun t => P (γ i t))
      (hF.comp_continuous (hγ i) (hmem i)) (fun t => h0 _ (hmem i t))
      (hPc.comp_continuous (hγ i) fun t => (hmem i t).2) (fun t => hP0 _ (hmem i t).2),
      hPlog _ (hγ i) fun t => (hmem i t).2]
  simp only [hsplit, Finset.sum_add_distrib] at hsum
  rw [Finset.sum_comm] at hsum
  simp only [← Finset.mul_sum, neg_mul, Finset.sum_neg_distrib] at hsum
  linear_combination hsum

end Complex
