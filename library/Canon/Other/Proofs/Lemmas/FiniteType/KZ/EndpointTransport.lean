import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Rectangle
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Tangential

/-!
# Moving the end point of a tangential solution

For a connection `(a / z + ρ z) dz` with `ρ` holomorphic, the value at the end of the segment from
`0` to `q`
of the tangential solution along it, times `q ^ a`, is a solution of the connection as `q` moves:
`Canon.NilpotentODE.isSolutionOn_endpoint`.
-/

noncomputable section

open Set Filter Topology NormedSpace MeasureTheory

namespace Canon.NilpotentODE

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {I : Submodule ℂ 𝔸} {n : ℕ}

/-- The regular part of `(a / z + ρ z) dz` on the segment `z = t q`. -/
def segmentRegular (ρ : ℂ → 𝔸) (q : ℂ) (t : ℝ) : 𝔸 := q • ρ (t * q)

/-- The value of `(a / z + ρ z) dz` on the velocity `q'` of `z = t q` for fixed `t`. -/
def radialCoeff (a : 𝔸) (ρ : ℂ → 𝔸) (q q' : ℂ) (t : ℝ) : 𝔸 :=
  (q' / q) • a + (q' * t) • ρ (t * q)

/-- The regular part on a segment lies in any space containing the values of `ρ`. -/
theorem segmentRegular_mem {ρ : ℂ → 𝔸} (hρI : ∀ z, ρ z ∈ I) (q : ℂ) (t : ℝ) :
    segmentRegular ρ q t ∈ I :=
  I.smul_mem _ (hρI _)

/-- The regular part is continuous along a segment inside the domain of `ρ`. -/
theorem continuousOn_segmentRegular {ρ : ℂ → 𝔸} {U : Set ℂ} (hρ : ContinuousOn ρ U) {q : ℂ} {T : ℝ}
    (hseg : ∀ t ∈ Ico 0 T, (t : ℂ) * q ∈ U) :
    ContinuousOn (segmentRegular ρ q) (Ico 0 T) :=
  (hρ.comp (by fun_prop) hseg).const_smul q

/-- The regular part `b / (z - 1)` of the KZ connection. -/
def kzField (b : 𝔸) (z : ℂ) : 𝔸 := (z - 1)⁻¹ • b

/-- The regular part of the KZ connection lies in any space containing its residue. -/
theorem kzField_mem {b : 𝔸} (hb : b ∈ I) (z : ℂ) : kzField b z ∈ I := I.smul_mem _ hb

/-- The regular part of the KZ connection is holomorphic away from `1`. -/
theorem differentiableOn_kzField (b : 𝔸) : DifferentiableOn ℂ (kzField b) {1}ᶜ := fun _ hz =>
  (((differentiableAt_id.sub_const (1 : ℂ)).inv (sub_ne_zero.2 hz)).smul_const b
    ).differentiableWithinAt

variable [CompleteSpace 𝔸]

/-- A tangential solution after a change of variable with linear leading term. -/
theorem IsTangentialSolution.comp {C : 𝔸} {R R' G : ℝ → 𝔸} {T T' : ℝ}
    (hG : IsTangentialSolution C R G T) {φ φ' : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ) (hT' : 0 < T')
    (hmaps : MapsTo φ (Ioo 0 T') (Ioo 0 T)) (hφ : ∀ t ∈ Ioo 0 T', HasDerivAt φ (φ' t) t)
    (hlim : Tendsto (fun t => φ t / t) (𝓝[>] 0) (𝓝 μ))
    (hR : ∀ t ∈ Ioo 0 T', φ' t • poleCoeff C R (φ t) = poleCoeff C R' t) :
    IsTangentialSolution C R' (fun t => G (φ t) * logExp (-C) μ) T' := by
  refine ⟨fun t ht => ?_, ?_⟩
  · simpa [hR t ht] using ((hG.1.comp hmaps hφ).mul_const (logExp (-C) μ)) t ht
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 T' := Ioo_mem_nhdsGT hT'
  have hφ0 : Tendsto φ (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hmem.mono fun t ht => (hmaps ht).1⟩
    have := hlim.mul (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ))))
    rw [mul_zero] at this
    exact this.congr' (hmem.mono fun t ht => by simp [ht.1.ne'])
  have h1 : Tendsto (fun t => logExp C (φ t / t)) (𝓝[>] 0) (𝓝 (logExp C μ)) :=
    (continuousAt_logExp C hμ.ne').tendsto.comp hlim
  have h2 := (h1.mul (hG.2.comp hφ0)).mul_const (logExp (-C) μ)
  rw [mul_one, logExp_mul_neg] at h2
  refine h2.congr' (hmem.mono fun t ht => ?_)
  have e : logExp (-C) t = logExp C (φ t / t) * logExp (-C) (φ t) := by
    rw [logExp_neg_eq, logExp_neg_eq, logExp, ← exp_smul_add,
      Real.log_div (hmaps ht).1.ne' ht.1.ne']
    push_cast
    congr 2
    ring
  simp only [Function.comp_apply, e, mul_assoc]

/-- Solutions whose coefficients tend to zero uniformly have equal limits at two times. -/
theorem tendsto_of_isSolutionOn (hI : I ^ n = ⊥) {ι : Type*} {l : Filter ι}
    {κ V : ι → ℝ → 𝔸} {ε : ι → ℝ} {c d s₀ s : ℝ} {v : 𝔸}
    (hs₀ : c < s₀) (hle : s₀ ≤ s) (hs : s < d)
    (hV : ∀ᶠ i in l, IsSolutionOn (κ i) (V i) (Ioo c d) ∧ ContinuousOn (κ i) (Ioo c d) ∧
      (∀ σ ∈ Ioo c d, κ i σ ∈ I) ∧ ∀ σ ∈ Icc s₀ s, ‖κ i σ‖ ≤ ε i)
    (hε : Tendsto ε l (𝓝 0)) (h₀ : Tendsto (fun i => V i s₀) l (𝓝 v)) :
    Tendsto (fun i => V i s) l (𝓝 v) := by
  have hmem : s₀ ∈ Ioo c d := ⟨hs₀, hle.trans_lt hs⟩
  suffices key : Tendsto (fun i => V i s - V i s₀) l (𝓝 0) by simpa using key.add h₀
  refine squeeze_zero_norm' (a := fun i =>
    (∑ k ∈ Finset.range n, (ε i * (s - s₀)) ^ (k + 1)) * ‖(1 : 𝔸)‖ * ‖V i s₀‖)
    (hV.mono fun i ⟨hsol, hcont, hκ, hbd⟩ => ?_) ?_
  · obtain ⟨W, hW, hlim, hWbd⟩ := exists_solution hI hcont hκ (Ioo_subset_Icc_self hmem) fun t ht =>
      (hcont.mono (ordConnected_Ioo.uIcc_subset hmem ht)).intervalIntegrable
    have : (𝓝[Ioo c d] s₀).NeBot := nhdsWithin_neBot_of_mem hmem
    have heq := hsol.eqOn hI (hW.mul_const (V i s₀)) hκ isOpen_Ioo isPreconnected_Ioo
      (l := 𝓝[Ioo c d] s₀) self_mem_nhdsWithin (hsol.continuousOn s₀ hmem)
      (by simpa using hlim.mul_const (V i s₀))
    have hint : IntervalIntegrable (κ i) volume s₀ s :=
      (hcont.mono (ordConnected_Ioo.uIcc_subset hmem ⟨hs₀.trans_le hle, hs⟩)).intervalIntegrable
    rw [heq ⟨hs₀.trans_le hle, hs⟩, show W s * V i s₀ - V i s₀ = (W s - 1) * V i s₀ by
      rw [sub_mul, one_mul]]
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((hWbd s ⟨hs₀.trans_le hle, hs⟩ hle).trans ?_) (norm_nonneg _))
    refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun k _ => ?_) (norm_nonneg _)
    refine pow_le_pow_left₀ (intervalIntegral.integral_nonneg hle fun _ _ => norm_nonneg _) ?_ _
    exact (intervalIntegral.integral_mono_on hle hint.norm intervalIntegrable_const hbd).trans_eq
      (by simp [mul_comm])
  · simpa using (((tendsto_finsetSum (Finset.range n) fun k _ =>
      (hε.mul_const (s - s₀)).pow (k + 1)).mul_const ‖(1 : 𝔸)‖).mul h₀.norm)

variable (hN : IsNilpotentSpace I n) {a : 𝔸} {ρ : ℂ → 𝔸} {U : Set ℂ} (ha : a ∈ I)
  (hρI : ∀ z, ρ z ∈ I) (hU : IsOpen U) (hρ : DifferentiableOn ℂ ρ U)
  {q q' L : ℝ → ℂ} {c d T : ℝ}
  (hq : ∀ σ ∈ Ioo c d, HasDerivAt q (q' σ) σ) (hq' : DifferentiableOn ℝ q' (Ioo c d))
  (hL : ∀ σ ∈ Ioo c d, HasDerivAt L (q' σ / q σ) σ)
  (hT : 1 < T) (hseg : ∀ σ ∈ Ioo c d, ∀ t ∈ Ico 0 T, (t : ℂ) * q σ ∈ U)

include hN ha hρI hρ hq hq' hL hT hseg in
/-- Near the pole, the joint solution conjugated by the logarithm hardly moves along the path. -/
theorem tendsto_gauge_joint {Z : ℝ → ℝ → 𝔸}
    (hZ : ∀ t ∈ Ioo 0 T,
      IsSolutionOn (fun σ => radialCoeff a ρ (q σ) (q' σ) t) (Z t) (Ioo c d))
    {s₀ s : ℝ} (hs₀ : c < s₀) (hle : s₀ ≤ s) (hs : s < d) {v : 𝔸}
    (h₀ : Tendsto (fun t => exp (-(Real.log t : ℂ) • a) * Z t s₀) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun t => exp (-((Real.log t : ℂ) + (L s - L s₀)) • a) * Z t s) (𝓝[>] 0) (𝓝 v) := by
  have hsub : Icc s₀ s ⊆ Ioo c d := fun σ hσ => ⟨hs₀.trans_le hσ.1, hσ.2.trans_lt hs⟩
  have hqc : ContinuousOn q (Ioo c d) := fun σ hσ => (hq σ hσ).continuousAt.continuousWithinAt
  have hLc : ContinuousOn L (Ioo c d) := fun σ hσ => (hL σ hσ).continuousAt.continuousWithinAt
  have hprod : Icc (0 : ℝ) 1 ×ˢ Icc s₀ s ⊆ Ico 0 T ×ˢ Ioo c d :=
    prod_mono (fun t ht => ⟨ht.1, ht.2.trans_lt hT⟩) hsub
  have hcoef : ContinuousOn (fun x : ℝ × ℝ => q' x.2 • ρ ((x.1 : ℂ) * q x.2))
      (Ico 0 T ×ˢ Ioo c d) :=
    (hq'.continuousOn.comp continuousOn_snd fun x hx => hx.2).smul
      (hρ.continuousOn.comp ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
        (hqc.comp continuousOn_snd fun x hx => hx.2)) fun x hx => hseg x.2 hx.2 x.1 hx.1)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hcoef.mono hprod)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hLc.mono hsub).sub (continuousOn_const (c := L s₀)))
  set S := ∑ k ∈ Finset.range (n + 1), ‖a ^ k‖
  set B := S ^ 2 * ((1 + max K 0) ^ (2 * n) * (1 + 2 * (2 * n : ℕ) : ℝ) ^ (2 * n))
  have hB : 0 ≤ B := by positivity
  refine tendsto_of_isSolutionOn hN.pow_eq_bot (κ := fun t σ => exp (-((Real.log t : ℂ) +
      (L σ - L s₀)) • a) * (radialCoeff a ρ (q σ) (q' σ) t - (q' σ / q σ) • a) *
      exp (((Real.log t : ℂ) + (L σ - L s₀)) • a))
    (V := fun t σ => exp (-((Real.log t : ℂ) + (L σ - L s₀)) • a) * Z t σ)
    (ε := fun t => max M 0 * B * Real.sqrt t)
    hs₀ hle hs ?_ ?_ (by simpa using h₀)
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have ht' : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans hT⟩
    refine ⟨(hZ t ht').gauge (l := fun σ => (Real.log t : ℂ) + (L σ - L s₀))
      (l' := fun σ => q' σ / q σ) fun σ hσ => ((hL σ hσ).sub_const _).const_add _,
      ?_, fun σ hσ => ?_, fun σ hσ => ?_⟩
    · simp only [radialCoeff, add_sub_cancel_left]
      refine ContinuousOn.mul (ContinuousOn.mul (fun σ hσ => ?_) ?_) fun σ hσ => ?_
      · exact (hasDerivAt_exp_smul a ((((hL σ hσ).sub_const _).const_add _).neg)
          ).continuousAt.continuousWithinAt
      · exact (hq'.continuousOn.mul continuousOn_const).smul
          (hρ.continuousOn.comp (continuousOn_const.mul hqc)
            fun σ hσ => hseg σ hσ t ⟨ht.1.le, ht'.2⟩)
      · exact (hasDerivAt_exp_smul a (((hL σ hσ).sub_const _).const_add _)
          ).continuousAt.continuousWithinAt
    · simp only [radialCoeff, add_sub_cancel_left]
      exact hN.exp_conj_mem ha _ _ (I.smul_mem _ (hρI _))
    · have hl : 1 + ‖(Real.log t : ℂ) + (L σ - L s₀)‖ ≤ (1 + max K 0) * (1 + |Real.log t|) := by
        have := (norm_add_le (Real.log t : ℂ) (L σ - L s₀)).trans
          (add_le_add (le_of_eq (Complex.norm_real _)) ((hK σ hσ).trans (le_max_left _ 0)))
        nlinarith [this, mul_nonneg (le_max_right K 0) (abs_nonneg (Real.log t)),
          Real.norm_eq_abs (Real.log t)]
      have hexp : ∀ x : ℂ, ‖x‖ = ‖(Real.log t : ℂ) + (L σ - L s₀)‖ →
          ‖exp (x • a)‖ ≤ S * ((1 + max K 0) * (1 + |Real.log t|)) ^ n := fun x hx =>
        (hN.norm_exp_smul_le ha x).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by rwa [hx]) n) (by positivity))
      have hsc : ‖(q' σ * t) • ρ (t * q σ)‖ ≤ max M 0 * t := by
        rw [mul_comm (q' σ) (t : ℂ), mul_smul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg ht.1.le, mul_comm (max M 0)]
        exact mul_le_mul_of_nonneg_left
          ((hM (t, σ) ⟨⟨ht.1.le, ht.2.le⟩, hσ⟩).trans (le_max_left _ _)) ht.1.le
      simp only [radialCoeff, add_sub_cancel_left]
      refine (norm_mul_le_of_le (norm_mul_le_of_le (hexp _ (norm_neg _))
        hsc) (hexp _ rfl)).trans ?_
      calc _ = max M 0 * (S ^ 2 * ((1 + max K 0) ^ (2 * n) *
            ((1 + |Real.log t|) ^ (2 * n) * t))) := by simp only [mul_pow]; ring
        _ ≤ max M 0 * (S ^ 2 * ((1 + max K 0) ^ (2 * n) *
            (((1 + 2 * (2 * n : ℕ) : ℝ) ^ (2 * n) * t ^ (-(1 / 2) : ℝ)) * t))) := by
          gcongr
          · exact ht.1.le
          · exact one_add_abs_log_pow_le (2 * n) ht.1 ht.2.le
        _ = _ := by
          rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = -(1 / 2) + 1 by norm_num,
            Real.rpow_add ht.1, Real.rpow_one]
          simp only [B]
          norm_num
          ring
  · simpa using ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul
      (max M 0 * B)

include hN ha hρI hU hρ hq hq' hT hseg in
/-- The flows along the segments and along the path have a joint solution. -/
theorem exists_joint_segment (hq₀ : ∀ σ ∈ Ioo c d, q σ ≠ 0) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo c d) :
    ∃ Z : ℝ → ℝ → 𝔸, Z 1 s₀ = 1 ∧
      (∀ σ ∈ Ioo c d,
        IsSolutionOn (poleCoeff a (segmentRegular ρ (q σ))) (fun t => Z t σ) (Ioo 0 T)) ∧
      ∀ t ∈ Ioo 0 T, IsSolutionOn (fun σ => radialCoeff a ρ (q σ) (q' σ) t) (Z t) (Ioo c d) := by
  have hqd : DifferentiableOn ℝ q (Ioo c d) := fun σ hσ =>
    (hq σ hσ).differentiableAt.differentiableWithinAt
  have hof : Differentiable ℝ fun x : ℝ × ℝ => (x.1 : ℂ) :=
    Complex.ofRealCLM.differentiable.comp differentiable_fst
  set s := Ioo (0 : ℝ) T ×ˢ Ioo c d
  have hs : IsOpen s := isOpen_Ioo.prod isOpen_Ioo
  have hQ : DifferentiableOn ℝ (fun x : ℝ × ℝ => q x.2) s :=
    hqd.comp differentiableOn_snd fun x hx => hx.2
  have hQ' : DifferentiableOn ℝ (fun x : ℝ × ℝ => q' x.2) s :=
    hq'.comp differentiableOn_snd fun x hx => hx.2
  have harg : ∀ x ∈ s, (x.1 : ℂ) * q x.2 ∈ U := fun x hx =>
    hseg x.2 hx.2 x.1 ⟨hx.1.1.le, hx.1.2⟩
  have hρR : DifferentiableOn ℝ (fun x : ℝ × ℝ => ρ ((x.1 : ℂ) * q x.2)) s :=
    (hρ.restrictScalars ℝ).comp (hof.differentiableOn.mul hQ) harg
  set Ωu : ℝ × ℝ → 𝔸 := fun x => poleCoeff a (segmentRegular ρ (q x.2)) x.1
  set Ωv : ℝ × ℝ → 𝔸 := fun x => radialCoeff a ρ (q x.2) (q' x.2) x.1
  have hu : DifferentiableOn ℝ Ωu s := by
    simp only [Ωu, poleCoeff, segmentRegular]
    exact ((hof.differentiableOn.inv fun x hx => by simpa using hx.1.1.ne').smul_const a).add
      (hQ.smul hρR)
  have hv : DifferentiableOn ℝ Ωv s := by
    simp only [Ωv, radialCoeff, div_eq_mul_inv]
    exact ((hQ'.mul (hQ.inv fun x hx => hq₀ x.2 hx.2)).smul_const a).add
      ((hQ'.mul hof.differentiableOn).smul hρR)
  suffices h : (∀ x ∈ s, fderiv ℝ Ωu x (0, 1) = fderiv ℝ Ωv x (1, 0)) ∧
      ∀ x ∈ s, Commute (Ωu x) (Ωv x) by
    obtain ⟨Z, hZ₀, hZ⟩ := exists_rectangle_solution hN.pow_eq_bot (x₀ := (1, s₀)) hu hv h.1 h.2
      (fun x hx => ⟨I.add_mem (I.smul_mem _ ha) (segmentRegular_mem hρI _ _),
        I.add_mem (I.smul_mem _ ha) (I.smul_mem _ (hρI _))⟩) ⟨⟨one_pos, hT⟩, hs₀⟩ 1
    exact ⟨fun t σ => Z (t, σ), hZ₀, fun σ hσ t ht => (hZ t ht σ hσ).1,
      fun t ht σ hσ => (hZ t ht σ hσ).2⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨t, σ⟩ := x
    have h1 := ((hu.differentiableAt (hs.mem_nhds hx)).hasFDerivAt.comp_hasDerivAt σ
      ((hasDerivAt_const σ t).prodMk (hasDerivAt_id σ)))
    have h2 := ((hv.differentiableAt (hs.mem_nhds hx)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t σ)))
    have hD := (hρ.differentiableAt (hU.mem_nhds (harg _ hx))).hasDerivAt
    set D := deriv ρ ((t : ℂ) * q σ)
    have h1' : HasDerivAt (fun r => Ωu (t, r))
        (q' σ • ρ ((t : ℂ) * q σ) + (t * q σ * q' σ) • D) σ := by
      simp only [Ωu, poleCoeff, segmentRegular]
      refine (((hq σ hx.2).smul (hD.scomp σ ((hq σ hx.2).const_mul (t : ℂ)))).const_add _
        ).congr_deriv ?_
      rw [Function.comp_apply, smul_smul, add_comm]
      ring_nf
    have h2' : HasDerivAt (fun r => Ωv (r, σ))
        (q' σ • ρ ((t : ℂ) * q σ) + (t * q σ * q' σ) • D) t := by
      have ht : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
      simp only [Ωv, radialCoeff]
      refine (((ht.const_mul (q' σ)).smul (hD.scomp t (ht.mul_const (q σ)))).const_add _
        ).congr_deriv ?_
      rw [Function.comp_apply, smul_smul, add_comm, mul_one, one_mul]
      ring_nf
    exact (h1.unique h1').trans (h2.unique h2').symm
  · have hne : (x.1 : ℂ) ≠ 0 := by simpa using hx.1.1.ne'
    have h0 := hq₀ x.2 hx.2
    have he : Ωv x = ((q' x.2 * x.1) / q x.2) • Ωu x := by
      simp only [Ωu, Ωv, poleCoeff, radialCoeff, segmentRegular, smul_add, smul_smul]
      congr 2 <;> field_simp
    rw [he]
    exact (Commute.refl _).smul_right _

include hN ha hρI hU hρ hq hq' hL hT hseg in
/-- The value at the moving end point solves the connection along the path. -/
theorem isSolutionOn_endpoint (hq₀ : ∀ σ ∈ Ioo c d, q σ ≠ 0) {g : ℝ → ℝ → 𝔸}
    (hg : ∀ σ ∈ Ioo c d, IsTangentialSolution a (segmentRegular ρ (q σ)) (g σ) T) :
    IsSolutionOn (fun σ => radialCoeff a ρ (q σ) (q' σ) 1)
      (fun σ => g σ 1 * exp (L σ • a)) (Ioo c d) := by
  intro s hs
  obtain ⟨s₀, hcs₀, hs₀s⟩ := exists_between hs.1
  have hs₀ : s₀ ∈ Ioo c d := ⟨hcs₀, hs₀s.trans hs.2⟩
  obtain ⟨Z, hZ₁, hZt, hZσ⟩ := exists_joint_segment hN ha hρI hU hρ hq hq' hT hseg hq₀ hs₀
  have h1 : (1 : ℝ) ∈ Ioo 0 T := ⟨one_pos, hT⟩
  have hmem : ∀ σ, ∀ t ∈ Ioo 0 T, poleCoeff a (segmentRegular ρ (q σ)) t ∈ I := fun σ t _ =>
    poleCoeff_mem ha (segmentRegular_mem hρI _ t)
  have heq₀ : EqOn (g s₀) (fun t => Z t s₀ * g s₀ 1) (Ioo 0 T) :=
    (hg s₀ hs₀).1.eqOn hN.pow_eq_bot ((hZt s₀ hs₀).mul_const _) (hmem s₀) isOpen_Ioo
      isPreconnected_Ioo (l := pure 1) (mem_pure.2 h1) (tendsto_pure_nhds _ 1)
      (by simpa [hZ₁] using tendsto_pure_nhds (fun t => Z t s₀ * g s₀ 1) 1)
  have key : ∀ σ ∈ Ioo s₀ d,
      g σ 1 * exp (L σ • a) = Z 1 σ * (g s₀ 1 * exp (L s₀ • a)) := by
    intro σ hσ
    have hσ' : σ ∈ Ioo c d := ⟨hcs₀.trans hσ.1, hσ.2⟩
    have hlim := tendsto_gauge_joint hN ha hρI hρ hq hq' hL hT hseg
      (Z := fun t σ => Z t σ * g s₀ 1) (fun t ht => (hZσ t ht).mul_const _)
      hcs₀ hσ.1.le hσ.2 ((hg s₀ hs₀).2.congr'
        (eventually_of_mem (Ioo_mem_nhdsGT (one_pos.trans hT)) fun t ht => by
          rw [heq₀ ht, logExp_neg_eq]))
    have htan : IsTangentialSolution a (segmentRegular ρ (q σ))
        (fun t => Z t σ * (g s₀ 1 * exp (-(L σ - L s₀) • a))) T := by
      refine ⟨(hZt σ hσ').mul_const _, ?_⟩
      have := (hlim.const_mul (exp ((L σ - L s₀) • a))).mul_const (exp (-(L σ - L s₀) • a))
      rw [mul_one, exp_smul_mul_neg] at this
      refine this.congr fun t => ?_
      rw [logExp_neg_eq, show -(Real.log t : ℂ) =
        (L σ - L s₀) + -((Real.log t : ℂ) + (L σ - L s₀)) by ring, exp_smul_add]
      simp only [mul_assoc]
    rw [(hg σ hσ').eqOn hN ha (fun t _ => segmentRegular_mem hρI _ t) htan h1]
    simp only [mul_assoc, ← exp_smul_add]
    congr 4
    ring
  have hsd : s ∈ Ioo s₀ d := ⟨hs₀s, hs.2⟩
  have hZs := (hZσ 1 h1).mul_const (g s₀ 1 * exp (L s₀ • a)) s hs
  refine (hZs.congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds hsd.1 hsd.2) key)).congr_deriv ?_
  simp only [key s hsd]

end Canon.NilpotentODE
