/-
The flux of the cutoff in the coordinates of one scale.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.BlockWeights
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The flux in the coordinates of a scale

In the coordinates of a division into blocks the forms are assumed to converge as the scale tends
to zero, and to stay bounded on compact sets of offsets without collisions.  Then the weighted
integral of the flux of the cutoff tends to an integral over first members and offsets.

## Main definitions

* `Manifold3.KKT.BlockMap.genericSet`: offsets without collisions over configurations in `U`.
* `Manifold3.KKT.BlockMap.scaledForms`: the forms in the coordinates of the scale.
* `Manifold3.KKT.BlockMap.HasScaledLimit`: their convergence.
* `Manifold3.KKT.BlockMap.faceDensity`: the integrand of the limit.

## Main results

* `Manifold3.KKT.BlockMap.tendsto_integral_weight`
* `Manifold3.KKT.BlockMap.tendsto_integral_abs_weight`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Jacobi.PointClusters
open scoped Topology ContDiff

noncomputable section

namespace Manifold3.KKT

variable {m : ℕ} {p : Fin m × Fin 3 → Fin m × Fin 3} {T : Finset (Fin m × Fin 3)}
  {ι : Type*} [DecidableEq ι] {cl : Option (Fin m) → ι}
  (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
  {β : Fin m × Fin 3 → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}

/-- The weighted flux of the cutoff. -/
def cutoffIntegrand (cl : Option (Fin m) → ι)
    (β : Fin m × Fin 3 → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ) (W : (Fin m → R3) → ℝ) (t ε : ℝ)
    (x : Fin m → R3) : ℝ :=
  W x * fluxDensity hp hT β (t, x) (fderiv ℝ (cutoff cl ε) x)

omit [DecidableEq ι] in
/-- The value of the flux is continuous with the forms and the differential. -/
theorem continuousAt_fluxDensity {X : Type*} [TopologicalSpace X] {x : X}
    {γ : X → ℝ × (Fin m → R3)} {ℓ : X → (Fin m → R3) →L[ℝ] ℝ}
    (hγ : ∀ h ∈ T, ContinuousAt (fun y => β h (γ y)) x) (hℓ : ContinuousAt ℓ x) :
    ContinuousAt (fun y => fluxDensity hp hT β (γ y) (ℓ y)) x := by
  simp only [fluxDensity, fluxForm_apply, edgeForm_apply, formsAt_apply]
  refine tendsto_finsetSum _ fun a _ => Tendsto.mul ?_ (tendsto_finsetSum _ fun σ _ =>
    tendsto_const_nhds.mul (tendsto_finsetProd _ fun h hh => ?_))
  · exact (hℓ.clm_apply continuousAt_const).tendsto
  · exact (((hγ h hh).clm_apply continuousAt_const).clm_apply continuousAt_const).tendsto

/-- The weighted flux of the cutoff is continuous. -/
theorem continuous_cutoffIntegrand {W : (Fin m → R3) → ℝ} (hW : Continuous W) {t ε : ℝ}
    (hε : 0 < ε) (hβ : ∀ h ∈ T, ∀ x ∈ tsupport W, x ∈ separatedSet cl →
      ContinuousAt (fun y => β h (t, y)) x) : Continuous (cutoffIntegrand hp hT cl β W t ε) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport W
  swap
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    simp [cutoffIntegrand, hy]
  by_cases hs : x ∈ separatedSet cl
  · exact hW.continuousAt.mul (continuousAt_fluxDensity hp hT (fun h hh => hβ h hh x hx hs)
      ((contDiff_cutoff cl ε).continuous_fderiv (by simp)).continuousAt)
  · simp only [separatedSet, mem_ofPred_eq, not_forall] at hs
    obtain ⟨a, b, hab, hcl, heq⟩ := hs
    have h0 : cutoff cl ε =ᶠ[𝓝 x] 0 := cutoff_eventuallyEq_zero hε (c := (a, b))
      ((mem_clusterPairs cl).2 ⟨hab, hcl⟩)
      (by rw [pairVector_apply, not_not.1 heq, sub_self, norm_zero]; exact hε)
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [h0.fderiv (𝕜 := ℝ)] with y hy
    simp [cutoffIntegrand, hy, fluxDensity, fluxForm_apply]

namespace BlockMap

variable (f : BlockMap cl)

/-- The offsets without collisions over configurations in `U`. -/
def genericSet (U : Set (Fin m → R3)) : Set (Fin m → R3) :=
  {q | f.scaleMap 0 q ∈ U ∧ (∀ c ∈ f.blockPairs, f.offsetVector c q ≠ 0) ∧
    ∀ c ∈ f.crossPairs, pairVector c (f.scaleMap 0 q) ≠ 0}

/-- The forms in the coordinates at scale `ε`. -/
def scaledForms (β : Fin m × Fin 3 → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ) (ε : ℝ) (h : Fin m × Fin 3)
    (q : ℝ × (Fin m → R3)) : (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ :=
  pullForms (fun h => β h (q.1, f.scaleMap ε q.2)) (f.scaleMap ε) h

/-- In the coordinates of the scale the forms converge, boundedly on compact sets. -/
structure HasScaledLimit (T : Finset (Fin m × Fin 3))
    (β γ : Fin m × Fin 3 → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ)
    (I : Set ℝ) (U : Set (Fin m → R3)) : Prop where
  /-- The forms converge. -/
  tendsto : ∀ t ∈ I, ∀ q ∈ f.genericSet U, ∀ h ∈ T, ∀ u v,
    Tendsto (fun ε => f.scaledForms β ε h (t, q) u v) (𝓝[>] 0) (𝓝 (γ h (t, q) u v))
  /-- The limit forms are continuous in the offsets without collisions. -/
  continuousOn : ∀ t ∈ I, ∀ h ∈ T, ContinuousOn (fun q => γ h (t, q)) (f.genericSet U)
  /-- The forms are bounded near the limit. -/
  bounded : ∀ Q, IsCompact Q → Q ⊆ f.genericSet U → ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∀ t ∈ I, ∀ q ∈ Q, ∀ h ∈ T, ∀ u v, |f.scaledForms β ε h (t, q) u v| ≤ C * ‖u‖ * ‖v‖

/-- The integrand of the limit: the weight at the collapsed configuration times the flux of the
cutoff of the offsets. -/
def faceDensity (W : (Fin m → R3) → ℝ)
    (γ : Fin m × Fin 3 → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ) (t : ℝ) (q : Fin m → R3) : ℝ :=
  W (f.scaleMap 0 q) * fluxDensity hp hT γ (t, q) (fderiv ℝ f.blockCutoff q)

omit [DecidableEq ι] in
theorem offsetVector_first {a : Option (Fin m)} (q : Fin m → R3) :
    f.offsetVector (a, f.first a) q = f.offset a q := by
  simp [offsetVector, offset, f.idem]

theorem norm_le_of_blockPairs {C : ℝ} (hC : 0 ≤ C) {q : Fin m → R3}
    (h : ∀ c ∈ f.blockPairs, ‖f.offsetVector c q‖ ≤ C) (a : Option (Fin m)) :
    ‖f.offset a q‖ ≤ C := by
  by_cases ha : f.first a = a
  · simp [offset, ha, hC]
  · rw [← offsetVector_first]
    exact h _ (Finset.mem_filter.2
      ⟨(mem_clusterPairs cl).2 ⟨Ne.symm ha, (f.cluster a).symm⟩, (f.idem a).symm⟩)

/-- The compact set of offsets that the weight allows. -/
theorem exists_compact_generic {U K : Set (Fin m → R3)} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q, IsCompact Q ∧ Q ⊆ f.genericSet U ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q,
      f.scaleMap ε q ∈ K → (∀ c ∈ f.blockPairs, 1 ≤ ‖f.offsetVector c q‖ ∧
        ‖f.offsetVector c q‖ ≤ 2 / δ) →
      (∀ c ∈ f.crossPairs, δ ≤ ‖pairVector c (f.scaleMap ε q)‖) → q ∈ Q := by
  obtain ⟨ρ, hρ, hρU⟩ := hK.exists_cthickening_subset_open hU hKU
  set Q : Set (Fin m → R3) := {q | f.scaleMap 0 q ∈ Metric.cthickening ρ K ∧
    (∀ c ∈ f.blockPairs, 1 ≤ ‖f.offsetVector c q‖) ∧
    (∀ c ∈ f.crossPairs, δ / 2 ≤ ‖pairVector c (f.scaleMap 0 q)‖) ∧
    ∀ a, ‖f.offset a q‖ ≤ 2 / δ} with hQdef
  have hQc : IsClosed Q := by
    simp only [hQdef, ofPred_and, ofPred_forall]
    exact (Metric.isClosed_cthickening.preimage (f.scaleMap 0).continuous).inter
      ((isClosed_iInter fun c => isClosed_iInter fun _ =>
        isClosed_le continuous_const (f.offsetVector c).continuous.norm).inter
      ((isClosed_iInter fun c => isClosed_iInter fun _ => isClosed_le continuous_const
        ((pairVector c).continuous.comp (f.scaleMap 0).continuous).norm).inter
      (isClosed_iInter fun a => isClosed_le (f.offset a).continuous.norm continuous_const)))
  have hQb : Bornology.IsBounded Q := by
    obtain ⟨R, hR⟩ := (hK.cthickening (r := ρ)).isBounded.exists_norm_le
    refine (Metric.isBounded_closedBall (x := (0 : Fin m → R3)) (r := max (max R (2 / δ)) 0)).subset
      fun q hq => mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (le_max_right _ _)).2
        fun v => le_trans ?_ (le_max_left _ _))
    by_cases hv : f.first (some v) = some v
    · have h : f.scaleMap 0 q v = q v := by simp [scaleMap, hv, position_apply]
      rw [← h]
      exact le_max_of_le_left ((norm_le_pi_norm _ v).trans (hR _ hq.1))
    · have h : f.offset (some v) q = q v := by simp [offset, hv, position_apply]
      rw [← h]
      exact le_max_of_le_right (hq.2.2.2 _)
  refine ⟨Q, Metric.isCompact_of_isClosed_isBounded hQc hQb, fun q hq => ⟨hρU hq.1,
    fun c hc h => ?_, fun c hc h => ?_⟩, ?_⟩
  · have := hq.2.1 c hc
    simp [h] at this
    linarith
  · have := hq.2.2.1 c hc
    simp [h] at this
    linarith
  have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * (4 / δ) ≤ min (δ / 2) ρ :=
    eventually_nhdsWithin_of_eventually_nhds
      (((continuous_mul_const (4 / δ)).tendsto' 0 0 (zero_mul _)).eventually_le_const
        (lt_min (by positivity) hρ))
  filter_upwards [hlt, self_mem_nhdsWithin] with ε hε hε0 q hqK hb hc
  replace hε0 : (0 : ℝ) < ε := hε0
  have hoff : ∀ a, ‖f.offset a q‖ ≤ 2 / δ :=
    f.norm_le_of_blockPairs (by positivity) fun c hc => (hb c hc).2
  refine ⟨Metric.mem_cthickening_of_dist_le _ _ _ _ hqK ?_, fun c hc => (hb c hc).1,
    fun c hcc => ?_, hoff⟩
  · rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hρ.le]
    intro v
    have e : f.scaleMap 0 q v - f.scaleMap ε q v = -(ε • f.offset (some v) q) := by
      simp [scaleMap]
    rw [Pi.sub_apply, e, norm_neg, norm_smul, Real.norm_of_nonneg hε0.le]
    refine (mul_le_mul_of_nonneg_left ((hoff _).trans ?_) hε0.le).trans
      (hε.trans (min_le_right _ _))
    gcongr
    norm_num
  · have h1 : ‖ε • f.offsetVector c q‖ ≤ δ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hε0.le]
      refine (mul_le_mul_of_nonneg_left ?_ hε0.le).trans (hε.trans (min_le_left _ _))
      refine (norm_sub_le _ _).trans ((add_le_add (hoff _) (hoff _)).trans ?_)
      exact le_of_eq (by ring)
    have h2 := hc c hcc
    rw [pairVector_scaleMap] at h2
    linarith [norm_add_le (pairVector c (f.scaleMap 0 q)) (ε • f.offsetVector c q)]

variable {I : Set ℝ} {U : Set (Fin m → R3)} {W : (Fin m → R3) → ℝ}
  {γ : Fin m × Fin 3 → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}

omit [DecidableEq ι] in
/-- The integral over configurations in the coordinates of the scale. -/
theorem integral_eq_scaled {ε : ℝ} (hε : 0 < ε) (g : (Fin m → R3) → ℝ) :
    ∫ x, g x = ∫ q, (f.scaleMap ε).det * g (f.scaleMap ε q) := by
  have hdet := f.det_scaleMap_pos hε
  have hne : LinearMap.det (f.scaleMap ε : (Fin m → R3) →ₗ[ℝ] Fin m → R3) ≠ 0 := hdet.ne'
  have hbij : Function.Bijective (f.scaleMap ε) :=
    (LinearMap.equivOfDetNeZero _ hne).bijective
  have h := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Fin m → R3))
    MeasurableSet.univ (f' := fun _ => f.scaleMap ε)
    (fun q _ => (f.scaleMap ε).hasFDerivWithinAt) hbij.1.injOn g
  rw [image_univ, hbij.2.range_eq, setIntegral_univ, setIntegral_univ] at h
  rw [h]
  simp [abs_of_pos hdet]

/-- The scaled weighted flux, where the cutoff is that of the offsets. -/
theorem scaled_cutoffIntegrand {t ε : ℝ} (hε : 0 < ε) {q : Fin m → R3}
    (h : ∀ c ∈ f.crossPairs, 2 * ε < ‖pairVector c (f.scaleMap ε q)‖) :
    (f.scaleMap ε).det * cutoffIntegrand hp hT cl β W t ε (f.scaleMap ε q) =
      W (f.scaleMap ε q) *
        fluxDensity hp hT (f.scaledForms β ε) (t, q) (fderiv ℝ f.blockCutoff q) := by
  have heq : (fun q => cutoff cl ε (f.scaleMap ε q)) =ᶠ[𝓝 q] f.blockCutoff := by
    have hev : ∀ᶠ y in 𝓝 q, ∀ c ∈ f.crossPairs, 2 * ε < ‖pairVector c (f.scaleMap ε y)‖ :=
      f.crossPairs.eventually_all.2 fun c hc => Tendsto.eventually_const_lt (h c hc)
        (((pairVector c).continuous.comp (f.scaleMap ε).continuous).norm.tendsto q)
    filter_upwards [hev] with y hy
    exact f.cutoff_scaleMap hε fun c hc => (hy c hc).le
  have hd : (fderiv ℝ (cutoff cl ε) (f.scaleMap ε q)).comp (f.scaleMap ε) =
      fderiv ℝ f.blockCutoff q := by
    rw [← heq.fderiv_eq]
    exact (((contDiff_cutoff cl ε).differentiable (by simp) _).hasFDerivAt.comp q
      (f.scaleMap ε).hasFDerivAt).fderiv.symm
  have hflux := congrArg (fun g : (Fin m → R3) [⋀^Fin m × Fin 3]→ₗ[ℝ] ℝ => g screenVector)
    (fluxForm_comp hp hT (formsAt β (t, f.scaleMap ε q)) (slotBasis m)
      (f.scaleMap ε : (Fin m → R3) →ₗ[ℝ] Fin m → R3)
      (fderiv ℝ (cutoff cl ε) (f.scaleMap ε q) : (Fin m → R3) →ₗ[ℝ] ℝ))
  simp only [AlternatingMap.smul_apply, smul_eq_mul] at hflux
  rw [cutoffIntegrand, mul_left_comm, ← hd]
  exact congrArg (W (f.scaleMap ε q) * ·) hflux.symm

variable (hU : IsOpen U) (hW : Continuous W) (hWc : HasCompactSupport W) (hWU : tsupport W ⊆ U)
  (hcont : ∀ h ∈ T, ∀ t ∈ I, ∀ x ∈ U, x ∈ separatedSet cl → ContinuousAt (fun y => β h (t, y)) x)
  (hlim : f.HasScaledLimit T β γ I U)
include hU hW hWc hWU hcont hlim

/-- **The limit in the coordinates of a scale**, after a continuous function of the weighted
flux that vanishes at zero and is compatible with positive factors. -/
theorem tendsto_integral_comp (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hφmul : ∀ a r, 0 ≤ a → φ (a * r) = a * φ r) (hφle : ∀ r, |φ r| ≤ |r|)
    {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t ∈ I) :
    Tendsto (fun ε => ∫ x, φ (f.weight δ ε x * cutoffIntegrand hp hT cl β W t ε x)) (𝓝[>] 0)
      (𝓝 (∫ q, φ (f.limitWeight δ q * f.faceDensity hp hT W γ t q))) := by
  classical
  obtain ⟨Q, hQ, hQG, hQev⟩ := f.exists_compact_generic hU hWc.isCompact hWU hδ
  obtain ⟨C, hC⟩ := hlim.bounded Q hQ hQG
  obtain ⟨Cw, hCw⟩ := hW.bounded_above_of_compact_support hWc
  obtain ⟨Cd, hCd⟩ := hQ.exists_bound_of_continuousOn
    (f := fun q => ∑ c, |fderiv ℝ f.blockCutoff q (screenVector c)|)
    (continuous_finsetSum _ fun c _ =>
      ((f.contDiff_blockCutoff.continuous_fderiv (by simp)).clm_apply
        continuous_const).abs).continuousOn
  set M : ℝ := |Cw| * (Fintype.card (Equiv.Perm (Fin m × Fin 3)) * |C| ^ T.card * |Cd|)
  set G : ℝ → (Fin m → R3) → ℝ := fun ε q => (f.scaleMap ε).det *
    φ (f.weight δ ε (f.scaleMap ε q) * cutoffIntegrand hp hT cl β W t ε (f.scaleMap ε q))
    with hG
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ 2 * ε < δ := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (half_pos hδ))] with ε h1 h2
    exact ⟨h1, by linarith⟩
  -- outside the compact set nothing is left
  have hout : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q, G ε q ≠ 0 →
      q ∈ Q ∧ ∀ c ∈ f.crossPairs, 2 * ε < ‖pairVector c (f.scaleMap ε q)‖ := by
    filter_upwards [hQev, hsmall] with ε hεQ ⟨hε, hεδ⟩ q hne
    have hne' : f.weight δ ε (f.scaleMap ε q) *
        cutoffIntegrand hp hT cl β W t ε (f.scaleMap ε q) ≠ 0 := fun h => hne (by
      have h0 : φ 0 = 0 := by simpa using hφmul 0 0 le_rfl
      simp [hG, h, h0])
    obtain ⟨hw, hi⟩ := mul_ne_zero_iff.1 hne'
    obtain ⟨hwb, hwc⟩ := mul_ne_zero_iff.1 hw
    have hK : f.scaleMap ε q ∈ tsupport W := subset_tsupport _ (mul_ne_zero_iff.1 hi).1
    have hd : fderiv ℝ (cutoff cl ε) (f.scaleMap ε q) ≠ 0 := fun h => hi (by
      simp [cutoffIntegrand, h, fluxDensity, fluxForm_apply])
    have hfar : ∀ c ∈ clusterPairs cl, ε ≤ ‖pairVector c (f.scaleMap ε q)‖ := fun c hc => by
      by_contra h
      refine hd ?_
      rw [(cutoff_eventuallyEq_zero hε hc (not_le.1 h)).fderiv_eq]
      exact fderiv_const_apply (0 : ℝ)
    have hcross : ∀ c ∈ f.crossPairs, δ ≤ ‖pairVector c (f.scaleMap ε q)‖ := fun c hc => by
      by_contra h
      refine hwc (Finset.prod_eq_zero hc (clampUnit_of_nonpos ?_))
      rw [sub_nonpos, div_le_one hδ]
      exact (not_le.1 h).le
    refine ⟨hεQ q hK (fun c hc => ⟨?_, ?_⟩) hcross, fun c hc => hεδ.trans_le (hcross c hc)⟩
    · have h := hfar c (Finset.mem_filter.1 hc).1
      rw [pairVector_scaleMap_of_eq f ε (Finset.mem_filter.1 hc).2, norm_smul,
        Real.norm_of_nonneg hε.le] at h
      exact le_of_mul_le_mul_left (by rwa [mul_one]) hε
    · by_contra h
      refine hwb (Finset.prod_eq_zero hc (clampUnit_of_nonpos ?_))
      rw [pairVector_scaleMap_of_eq f ε (Finset.mem_filter.1 hc).2, norm_smul,
        Real.norm_of_nonneg hε.le, mul_div_cancel_left₀ _ hε.ne', sub_nonpos, mul_comm]
      exact ((div_lt_iff₀ hδ).1 (not_le.1 h)).le
  have hval : ∀ ε, 0 < ε → ∀ q, (∀ c ∈ f.crossPairs, 2 * ε < ‖pairVector c (f.scaleMap ε q)‖) →
      G ε q = φ (f.weight δ ε (f.scaleMap ε q) * (W (f.scaleMap ε q) *
        fluxDensity hp hT (f.scaledForms β ε) (t, q) (fderiv ℝ f.blockCutoff q))) := by
    intro ε hε q hq
    simp only [hG]
    rw [← f.scaled_cutoffIntegrand hp hT hε hq, ← hφmul _ _ (f.det_scaleMap_pos hε).le]
    congr 1
    ring
  have hmain : Tendsto (fun ε => ∫ q, G ε q) (𝓝[>] 0)
      (𝓝 (∫ q, φ (f.limitWeight δ q * f.faceDensity hp hT W γ t q))) := by
    refine tendsto_integral_filter_of_dominated_convergence (Q.indicator fun _ => M) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine (Continuous.aestronglyMeasurable ?_)
      exact continuous_const.mul (hφ.comp (((f.continuous_weight δ ε).mul
        (continuous_cutoffIntegrand hp hT hW hε fun h hh x hx hs =>
          hcont h hh t ht x (hWU hx) hs)).comp (f.scaleMap ε).continuous))
    · filter_upwards [hout, hC, self_mem_nhdsWithin] with ε hε hεC hε0
      refine Eventually.of_forall fun q => ?_
      by_cases hz : G ε q = 0
      · rw [hz, norm_zero]
        exact indicator_nonneg (fun _ _ => by positivity) q
      obtain ⟨hqQ, hq⟩ := hε q hz
      rw [indicator_of_mem hqQ, hval ε hε0 q hq, Real.norm_eq_abs]
      refine (hφle _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (f.weight_nonneg _ _ _)]
      refine (mul_le_of_le_one_left (by positivity) (f.weight_le_one _ _ _)).trans ?_
      refine mul_le_mul ((hCw _).trans (le_abs_self Cw)) ?_ (abs_nonneg _) (abs_nonneg _)
      refine (abs_fluxDensity_le hp hT (f.scaledForms β ε) (hεC t ht q hqQ) _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (le_abs_self _).trans ((hCd q hqQ).trans (le_abs_self _))
    · exact (integrableOn_const hQ.measure_lt_top.ne).integrable_indicator hQ.measurableSet
    · refine Eventually.of_forall fun q => ?_
      by_cases hqQ : q ∈ Q
      · have hgen := hQG hqQ
        have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c ∈ f.crossPairs,
            2 * ε < ‖pairVector c (f.scaleMap ε q)‖ := by
          refine f.crossPairs.eventually_all.2 fun c hc => ?_
          have h1 : Tendsto (fun ε : ℝ => ‖pairVector c (f.scaleMap ε q)‖ - 2 * ε) (𝓝[>] 0)
              (𝓝 ‖pairVector c (f.scaleMap 0 q)‖) := by
            rw [show (fun ε : ℝ => ‖pairVector c (f.scaleMap ε q)‖ - 2 * ε) = fun ε =>
              ‖pairVector c (f.scaleMap 0 q) + ε • f.offsetVector c q‖ - 2 * ε from
              funext fun ε => by rw [f.pairVector_scaleMap ε]]
            refine (Continuous.tendsto' ?_ 0 _ (by simp)).mono_left nhdsWithin_le_nhds
            fun_prop
          filter_upwards [h1.eventually_const_lt (norm_pos_iff.2 (hgen.2.2 c hc))] with ε hε
          linarith
        have hlimit : Tendsto (fun ε => φ (f.weight δ ε (f.scaleMap ε q) * (W (f.scaleMap ε q) *
            fluxDensity hp hT (f.scaledForms β ε) (t, q) (fderiv ℝ f.blockCutoff q))))
            (𝓝[>] 0) (𝓝 (φ (f.limitWeight δ q * f.faceDensity hp hT W γ t q))) := by
          refine (hφ.tendsto _).comp ((f.tendsto_weight_scaleMap δ q).mul (Tendsto.mul ?_ ?_))
          · refine (hW.tendsto _).comp ((tendsto_pi_nhds.2 fun v => ?_).mono_left nhdsWithin_le_nhds)
            refine Continuous.tendsto' ?_ 0 _ rfl
            simp only [scaleMap, ContinuousLinearMap.pi_apply, add_apply, smul_apply]
            exact continuous_const.add (continuous_id.smul continuous_const)
          · simp only [fluxDensity, fluxForm_apply, edgeForm_apply, formsAt_apply]
            exact tendsto_finsetSum _ fun a _ => tendsto_const_nhds.mul
              (tendsto_finsetSum _ fun σ _ => tendsto_const_nhds.mul
                (tendsto_finsetProd _ fun h hh => hlim.tendsto t ht q hgen h hh _ _))
        refine hlimit.congr' ?_
        filter_upwards [hev, self_mem_nhdsWithin] with ε hε hε0
        exact (hval ε hε0 q hε).symm
      · -- nothing is left at this point
        refine Tendsto.congr' (f₁ := fun _ => (0 : ℝ)) ?_ ?_
        · filter_upwards [hout] with ε hε
          by_contra h
          exact hqQ (hε q (Ne.symm h)).1
        · suffices h0 : φ (f.limitWeight δ q * f.faceDensity hp hT W γ t q) = 0 by
            rw [h0]; exact tendsto_const_nhds
          have h0φ : φ 0 = 0 := by simpa using hφmul 0 0 le_rfl
          by_contra hne
          obtain ⟨hw, hi⟩ := mul_ne_zero_iff.1 fun h => hne (by rw [h, h0φ])
          obtain ⟨hwb, hwc⟩ := mul_ne_zero_iff.1 hw
          have hd : fderiv ℝ f.blockCutoff q ≠ 0 := fun h => hi (by
            simp [faceDensity, h, fluxDensity, fluxForm_apply])
          have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c ∈ f.crossPairs,
              δ ≤ ‖pairVector c (f.scaleMap ε q)‖ := by
            refine f.crossPairs.eventually_all.2 fun c hc => ?_
            have hlt : δ < ‖pairVector c (f.scaleMap 0 q)‖ := by
              by_contra h
              refine hwc (Finset.prod_eq_zero hc (clampUnit_of_nonpos ?_))
              rw [sub_nonpos, div_le_one hδ]
              exact not_lt.1 h
            have h1 : Tendsto (fun ε : ℝ => ‖pairVector c (f.scaleMap ε q)‖) (𝓝[>] 0)
                (𝓝 ‖pairVector c (f.scaleMap 0 q)‖) := by
              rw [show (fun ε : ℝ => ‖pairVector c (f.scaleMap ε q)‖) = fun ε =>
                ‖pairVector c (f.scaleMap 0 q) + ε • f.offsetVector c q‖ from
                funext fun ε => by rw [f.pairVector_scaleMap ε]]
              refine (Continuous.tendsto' ?_ 0 _ (by simp)).mono_left nhdsWithin_le_nhds
              fun_prop
            exact (h1.eventually_const_lt hlt).mono fun ε h => h.le
          have hblock : ∀ c ∈ f.blockPairs,
              1 ≤ ‖f.offsetVector c q‖ ∧ ‖f.offsetVector c q‖ ≤ 2 / δ := fun c hc => by
            refine ⟨not_lt.1 fun h => hd ?_, not_lt.1 fun h => ?_⟩
            · have hev : f.blockCutoff =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
                filter_upwards [((f.offsetVector c).continuous.norm.tendsto q).eventually_lt_const h]
                  with y hy
                exact Finset.prod_eq_zero hc (pairBump_of_le hy.le)
              rw [hev.fderiv_eq]
              exact fderiv_const_apply (0 : ℝ)
            · refine hwb (Finset.prod_eq_zero hc (clampUnit_of_nonpos ?_))
              rw [sub_nonpos, mul_comm]
              exact ((div_lt_iff₀ hδ).1 h).le
          -- the point is the collapsed one, so the weight is not zero near it
          have hW0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f.scaleMap ε q ∈ tsupport W := by
            have hne0 : W (f.scaleMap 0 q) ≠ 0 := (mul_ne_zero_iff.1 hi).1
            have h1 : Tendsto (fun ε : ℝ => f.scaleMap ε q) (𝓝[>] 0) (𝓝 (f.scaleMap 0 q)) := by
              refine (tendsto_pi_nhds.2 fun v => ?_).mono_left nhdsWithin_le_nhds
              refine Continuous.tendsto' ?_ 0 _ rfl
              simp only [scaleMap, ContinuousLinearMap.pi_apply, add_apply, smul_apply]
              exact continuous_const.add (continuous_id.smul continuous_const)
            filter_upwards [((hW.tendsto _).comp h1).eventually_ne hne0] with ε hε
            exact subset_tsupport _ hε
          obtain ⟨ε, h1, h2, h3⟩ := (hQev.and (hW0.and hev)).exists
          exact hqQ (h1 q h2 hblock h3)
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (f.integral_eq_scaled hε fun x =>
    φ (f.weight δ ε x * cutoffIntegrand hp hT cl β W t ε x)).symm

/-- The weighted limit. -/
theorem tendsto_integral_weight {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t ∈ I) :
    Tendsto (fun ε => ∫ x, f.weight δ ε x * cutoffIntegrand hp hT cl β W t ε x) (𝓝[>] 0)
      (𝓝 (∫ q, f.limitWeight δ q * f.faceDensity hp hT W γ t q)) :=
  f.tendsto_integral_comp hp hT hU hW hWc hWU hcont hlim id continuous_id (fun _ _ _ => rfl)
    (fun _ => le_rfl) hδ ht

/-- The weighted limit of absolute values. -/
theorem tendsto_integral_abs_weight {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t ∈ I) :
    Tendsto (fun ε => ∫ x, |f.weight δ ε x * cutoffIntegrand hp hT cl β W t ε x|) (𝓝[>] 0)
      (𝓝 (∫ q, |f.limitWeight δ q * f.faceDensity hp hT W γ t q|)) :=
  f.tendsto_integral_comp hp hT hU hW hWc hWU hcont hlim (|·|) continuous_abs
    (fun a r ha => by rw [abs_mul, abs_of_nonneg ha]) (fun _ => by rw [abs_abs]) hδ ht

end BlockMap

end Manifold3.KKT

end
