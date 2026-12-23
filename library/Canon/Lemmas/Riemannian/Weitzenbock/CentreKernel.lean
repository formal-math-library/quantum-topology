/-
Approximate heat solutions of a space of sections from curves in the coordinates of a centre.
-/
import Canon.Lemmas.Riemannian.Weitzenbock.ChartReading
import Canon.Lemmas.Analysis.HeatTrace.Duhamel
import Mathlib.Topology.UrysohnsLemma

/-!
# Approximate heat solutions issued from a centre

A curve of functions in the coordinates of a centre that solves the heat equation of the square of
the Dirac operator of the model up to a small residual, and starts at the delta function in a
direction `v`, gives by pushing forward, taking the section and its component in the first half an
approximate heat solution issued from the centre, with the norm given by an integral in those
coordinates.
-/

open Finset Set MeasureTheory Filter
open scoped Topology ContDiff InnerProductSpace

noncomputable section

namespace Riemannian

namespace Weitzenbock

variable {ι E W S : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- A curve `p` of functions supported in `K` with time derivative `q` that solves the heat
equation of the square of the Dirac operator of `F'` up to `Rs` for times in `(0, T]` and starts
at the delta function in the direction `v`. -/
structure IsHeatCurve (F' : DiracFrame ι (ι → ℝ) W) (K : Set (ι → ℝ)) (v : W)
    (p q : ℝ → (ι → ℝ) → W) (T : ℝ) (Rs : ℝ → ℝ) : Prop where
  /-- The functions are smooth. -/
  contDiff : ∀ t, ContDiff ℝ ∞ (p t)
  /-- The derivatives are smooth. -/
  contDiff_deriv : ∀ t, ContDiff ℝ ∞ (q t)
  /-- The functions are supported in `K`. -/
  subset : ∀ t, tsupport (p t) ⊆ K
  /-- The derivatives are supported in `K`. -/
  subset_deriv : ∀ t, tsupport (q t) ⊆ K
  /-- The integrals against continuous functions are differentiable in time. -/
  hasDerivAt : ∀ g : (ι → ℝ) → W, Continuous g → ∀ t ∈ Ioc 0 T,
    HasDerivAt (fun t => ∫ z, ⟪g z, p t z⟫_ℝ) (∫ z, ⟪g z, q t z⟫_ℝ) t
  /-- The residual in the heat equation is bounded. -/
  norm_le : ∀ t ∈ Ioc 0 T, ∀ z, ‖q t z + F'.dirac (F'.dirac (p t)) z‖ ≤ Rs t
  /-- The bounds increase. -/
  monotone : MonotoneOn Rs (Ioc 0 T)
  /-- The curve starts at the delta function. -/
  tendsto : ∀ g : (ι → ℝ) → W, Continuous g →
    Tendsto (fun t => ∫ z, ⟪g z, p t z⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪g 0, v⟫_ℝ)

variable [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  {F : DiracFrame ι E W} {γ : ι → W →L[ℝ] W}
  {F' : E → DiracFrame ι (ι → ℝ) W} {R : E × (ι → ℝ) → ι → ι → ℝ}
  {G Ginv : E × (ι → ℝ) → W →L[ℝ] W}
  {T : Module.End ℝ S} {read : S →ₗ[ℝ] E → W} {m : E → ℝ} {μ : Measure E}
  [μ.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ]

/-- The volume of a compact set of coordinates at a centre. -/
def centreVolume (F : DiracFrame ι E W) (m : E → ℝ) (x : E) (c : ℝ) (K : Set (ι → ℝ)) : ℝ :=
  c⁻¹ * ∫ z in K, m (centreMap F (x, z))

variable (h : IsCentredModel F γ F' R G Ginv) (hR : IsChartReading T read F m μ) {x : E} {c : ℝ}
  (hc0 : 0 < c) (hinv : (frameMap F x).IsInvertible)
  (hmap : Measure.map (frameMap F x) volume = ENNReal.ofReal c • μ) {K : Set (ι → ℝ)}
  (hK : IsCompact K) (hKsub : K ⊆ {z | (x, z) ∈ centreSet F})
include h hR hc0 hinv hmap hK hKsub

omit [IsFiniteMeasureOnCompacts μ] in
/-- The section of a pushed function bounded by `B` has norm at most `B` times the root of the
volume. -/
theorem norm_put_le {g : (ι → ℝ) → W} (hg : ContDiff ℝ ∞ g) (hgs : tsupport g ⊆ K) {B : ℝ}
    (hB : ∀ z, ‖g z‖ ≤ B) {s : S} (hs : IsPut read m μ (push F G x g) s) :
    ‖s‖ ≤ B * Real.sqrt (centreVolume F m x c K) := by
  have hgc : HasCompactSupport g := hK.of_isClosed_subset (isClosed_tsupport g) hgs
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hΦ : Continuous fun z => centreMap F (x, z) :=
    continuous_const.add (frameMap F x).continuous
  have hmc : ContinuousOn (fun z => m (centreMap F (x, z))) K :=
    hR.continuousOn_density.comp hΦ.continuousOn fun z hz => (hKsub hz).2
  have hle : ‖s‖ ^ 2 ≤ B ^ 2 * centreVolume F m x c K := by
    rw [h.norm_sq_put hc0 hinv hmap hR hg hgc (hgs.trans hKsub) hs, centreVolume, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hc0.le)
    rw [← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      fun z hz => by simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hgs hm)]]
    refine setIntegral_mono_on ((hmc.mul (hg.continuous.norm.pow 2).continuousOn).integrableOn_compact hK)
      ((hmc.integrableOn_compact hK).const_mul _) hK.measurableSet fun z hz => ?_
    rw [mul_comm (B ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB z) 2)
      (hR.density_pos _ (hKsub hz).2).le
  have hV : 0 ≤ centreVolume F m x c K := mul_nonneg (inv_nonneg.2 hc0.le)
    (setIntegral_nonneg hK.measurableSet fun z hz => (hR.density_pos _ (hKsub hz).2).le)
  calc ‖s‖ ≤ Real.sqrt (B ^ 2 * centreVolume F m x c K) := Real.le_sqrt_of_sq_le hle
    _ = B * Real.sqrt (centreVolume F m x c K) := by
      rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB0]

variable {P M : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] {D : P →ₗ[ℂ] M} {D' : M →ₗ[ℂ] P}
  {iP : P →ₗ[ℝ] S} {iM : M →ₗ[ℝ] S} (hgr : HeatTrace.IsGradedOperator D D' T iP iM)
  {ε : W →L[ℝ] W} (hεP : ∀ a, ∀ y ∈ F.domain, ε (read (iP a) y) = read (iP a) y)
  (hεM : ∀ b, ∀ y ∈ F.domain, ε (read (iM b) y) = -read (iM b) y)
  (hεG : ∀ z, (x, z) ∈ centreSet F → Commute ε (G (x, z)))
include hgr hεP hεM hεG

/-- **Approximate heat solutions from a centre.**  A heat curve in the coordinates at `x` gives
an approximate solution in the first half issued from the delta function at `x` in direction
`v`, with squared norm given by an integral in those coordinates. -/
theorem exists_isApproxSolution (hx : x ∈ F.domain) (hm : m x = c) (hK0 : (0 : ι → ℝ) ∈ K) {v : W}
    {p q : ℝ → (ι → ℝ) → W} {T₀ : ℝ} {Rs : ℝ → ℝ}
    (hp : IsHeatCurve (F' x) K v p q T₀ Rs) {κ : Type*} {φ : κ → P} {eig : κ → ℝ}
    (hφ : Orthonormal ℂ φ) (hφe : ∀ i, D' (D (φ i)) = (eig i : ℂ) • φ i)
    (heig : ∀ i, 0 ≤ eig i) :
    ∃ u r : ℝ → P, (∀ t ∈ Ioc 0 T₀, HeatTrace.IsApproxSolution φ eig u r
        (fun i => (⟪read (iP (φ i)) x, v⟫_ℝ : ℂ)
          + Complex.I * ⟪read (iP (Complex.I • φ i)) x, v⟫_ℝ)
        t (Rs t * Real.sqrt (centreVolume F m x c K))) ∧
      (∀ t B, (∀ z, ‖p t z‖ ≤ B) → ‖u t‖ ≤ B * Real.sqrt (centreVolume F m x c K)) ∧
      ∀ t, ‖u t‖ ^ 2 = c⁻¹ * ∫ z, m (centreMap F (x, z)) *
        ((‖p t z‖ ^ 2 + ⟪ε (p t z), p t z⟫_ℝ) / 2) := by
  set O : Set (ι → ℝ) := {z | (x, z) ∈ centreSet F}
  have hO : IsOpen O := h.family.isOpen.preimage (Continuous.prodMk_right x)
  have hd : IsOpen F.domain := by
    have H := h.family.isOpen.preimage (f := fun y : E => (y, (0 : ι → ℝ))) (by fun_prop)
    convert H using 1
    ext y
    exact ⟨zero_mem_centreSet, fun hy => hy.1⟩
  have hdom : ∀ {g : (ι → ℝ) → W}, tsupport g ⊆ K → HasCompactSupport g ∧ tsupport g ⊆ O :=
    fun hg => ⟨hK.of_isClosed_subset (isClosed_tsupport _) hg, hg.trans hKsub⟩
  have hput : ∀ {g : (ι → ℝ) → W}, ContDiff ℝ ∞ g → tsupport g ⊆ K →
      ∃ s, IsPut read m μ (push F G x g) s := fun hg hgs =>
    ⟨_, (hR.exists_put _ (h.contDiff_push hg (hdom hgs).2)
      (hasCompactSupport_push hinv (hdom hgs).1)
      (tsupport_push_subset_domain hinv (hdom hgs).1 (hdom hgs).2)).choose_spec.1⟩
  choose U hU using fun t => hput (hp.contDiff t) (hp.subset t)
  choose V hV using fun t => hput (hp.contDiff_deriv t) (hp.subset_deriv t)
  -- the residual as the section of a pushed function
  have hsq : ∀ t, ContDiff ℝ ∞ ((F' x).dirac ((F' x).dirac (p t))) ∧
      tsupport ((F' x).dirac ((F' x).dirac (p t))) ⊆ K := fun t =>
    ⟨h.contDiff_dirac (h.contDiff_dirac (hp.contDiff t) (hdom (hp.subset t)).2)
      (((F' x).tsupport_dirac_subset _).trans (hdom (hp.subset t)).2),
    (((F' x).tsupport_dirac_subset _).trans ((F' x).tsupport_dirac_subset _)).trans (hp.subset t)⟩
  have hTT : ∀ t, IsPut read m μ (push F G x ((F' x).dirac ((F' x).dirac (p t)))) (T (T (U t))) :=
    fun t => by
    have h1 := hR.map_put _ _ (h.contDiff_push (hp.contDiff t) (hdom (hp.subset t)).2)
      (hasCompactSupport_push hinv (hdom (hp.subset t)).1)
      (tsupport_push_subset_domain hinv (hdom (hp.subset t)).1 (hdom (hp.subset t)).2) (hU t)
    rw [h.dirac_push hinv (hp.contDiff t) (hdom (hp.subset t)).2] at h1
    have hs1 := ((F' x).tsupport_dirac_subset (p t)).trans (hp.subset t)
    have hc1 := h.contDiff_dirac (hp.contDiff t) (hdom (hp.subset t)).2
    have h2 := hR.map_put _ _ (h.contDiff_push hc1 (hdom hs1).2)
      (hasCompactSupport_push hinv (hdom hs1).1)
      (tsupport_push_subset_domain hinv (hdom hs1).1 (hdom hs1).2) h1
    rwa [h.dirac_push hinv hc1 (hdom hs1).2] at h2
  have hres : ∀ t, IsPut read m μ
      (push F G x fun z => q t z + (F' x).dirac ((F' x).dirac (p t)) z) (V t + T (T (U t))) := by
    intro t
    rw [push_add]
    have hq := hdom (hp.subset_deriv t)
    have hs2 := hdom (hsq t).2
    exact hR.isPut_add hd (h.contDiff_push (hp.contDiff_deriv t) hq.2).continuous
      (hasCompactSupport_push hinv hq.1) (tsupport_push_subset_domain hinv hq.1 hq.2)
      (h.contDiff_push (hsq t).1 hs2.2).continuous
      (hasCompactSupport_push hinv hs2.1) (tsupport_push_subset_domain hinv hs2.1 hs2.2) (hV t) (hTT t)
  -- test functions
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKsub
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_continuous_one_zero_of_isCompact hK
    isOpen_interior.isClosed_compl (Set.disjoint_left.2 fun z hz hz' => hz' (hKL hz))
  set test : S → (ι → ℝ) → W := fun s z =>
    (χ z * m (centreMap F (x, z))) • Ginv (x, z) (read s (centreMap F (x, z)))
  have hΦ : Continuous fun z => centreMap F (x, z) :=
    continuous_const.add (frameMap F x).continuous
  have htest : ∀ s, Continuous (test s) := fun s => by
    refine continuous_of_tsupport fun z hz => ?_
    have hzL : z ∈ L := by
      refine closure_minimal (fun w hw => ?_) hL.isClosed hz
      by_contra hwL
      exact hw (by simp [test, hχ0 fun hw' => hwL (interior_subset hw')])
    have hzO : (x, z) ∈ centreSet F := hLO hzL
    exact ((χ.continuous.continuousAt.mul (ContinuousAt.comp (g := m)
      (f := fun w => centreMap F (x, w)) (hR.continuousOn_density.continuousAt
        (hd.mem_nhds hzO.2)) hΦ.continuousAt)).smul
        (((h.contDiffOn_inv.continuousOn.continuousAt (h.family.isOpen.mem_nhds hzO)).comp
          (Continuous.prodMk_right x).continuousAt).clm_apply
            (ContinuousAt.comp (g := read s) (f := fun w => centreMap F (x, w))
              ((hR.continuousOn_read s).continuousAt (hd.mem_nhds hzO.2)) hΦ.continuousAt)))
  have hcoord : ∀ s' {g : (ι → ℝ) → W} {s : S}, tsupport g ⊆ K →
      IsPut read m μ (push F G x g) s → ⟪s', s⟫_ℝ = c⁻¹ * ∫ z, ⟪test s' z, g z⟫_ℝ := by
    intro s' g s hgs hs
    rw [h.inner_put hc0 hinv hmap (hdom hgs).2 hs]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ K
    · have h1 : χ z = 1 := hχ1 hz
      simp [test, real_inner_smul_left, h1]
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hgs hm)]
  refine ⟨fun t => hgr.plusPart (U t), fun t => hgr.plusPart (V t + T (T (U t))),
    fun t ht => ⟨hφ, heig, fun i s hs => ?_, fun s hs => ?_, fun i => ?_⟩, fun t B hB => ?_,
    fun t => ?_⟩
  · refine hgr.hasDerivAt_coordinate (hφe i) (w := V s) fun s' => ?_
    simp only [fun r => hcoord s' (hp.subset r) (hU r), hcoord s' (hp.subset_deriv s) (hV s)]
    exact (hp.hasDerivAt _ (htest s') s ⟨hs.1, hs.2.trans ht.2⟩).const_mul _
  · refine (hgr.norm_plusPart_le _).trans ((norm_put_le h hR hc0 hinv hmap hK hKsub
      ((hp.contDiff_deriv s).add (hsq s).1) ((tsupport_add (q s) _).trans
        (Set.union_subset (hp.subset_deriv s) (hsq s).2))
      (hp.norm_le s ⟨hs.1, hs.2.trans ht.2⟩) (hres s)).trans ?_)
    exact mul_le_mul_of_nonneg_right (hp.monotone ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2)
      (Real.sqrt_nonneg _)
  · have hlim : ∀ a : P, Tendsto (fun r => ⟪iP a, U r⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪read (iP a) x, v⟫_ℝ) := by
      intro a
      simp only [fun r => hcoord (iP a) (hp.subset r) (hU r)]
      have h0 : test (iP a) 0 = (χ 0 * c) • read (iP a) x := by
        simp [test, centreMap, h.inv_centre hx, hm]
      refine ((hp.tendsto _ (htest (iP a))).const_mul c⁻¹).trans (le_of_eq ?_)
      rw [h0, show χ 0 = 1 from hχ1 hK0, one_mul, real_inner_smul_left, ← mul_assoc,
        inv_mul_cancel₀ hc0.ne', one_mul]
    simp only [hgr.inner_plusPart_eq]
    exact ((Complex.continuous_ofReal.tendsto _).comp (hlim (φ i))).add
      (((Complex.continuous_ofReal.tendsto _).comp (hlim (Complex.I • φ i))).const_mul Complex.I)
  · exact (hgr.norm_plusPart_le _).trans
      (norm_put_le h hR hc0 hinv hmap hK hKsub (hp.contDiff t) (hp.subset t) hB (hU t))
  · exact h.norm_plusPart_sq_put hc0 hinv hmap hgr hεP hεM hεG hR (hp.contDiff t)
      (hdom (hp.subset t)).1 (hdom (hp.subset t)).2 (hU t)

end Weitzenbock

end Riemannian
