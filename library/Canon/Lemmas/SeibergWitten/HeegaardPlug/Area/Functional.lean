/-
Functionals on the two-forms of a closed Riemann surface.
-/
import Canon.Lemmas.FloerAnalysis.CPT.AreaPrimitive
import Canon.Lemmas.FloerAnalysis.Diag.HermitianMetric
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Area.Integral

/-!
# Functionals on two-forms

* `SeibergWitten.HeegaardPlug.exists_functional`: if no two-form of a space is positive on a compact
  set, there is a functional that vanishes on the space and is positive on the two-forms that are
  positive on the set.
* `SeibergWitten.HeegaardPlug.exists_forall_ne_zero`: such a functional does not vanish near every
  point.
-/

open Filter Set Topology FloerAnalysis.CPT
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The quotient of two smooth two-forms is continuous where the second one is not zero. -/
theorem continuousAt_div {c b : S → ℝ} (hc : IsSmoothDensity c) (hb : IsSmoothDensity b) {p : S}
    (hp : b p ≠ 0) : ContinuousAt (fun q => c q / b q) p := by
  set e := chartAt ℂ p
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) p
  have hps : p ∈ e.source := mem_chart_source ℂ p
  have hval : ∀ c : S → ℝ, densityPullback c e.symm (e p) = c p := fun c => by
    rw [densityPullback, FloerAnalysis.mapJac_chartAt_symm_self, planeDet_id, mul_one,
      e.left_inv hps]
  have hcont : ∀ {c : S → ℝ}, IsSmoothDensity c →
      ContinuousAt (fun q => densityPullback c e.symm (e q)) p := fun hc =>
    ((hc e he).continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source hps))).comp
      (e.continuousAt hps)
  refine ((hcont hc).div (hcont hb) (by rwa [hval])).congr ?_
  have h0 : ∀ᶠ q in 𝓝 p, densityPullback b e.symm (e q) ≠ 0 :=
    (hcont hb).eventually_ne (by rwa [hval])
  filter_upwards [h0, e.open_source.mem_nhds hps] with q hq hqs
  simp only [Pi.div_apply, densityPullback, e.left_inv hqs] at hq ⊢
  exact mul_div_mul_right _ _ (right_ne_zero_of_mul hq)

/-- There is a positive smooth two-form. -/
theorem exists_pos_density [CompactSpace S] : ∃ b : S → ℝ, IsSmoothDensity b ∧ ∀ p, 0 < b p := by
  obtain ⟨g, hg⟩ := FloerAnalysis.Diag.exists_hermitianMetric (S := S)
  exact ⟨areaCoefficient g, isSmoothDensity_areaCoefficient hg, FloerAnalysis.inner_one_pos⟩

/-- **The Hahn-Banach theorem for two-forms.** -/
theorem exists_functional [CompactSpace S] {K : Set S} (hK : IsCompact K) {W : Submodule ℝ (S → ℝ)}
    (hW : ∀ c ∈ W, IsSmoothDensity c) (h : ∀ c ∈ W, ∃ p ∈ K, c p ≤ 0) :
    ∃ L : (S → ℝ) →ₗ[ℝ] ℝ, (∀ c ∈ W, L c = 0) ∧
      ∀ c, IsSmoothDensity c → (∀ p ∈ K, 0 < c p) → 0 < L c := by
  obtain ⟨b, hb, hb0⟩ := exists_pos_density (S := S)
  let Q : smoothDensity S →ₗ[ℝ] C(S, ℝ) :=
    { toFun := fun c => ⟨fun p => (c : S → ℝ) p / b p,
        continuous_iff_continuousAt.2 fun p => continuousAt_div c.2 hb (hb0 p).ne'⟩
      map_add' := fun _ _ => ContinuousMap.ext fun _ => add_div _ _ _
      map_smul' := fun _ _ => ContinuousMap.ext fun _ => mul_div_assoc _ _ _ }
  set U : Set C(S, ℝ) := {f | ∀ p ∈ K, 0 < f p}
  have hU : IsOpen U := ContinuousMap.isOpen_setOfPred_mapsTo hK isOpen_Ioi
  have hUc : Convex ℝ U := fun f hf g hg s t hs ht hst p hp =>
    convex_Ioi (0 : ℝ) (hf p hp) (hg p hp) hs ht hst
  set T : Submodule ℝ C(S, ℝ) := (W.comap (smoothDensity S).subtype).map Q
  have hdisj : Disjoint U (T : Set C(S, ℝ)) := by
    refine disjoint_left.2 ?_
    rintro _ hf ⟨c, hc, rfl⟩
    obtain ⟨p, hp, hcp⟩ := h _ hc
    exact (div_nonpos_of_nonpos_of_nonneg hcp (hb0 p).le).not_gt (hf p hp)
  obtain ⟨f, u, hfU, hfT⟩ := geometric_hahn_banach_open hUc hU T.convex hdisj
  have hu : u ≤ 0 := by simpa using hfT 0 T.zero_mem
  have hf0 : ∀ t ∈ T, f t = 0 := fun t ht => by
    by_contra hne
    have h1 := hfT _ (T.smul_mem ((u - 1) / f t) ht)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h1
    linarith
  obtain ⟨L, hL⟩ := (-(f : C(S, ℝ) →ₗ[ℝ] ℝ).comp Q).exists_extend
  have hL' : ∀ {c : S → ℝ} (hc : IsSmoothDensity c), L c = -f (Q ⟨c, hc⟩) := fun {c} hc =>
    DFunLike.congr_fun hL (⟨c, hc⟩ : smoothDensity S)
  refine ⟨L, fun c hc => ?_, fun c hc hcK => ?_⟩
  · rw [hL' (hW c hc), hf0 _ (Submodule.mem_map_of_mem hc), neg_zero]
  · rw [hL' hc, neg_pos]
    exact (hfU _ fun p hp => div_pos (hcK p hp) (hb0 p)).trans_le hu

/-- A functional that is positive on the two-forms positive on `K` is nonnegative on the
nonnegative ones. -/
theorem nonneg_of_forall_pos [CompactSpace S] {L : (S → ℝ) →ₗ[ℝ] ℝ} {K : Set S} {k : S → ℝ}
    (hL : ∀ k, IsSmoothDensity k → (∀ p ∈ K, 0 < k p) → 0 < L k)
    (hk : IsSmoothDensity k) (h : ∀ p ∈ K, 0 ≤ k p) : 0 ≤ L k := by
  obtain ⟨b, hb, hb0⟩ := exists_pos_density (S := S)
  by_contra! hlt
  have hLb : 0 < L b := hL b hb fun p _ => hb0 p
  have h1 := hL (k + (-L k / L b) • b)
    ((smoothDensity S).add_mem hk ((smoothDensity S).smul_mem _ hb)) fun p hp =>
      add_pos_of_nonneg_of_pos (h p hp) (mul_pos (div_pos (neg_pos.2 hlt) hLb) (hb0 p))
  rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hLb.ne'] at h1
  linarith

/-- A functional that is positive on the positive two-forms does not vanish near every point. -/
theorem exists_forall_ne_zero [CompactSpace S] {L : (S → ℝ) →ₗ[ℝ] ℝ}
    (hL : ∀ k, IsSmoothDensity k → (∀ p, 0 < k p) → 0 < L k) :
    ∃ p, ∀ k, IsSmoothDensity k → (∀ q, 0 ≤ k q) → 0 < k p → L k ≠ 0 := by
  by_contra! h
  obtain ⟨b, hb, hb0⟩ := exists_pos_density (S := S)
  choose k hk hk0 hkp hkL using h
  have hev : ∀ p, ∀ᶠ q in 𝓝 p, 0 < k p q := fun p => by
    filter_upwards [(continuousAt_div (hk p) hb (hb0 p).ne').eventually
      (lt_mem_nhds (div_pos (hkp p) (hb0 p)))] with q hq
    exact (div_pos_iff_of_pos_right (hb0 q)).1 hq
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover _ fun p _ => hev p
  have h1 := hL (∑ p ∈ s, k p) ((smoothDensity S).sum_mem fun p _ => hk p) fun q => by
    obtain ⟨p, hp, hq⟩ := mem_iUnion₂.1 (hs (mem_univ q))
    rw [Finset.sum_apply]
    exact Finset.sum_pos' (fun p _ => hk0 p q) ⟨p, hp, hq⟩
  rw [map_sum, Finset.sum_eq_zero fun p _ => hkL p] at h1
  exact h1.false

end SeibergWitten.HeegaardPlug
