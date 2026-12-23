/-
Sections of the line bundle of a dot are continuous.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Marking
import Canon.Lemmas.FurtherTheorems.DottedFoams.RegularPart
import Canon.Lemmas.WebFoams.DotCount.CarriedForm
import Canon.Lemmas.WebFoams.DotCount.FormFamily
import Canon.FurtherTheorems.DottedFoams.DotSection

/-!
# Sections of the line bundle of a dot are continuous

A section of the line bundle of a dot is smooth along smooth families of connections.  Hence it is
continuous: marked connections have near values if over a neighbourhood of the region of the section
an isomorphism carries the one near to the other.

## Main results

* `WebFoams.exists_abs_value_sub_lt`
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric InstantonWeb GaugeAnalysis FurtherTheorems.DottedFoams
open GaugeAnalysis.Marking (carriedForm)

noncomputable section

namespace WebFoams

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 4 I M S} {δ : M}

/-- **Sections of the line bundle of a dot are continuous.**  Let `V` be an open set around the
closed region of the section.  There are finitely many compact sets in charts over `V` with this
property.  The values at two marked connections are near if an isomorphism over `V` carries the
first to a form which on these sets has nearly the derivatives of the second. -/
theorem exists_abs_value_sub_lt [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    [IsManifold I ∞ M] (s : DotSection A U w δ) {V : Set M} (hV : IsOpen V)
    (hs : closure s.region ⊆ V) :
    ∃ J : Finset (A.Index × Set (Coord 4)),
      (∀ j ∈ J, IsCompact j.2 ∧ j.2 ⊆ A.domain j.1 ∩ A.chart j.1 ⁻¹' (V \ S)) ∧
      ∀ (c : MarkedConnection A U w) (N : SpinLift c.bundle (s.ball \ S)), ∀ ε > 0,
        ∃ (m : ℕ) (η : ℝ), 0 < η ∧
          ∀ (c' : MarkedConnection A U w) (N' : SpinLift c'.bundle (s.ball \ S))
            (τ : FrameZeroForm A), IsBundleIsoOver c'.bundle c.bundle V τ →
            c'.spin.IsCompatible c.spin (V ∩ (U \ (S ∪ w))) τ →
            N'.IsCompatible N (V ∩ (s.ball \ S)) τ →
            (∀ j ∈ J, ∀ μ, ∀ i ≤ m, ∀ x ∈ j.2, ‖iteratedFDeriv ℝ i (fun x =>
              carriedForm τ c'.form j.1 x μ - c.form j.1 x μ) x‖ ≤ η) →
              |s.value c' N' - s.value c N| < ε := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have hVS := isOpen_sdiff_singular A hV
  obtain ⟨L, hL, hL1, hL2⟩ := exists_compact_between s.isCompact_closure hVS fun p hp =>
    ⟨hs hp, disjoint_left.1 s.disjoint_closure hp⟩
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) I
    isOpen_interior.isClosed_compl isClosed_closure (disjoint_compl_left_iff_subset.2 hL1)
  have hχ : tsupport χ ⊆ L := closure_minimal
    (fun p hp => interior_subset (by_contra fun h => hp (h0 h))) hL.isClosed
  obtain ⟨J, hJ, h⟩ := exists_isOneForm_family A hL hVS hL2 disjoint_sdiff_left
  refine ⟨J, hJ, fun c N ε hε => ?_⟩
  by_contra! hc
  choose c' N' τ h2 h3 h4 h5 h6 using fun k : ℕ => hc k (1 / (k + 1)) (by positivity)
  let D (k : ℕ) : FrameOneForm A := fun i x μ =>
    χ (A.chart i x) • (carriedForm (τ k) (c' k).form i x μ - c.form i x μ)
  have hD (k : ℕ) : c.bundle.IsOneForm (D k) :=
    (h2 k).isOneForm_smul_sub hV (c' k).isConnection c.isConnection χ.contMDiff (hχ.trans hL2)
  obtain ⟨φ, B, hφ, hB0, hBk, hB, hBs⟩ := h c.bundle D hD (fun k i x hx => funext fun μ => by
    have h7 : χ (A.chart i x) = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hχ h)
    exact (congrArg (· • _) h7).trans (zero_smul_end3 _)) fun j hj μ m δ hδ => by
    have hO := (A.continuousOn_chart j.1).isOpen_inter_preimage (A.isOpen_domain j.1) hVS
    have hg : ContDiffOn ℝ ∞ (fun x => χ (A.chart j.1 x))
        (A.domain j.1 ∩ A.chart j.1 ⁻¹' (V \ S)) := fun x hx =>
      (χ.contMDiff.contMDiffAt.comp x (A.contMDiffAt_chart j.1 x hx.1 (not_not.1 fun h =>
        hx.2.2 ((A.chart_mem_iff j.1 x hx.1).2 h)))).contDiffAt.contDiffWithinAt
    refine eventually_norm_iteratedFDeriv_smul_le hO (hJ j hj).2 hg (fun k =>
      (((h2 k).contDiffOn_carriedForm hV (c' k).isConnection j.1 μ).mono
        (inter_subset_inter_right _ (preimage_mono sdiff_subset))).sub
          ((c.isConnection.1 j.1 μ).mono inter_subset_left)) (fun i => ?_) (fun i ε hε => ?_) m hδ
    · refine (hJ j hj).1.exists_bound_of_continuousOn (ContinuousOn.mono ?_ (hJ j hj).2)
      exact (hg.continuousOn_iteratedFDerivWithin (mod_cast le_top) hO.uniqueDiffOn).congr
        fun x hx => (iteratedFDerivWithin_of_isOpen i hO hx).symm
    · filter_upwards [eventually_ge_atTop i, (tendsto_one_div_add_atTop_nhds_zero_nat
        (𝕜 := ℝ)).eventually (ge_mem_nhds hε)] with k hk hk' x hx
      exact (h5 k j hj μ i hk x hx).trans hk'
  have hv (B' : FrameOneForm A) (hB' : c.bundle.IsConnection B') (e : B' = c.form) :
      s.value (withForm c B' hB') N = s.value c N := by
    subst e
    rfl
  have h7 := s.contDiff_value c N 1 (fun t => c.form + B (t 0))
    (fun t => isConnection_add c.isConnection (hB _)) fun i μ =>
      ((c.isConnection.1 i μ).comp contDiffOn_snd fun _ hp => hp.2).add
        ((hBs i μ).comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp
          contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ hp => ⟨mem_univ _, hp.2⟩)
  have h8 : Tendsto (fun k : ℕ => WithLp.toLp 2 fun _ : Fin 1 => (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
    ((PiLp.continuous_toLp 2 _).tendsto 0).comp (tendsto_pi_nhds.2 fun _ =>
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have h9 (k : ℕ) : s.value (c' (φ k)) (N' (φ k)) = s.value (withForm c (c.form + B (2⁻¹ ^ k))
      (isConnection_add c.isConnection (hB _))) N := by
    have hsV : s.region ⊆ V := subset_closure.trans hs
    refine s.value_eq _ _ (τ (φ k)) _ _ ⟨fun i => ((h2 _).contDiffOn i).mono
      (inter_subset_inter_right _ (preimage_mono hsV)), fun i x hx hxs =>
        ⟨(h2 _).isRotation hx (hsV hxs), fun μ => ?_⟩, fun i j x y hx hy e hxs =>
          (h2 _).transition_mul hx hy e (hsV hxs),
      BifoldConnection.isCompatible_mono (inter_subset_inter_left _ hsV) (h3 _)⟩
      (BifoldConnection.isCompatible_mono (inter_subset_inter_left _ hsV) (h4 _))
    have h10 : (c.form + B (2⁻¹ ^ k)) i x μ = carriedForm (τ (φ k)) (c' (φ k)).form i x μ := by
      have h11 : B (2⁻¹ ^ k) i x μ =
          carriedForm (τ (φ k)) (c' (φ k)).form i x μ - c.form i x μ := by
        rw [hBk]
        exact (congrArg (· • _) (h1 (subset_closure hxs))).trans (one_smul ℝ (_ : End3))
      exact (congrArg (c.form i x μ + ·) h11).trans (add_sub_cancel _ _)
    refine (congrArg (· * τ (φ k) i x) h10).trans ?_
    rw [carriedForm, if_pos hx, mul_assoc, ((h2 (φ k)).isRotation hx (hsV hxs)).1, mul_one]
  have h10 := (h7.continuous.tendsto 0).comp h8
  rw [hv _ _ (by rw [PiLp.zero_apply, hB0, add_zero])] at h10
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.1 h10 ε hε)).exists
  refine (h6 (φ k)).not_gt ?_
  rw [h9]
  exact hk

end WebFoams
