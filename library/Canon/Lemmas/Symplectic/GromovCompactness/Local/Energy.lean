/-
The energy of holomorphic curves on the plane, the half plane and the strip.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Setting
import Canon.Lemmas.FloerAnalysis.CPT.Ambient
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The energy

On a side, that is a closed convex part of the plane with interior, such as the plane, the half
plane or the strip, the energy density of a curve is continuous up to the edge and lies between
two constant multiples of the squared norm of the derivative of the curve in the space of the
embedding.  The edge carries no energy.

## Main results

* `IsSideSet`: the parts of the plane on which curves are read.
* `IsHolomorphicOn.continuousOn_energyDensity`: continuity up to the edge.
* `IsCurveSetting.exists_density_bounds`: the two bounds.
* `energyOn_eq_interior`, `energyOn_ne_top_of_isCompact`: the edge, compact parts.
* `tendsto_energyOn`: convergence with first derivatives gives convergence of energies.
-/

open Set Filter Metric MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

/-- A closed convex part of the plane with interior: the domains on which curves are read. -/
structure IsSideSet (S : Set (ℝ × ℝ)) : Prop where
  /-- It is convex. -/
  convex : Convex ℝ S
  /-- It is closed. -/
  isClosed : IsClosed S
  /-- It has interior. -/
  interior_nonempty : (interior S).Nonempty

/-- The interior of the half plane. -/
theorem interior_halfPlane : interior halfPlane = Ioi (0 : ℝ) ×ˢ univ := by
  rw [halfPlane, interior_prod_eq, interior_Ici, interior_univ]

/-- The plane and the half plane are sides. -/
theorem IsCurveSide.isSideSet {S : Set (ℝ × ℝ)} (h : IsCurveSide S) : IsSideSet S := by
  rcases h with rfl | rfl
  · exact ⟨convex_univ, isClosed_univ, by simp⟩
  · exact ⟨(convex_Ici 0).prod convex_univ, isClosed_Ici.prod isClosed_univ,
      ⟨(1, 0), by simp [interior_halfPlane]⟩⟩

/-- The strip is a side. -/
theorem isSideSet_strip : IsSideSet (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
  ⟨(convex_Icc 0 1).prod convex_univ, isClosed_Icc.prod isClosed_univ,
    ⟨(1 / 2, 0), by rw [interior_prod_eq, interior_Icc, interior_univ]; norm_num⟩⟩

variable {S D : Set (ℝ × ℝ)}

/-- Derivatives within a side are unique. -/
theorem IsSideSet.uniqueDiffOn (hS : IsSideSet S) : UniqueDiffOn ℝ S :=
  uniqueDiffOn_convex hS.convex hS.interior_nonempty

/-- Points of a side in an open set are limits of interior ones. -/
theorem IsSideSet.inter_subset_closure (hS : IsSideSet S) (hD : IsOpen D) :
    D ∩ S ⊆ closure (D ∩ interior S) :=
  subset_trans (inter_subset_inter_right D
    (by rw [hS.convex.closure_interior_eq_closure_of_nonempty_interior hS.interior_nonempty]
        exact subset_closure)) hD.inter_closure

/-- The edge of a side is null. -/
theorem IsSideSet.ae_eq_interior (hS : IsSideSet S) :
    interior S =ᵐ[(volume : Measure (ℝ × ℝ))] S := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  exact interior_ae_eq_of_null_frontier (hS.convex.addHaar_frontier volume)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The squared norm of a linear map of the plane by its two values. -/
theorem sq_norm_le_of_basis (f : ℝ × ℝ →L[ℝ] W) :
    ‖f‖ ^ 2 ≤ 2 * (‖f (1, 0)‖ ^ 2 + ‖f (0, 1)‖ ^ 2) := by
  have h : ‖f‖ ≤ ‖f (1, 0)‖ + ‖f (0, 1)‖ := by
    refine f.opNorm_le_bound (by positivity) fun x => ?_
    have hx : f x = x.1 • f (1, 0) + x.2 • f (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]; simp
    rw [hx, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, mul_comm] <;>
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exacts [norm_fst_le x, norm_snd_le x]
  nlinarith [norm_nonneg f, sq_nonneg (‖f (1, 0)‖ - ‖f (0, 1)‖)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {L : Set X} {e : X → W} {Ω : X → W →L[ℝ] W →L[ℝ] ℝ} {v : ℝ × ℝ → X}

section One

variable {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- A curve read in the space of the embedding is smooth up to the edge. -/
theorem IsHolomorphicOn.contDiffOn_embedding (hv : IsHolomorphicOn L J S D v)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) : ContDiffOn ℝ ∞ (e ∘ v) (D ∩ S) :=
  contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn hv.contMDiffOn)

/-- The first derivative read in the embedding is continuous up to the edge. -/
theorem IsHolomorphicOn.continuousOn_fderivWithin (hv : IsHolomorphicOn L J S D v)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) (hS : UniqueDiffOn ℝ S) :
    ContinuousOn (fderivWithin ℝ (e ∘ v) S) (D ∩ S) := by
  have hu : UniqueDiffOn ℝ (D ∩ S) := by
    rw [inter_comm]; exact hS.inter hv.isOpen
  refine ((hv.contDiffOn_embedding he).continuousOn_fderivWithin hu (by simp)).congr fun z hz => ?_
  rw [inter_comm D S, fderivWithin_inter (hv.isOpen.mem_nhds hz.1)]

/-- The density of the energy is continuous up to the edge. -/
theorem IsHolomorphicOn.continuousOn_energyDensity (hv : IsHolomorphicOn L J S D v)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) (hΩ : Continuous Ω) (hS : UniqueDiffOn ℝ S) :
    ContinuousOn (energyDensity Ω e S v) (D ∩ S) := by
  have hd := hv.continuousOn_fderivWithin he hS
  exact ((hΩ.comp_continuousOn hv.contMDiffOn.continuousOn).clm_apply
    (hd.clm_apply continuousOn_const)).clm_apply (hd.clm_apply continuousOn_const)

variable [IsManifold 𝓘(ℝ, E) ∞ X]

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- At an interior point the derivatives in the embedding are images of tangent vectors. -/
theorem IsHolomorphicOn.fderivWithin_eq_push (hv : IsHolomorphicOn L J S D v)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) {z : ℝ × ℝ} (hz : z ∈ D ∩ interior S) (x : ℝ × ℝ) :
    fderivWithin ℝ (e ∘ v) S z x =
      pushTangent e (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z x) := by
  have hS : S ∈ 𝓝 z := mem_interior_iff_mem_nhds.1 hz.2
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z :=
    (hv.contMDiffOn.contMDiffAt (inter_mem (hv.isOpen.mem_nhds hz.1) hS)).mdifferentiableAt
      (by simp)
  rw [fderivWithin_of_mem_nhds hS, ← mfderiv_eq_fderiv,
    mfderiv_comp z (he.mdifferentiableAt (by simp)) hd]
  rfl

end One

variable [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- The structures of a setting square to minus one. -/
theorem IsCurveSetting.sq_apply (h : IsCurveSetting L e Ω J) (i : Option ℕ) (x : X)
    (ξ : TangentSpace 𝓘(ℝ, E) x) : J i x (J i x ξ) = -ξ :=
  h.family.sq_apply i (0, 0) ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩ x ξ

/-- **The bounds on the density.**  One constant bounds the squared derivative by the density, one
the density by the squared derivative, for all structures, sides, curves and points. -/
theorem IsCurveSetting.exists_density_bounds (h : IsCurveSetting L e Ω J) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (i : Option ℕ) (S D : Set (ℝ × ℝ)) (v : ℝ × ℝ → X), IsSideSet S →
      IsHolomorphicOn L (J i) S D v → ∀ z ∈ D ∩ S,
        c * ‖fderivWithin ℝ (e ∘ v) S z‖ ^ 2 ≤ energyDensity Ω e S v z ∧
        energyDensity Ω e S v z ≤ C * ‖fderivWithin ℝ (e ∘ v) S z‖ ^ 2 := by
  obtain ⟨c, hc, htame⟩ := h.tamed
  have hΩc : Continuous fun x => ‖Ω x‖ := Continuous.norm (E := W →L[ℝ] W →L[ℝ] ℝ) h.continuous_form
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖Ω x‖ ≤ C :=
    (h.compact.bddAbove_image hΩc.continuousOn).imp fun C hC x => hC ⟨x, mem_univ _, rfl⟩
  refine ⟨c / 2, half_pos hc, max C 0, le_max_right _ _, fun i S D v hS hv z hz => ⟨?_, ?_⟩⟩
  · have hd := hv.continuousOn_fderivWithin h.target.contMDiff hS.uniqueDiffOn
    refine ContinuousWithinAt.closure_le (hS.inter_subset_closure hv.isOpen hz)
      ((((hd.norm.pow 2).const_mul (c / 2) : ContinuousOn _ _) z hz).mono
        (inter_subset_inter_right _ interior_subset))
      (((hv.continuousOn_energyDensity h.target.contMDiff h.continuous_form hS.uniqueDiffOn)
        z hz).mono (inter_subset_inter_right _ interior_subset)) fun y hy => ?_
    set a := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v y (1, 0)
    set b := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v y (0, 1)
    have heq : a + J i (v y) b = 0 := hv.equation y hy
    have hb : b = J i (v y) a := by
      rw [eq_neg_of_add_eq_zero_left heq, map_neg, h.sq_apply, neg_neg]
    have ht := htame i (v y) a
    rw [← hb, ← hv.fderivWithin_eq_push h.target.contMDiff hy,
      ← hv.fderivWithin_eq_push h.target.contMDiff hy] at ht
    have hn := sq_norm_le_of_basis (fderivWithin ℝ (e ∘ v) S y)
    refine le_trans ?_ ht
    simp only [Pi.pow_apply]
    nlinarith
  · set f := fderivWithin ℝ (e ∘ v) S z
    have h1 : ‖f (1, 0)‖ ≤ ‖f‖ := by simpa [Prod.norm_def] using f.le_opNorm (1, 0)
    have h2 : ‖f (0, 1)‖ ≤ ‖f‖ := by simpa [Prod.norm_def] using f.le_opNorm (0, 1)
    refine (le_abs_self _).trans (((Ω (v z)).le_opNorm₂ _ _).trans ?_)
    rw [sq, mul_assoc]
    exact mul_le_mul ((hC _).trans (le_max_left _ _))
      (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)) (by positivity) (le_max_right _ _)

/-- The density is non-negative on the domain. -/
theorem IsCurveSetting.energyDensity_nonneg (h : IsCurveSetting L e Ω J) {i : Option ℕ}
    (hS : IsSideSet S) (hv : IsHolomorphicOn L (J i) S D v) {z : ℝ × ℝ} (hz : z ∈ D ∩ S) :
    0 ≤ energyDensity Ω e S v z := by
  obtain ⟨c, hc, C, -, hbd⟩ := h.exists_density_bounds
  exact (mul_nonneg hc.le (sq_nonneg _)).trans (hbd i S D v hS hv z hz).1

omit [NormedSpace ℝ E] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace X] in
/-- The edge carries no energy. -/
theorem energyOn_eq_interior (hS : IsSideSet S) (A : Set (ℝ × ℝ)) :
    energyOn Ω e S v A = ∫⁻ z in interior S ∩ A, ENNReal.ofReal (energyDensity Ω e S v z) :=
  setLIntegral_congr (ae_eq_set_inter hS.ae_eq_interior.symm (EventuallyEq.refl _ A))

omit [NormedSpace ℝ E] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace X] in
/-- A larger part carries more energy. -/
theorem energyOn_mono {A B : Set (ℝ × ℝ)} (hAB : A ⊆ B) :
    energyOn Ω e S v A ≤ energyOn Ω e S v B :=
  lintegral_mono_set (inter_subset_inter_right _ hAB)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A compact part of the domain carries finite energy. -/
theorem energyOn_ne_top_of_isCompact {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hv : IsHolomorphicOn L J S D v) (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) (hΩ : Continuous Ω)
    (hS : IsSideSet S) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKD : K ⊆ D) :
    energyOn Ω e S v K ≠ ⊤ := by
  obtain ⟨C, hC⟩ := (hK.inter_left hS.isClosed).exists_bound_of_continuousOn
    ((hv.continuousOn_energyDensity he hΩ hS.uniqueDiffOn).mono
      fun z hz => ⟨hKD hz.2, hz.1⟩)
  exact (setLIntegral_lt_top_of_le_nnreal (hK.inter_left hS.isClosed).measure_lt_top.ne
    ⟨C.toNNReal, fun z hz => ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal
      ((le_abs_self _).trans (hC z hz)))⟩).ne

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Where maps converge with their first derivatives, their densities converge. -/
theorem tendsto_energyDensity (hemb : Topology.IsClosedEmbedding e) (hΩ : Continuous Ω)
    (hS : UniqueDiffOn ℝ S) {U : Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X} {w : ℝ × ℝ → X}
    (hconv : TendstoSmoothlyOn e S U v w) {z : ℝ × ℝ} (hz : z ∈ U ∩ S) :
    Tendsto (fun n => energyDensity Ω e S (v n) z) atTop (𝓝 (energyDensity Ω e S w z)) := by
  have hv0 : Tendsto (fun n => v n z) atTop (𝓝 (w z)) := by
    rw [hemb.isInducing.tendsto_nhds_iff]
    have h0 := ((continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) W).continuous.tendsto _).comp
      ((hconv 0).tendsto_at hz)
    simpa [Function.comp_def, iteratedFDerivWithin_zero_eq_comp] using h0
  have happ : ∀ p : ℝ × ℝ, Tendsto (fun n => fderivWithin ℝ (e ∘ v n) S z p) atTop
      (𝓝 (fderivWithin ℝ (e ∘ w) S z p)) := fun p => by
    have h1 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℝ × ℝ) W
      fun _ => p).continuous.tendsto _).comp ((hconv 1).tendsto_at hz)
    simpa [Function.comp_def, iteratedFDerivWithin_one_apply (hS z hz.2)] using h1
  have hb := isBoundedBilinearMap_apply (𝕜 := ℝ) (E := W) (F := W →L[ℝ] ℝ)
  have hb' := isBoundedBilinearMap_apply (𝕜 := ℝ) (E := W) (F := ℝ)
  exact (hb'.continuous.tendsto _).comp (((hb.continuous.tendsto _).comp
    (((hΩ.tendsto _).comp hv0).prodMk_nhds (happ (1, 0)))).prodMk_nhds (happ (0, 1)))

/-- **Convergence of energies.**  On a compact part where curves converge with their first
derivatives, uniformly, the energies converge. -/
theorem tendsto_energyOn (h : IsCurveSetting L e Ω J) (hS : IsSideSet S) {i : ℕ → Option ℕ}
    {Dn : ℕ → Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X} {w : ℝ × ℝ → X}
    (hv : ∀ n, IsHolomorphicOn L (J (i n)) S (Dn n) (v n))
    {j : Option ℕ} (hw : IsHolomorphicOn L (J j) S D w) {U K : Set (ℝ × ℝ)}
    (hconv : TendstoSmoothlyOn e S U v w) (hK : IsCompact K) (hKD : K ⊆ D) (hKU : K ⊆ U)
    (hKn : ∀ᶠ n in atTop, K ⊆ Dn n) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (hAK : A ⊆ K) :
    Tendsto (fun n => (energyOn Ω e S (v n) A).toReal) atTop
      (𝓝 (energyOn Ω e S w A).toReal) := by
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  have hcK : IsCompact (S ∩ K) := hK.inter_left hS.isClosed
  have he := h.target.contMDiff
  obtain ⟨c, hc, C, hC0, hbd⟩ := h.exists_density_bounds
  -- the derivatives converge and are bounded on the compact part
  have hone : TendstoUniformlyOn (fun n => fderivWithin ℝ (e ∘ v n) S)
      (fderivWithin ℝ (e ∘ w) S) atTop (S ∩ K) := by
    have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hcK).1
      ((hconv 1).mono (fun z hz => ⟨hKU hz.2, hz.1⟩))
    have hform : ∀ (f : ℝ × ℝ → W), ∀ z ∈ S ∩ K, fderivWithin ℝ f S z =
        continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) W (iteratedFDerivWithin ℝ 1 f S z) := by
      intro f z hz
      ext <;> simp [iteratedFDerivWithin_one_apply (hS.uniqueDiffOn z hz.1)]
    exact (((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) W).lipschitz.uniformContinuous
      |>.comp_tendstoUniformlyOn hu).congr
        (Eventually.of_forall fun n z hz => (hform _ z hz).symm)).congr_right
          fun z hz => (hform _ z hz).symm
  have hcw : ContinuousOn (fderivWithin ℝ (e ∘ w) S) (S ∩ K) :=
    (hw.continuousOn_fderivWithin he hS.uniqueDiffOn).mono fun z hz => ⟨hKD hz.2, hz.1⟩
  obtain ⟨M, hM⟩ := hcK.exists_bound_of_continuousOn hcw
  have hev : ∀ᶠ n in atTop, ∀ z ∈ S ∩ K, ‖fderivWithin ℝ (e ∘ v n) S z‖ ≤ |M| + 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hone 1 one_pos] with n hn z hz
    have h1 := norm_sub_norm_le (fderivWithin ℝ (e ∘ v n) S z) (fderivWithin ℝ (e ∘ w) S z)
    rw [← dist_eq_norm, dist_comm] at h1
    linarith [hM z hz, hn z hz, le_abs_self M]
  have hsub : S ∩ A ⊆ S ∩ K := inter_subset_inter_right _ hAK
  have hfin : volume (S ∩ A) ≠ ⊤ :=
    ((measure_mono hsub).trans_lt hcK.measure_lt_top).ne
  refine (ENNReal.tendsto_toReal ?_).comp ?_
  · exact ((energyOn_mono hAK).trans_lt
      (energyOn_ne_top_of_isCompact hw he h.continuous_form hS hK hKD).lt_top).ne
  have hcont : ∀ {k : Option ℕ} {D' : Set (ℝ × ℝ)} {f : ℝ × ℝ → X},
      IsHolomorphicOn L (J k) S D' f → K ⊆ D' →
      AEMeasurable (fun z => ENNReal.ofReal (energyDensity Ω e S f z))
        (volume.restrict (S ∩ A)) :=
    fun {k D' f} hf hsubD => ENNReal.measurable_ofReal.comp_aemeasurable
      (((hf.continuousOn_energyDensity he h.continuous_form hS.uniqueDiffOn).mono
        fun z hz => ⟨hsubD (hsub hz).2, hz.1⟩).aemeasurable (hSm.inter hA))
  refine tendsto_lintegral_filter_of_dominated_convergence'
    (fun _ => ENNReal.ofReal (C * (|M| + 1) ^ 2)) ?_ ?_ ?_ ?_
  · exact hKn.mono fun n hn => hcont (hv n) hn
  · filter_upwards [hKn, hev] with n hn hb
    refine (ae_restrict_iff' (hSm.inter hA)).2 (Eventually.of_forall fun z hz => ?_)
    refine ENNReal.ofReal_le_ofReal ((hbd (i n) S _ _ hS (hv n) z ⟨hn (hsub hz).2, hz.1⟩).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb z (hsub hz)) 2) hC0))
  · rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  · refine (ae_restrict_iff' (hSm.inter hA)).2 (Eventually.of_forall fun z hz => ?_)
    exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_energyDensity
      h.target.isClosedEmbedding h.continuous_form hS.uniqueDiffOn hconv
      ⟨hKU (hsub hz).2, hz.1⟩)

end Symplectic.GromovCompactness
