/-
The spinors of a sequence of stationary solutions where the limit current vanishes.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LimitCurrent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StationaryMass
import Canon.Lemmas.SeibergWitten.MovingPath.StaticVacuum

/-!
# Where the limit current vanishes

Along a sequence of stationary solutions with growing perturbations the currents have a limit for
each ultrafilter. Near a point where this limit vanishes and the field is not zero, the parts of the
spinors along the field are at least as large as the vacuum, up to a small number.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.IsStationaryOn.eventually_le_norm_sq_alphaPart`
* `SeibergWitten.HeegaardPlug.PathSequence.IsStationary.eventually_le_norm_sq_of_vanishesAt`
-/

open Filter Manifold MeasureTheory Set Topology
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {G : ExactField o} {Λ : (M → Fin 3 → ℝ) → ℝ}

/-- **Where the limit current vanishes** the parts of the spinors along the field are as large as
those of the vacuum, for solutions over an open set. -/
theorem PathSequence.IsStationaryOn.eventually_le_norm_sq_alphaPart {P : PathSequence o} {V : Set M}
    {x : ℕ → MonopoleFloer.Field M} (h : P.IsStationaryOn G V x) {W : M → Fin 3 → ℝ}
    {τ : M → Fin 3 → Fin 3 → ℝ}
    (hW : IsVacuumData G.isFrame (fun y => G.vector (P.direction y) y) G.field W τ)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (hΛ : ∀ η, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η → tsupport η ⊆ V → Tendsto (fun n =>
      VortexLine.energy G.isFrame (fun y => G.vector (P.direction y) y) η W (x n)) U (𝓝 (Λ η)))
    {y : M} (hyV : y ∈ V) (hy : G.field y ≠ 0) (hΛy : G.VanishesAt Λ y) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q : ℕ × M in (U : Filter ℕ) ×ˢ 𝓝 y, √(G.field q.2 ⬝ᵥ G.field q.2) ≤
      ‖alphaPart ((√(G.field q.2 ⬝ᵥ G.field q.2))⁻¹ • G.field q.2) (P.direction q.2)
        ((x q.1).2 q.2)‖ ^ 2 + δ := by
  have hd : SeibergWitten.direction G.isFrame (fun y => G.vector (P.direction y) y) =
      P.direction := h.field_eq 0 ▸ P.direction_eq 0
  let u := fun y => G.vector (P.direction y) y
  have hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (SeibergWitten.direction G.isFrame u) :=
    hd.symm ▸ P.contMDiff_direction
  have hn : ∀ y, SeibergWitten.direction G.isFrame u y ⬝ᵥ
      SeibergWitten.direction G.isFrame u y = 1 := hd.symm ▸ P.direction_self
  obtain ⟨l, v, hl, hv, hl0, hv1, hGv⟩ := MovingPath.exists_length_direction G.contMDiff hy
  -- the curvature of the vacua is continuous near the point
  obtain ⟨a, φ, ha, -, hvac⟩ := exists_isVacuumAt (W := ℝ) (w := 0) (isFrameFamily_const G.isFrame)
      (isSmoothFunctionFamily_const hdir) (fun _ => hn) (isSmoothFunctionFamily_const G.contMDiff)
      (fun _ => G.codifferential_eq_zero) hy
  let W' : M → Fin 3 → ℝ := MonopoleFloer.starCurvature G.isFrame u (a 0)
  have hW' : Continuous W' := continuous_pi fun k =>
    ((isSmoothFunctionFamily_starCurvature hdir ha k).contMDiff 0).continuous
  have hWW : ∀ᶠ z in 𝓝 y, G.field z ≠ 0 ∧ W z = W' z ∧ |v z ⬝ᵥ W' z| < |v y ⬝ᵥ W' y| + 1 := by
    have h1 : Tendsto (fun z => ((0 : ℝ), z)) (𝓝 y) (𝓝 (0, y)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [h1.eventually hvac, G.contMDiff.continuous.continuousAt.eventually_ne hy,
      (hv.continuous.dotProduct hW').abs.continuousAt.eventually_lt_const (lt_add_one _)]
      with z h2 h3 h4
    exact ⟨h3, (hW.starCurvature_eq h3 h2).symm, h4⟩
  obtain ⟨U₀, hU₀, hΛ0⟩ := hΛy
  obtain ⟨O, hO, hOo, hyO⟩ := mem_nhds_iff.1
    (inter_mem (inter_mem hU₀ (h.isOpen.mem_nhds hyV)) (hGv.and hWW))
  -- the spinors and the masses are bounded
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (G.contMDiff.continuous.dotProduct G.contMDiff.continuous).sqrt.continuousOn
  obtain ⟨C, hC⟩ := h.exists_integral_le
  obtain ⟨g, c, R, hc, hg, hg0, hgO, hR⟩ := MovingPath.exists_cutOff_le_norm_sq hdir hn hl hv hl0
    hv1 (hOo.mem_nhds hyO) (B + 1) (2 * C) (|v y ⬝ᵥ W' y| + 1) hδ
  have hg1 (z : M) (hz : z ∉ O) : g z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hz (hgO h)
  -- the energies with the weight `g`
  have hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun z => g z • v z := hg.smul hv
  have hηg : tsupport (fun z => g z • v z) ⊆ tsupport g :=
    closure_mono fun z hz h => hz (by simp [h])
  have h1 : Λ (fun z => g z • v z) = 0 := by
    refine hΛ0 _ ⟨hη, fun z hz => ?_⟩ (hηg.trans (hgO.trans fun z hz => (hO hz).1.1))
    exact notMem_tsupport_iff_eventuallyEq.1 fun h => (hO (hgO (hηg h))).2.2.1 hz
  have h2 : ∀ᶠ n in (U : Filter ℕ), VortexLine.energy G.isFrame u (fun z => g z • v z) W (x n) <
      (4 * π)⁻¹ * c := (hΛ _ hη (hηg.trans (hgO.trans fun z hz => (hO hz).1.2))).eventually_lt_const
        (by rw [h1]; positivity)
  have h3 : ∀ᶠ z in 𝓝 y, z ∈ O := hOo.mem_nhds hyO
  have h4 : ∀ᶠ n in (U : Filter ℕ), max R 1 ≤ P.strength n :=
    (P.tendsto_strength.eventually_ge_atTop _).filter_mono hU
  have hGl (z : M) (hz : z ∈ O) : √(G.field z ⬝ᵥ G.field z) = l z := by
    rw [(hO hz).2.1, smul_dotProduct, dotProduct_smul, hv1, smul_eq_mul, smul_eq_mul, mul_one]
    exact Real.sqrt_mul_self (hl0 z).le
  filter_upwards [((h2.and h4).and (h.eventually_norm_sq_le.filter_mono hU)).prod_mk (h3.and hR)]
    with ⟨n, z⟩ ⟨⟨⟨h5, h6⟩, hnV⟩, h7, h8⟩
  have hr : 1 ≤ P.strength n := (le_max_right _ _).trans h6
  have hx := (h.isPathAt n 0 y hyV).smooth
  have hsv : Continuous fun z => spinorVector (P.direction z) ((x n).2 z) := by
    have h9 : FurtherProofs.MonopoleKnot.IsSmoothFunctionFamily fun _ : ℝ => (x n).2 := hx.2
    rw [← hd]
    exact continuous_pi fun k =>
      ((isSmoothFunctionFamily_spinorVector hdir h9 k).contMDiff 0).continuous
  have hF (z : M) (hz : z ∈ O) : MonopoleFloer.starCurvature G.isFrame u (x n).1 z =
      P.strength n • (spinorVector (P.direction z) ((x n).2 z) - G.field z) := funext fun k => by
    have h9 := (h.isPathAt n 0 z (hO hz).1.2).deriv_form.self_of_nhds k
    rw [hd, deriv_const] at h9
    simp only [Pi.zero_apply, add_zero] at h9
    rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linarith
  change √(G.field z ⬝ᵥ G.field z) ≤ ‖alphaPart ((√(G.field z ⬝ᵥ G.field z))⁻¹ • G.field z)
    (P.direction z) ((x n).2 z)‖ ^ 2 + δ
  rw [hGl z h7, (hO h7).2.1, smul_smul, inv_mul_cancel₀ (hl0 z).ne', one_smul, ← hd]
  refine h8 _ ((le_max_left _ _).trans h6) (x n) (fun t z hz => ?_) (fun z hz => ?_) ?_ ?_
  · have h9 := h.isPathAt n t z (hO hz).1.2
    refine ⟨hx, ?_, h9.deriv_spinor⟩
    filter_upwards [h9.deriv_form, continuous_snd.continuousAt.eventually (hOo.mem_nhds hz)]
      with p hp hpO k
    rw [hp k, (hO hpO).2.1]
    simp [u]
  · have h9 : ‖(x n).2 z‖ ^ 2 ≤ √(G.field z ⬝ᵥ G.field z) + 1 := hnV z (hO hz).1.2
    have h10 := hB z (mem_univ z)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h10
    have h11 := (Real.sqrt_nonneg _).trans h10
    by_contra! h12
    nlinarith [norm_nonneg ((x n).2 z)]
  · have h9 : Integrable (fun z => P.strength n *
        ‖spinorVector (P.direction z) ((x n).2 z) - G.field z‖) (frameVolume G.frame) :=
      MonopoleFloer.integrable_frameVolume G.isFrame
        (continuous_const.mul (hsv.sub G.contMDiff.continuous).norm)
    refine (integral_mono_of_nonneg (ae_of_all _ fun z => by positivity)
      (h9.const_mul 2).integrableOn
      (ae_restrict_of_forall_mem hOo.measurableSet fun z hz => ?_)).trans
        ((setIntegral_mono_set (t := V) (h9.const_mul 2).integrableOn
          (ae_of_all _ fun z => by positivity) (ae_of_all _ fun z hz => (hO hz).1.2)).trans ?_)
    · have h10 := abs_norm_sq_sub_sqrt_le (P.direction_self z) ((x n).2 z) (G.field z)
      rw [hGl z hz, abs_sub_comm] at h10
      change _ ≤ 2 * _
      rw [mul_left_comm]
      gcongr
    · rw [integral_const_mul]
      linarith [hC n]
  · have i1 : Integrable (fun z => g z * (P.strength n * (l z - ∑ k,
        spinorVector (P.direction z) ((x n).2 z) k * v z k))) (frameVolume G.frame) :=
      MonopoleFloer.integrable_frameVolume G.isFrame (hg.continuous.mul (continuous_const.mul
        (hl.continuous.sub (hsv.dotProduct hv.continuous))))
    have i2 : Integrable (fun z => g z * (v z ⬝ᵥ W' z)) (frameVolume G.frame) :=
      MonopoleFloer.integrable_frameVolume G.isFrame
        (hg.continuous.mul (hv.continuous.dotProduct hW'))
    have i3 : Integrable (fun z => (|v y ⬝ᵥ W' y| + 1) * g z) (frameVolume G.frame) :=
      MonopoleFloer.integrable_frameVolume G.isFrame (continuous_const.mul hg.continuous)
    have h9 : ∫ z, (g z • v z) ⬝ᵥ (W z - MonopoleFloer.starCurvature G.isFrame u (x n).1 z)
        ∂frameVolume G.frame = ∫ z, g z * (P.strength n * (l z - ∑ k,
          spinorVector (P.direction z) ((x n).2 z) k * v z k)) ∂frameVolume G.frame +
            ∫ z, g z * (v z ⬝ᵥ W' z) ∂frameVolume G.frame := by
      rw [← integral_add i1 i2]
      congr 1
      funext z
      by_cases hz : z ∈ O
      · have h10 : v z ⬝ᵥ spinorVector (P.direction z) ((x n).2 z) =
            ∑ k, spinorVector (P.direction z) ((x n).2 z) k * v z k := dotProduct_comm _ _
        rw [hF z hz, (hO hz).2.2.2.1, (hO hz).2.1, smul_dotProduct, dotProduct_sub, dotProduct_smul,
          dotProduct_sub, dotProduct_smul, hv1, h10, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring
      · simp [hg1 z hz]
    have h10 : -∫ z, g z * (v z ⬝ᵥ W' z) ∂frameVolume G.frame ≤
        (|v y ⬝ᵥ W' y| + 1) * ∫ z, g z ∂frameVolume G.frame := by
      rw [← integral_neg, ← integral_const_mul]
      refine integral_mono i2.neg i3 fun z => ?_
      by_cases hz : z ∈ O
      · have h11 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hO hz).2.2.2.2.le) (hg0 z)
        simp only
        linarith
      · simp [hg1 z hz]
    rw [VortexLine.energy, mul_lt_mul_iff_right₀ (by positivity), h9] at h5
    have h12 : SeibergWitten.direction G.isFrame u = P.direction := hd
    rw [h12]
    linarith

/-- **Where the limit current vanishes** the spinors are as large as those of the vacuum. -/
theorem PathSequence.IsStationary.eventually_le_norm_sq_of_vanishesAt {P : PathSequence o}
    {x : ℕ → MonopoleFloer.Field M} (h : P.IsStationary G x) {W : M → Fin 3 → ℝ}
    {τ : M → Fin 3 → Fin 3 → ℝ}
    (hW : IsVacuumData G.isFrame (fun y => G.vector (P.direction y) y) G.field W τ)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (hΛ : ∀ η, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η → Tendsto (fun n =>
      VortexLine.energy G.isFrame (fun y => G.vector (P.direction y) y) η W (x n)) U (𝓝 (Λ η)))
    {y : M} (hy : G.field y ≠ 0) (hΛy : G.VanishesAt Λ y) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q : ℕ × M in (U : Filter ℕ) ×ˢ 𝓝 y,
      √(G.field q.2 ⬝ᵥ G.field q.2) ≤ ‖(x q.1).2 q.2‖ ^ 2 + δ := by
  filter_upwards [(h.isStationaryOn isOpen_univ).eventually_le_norm_sq_alphaPart hW hU
    (fun η hη _ => hΛ η hη) (mem_univ y) hy hΛy hδ,
    (G.contMDiff.continuous.continuousAt.eventually_ne hy).prod_inr _] with q hq hq0
  have h1 : 0 < G.field q.2 ⬝ᵥ G.field q.2 :=
    (Finset.sum_nonneg fun i _ => mul_self_nonneg _).lt_of_ne' (dotProduct_self_eq_zero.not.2 hq0)
  rw [norm_sq_eq (φ := (x q.1).2 q.2) (v := (√(G.field q.2 ⬝ᵥ G.field q.2))⁻¹ • G.field q.2) ?_
    (P.direction_self q.2)]
  · exact hq.trans (add_le_add_left (le_add_of_nonneg_right (sq_nonneg _)) δ)
  · rw [smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← mul_inv,
      Real.mul_self_sqrt h1.le, inv_mul_cancel₀ h1.ne']

end SeibergWitten.HeegaardPlug
