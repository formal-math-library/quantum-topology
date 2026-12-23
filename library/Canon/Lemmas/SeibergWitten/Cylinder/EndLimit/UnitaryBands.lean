/-
Convergence of the conjugated gauge images on the bands of the necks and off them.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.PhaseField
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.UnitaryConjugate

/-!
# The conjugated gauge images on bands

Off the third level they are the gauge images of the sequence, conjugated, so they converge with
those.  Between the third and the fourth level they are moved by what is left of the converging
phases, and deeper they are the constant solution plus the converging fields of the unitary gauge.

## Main results

* `SeibergWitten.Cylinder.IsUnitarySequence.exists_jet_le_off_strip`: off the third level.
* `SeibergWitten.Cylinder.IsUnitarySequence.exists_jet_le_outer_band`: the band of the cut phases.
* `SeibergWitten.Cylinder.IsUnitarySequence.exists_jet_le_inner_band`: the bands deeper inside.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Filter Quaternion Manifold MeasureTheory Module
open Manifold.FrameHodge Manifold.SobolevEmbedding

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {V : Set M} {τ : M → ℝ}

/-- The squared jet of a smooth configuration of a closed manifold is integrable. -/
theorem integrable_norm_jet_sq (he : IsLocalFrameOn I E ∞ e univ) {p : M → C₇}
    (hp : ContMDiff I 𝓘(ℝ, C₇) ∞ p) :
    Integrable (fun x => ‖((p x, fun l => frameDeriv e l p x) : C₇ × (Fin 3 → C₇))‖ ^ 2)
      (frameVolume e) :=
  (Lp.memLp (smoothJet he hp).1).norm.integrable_sq.congr (by
    filter_upwards [coeFn_smoothJet he hp] with x hx
    rw [hx])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- A point of a neck in an interval of arclengths is the image of one of one period. -/
theorem IsNeckCoordinates.mem_image_neckBox {U : Set M} {Φ : (Fin 3 → ℝ) → M}
    {L : AddSubgroup (Fin 3 → ℝ)} {A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    (hΦ : IsNeckCoordinates he u U τ Φ L A) {n a b : ℝ} (ha : -neckLength n < a)
    (hb : b < neckLength n) {y : Fin 3 → ℝ} (hy : y 2 ∈ Icc a b) :
    neckChart Φ n y ∈ neckChart Φ n '' (A '' neckBox a b) := by
  have hys : y ∈ slab (neckLength n) :=
    mem_slab.2 (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  obtain ⟨hU', hτ⟩ := hΦ.neckChart_mem hys
  have hmem : neckChart Φ n y ∈ {x ∈ U | |τ x| < 1 / 4 ∧
      arcLength (cappedProfile n) (τ x) ∈ Icc a b} :=
    ⟨hU', by rw [hτ]; exact (abs_neckTime_lt n).2 (mem_slab.1 hys),
      by rw [hΦ.arcLength_neckChart hys]; exact hy⟩
  rw [← (hΦ.image_band ha hb).1] at hmem
  obtain ⟨z, ⟨h0, h1, h2⟩, hz⟩ := hmem
  exact ⟨A z, ⟨z, mem_neckBox.2 ⟨Ico_subset_Icc_self h0, Ico_subset_Icc_self h1, h2⟩, rfl⟩, hz⟩

/-- Where frames of two parameters agree, so do the square means of the jets. -/
theorem IsCollar.setIntegral_jet_sub_eq (hU : IsCollar he u V τ) {m n : ℝ} (hm : 2 ≤ m)
    (hmn : m ≤ n) {S : Set M} (hS : MeasurableSet S)
    (hSm : S ⊆ (V ∩ τ ⁻¹' Icc (-(1 / m)) (1 / m))ᶜ) {p p' : M → C₇}
    (hp : ∀ x ∈ (V ∩ τ ⁻¹' Icc (-(1 / m)) (1 / m))ᶜ, p' x = p x) :
    ∫ x in S, ‖((p' x, fun l => frameDeriv (stretchFrame V τ (cappedProfile n) e) l p' x) :
        C₇ × (Fin 3 → C₇))‖ ^ 2 ∂frameVolume (stretchFrame V τ (cappedProfile n) e) =
      ∫ x in S, ‖((p x, fun l => frameDeriv (stretchFrame V τ (cappedProfile m) e) l p x) :
        C₇ × (Fin 3 → C₇))‖ ^ 2 ∂frameVolume (stretchFrame V τ (cappedProfile m) e) := by
  have hvol := hU.frameVolume_restrict_eq hm hmn
  rw [← Measure.restrict_restrict_of_subset hSm, hvol, Measure.restrict_restrict_of_subset hSm]
  refine setIntegral_congr_fun hS fun x hx => ?_
  have hev : p' =ᶠ[𝓝 x] p := eventually_of_mem ((hU.isClosed_inter_preimage
    (one_div_le_one_div_of_le two_pos hm)).isOpen_compl.mem_nhds (hSm hx)) hp
  show ‖_‖ ^ 2 = ‖_‖ ^ 2
  congr 2
  refine Prod.ext hev.eq_of_nhds (funext fun l => ?_)
  show frameDeriv (stretchFrame V τ (cappedProfile n) e) l p' x = _
  rw [frameDeriv_cappedProfile_eq (by linarith) hmn (hSm hx)]
  simp only [frameDeriv, hev.mfderiv_eq]
  rfl

/-- **Configurations whose readings converge with their derivatives on one period converge on the
band.** -/
theorem IsCollar.exists_jet_le_of_reading (hU : IsCollar he u V τ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {U : Set M} {Φ : (Fin 3 → ℝ) → M} {L : AddSubgroup (Fin 3 → ℝ)}
    {A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (hΦ : IsNeckCoordinates he u U τ Φ L A) (hUV : U ⊆ V)
    {t a b : ℝ} (ha : -neckLength t < a) (hb : b < neckLength t) {F : ℕ → M → C₇}
    (hF : ∀ k, ContMDiff I 𝓘(ℝ, C₇) ∞ (F k))
    (hJ : SquareMeanCauchy (volume.restrict (A '' neckBox a b)) fun k y =>
      ((flatReading he u (F k) (neckChart Φ t y),
        fun i => fderiv ℝ (fun z => flatReading he u (F k) (neckChart Φ t z)) y (Pi.single i 1)) :
          C₇ × (Fin 3 → C₇))) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∀ i ≥ K, ∀ j ≥ K, ∫ x in neckChart Φ t '' (A '' neckBox a b),
      ‖((F i x - F j x, fun l => frameDeriv (stretchFrame V τ (cappedProfile t) e) l
        (fun z => F i z - F j z) x) : C₇ × (Fin 3 → C₇))‖ ^ 2
        ∂frameVolume (stretchFrame V τ (cappedProfile t) e) ≤ ε := by
  obtain ⟨C, hC0, hC⟩ := hU.exists_setIntegral_band_le hu.1 hu.2
  obtain ⟨K, hK⟩ := hJ.cauchy (ε / (16 * C + 1)) (by positivity)
  refine ⟨K, fun i hi j hj => ?_⟩
  have hKc : IsCompact (A '' neckBox a b) := isCompact_Icc.image A.continuous
  have hKs : ∀ y ∈ A '' neckBox a b, y 2 ∈ Icc a b ∧ y ∈ slab (neckLength t) := by
    rintro _ ⟨z, hz, rfl⟩
    have h := (mem_neckBox.1 hz).2.2
    rw [mem_slab, hΦ.apply_two]
    exact ⟨h, abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have hp : ContMDiff I 𝓘(ℝ, C₇) ∞ fun z => F i z - F j z := (hF i).sub (hF j)
  refine (setIntegral_mono_set (integrable_norm_jet_sq
      (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile t)) hp).integrableOn
    (ae_of_all _ fun x => sq_nonneg _)
    (LE.le.eventuallyLE (show neckChart Φ t '' (A '' neckBox a b) ⊆
      {x ∈ U | |τ x| < 1 / 4 ∧ arcLength (cappedProfile t) (τ x) ∈ Icc a b} from ?_))).trans
    (((hC U Φ L A hΦ hUV t a b ha hb _ hp).1).trans ?_)
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨h, hys⟩ := hKs y hy
    obtain ⟨hU', hτ⟩ := hΦ.neckChart_mem hys
    exact ⟨hU', by rw [hτ]; exact (abs_neckTime_lt t).2 (mem_slab.1 hys),
      by rw [hΦ.arcLength_neckChart hys]; exact h⟩
  set R : ℕ → (Fin 3 → ℝ) → C₇ := fun k z => flatReading he u (F k) (neckChart Φ t z)
  have hR : ∀ k, ContDiffOn ℝ ∞ (R k) (slab (neckLength t)) := fun k =>
    contMDiffOn_iff_contDiffOn.1 ((hU.toIsRotatedFlatRegion.contMDiffOn_flatReading hu.1 hu.2
      (hF k).contMDiffOn).comp (hΦ.isTorusCollar_neckChart t).contMDiffOn fun z hz =>
        hUV (hΦ.neckChart_mem hz).1)
  have hsub : (fun z => flatReading he u (fun x => F i x - F j x) (neckChart Φ t z)) = R i - R j :=
    funext fun z => flatReading_sub _ _ _
  rw [hsub]
  have hle : ∫ y in A '' neckBox a b, energyDensity (R i - R j) y ≤ 16 * (ε / (16 * C + 1)) := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun y => energyDensity_nonneg _ _)
      ((hJ.integrable_sub i j).const_mul 16) ?_).trans
        (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hK i hi j hj) (by norm_num))
    refine ae_restrict_of_forall_mem hKc.measurableSet fun y hy => ?_
    have hd : ∀ k, DifferentiableAt ℝ (R k) y := fun k =>
      ((hR k).differentiableOn (by simp)).differentiableAt
        ((isOpen_slab _).mem_nhds (hKs y hy).2)
    have h1 : ∀ w : C₇, ‖w‖ ≤ ‖((R i y, fun l => fderiv ℝ (R i) y (Pi.single l 1)) :
        C₇ × (Fin 3 → C₇)) - (R j y, fun l => fderiv ℝ (R j) y (Pi.single l 1))‖ →
        pairing w w ≤ 4 * ‖((R i y, fun l => fderiv ℝ (R i) y (Pi.single l 1)) :
          C₇ × (Fin 3 → C₇)) - (R j y, fun l => fderiv ℝ (R j) y (Pi.single l 1))‖ ^ 2 :=
      fun w hw => (pairing_le_norm_sq w).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) (by norm_num))
    simp only [energyDensity, fderiv_sub (hd i) (hd j), Pi.sub_apply, sub_apply]
    set Jd : C₇ × (Fin 3 → C₇) := (R i y, fun l => fderiv ℝ (R i) y (Pi.single l 1)) -
      (R j y, fun l => fderiv ℝ (R j) y (Pi.single l 1)) with hJd
    refine (add_le_add (h1 _ (norm_fst_le Jd)) (Finset.sum_le_sum fun l _ =>
      h1 (fderiv ℝ (R i) y (Pi.single l 1) - fderiv ℝ (R j) y (Pi.single l 1))
        ((norm_le_pi_norm Jd.2 l).trans (norm_snd_le Jd)))).trans_eq ?_
    simp only [Fin.sum_univ_three, R, Jd]
    ring
  refine (mul_le_mul_of_nonneg_left hle hC0).trans ?_
  rw [← mul_assoc, mul_div, div_le_iff₀ (by linarith)]
  nlinarith

variable {ι : Type*} [Finite ι] {U : ι → Set M} {Φ : ι → (Fin 3 → ℝ) → M}
  {L : ι → AddSubgroup (Fin 3 → ℝ)} {A : ι → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
  {hU : IsCollar he u V τ} {r D δ : ℝ} {N : ℕ → ℕ} {n : ℕ → ℝ} {v : ℕ → M → C₇}
  {g : ℕ → M → ℂ} {W : ι → ℕ → (Fin 3 → ℝ) → C₇} {θ : ι → ℕ → (Fin 3 → ℝ) → ℝ}
  {q : M → ℍ[ℝ]} {G : ℕ → M → ℂ}

omit [Finite ι] in
/-- **Off the third level** the conjugated gauge images converge. -/
theorem IsUnitarySequence.exists_jet_le_off_strip (h : IsUnitarySequence hU Φ A r D δ N n v g W θ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q) (hq1 : ∀ x, normSq (q x) = 1)
    (hG : ∀ k, ContMDiff I 𝓘(ℝ, ℂ) ∞ (G k)) (hG1 : ∀ k x, ‖G k x‖ = 1)
    (hGg : ∀ k x, (x ∈ V → 1 / (N 3 : ℝ) ≤ |τ x|) → G k x = g k x) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∀ i ≥ K, ∀ j ≥ K, ∫ x in (V ∩ τ ⁻¹' Icc (-(1 / (N 3 : ℝ))) (1 / N 3))ᶜ,
      ‖((conjugatedGauge (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (N 9))) u q
            (G i) (v i) x -
          conjugatedGauge (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (N 9))) u q
            (G j) (v j) x,
        fun l => frameDeriv (stretchFrame V τ (cappedProfile (N 9)) e) l (fun z =>
          conjugatedGauge (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (N 9))) u q
            (G i) (v i) z -
          conjugatedGauge (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (N 9))) u q
            (G j) (v j) z) x) : C₇ × (Fin 3 → C₇))‖ ^ 2
      ∂frameVolume (stretchFrame V τ (cappedProfile (N 9)) e) ≤ ε := by
  set m : ℝ := (N 9 : ℝ) with hm
  set hem := hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile m)
  set em := stretchFrame V τ (cappedProfile m) e
  set O : Set M := (V ∩ τ ⁻¹' Icc (-(1 / (N 3 : ℝ))) (1 / N 3))ᶜ
  have hN4 : ∀ i, (4 : ℝ) ≤ N i := fun i => by exact_mod_cast h.four_le i
  have hO : IsOpen O := (hU.isClosed_inter_preimage
    (one_div_le_one_div_of_le two_pos (by linarith [hN4 3]))).isOpen_compl
  have hO5 : O ⊆ (V ∩ τ ⁻¹' Icc (-(1 / (N 5 : ℝ))) (1 / N 5))ᶜ :=
    compl_strip_subset (by linarith [hN4 3])
      (Nat.cast_le.2 (h.strictMono.monotone (show 3 ≤ 5 by norm_num)))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun x l => frameDeriv em l q x)
    (continuous_pi fun l => (contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn hem l) hq).continuous).continuousOn
  have hC0 : 0 ≤ |C| := abs_nonneg C
  obtain ⟨K, hK⟩ := h.cauchy_off_strip (ε / (1 + |C|) ^ 2) (by positivity)
  refine ⟨K, fun i hi j hj => ?_⟩
  set w := fun k => gaugeField hem u (g k) (v k)
  have hw : ∀ k, ContMDiff I 𝓘(ℝ, C₇) ∞ (w k) := fun k =>
    contMDiffOn_univ.1 (contMDiffOn_gaugeField hem hu (h.contMDiff_gauge k)
      (fun x _ => h.norm_gauge k x) (h.contMDiff_config k))
  set Δ : M → C₇ := fun z => w i z - w j z
  have hΔ : ContMDiff I 𝓘(ℝ, C₇) ∞ Δ := (hw i).sub (hw j)
  have hint := integrable_norm_jet_sq hem hΔ
  have hval : ∀ k, ∀ z ∈ O, conjugatedGauge hem u q (G k) (v k) z =
      ((w k z).1 * q z, (w k z).2 + conjugationForm hem u q z) := fun k z hz => by
    have hev : G k =ᶠ[𝓝 z] g k := eventually_of_mem (hO.mem_nhds hz) fun x hx =>
      hGg k x fun hxV => (notMem_strip_iff.1 hx hxV).le
    simp only [conjugatedGauge, gaugeField_congr hev, w]
  set inlL := ContinuousLinearMap.inl ℝ ℍ[ℝ] (Fin 3 → ℝ)
  set inrL := ContinuousLinearMap.inr ℝ ℍ[ℝ] (Fin 3 → ℝ)
  set fstL := ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)
  set sndL := ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)
  refine (setIntegral_mono_on
    (integrable_norm_jet_sq hem ((contMDiff_conjugatedGauge hem hu hq (hG i) (hG1 i)
      (h.contMDiff_config i)).sub (contMDiff_conjugatedGauge hem hu hq (hG j) (hG1 j)
      (h.contMDiff_config j)))).integrableOn
    (hint.integrableOn.const_mul ((1 + |C|) ^ 2)) hO.measurableSet fun x hx => ?_).trans ?_
  · have hev : (fun z => conjugatedGauge hem u q (G i) (v i) z -
        conjugatedGauge hem u q (G j) (v j) z) =ᶠ[𝓝 x]
        fun z => inlL (fstL (Δ z) * q z) + inrL (sndL (Δ z)) :=
      eventually_of_mem (hO.mem_nhds hx) fun z hz => by
        simp [hval i z hz, hval j z hz, inlL, inrL, fstL, sndL, Δ, sub_mul]
    have hΔ' : MDifferentiableAt I 𝓘(ℝ, C₇) Δ x := hΔ.mdifferentiableAt (by simp)
    have hq' : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) q x := hq.mdifferentiableAt (by simp)
    have h1 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun z => fstL (Δ z)) x :=
      (fstL.contMDiff.comp hΔ).mdifferentiableAt (by simp)
    have h12 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun z => fstL (Δ z) * q z) x :=
      (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
        (fstL.contMDiff.comp hΔ) hq).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (fun z => sndL (Δ z)) x :=
      (sndL.contMDiff.comp hΔ).mdifferentiableAt (by simp)
    have hi1 : MDifferentiableAt I 𝓘(ℝ, C₇) (fun z => inlL (fstL (Δ z) * q z)) x :=
      inlL.differentiableAt.comp_mdifferentiableAt h12
    have hi2 : MDifferentiableAt I 𝓘(ℝ, C₇) (fun z => inrL (sndL (Δ z))) x :=
      inrL.differentiableAt.comp_mdifferentiableAt h2
    set J : C₇ × (Fin 3 → C₇) := (Δ x, fun l => frameDeriv em l Δ x)
    have hd : ∀ l, frameDeriv em l (fun z => conjugatedGauge hem u q (G i) (v i) z -
        conjugatedGauge hem u q (G j) (v j) z) x =
        ((Δ x).1 * frameDeriv em l q x + (frameDeriv em l Δ x).1 * q x,
          (frameDeriv em l Δ x).2) := fun l => by
      rw [show frameDeriv em l (fun z => conjugatedGauge hem u q (G i) (v i) z -
        conjugatedGauge hem u q (G j) (v j) z) x =
          frameDeriv em l (fun z => inlL (fstL (Δ z) * q z) + inrL (sndL (Δ z))) x by
            simp only [frameDeriv, hev.mfderiv_eq]; rfl,
        frameDeriv_fun_add em l hi1 hi2,
        frameDeriv_clm_apply _ _ inlL h12, frameDeriv_clm_apply _ _ inrL h2,
        frameDeriv_fun_mul _ _ h1 hq', frameDeriv_clm_apply _ _ fstL hΔ',
        frameDeriv_clm_apply _ _ sndL hΔ']
      simp [inlL, inrL, fstL, sndL]
    have hnq : ‖q x‖ = 1 := by
        nlinarith [Quaternion.normSq_eq_norm_mul_self (q x), hq1 x, norm_nonneg (q x)]
    have hJ1 : ‖Δ x‖ ≤ ‖J‖ := norm_fst_le J
    have hJ2 : ∀ l, ‖frameDeriv em l Δ x‖ ≤ ‖J‖ := fun l =>
      (norm_le_pi_norm J.2 l).trans (norm_snd_le J)
    have hCx : ∀ l, ‖frameDeriv em l q x‖ ≤ |C| := fun l =>
      ((norm_le_pi_norm _ l).trans (hC x (mem_univ x))).trans (le_abs_self C)
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) (max_le ?_
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_)) 2
    · refine (show ‖_‖ ≤ ‖Δ x‖ from ?_).trans (hJ1.trans
        (le_mul_of_one_le_left (norm_nonneg _) (by linarith)))
      show ‖conjugatedGauge hem u q (G i) (v i) x - conjugatedGauge hem u q (G j) (v j) x‖ ≤ _
      rw [hev.eq_of_nhds]
      simp [inlL, inrL, fstL, sndL, Prod.norm_def, hnq]
    · show ‖frameDeriv em l _ x‖ ≤ _
      rw [hd l]
      refine norm_prod_le_iff.2 ⟨(norm_add_le _ _).trans ?_,
        (norm_snd_le (frameDeriv em l Δ x)).trans ((hJ2 l).trans
          (le_mul_of_one_le_left (norm_nonneg _) (by linarith)))⟩
      rw [norm_mul, norm_mul, hnq, mul_one, add_mul, one_mul, add_comm ‖J‖]
      exact add_le_add ((mul_le_mul ((norm_fst_le _).trans hJ1) (hCx l) (norm_nonneg _)
        (norm_nonneg _)).trans_eq (mul_comm _ _)) ((norm_fst_le _).trans (hJ2 l))
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left ((setIntegral_mono_set hint.integrableOn
      (ae_of_all _ fun x => sq_nonneg _) hO5.eventuallyLE).trans (hK i hi j hj))
      (sq_nonneg _)).trans_eq ?_
    field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [Finite ι] in
/-- The absolute values in an interval on one side of zero. -/
private theorem abs_mem_of_mem_side {s c R t : ℝ} (hs : s = 1 ∨ s = -1) (hR : R < c)
    (ht : t ∈ Icc (s * c - R) (s * c + R)) : |t| ∈ Icc (c - R) (c + R) := by
  rcases hs with rfl | rfl
  · rw [abs_of_pos (by linarith [ht.1])]
    constructor <;> linarith [ht.1, ht.2]
  · rw [abs_of_neg (by linarith [ht.2])]
    constructor <;> linarith [ht.1, ht.2]

omit [Finite ι] in
/-- **On the band of the cut phases** the conjugated gauge images converge. -/
theorem IsUnitarySequence.exists_jet_le_outer_band (h : IsUnitarySequence hU Φ A r D δ N n v g W θ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hΦ : ∀ a, IsNeckCoordinates he u (U a) τ (Φ a) (L a) (A a)) (hUV : ∀ a, U a ⊆ V)
    (hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q)
    (hG : ∀ k, ContMDiff I 𝓘(ℝ, ℂ) ∞ (G k)) (hG1 : ∀ k x, ‖G k x‖ = 1)
    {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ)
    (hread : ∀ a k (y : Fin 3 → ℝ), |y 2| < neckLength (N 9) - stripDepth (N 2) →
        flatReading he u (conjugatedGauge
            (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (N 9))) u q (G k) (v k))
            (neckChart (Φ a) (N 9) y) =
          gaugedFlat (fun z => Complex.exp
              (((1 - ρ (neckChart (Φ a) (N 9) z)) * θ a k z : ℝ) * Complex.I))
            (addReference r (readingUnitaryField he u r (neckChart (Φ a) (N 9)) (v k))) y)
    (a : ι) {s : ℝ} (hs : s = 1 ∨ s = -1) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∀ i ≥ K, ∀ j ≥ K, ∫ x in neckChart (Φ a) (N 9) '' (A a '' neckBox
        (s * (neckLength (N 9) - (stripDepth (N 3) + stripDepth (N 4)) / 2) -
          (stripDepth (N 4) - stripDepth (N 3)) / 2)
        (s * (neckLength (N 9) - (stripDepth (N 3) + stripDepth (N 4)) / 2) +
          (stripDepth (N 4) - stripDepth (N 3)) / 2)),
      ‖((conjugatedGauge (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (N 9))) u q
            (G i) (v i) x -
          conjugatedGauge (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (N 9))) u q
            (G j) (v j) x,
        fun l => frameDeriv (stretchFrame V τ (cappedProfile (N 9)) e) l (fun z =>
          conjugatedGauge (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (N 9))) u q
            (G i) (v i) z -
          conjugatedGauge (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (N 9))) u q
            (G j) (v j) z) x) : C₇ × (Fin 3 → C₇))‖ ^ 2
      ∂frameVolume (stretchFrame V τ (cappedProfile (N 9)) e) ≤ ε := by
  set m : ℝ := (N 9 : ℝ)
  set ℓ := neckLength m
  have hN4 : ∀ i, (4 : ℝ) ≤ N i := fun i => by exact_mod_cast h.four_le i
  have hdep : ∀ {i j : ℕ}, i ≤ j → stripDepth (N i) ≤ stripDepth (N j) := fun {i _} hij =>
    stripDepth_le_stripDepth (by linarith [hN4 i]) (Nat.cast_le.2 (h.strictMono.monotone hij))
  have hℓ : stripDepth (N 9) ≤ ℓ := stripDepth_le_neckLength (hN4 9)
  set p := s * (ℓ - (stripDepth (N 3) + stripDepth (N 4)) / 2)
  set R := (stripDepth (N 4) - stripDepth (N 3)) / 2
  have h02 := hdep (show 0 ≤ 2 by norm_num)
  have h49 := hdep (show 5 ≤ 9 by norm_num)
  have g2 := h.gap 2
  have g3 := h.gap 3
  have g4 := h.gap 4
  have hR0 : 0 ≤ R := by simp only [R]; linarith
  have hrange : ∀ t ∈ Icc (p - R) (p + R),
      stripDepth (N 3) ≤ ℓ - |t| ∧ ℓ - |t| ≤ stripDepth (N 4) := fun t ht => by
    obtain ⟨h1, h2⟩ := abs_mem_of_mem_side hs (by simp only [R]; linarith) ht
    simp only [R] at h1 h2
    constructor <;> linarith
  obtain ⟨O, W', hO, hKO, hOD, hW', hW'eq, hW'δ, hc0, hc1⟩ := exists_shifted_field
    (fun y => (hΦ a).apply_two y) (h.contDiff_field a) (h.field_eq a) (h.pairing_le a)
    (h.window a) h.nonneg (hN4 9) (fun k => h.le_param k) hR0 fun t ht =>
      ⟨by linarith [(hrange t ht).1, h.depth_le],
        lt_of_le_of_lt (hrange t ht).2 (by linarith)⟩
  obtain ⟨hθ0, hθ1, hθ2⟩ := h.phase_cauchy a p R hR0 fun t ht =>
    ⟨by linarith [(hrange t ht).1], by linarith [(hrange t ht).2]⟩
  set K := A a '' neckBox (p - R) (p + R)
  have hK : IsCompact K := isCompact_Icc.image (A a).continuous
  set O' := O ∩ slab (ℓ - stripDepth (N 2))
  have hO' : IsOpen O' := hO.inter (isOpen_slab _)
  have hKO' : K ⊆ O' := fun z hz => ⟨hKO hz, by
    obtain ⟨w, hw, rfl⟩ := hz
    rw [mem_slab, (hΦ a).apply_two]
    linarith [(hrange _ (mem_neckBox.1 hw).2.2).1]⟩
  have hO1 : O' ⊆ slab (ℓ - stripDepth (N 1)) := fun z hz =>
    mem_slab.2 ((mem_slab.1 hz.2).trans_le (by linarith [hdep (show 1 ≤ 2 by norm_num)]))
  have hOℓ : O' ⊆ slab ℓ := fun z hz =>
    mem_slab.2 ((hOD z hz.1).1.trans_le (by linarith [h.nonneg]))
  set c := neckChart (Φ a) m
  set β : (Fin 3 → ℝ) → ℝ := fun z => 1 - ρ (c z)
  have hβ : ContDiffOn ℝ ∞ β O' := contDiffOn_const.sub
    ((contMDiffOn_iff_contDiffOn.1 (hρ.comp_contMDiffOn
      ((hΦ a).isTorusCollar_neckChart m).contMDiffOn)).mono hOℓ)
  have hθs : ∀ k, ContDiffOn ℝ ∞ (θ a k) O' := fun k => (h.contDiffOn_phase a k).mono hO1
  set σ : ℕ → (Fin 3 → ℝ) → ℝ := fun k z => β z * θ a k z
  have hσ : ∀ k, ContDiffOn ℝ ∞ (σ k) O' := fun k => hβ.mul (hθs k)
  obtain ⟨hσ0, hσ1⟩ := squareMeanCauchy_fderiv_bilin hK hO' hKO' (ContinuousLinearMap.mul ℝ ℝ) hβ
    hθs hθ0 hθ1
  have hdθ : ∀ k, ContDiffOn ℝ ∞ (fderiv ℝ (θ a k)) O' := fun k =>
    (hθs k).fderiv_of_isOpen hO' (by simp)
  have hdβ : ContDiffOn ℝ ∞ (fderiv ℝ β) O' := hβ.fderiv_of_isOpen hO' (by simp)
  obtain ⟨-, h21⟩ := squareMeanCauchy_fderiv_bilin hK hO' hKO'
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ((Fin 3 → ℝ) →L[ℝ] ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ) hβ
    hdθ hθ1 hθ2
  obtain ⟨-, h22⟩ := squareMeanCauchy_fderiv_bilin hK hO' hKO'
    (ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] ((Fin 3 → ℝ) →L[ℝ] ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ).flip hdβ hθs hθ0 hθ1
  have hσ2 : SquareMeanCauchy (volume.restrict K) fun k => fderiv ℝ (fderiv ℝ (σ k)) :=
    (h21.add h22).congr fun k => ae_restrict_of_forall_mem hK.measurableSet fun z hz => by
      have hev : fderiv ℝ (σ k) =ᶠ[𝓝 z]
          fun w => β w • fderiv ℝ (θ a k) w + θ a k w • fderiv ℝ β w :=
        eventually_of_mem (hO'.mem_nhds (hKO' hz)) fun w hw =>
          fderiv_fun_mul ((hβ.differentiableOn (by simp)).differentiableAt (hO'.mem_nhds hw))
            (((hθs k).differentiableOn (by simp)).differentiableAt (hO'.mem_nhds hw))
      have hz' := hO'.mem_nhds (hKO' hz)
      have d1 : DifferentiableAt ℝ (fun w => β w • fderiv ℝ (θ a k) w) z :=
        ((hβ.differentiableOn (by simp)).differentiableAt hz').smul
          (((hdθ k).differentiableOn (by simp)).differentiableAt hz')
      have d2 : DifferentiableAt ℝ (fun w => θ a k w • fderiv ℝ β w) z :=
        (((hθs k).differentiableOn (by simp)).differentiableAt hz').smul
          ((hdβ.differentiableOn (by simp)).differentiableAt hz')
      rw [hev.fderiv_eq, fderiv_fun_add d1 d2]
      rfl
  have hJ := squareMeanCauchy_phaseImage hK hO' hKO' r hσ (fun k => (hW' k).contDiffOn)
    (S := √δ) (fun k z hz => Real.le_sqrt_of_sq_le
      ((norm_sq_le_pairing _).trans (hW'δ k z (hKO hz)))) hσ0 hσ1 hσ2 hc0 hc1
  refine hU.exists_jet_le_of_reading hu (hΦ a) (hUV a) ?_ ?_ (fun k =>
    contMDiff_conjugatedGauge (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile m)) hu
      hq (hG k) (hG1 k) (h.contMDiff_config k)) ?_ hε
  · rcases hs with rfl | rfl <;> simp only [p, R] <;> linarith [h.nonneg, h.depth_le]
  · rcases hs with rfl | rfl <;> simp only [p, R] <;> linarith [h.nonneg, h.depth_le]
  refine hJ.congr fun k => ae_restrict_of_forall_mem hK.measurableSet fun z hz => ?_
  have hev : (fun y => flatReading he u (conjugatedGauge (hU.isLocalFrameOn_stretchFrame
      (isNeckProfile_cappedProfile m)) u q (G k) (v k)) (c y)) =ᶠ[𝓝 z]
      gaugedFlat (fun y => Complex.exp (σ k y * Complex.I)) (addReference r (W' k)) :=
    eventually_of_mem (hO'.mem_nhds (hKO' hz)) fun y hy => by
      refine (hread a k y (mem_slab.1 hy.2)).trans (gaugedFlat_congr EventuallyEq.rfl ?_)
      simp only [addReference, (hW'eq k y hy.1).eq_of_nhds]
      rfl
  exact Prod.ext hev.eq_of_nhds.symm (funext fun i =>
    congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] C₇ => L (Pi.single i 1)) hev.fderiv_eq.symm)

omit [Finite ι] in
/-- **Deeper inside** the conjugated gauge images converge on bands of every neck. -/
theorem IsUnitarySequence.exists_jet_le_inner_band (h : IsUnitarySequence hU Φ A r D δ N n v g W θ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hΦ : ∀ a, IsNeckCoordinates he u (U a) τ (Φ a) (L a) (A a)) (hUV : ∀ a, U a ⊆ V)
    (hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q)
    (hG : ∀ k, ContMDiff I 𝓘(ℝ, ℂ) ∞ (G k)) (hG1 : ∀ k x, ‖G k x‖ = 1)
    {b : ℝ} (hb : 1 / (N 4 : ℝ) < b)
    (hread : ∀ a k (t : ℝ) (y : Fin 3 → ℝ), y ∈ slab (neckLength t) →
        |neckTime (cappedProfile t) (y 2)| < b →
        flatReading he u (conjugatedGauge
            (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile t)) u q (G k) (v k))
            (neckChart (Φ a) t y) =
          addReference r (readingUnitaryField he u r (neckChart (Φ a) t) (v k)) y)
    (a : ι) {M₁ M₂ : ℝ} (hM₁ : (N 9 : ℝ) ≤ M₁) (hM₂ : M₁ < M₂)
    {s : ℝ} (hs : s = 1 ∨ s = -1) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∀ i ≥ K, ∀ j ≥ K, ∫ x in neckChart (Φ a) M₂ '' (A a '' neckBox
        (s * (neckLength M₂ - (stripDepth (N 4) + stripDepth M₁) / 2) -
          (stripDepth M₁ - stripDepth (N 4)) / 2)
        (s * (neckLength M₂ - (stripDepth (N 4) + stripDepth M₁) / 2) +
          (stripDepth M₁ - stripDepth (N 4)) / 2)),
      ‖((conjugatedGauge (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile M₂)) u q
            (G i) (v i) x -
          conjugatedGauge (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile M₂)) u q
            (G j) (v j) x,
        fun l => frameDeriv (stretchFrame V τ (cappedProfile M₂) e) l (fun z =>
          conjugatedGauge (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile M₂)) u q
            (G i) (v i) z -
          conjugatedGauge (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile M₂)) u q
            (G j) (v j) z) x) : C₇ × (Fin 3 → C₇))‖ ^ 2
      ∂frameVolume (stretchFrame V τ (cappedProfile M₂) e) ≤ ε := by
  set ℓ := neckLength M₂
  have hN4 : ∀ i, (4 : ℝ) ≤ N i := fun i => by exact_mod_cast h.four_le i
  have hdep : ∀ {i j : ℕ}, i ≤ j → stripDepth (N i) ≤ stripDepth (N j) := fun {i _} hij =>
    stripDepth_le_stripDepth (by linarith [hN4 i]) (Nat.cast_le.2 (h.strictMono.monotone hij))
  have hM4 : 4 ≤ M₂ := by linarith [hN4 9]
  have hM₁4 : 4 ≤ M₁ := by linarith [hN4 9]
  have hℓ : stripDepth M₂ ≤ ℓ := stripDepth_le_neckLength hM4
  have h41 : stripDepth (N 4) ≤ stripDepth M₁ :=
    (hdep (show 4 ≤ 9 by norm_num)).trans (stripDepth_le_stripDepth (by linarith [hN4 9]) hM₁)
  have h12 : stripDepth M₁ ≤ stripDepth M₂ := stripDepth_le_stripDepth (by linarith) hM₂.le
  have h12' : stripDepth M₁ < stripDepth M₂ := by
    refine lt_of_le_of_ne h12 fun h => ?_
    have h1 := arcLength_one_div (n := M₂) hM₁4 hM₂.le
    rw [h, ← arcLength_one_div (n := M₂) hM4 le_rfl] at h1
    exact (one_div_lt_one_div_of_lt (by linarith) hM₂).ne
      ((strictMono_arcLength (isNeckProfile_cappedProfile M₂)).injective h1).symm
  set p := s * (ℓ - (stripDepth (N 4) + stripDepth M₁) / 2)
  set R := (stripDepth M₁ - stripDepth (N 4)) / 2
  have h04 := hdep (show 0 ≤ 4 by norm_num)
  have hR0 : 0 ≤ R := by simp only [R]; linarith
  have hrange : ∀ t ∈ Icc (p - R) (p + R),
      stripDepth (N 4) ≤ ℓ - |t| ∧ ℓ - |t| ≤ stripDepth M₁ := fun t ht => by
    obtain ⟨h1, h2⟩ := abs_mem_of_mem_side hs (by simp only [R]; linarith) ht
    simp only [R] at h1 h2
    constructor <;> linarith
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (h.tendsto.eventually_ge_atTop M₂)
  have hsh : StrictMono fun k : ℕ => k + K₀ := fun i j hij => Nat.add_lt_add_right hij _
  obtain ⟨O, W', hO, hKO, hOD, hW', hW'eq, -, hc0, hc1⟩ := exists_shifted_field
    (n := fun k => n (k + K₀)) (v := fun k => v (k + K₀)) (W := fun k => W a (k + K₀))
    (fun y => (hΦ a).apply_two y) (fun k => h.contDiff_field a _) (fun k => h.field_eq a _)
    (fun k => h.pairing_le a _)
    (fun t ht p' d R' hR' hd => ⟨(h.window a t ht p' d R' hR' hd).1.comp hsh,
      (h.window a t ht p' d R' hR' hd).2.comp hsh⟩)
    h.nonneg hM4 (fun k => hK₀ _ (Nat.le_add_left _ _)) hR0 fun t ht =>
      ⟨by linarith [(hrange t ht).1, h.depth_le], lt_of_le_of_lt (hrange t ht).2 h12'⟩
  set K := A a '' neckBox (p - R) (p + R)
  have hK : IsCompact K := isCompact_Icc.image (A a).continuous
  set O' := O ∩ {y | |neckTime (cappedProfile M₂) (y 2)| < b}
  have hO' : IsOpen O' := hO.inter (isOpen_lt ((contDiff_neckTime
    (isNeckProfile_cappedProfile M₂)).1.continuous.comp (continuous_apply (2 : Fin 3))).abs
      continuous_const)
  have hKO' : K ⊆ O' := fun z hz => ⟨hKO hz, by
    obtain ⟨w, hw, rfl⟩ := hz
    show |neckTime _ (A a w 2)| < b
    rw [(hΦ a).apply_two]
    refine ((abs_neckTime_le_iff (hN4 4) ?_).2 ?_).trans_lt hb
    · linarith [Nat.cast_le (α := ℝ).2 (h.strictMono.monotone (show 4 ≤ 9 by norm_num))]
    · linarith [(hrange _ (mem_neckBox.1 hw).2.2).1]⟩
  have hJ : SquareMeanCauchy (volume.restrict K) fun k y =>
      ((addReference r (W' k) y, fun i => fderiv ℝ (addReference r (W' k)) y (Pi.single i 1)) :
        C₇ × (Fin 3 → C₇)) := by
    have heq : ∀ k, addReference r (W' k) = fun y => ((((2 * √r : ℝ) : ℍ[ℝ]), 0) : C₇) + W' k y :=
      fun k => funext fun y => by simp [addReference, Prod.ext_iff]
    refine ((hc0.add (SquareMeanCauchy.const
      (f₀ := fun _ => ((((2 * √r : ℝ) : ℍ[ℝ]), 0) : C₇))
      (memLp_restrict_of_continuousOn hK continuousOn_const).1)).prodMk
        (SquareMeanCauchy.pi fun i : Fin 3 =>
          hc1.clm (ContinuousLinearMap.apply ℝ C₇ (Pi.single i 1)))).congr fun k =>
            ae_of_all _ fun y => ?_
    simp [heq k, add_comm]
  obtain ⟨K', hK'⟩ := hU.exists_jet_le_of_reading hu (hΦ a) (hUV a) (t := M₂)
    (a := p - R) (b := p + R)
    (by rcases hs with rfl | rfl <;> simp only [p, R] <;> linarith [h.nonneg, h.depth_le])
    (by rcases hs with rfl | rfl <;> simp only [p, R] <;> linarith [h.nonneg, h.depth_le])
    (F := fun k => conjugatedGauge (hU.isLocalFrameOn_stretchFrame
      (isNeckProfile_cappedProfile M₂)) u q (G (k + K₀)) (v (k + K₀)))
    (fun k => contMDiff_conjugatedGauge _ hu hq (hG _) (hG1 _) (h.contMDiff_config _)) (by
    refine hJ.congr fun k => ae_restrict_of_forall_mem hK.measurableSet fun z hz => ?_
    have hev : (fun y => flatReading he u (conjugatedGauge (hU.isLocalFrameOn_stretchFrame
        (isNeckProfile_cappedProfile M₂)) u q (G (k + K₀)) (v (k + K₀))) (neckChart (Φ a) M₂ y))
        =ᶠ[𝓝 z] addReference r (W' k) :=
      eventually_of_mem (hO'.mem_nhds (hKO' hz)) fun y hy => by
        refine (hread a _ M₂ y (mem_slab.2 ((hOD y hy.1).1.trans_le (by linarith [h.nonneg])))
          hy.2).trans ?_
        simp only [addReference, (hW'eq k y hy.1).eq_of_nhds]
    exact Prod.ext hev.eq_of_nhds.symm (funext fun i =>
      congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] C₇ => L (Pi.single i 1)) hev.fderiv_eq.symm)) hε
  refine ⟨K' + K₀, fun i hi j hj => ?_⟩
  have hi' := hK' (i - K₀) (by omega) (j - K₀) (by omega)
  simpa only [Nat.sub_add_cancel (by omega : K₀ ≤ i), Nat.sub_add_cancel (by omega : K₀ ≤ j)]
    using hi'

end SeibergWitten.Cylinder

end
