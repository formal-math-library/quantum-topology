/-
Monopoles of long necks capped by the gauge images of the constant solution.
-/
import Canon.Lemmas.SeibergWitten.Compactness.CappedLimit
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.BandBound
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.GaugeReading
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli

/-!
# The capped monopoles in the unitary gauge of the necks

Levels `N` cut the necks.  Monopoles of necks of parameters at least `N 9`, close to the constant
solution in the unitary gauge between the levels `0` and `9`, are capped between the levels `7`
and `8` by the gauge images of the constant solution by their phases.  In the frame of level `9`
gauge transformations make these subconverge off the level `5`, and read on a seam the angular
forms `Y` of the gauge transformations against the phases are bounded in square mean and converge
with their differentials where the fields in the unitary gauge do.

## Main definitions

* `SeibergWitten.Cylinder.readingUnitaryField`: the field in the unitary gauge of a reading.

## Main results

* `SeibergWitten.Cylinder.exists_subseq_unitary_cap`: the subsequence.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Filter Quaternion Manifold MeasureTheory Module
open Manifold.FrameHodge Manifold.SobolevEmbedding

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The field in the unitary gauge of a configuration read along coordinates. -/
def readingUnitaryField (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (r : ℝ) (c : (Fin 3 → ℝ) → M) (v : M → C₇) : (Fin 3 → ℝ) → C₇ :=
  unitaryField r (fun z => (flatReading he u v (c z)).1) fun z => (flatReading he u v (c z)).2

/-- A unit number keeps the square of a configuration of flat space. -/
private theorem pairing_spinorSMul {z : ℂ} (hz : ‖z‖ = 1) (p : C₇) :
    pairing (spinorSMul (Pi.single 0 1) z p.1, p.2) (spinorSMul (Pi.single 0 1) z p.1, p.2) =
      pairing p p := by
  have h : z.re ^ 2 + z.im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  obtain ⟨r0, r1, r2, r3⟩ := phaseRotate_components z.re (-z.im) p.1
  simp only [spinorSMul_single, pairing, r0, r1, r2, r3]
  linear_combination (p.1.re ^ 2 + p.1.imI ^ 2 + p.1.imJ ^ 2 + p.1.imK ^ 2) * h

/-- Gauge images are affine in the configuration. -/
private theorem gaugedFlat_combination (r : ℝ) (z : (Fin 3 → ℝ) → ℂ) (c : ℝ)
    (W : (Fin 3 → ℝ) → C₇) (y : Fin 3 → ℝ) :
    c • gaugedFlat z (addReference r W) y + (1 - c) • gaugedFlat z (addReference r 0) y =
      gaugedFlat z (addReference r (c • W)) y := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [gaugedFlat, addReference, spinorSMul, Prod.fst_add, Prod.smul_fst, Pi.zero_apply,
      Pi.smul_apply, Prod.fst_zero, add_zero, ← smul_mul_assoc, ← add_mul]
    congr 1
    module
  · simp [gaugedFlat, addReference]
    ring

/-- Fields with small energies of differences on a compact set converge there in square mean with
their differentials. -/
private theorem squareMeanCauchy_of_energy {K O : Set (Fin 3 → ℝ)} (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) {F : ℕ → (Fin 3 → ℝ) → C₇} (hF : ∀ k, ContDiffOn ℝ ∞ (F k) O)
    (h : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ k ≥ N, ∫ y in K, energyDensity (F n - F k) y ≤ ε) :
    SquareMeanCauchy (volume.restrict K) F ∧
      SquareMeanCauchy (volume.restrict K) fun k => fderiv ℝ (F k) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_sq_le_energyDensity
  have hd : ∀ k, ContinuousOn (fderiv ℝ (F k)) K := fun k =>
    ((hF k).continuousOn_fderiv_of_isOpen hO (by simp)).mono hKO
  have hie : ∀ n k, IntegrableOn (energyDensity (F n - F k)) K := fun n k =>
    ((continuous_pairing_self.comp_continuousOn
      (((hF n).sub (hF k)).continuousOn.mono hKO)).add
      (continuousOn_finsetSum _ fun _ _ => continuous_pairing_self.comp_continuousOn
        (((((hF n).sub (hF k)).continuousOn_fderiv_of_isOpen hO (by simp)).mono hKO).clm_apply
          continuousOn_const))).integrableOn_compact hK
  have key : ∀ (G : ℕ → ℕ → (Fin 3 → ℝ) → ℝ), (∀ n k, IntegrableOn (G n k) K) →
      (∀ n k, ∀ y ∈ K, G n k y ≤ C * energyDensity (F n - F k) y) →
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ k ≥ N, ∫ y in K, G n k y ≤ ε := fun G hG hle ε hε => by
    obtain ⟨N, hN⟩ := h (ε / (C + 1)) (by positivity)
    refine ⟨N, fun n hn k hk => (setIntegral_mono_on (hG n k) ((hie n k).const_mul C)
      hK.measurableSet (hle n k)).trans ?_⟩
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hN n hn k hk) hC0).trans ?_
    rw [mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨⟨fun k => (memLp_restrict_of_continuousOn hK ((hF k).continuousOn.mono hKO)).1,
    key (fun n k y => ‖F n y - F k y‖ ^ 2) (fun n k => ((((hF n).continuousOn.mono hKO).sub
      ((hF k).continuousOn.mono hKO)).norm.pow 2).integrableOn_compact hK)
      fun n k y _ => (hC (F n - F k) y).1⟩,
    ⟨fun k => (memLp_restrict_of_continuousOn hK (hd k)).1,
    key (fun n k y => ‖fderiv ℝ (F n) y - fderiv ℝ (F k) y‖ ^ 2)
      (fun n k => (((hd n).sub (hd k)).norm.pow 2).integrableOn_compact hK) fun n k y hy => ?_⟩⟩
  have h' := (hC (F n - F k) y).2
  rwa [fderiv_sub (((hF n).differentiableOn (by simp)).differentiableAt (hO.mem_nhds (hKO hy)))
    (((hF k).differentiableOn (by simp)).differentiableAt (hO.mem_nhds (hKO hy)))] at h'

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} {V : Set M} {τ : M → ℝ}
  {ι : Type*} {U : ι → Set M} {Φ : ι → (Fin 3 → ℝ) → M} {L : ι → AddSubgroup (Fin 3 → ℝ)}
  {A : ι → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}

/-- Levels decrease in the strip and increase in depth. -/
private theorem levels {N : ℕ → ℕ} (hN4 : ∀ i, 4 ≤ N i) (hNs : StrictMono N) :
    (∀ i, (4 : ℝ) ≤ N i) ∧ (∀ {i j : ℕ}, i < j → (1 / (N j : ℝ)) < 1 / N i) ∧
      (∀ i, 1 / (N i : ℝ) ≤ 1 / 4) ∧ ∀ {i j : ℕ}, i ≤ j →
        (N i : ℝ) ≤ N j ∧ stripDepth (N i) ≤ stripDepth (N j) := by
  have h4 : ∀ i, (4 : ℝ) ≤ N i := fun i => by exact_mod_cast hN4 i
  refine ⟨h4, fun {i _} h => one_div_lt_one_div_of_lt (by linarith [h4 i])
    (by exact_mod_cast hNs h), fun i => one_div_le_one_div_of_le four_pos (h4 i),
    fun {i j} h => ?_⟩
  have hij : (N i : ℝ) ≤ N j := by exact_mod_cast hNs.monotone h
  exact ⟨hij, stripDepth_le_stripDepth (by linarith [h4 i]) hij⟩

/-- Configurations whose cut off jets converge have small jets of differences where the cut-off
is one. -/
private theorem setIntegral_jet_sub_le_of_cauchySeq {e : Fin 3 → (x : M) → TangentSpace I x}
    {he : IsLocalFrameOn I E ∞ e univ} {ξ : M → ℝ} (hξ : IsBoundedCutoff e ξ) {O : Set M}
    (hO : IsOpen O) (hξ1 : ∀ z ∈ O, ξ z = 1) {w : ℕ → M → C₇}
    (hw : ∀ k, ContMDiff I 𝓘(ℝ, C₇) ∞ (w k))
    (h : CauchySeq fun k => jetSmul (V := C₇) he hξ (smoothJet he (hw k))) :
    ∀ ε > 0, ∃ K, ∀ i ≥ K, ∀ j ≥ K, ∫ x in O, ‖((w i x - w j x,
        fun l => frameDeriv e l (fun z => w i z - w j z) x) : C₇ × (Fin 3 → C₇))‖ ^ 2
      ∂frameVolume e ≤ ε := by
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 h (√ε) (Real.sqrt_pos.2 hε)
  refine ⟨K, fun i hi j hj => ?_⟩
  set J := fun k => jetSmul (V := C₇) he hξ (smoothJet he (hw k))
  have hsq : ‖J i - J j‖ ^ 2 ≤ ε := by
    rw [← Real.le_sqrt (norm_nonneg _) hε.le]
    exact (dist_eq_norm (J i) (J j)).symm.trans_le (hK i hi j hj).le
  rw [configuration_norm_sq] at hsq
  refine le_trans (le_of_eq_of_le ?_ (setIntegral_le_integral (s := O)
    (Lp.memLp (J i - J j).1).norm.integrable_sq (ae_of_all _ fun x => sq_nonneg _))) hsq
  refine setIntegral_congr_ae hO.measurableSet ?_
  filter_upwards [coeFn_jetSmul he hξ (smoothJet he (hw i)),
    coeFn_jetSmul he hξ (smoothJet he (hw j)), coeFn_smoothJet he (hw i),
    coeFn_smoothJet he (hw j), Lp.coeFn_sub (J i).1 (J j).1] with x a1 a2 a3 a4 a5 hx
  rw [Submodule.coe_sub, a5, Pi.sub_apply]
  simp only [J]
  rw [a1, a2, a3, a4]
  simp only [hξ1 x hx, frameDeriv_eq_zero_of_eqOn hO hξ1 hx, one_smul, zero_smul, add_zero]
  congr 2
  refine Prod.ext rfl (funext fun l => ?_)
  show frameDeriv e l (fun z => w i z - w j z) x = _
  refine eq_sub_of_add_eq ?_
  rw [← frameDeriv_fun_add e l ((hw i).sub (hw j) |>.mdifferentiableAt (by simp))
    ((hw j).mdifferentiableAt (by simp))]
  simp only [sub_add_cancel]

/-- The angular forms of gauge transformations of capped configurations are bounded in square
mean on a seam and converge with their differentials where the fields in the unitary gauge do. -/
private theorem angularForm_of_capped
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hU : IsCollar he u V τ) {U : Set M} {Φ : (Fin 3 → ℝ) → M} {L : AddSubgroup (Fin 3 → ℝ)}
    {A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (hΦ : IsNeckCoordinates he u U τ Φ L A) (hUV : U ⊆ V)
    {N : ℕ → ℕ} (hN4 : ∀ i, 4 ≤ N i) (hNs : StrictMono N)
    (hgap : ∀ i, stripDepth (N i) + 5 ≤ stripDepth (N (i + 1))) {r δ : ℝ} {v : ℕ → M → C₇}
    (hUF : ∀ k (y : Fin 3 → ℝ), 1 / (N 9 : ℝ) < |neckTime (cappedProfile (N 9)) (y 2)| →
      |y 2| < neckLength (N 9) - stripDepth (N 0) →
        pairing (readingUnitaryField he u r (neckChart Φ (N 9)) (v k) y)
          (readingUnitaryField he u r (neckChart Φ (N 9)) (v k) y) ≤ δ ∧
        DifferentiableAt ℝ (readingUnitaryField he u r (neckChart Φ (N 9)) (v k)) y)
    (hUFc : ∀ (p R : ℝ), 0 ≤ R → (∀ t ∈ Icc (p - R) (p + R),
        stripDepth (N 1) ≤ neckLength (N 9) - |t| ∧ neckLength (N 9) - |t| ≤ stripDepth (N 7)) →
      SquareMeanCauchy (volume.restrict (A '' neckBox (p - R) (p + R)))
          (fun k => readingUnitaryField he u r (neckChart Φ (N 9)) (v k)) ∧
        SquareMeanCauchy (volume.restrict (A '' neckBox (p - R) (p + R)))
          fun k => fderiv ℝ (readingUnitaryField he u r (neckChart Φ (N 9)) (v k)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {χ : M → ℝ} (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ x, χ x ≠ 0 → x ∈ (V ∩ τ ⁻¹' Icc (-(1 / (N 8 : ℝ))) (1 / N 8))ᶜ)
    (hχ1 : ∀ x, (x ∈ V → 1 / (N 7 : ℝ) ≤ |τ x|) → χ x = 1) {w : ℕ → M → C₇}
    (hw : ∀ k, ContMDiff I 𝓘(ℝ, C₇) ∞ (w k)) {B : ℝ}
    (hwB : ∀ k, ‖smoothJet (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (N 9)))
      (hw k)‖ ≤ B)
    (hdiff : ∀ ε > 0, ∃ K, ∀ i ≥ K, ∀ j ≥ K,
      ∫ x in (V ∩ τ ⁻¹' Icc (-(1 / (N 5 : ℝ))) (1 / N 5))ᶜ,
        ‖((w i x - w j x, fun l => frameDeriv (stretchFrame V τ (cappedProfile (N 9)) e) l
          (fun z => w i z - w j z) x) : C₇ × (Fin 3 → C₇))‖ ^ 2
        ∂frameVolume (stretchFrame V τ (cappedProfile (N 9)) e) ≤ ε)
    {Y : ℕ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hYC : ∀ k, ContinuousOn (Y k) (slab (neckLength (N 9) - stripDepth (N 1))))
    (hYeq : ∀ k, ∀ z ∈ slab (neckLength (N 9) - stripDepth (N 1)), ∀ i, Y k z i =
      ((flatReading he u (w k) (neckChart Φ (N 9) z)).2 i - (χ (neckChart Φ (N 9) z) •
        readingUnitaryField he u r (neckChart Φ (N 9)) (v (φ k)) z).2 i) / 2) :
    (∃ B', ∀ k, ∫ y in A '' neckBox (-(neckLength (N 9) - stripDepth (N 2)))
        (neckLength (N 9) - stripDepth (N 2)), ‖Y k y‖ ^ 2 ≤ B') ∧
      ∀ p R : ℝ, 0 ≤ R → (∀ t ∈ Icc (p - R) (p + R), stripDepth (N 2) ≤ neckLength (N 9) - |t| ∧
          neckLength (N 9) - |t| ≤ stripDepth (N 5) - 1) →
        SquareMeanCauchy (volume.restrict (A '' neckBox (p - R) (p + R))) Y ∧
          SquareMeanCauchy (volume.restrict (A '' neckBox (p - R) (p + R)))
            fun k => fderiv ℝ (Y k) := by
  set m : ℝ := (N 9 : ℝ) with hm_def
  obtain ⟨hN4', hlt, hq, hle⟩ := levels hN4 hNs
  have hdep : ∀ {i j : ℕ}, i ≤ j → stripDepth (N i) ≤ stripDepth (N j) := fun h => (hle h).2
  set e₀ := stretchFrame V τ (cappedProfile m) e
  set he₀ := hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile m)
  have hρ := isNeckProfile_cappedProfile m
  set ℓ := neckLength m
  have hlev : ∀ {i : ℕ}, i ≤ 9 → ∀ t : ℝ,
      (|neckTime (cappedProfile m) t| < 1 / N i ↔ |t| < ℓ - stripDepth (N i)) ∧
      (|neckTime (cappedProfile m) t| ≤ 1 / N i ↔ |t| ≤ ℓ - stripDepth (N i)) := fun hi t =>
    ⟨abs_neckTime_lt_iff (hN4' _) (hle hi).1, abs_neckTime_le_iff (hN4' _) (hle hi).1⟩
  have hchart : ∀ {y : Fin 3 → ℝ}, y ∈ slab ℓ → neckChart Φ m y ∈ V ∧
      τ (neckChart Φ m y) = neckTime (cappedProfile m) (y 2) := fun hy =>
    ⟨hUV (hΦ.neckChart_mem hy).1, (hΦ.neckChart_mem hy).2⟩
  set c := neckChart Φ m
  set T := ℓ - stripDepth (N 2)
  set L₁ := ℓ - stripDepth (N 1)
  have hT := hΦ.isTorusCollar_neckChart m
  have hsub1 : slab L₁ ⊆ slab ℓ := fun z hz => by
    rw [mem_slab] at hz ⊢
    exact (abs_neckTime_lt m).1 (((hlev (show 1 ≤ 9 by norm_num) _).1.2 hz).trans_le (hq 1))
  set UF : ℕ → (Fin 3 → ℝ) → C₇ := fun k => readingUnitaryField he u r c (v k)
  set X : ℕ → (Fin 3 → ℝ) → C₇ := fun k z => χ (c z) • UF (φ k) z
  set Rw : ℕ → (Fin 3 → ℝ) → C₇ := fun k z => flatReading he u (w k) (c z)
  have hRwC : ∀ k, ContDiffOn ℝ ∞ (Rw k) (slab ℓ) := fun k =>
    contMDiffOn_iff_contDiffOn.1 ((hU.toIsRotatedFlatRegion.contMDiffOn_flatReading hu.1 hu.2
      (hw k).contMDiffOn).comp hT.contMDiffOn fun z hz => (hchart hz).1)
  refine ⟨?_, fun p R' hR' hrange => ?_⟩
  · obtain ⟨C, hC0, hC⟩ := hU.exists_setIntegral_band_le hu.1 hu.2
    obtain ⟨C', hC'0, hC'⟩ := exists_norm_sq_le_energyDensity
    set K := A '' neckBox (-T) T
    have hK : IsCompact K := isCompact_Icc.image (A).continuous
    have hT1 : T < L₁ := by
      have := hgap 1
      linarith
    have hKs : K ⊆ slab L₁ := by
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_slab, hΦ.apply_two]
      exact (abs_le.2 (mem_neckBox.1 hz).2.2).trans_lt hT1
    have hTℓ : T < ℓ := by
      have h := hdep (show 0 ≤ 2 by norm_num)
      have h0 : 0 ≤ stripDepth (N 0) := by
        have := stripDepth_le_stripDepth (m := 4) four_pos (hN4' 0)
        simpa [stripDepth] using this
      have := hgap 1
      have := hgap 0
      linarith
    refine ⟨C' * (C * B ^ 2) + |δ| * (volume K).toReal, fun k => ?_⟩
    have hRw1 := (hRwC k).mono hsub1
    have hie : IntegrableOn (energyDensity (Rw k)) K :=
      ((continuous_pairing_self.comp_continuousOn (hRw1.continuousOn.mono hKs)).add
        (continuousOn_finsetSum _ fun _ _ => continuous_pairing_self.comp_continuousOn
          (((hRw1.continuousOn_fderiv_of_isOpen (isOpen_slab _) (by simp)).mono hKs).clm_apply
            continuousOn_const))).integrableOn_compact hK
    have hpt : ∀ z ∈ K, ‖Y k z‖ ^ 2 ≤ C' * energyDensity (Rw k) z + |δ| := fun z hz => by
      have hXδ : ‖X k z‖ ^ 2 ≤ |δ| := by
        by_cases h0 : χ (c z) = 0
        · simp [X, h0]
        · have hzs := hsub1 (hKs hz)
          have h8 := notMem_strip_iff.1 (hχ0 _ h0) (hchart hzs).1
          rw [(hchart hzs).2] at h8
          have h := (hUF (φ k) z ((hlt (show 8 < 9 by norm_num)).trans h8)
            ((mem_slab.1 (hKs hz)).trans_le (by linarith [hdep (show 0 ≤ 1 by norm_num)]))).1
          simp only [X, norm_smul, mul_pow, Real.norm_eq_abs]
          refine (mul_le_of_le_one_left (sq_nonneg _) ?_).trans
            (((norm_sq_le_pairing _).trans h).trans (le_abs_self δ))
          rw [sq_le_one_iff_abs_le_one, abs_abs, abs_le]
          constructor <;> linarith [(hχI (c z)).1, (hχI (c z)).2]
      have hn : ‖Y k z‖ ≤ (‖Rw k z‖ + ‖X k z‖) / 2 :=
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
          rw [hYeq k z (hKs hz) i, Real.norm_eq_abs, abs_div, abs_two]
          refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ ?_)) two_pos.le
          · exact ((norm_le_pi_norm (Rw k z).2 i).trans (norm_snd_le _))
          · exact ((norm_le_pi_norm (X k z).2 i).trans (norm_snd_le _))
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hn 2, sq_nonneg (‖Rw k z‖ - ‖X k z‖),
        (hC' (Rw k) z).1, energyDensity_nonneg (Rw k) z]
    refine (setIntegral_mono_on ((((hYC k).mono hKs).norm.pow 2).integrableOn_compact hK)
      ((hie.const_mul C').add (integrableOn_const hK.measure_lt_top.ne)) hK.measurableSet hpt).trans
      ?_
    rw [integral_add' (hie.const_mul C') (integrableOn_const hK.measure_lt_top.ne),
      integral_const_mul, setIntegral_const, smul_eq_mul, measureReal_def, mul_comm _ |δ|]
    refine add_le_add_left (mul_le_mul_of_nonneg_left ((hC _ _ _ _ hΦ hUV m (-T) T
      (by linarith) hTℓ (w k) (hw k)).2.trans (mul_le_mul_of_nonneg_left ?_ hC0)) hC'0) _
    have hj : (fun x => ‖((w k x, fun i => frameDeriv e₀ i (w k) x) :
        C₇ × (Fin 3 → C₇))‖ ^ 2) =ᵐ[frameVolume e₀]
          fun x => ‖(smoothJet he₀ (hw k)).1 x‖ ^ 2 := by
      filter_upwards [coeFn_smoothJet he₀ (hw k)] with x hx
      rw [hx]
    have hint := (Lp.memLp (smoothJet he₀ (hw k)).1).norm.integrable_sq
    calc _ ≤ ∫ x, ‖((w k x, fun i => frameDeriv e₀ i (w k) x) : C₇ × (Fin 3 → C₇))‖ ^ 2
          ∂frameVolume e₀ := setIntegral_le_integral (hint.congr hj.symm)
            (ae_of_all _ fun x => sq_nonneg _)
      _ = ‖smoothJet he₀ (hw k)‖ ^ 2 := by rw [configuration_norm_sq, integral_congr_ae hj]
      _ ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hwB k) 2
  -- the convergence on windows
  set K := A '' neckBox (p - R') (p + R')
  have hK : IsCompact K := isCompact_Icc.image (A).continuous
  set O : Set (Fin 3 → ℝ) := slab L₁ ∩ {z | ℓ - stripDepth (N 5) < |z 2|}
  have hO : IsOpen O :=
    (isOpen_slab _).inter (isOpen_lt continuous_const (continuous_apply 2).abs)
  have hKO : K ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    have hzr := hrange _ (mem_neckBox.1 hz).2.2
    have := hgap 1
    refine ⟨?_, ?_⟩
    · rw [mem_slab, hΦ.apply_two]
      linarith [hzr.1]
    · show _ < |A z 2|
      rw [hΦ.apply_two]
      linarith [hzr.2]
  have h5 : ∀ z ∈ O, 1 / (N 5 : ℝ) < |τ (c z)| := fun z hz => by
    rw [(hchart (hsub1 hz.1)).2]
    exact lt_of_not_ge fun h => (not_le.2 hz.2) ((hlev (show 5 ≤ 9 by norm_num) _).2.1 h)
  have hYO : ∀ k, ∀ z ∈ O, Y k z = (1 / 2 : ℝ) • ((Rw k z).2 - (UF (φ k) z).2) :=
    fun k z hz => funext fun i => by
      have h1 : χ (c z) = 1 := hχ1 _ fun _ =>
        ((hlt (show 5 < 7 by norm_num)).trans (h5 z hz)).le
      rw [hYeq k z hz.1 i]
      simp [h1]
      ring
  have hUFd : ∀ k, ∀ z ∈ O, DifferentiableAt ℝ (UF k) z := fun k z hz =>
    (hUF k z (by
      rw [← (hchart (hsub1 hz.1)).2]
      exact (hlt (show 5 < 9 by norm_num)).trans (h5 z hz))
      ((mem_slab.1 hz.1).trans_le (by linarith [hdep (show 0 ≤ 1 by norm_num)]))).2
  obtain ⟨hF0, hF1⟩ := hUFc p R' hR' fun t ht =>
    ⟨(hdep (show 1 ≤ 2 by norm_num)).trans (hrange t ht).1,
      (hrange t ht).2.trans (by linarith [hdep (show 5 ≤ 7 by norm_num)])⟩
  obtain ⟨C, hC0, hC⟩ := hU.exists_setIntegral_band_le hu.1 hu.2
  have hpr : ∀ t ∈ Icc (p - R') (p + R'), |t| < ℓ := fun t ht => by
    have h := (hrange t ht).1
    have := hgap 1
    have := hgap 0
    have h0 : 0 ≤ stripDepth (N 0) := by
      have := stripDepth_le_stripDepth (m := 4) four_pos (hN4' 0)
      simpa [stripDepth] using this
    linarith
  have hlo := abs_lt.1 (hpr (p - R') ⟨le_rfl, by linarith⟩)
  have hhi := abs_lt.1 (hpr (p + R') ⟨by linarith, le_rfl⟩)
  obtain ⟨hR0, hR1⟩ := squareMeanCauchy_of_energy hK (hO) hKO (F := Rw)
    (fun k => (hRwC k).mono fun z hz => hsub1 hz.1) fun ε hε => by
      obtain ⟨K', hK'⟩ := hdiff (ε / (C + 1)) (by positivity)
      refine ⟨K', fun i hi j hj => ?_⟩
      have hsub : (fun z => flatReading he u (fun x => w i x - w j x) (c z)) = Rw i - Rw j :=
        funext fun z => flatReading_sub _ _ _
      rw [← hsub]
      refine ((hC _ _ _ _ hΦ hUV m _ _ hlo.1 hhi.2 (fun x => w i x - w j x)
        ((hw i).sub (hw j))).2.trans (mul_le_mul_of_nonneg_left ((setIntegral_mono_set ?_
          (ae_of_all _ fun x => sq_nonneg _) (LE.le.eventuallyLE fun x hx => ?_)).trans
          (hK' i hi j hj)) hC0)).trans ?_
      · have hd : ContMDiff I 𝓘(ℝ, C₇) ∞ fun x => w i x - w j x := (hw i).sub (hw j)
        exact ((Lp.memLp (smoothJet he₀ hd).1).norm.integrable_sq.congr (by
          filter_upwards [coeFn_smoothJet he₀ hd] with x hx
          rw [hx])).integrableOn
      · obtain ⟨hxa, h4, hxt⟩ := hx
        refine notMem_strip_iff.2 fun hxV => lt_of_not_ge fun h => ?_
        have hr := (hrange _ hxt).2
        have h' : |arcLength (cappedProfile m) (τ x)| ≤ ℓ - stripDepth (N 5) :=
          (hlev (show 5 ≤ 9 by norm_num) _).2.1 (by rwa [neckTime_arcLength hρ])
        linarith
      · rw [mul_div, div_le_iff₀ (by linarith)]
        nlinarith
  set Lh : C₇ →L[ℝ] (Fin 3 → ℝ) := (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)
  refine ⟨((hR0.clm Lh).add ((hF0.comp hφ).clm (-Lh))).congr fun k =>
      ae_restrict_of_forall_mem hK.measurableSet fun z hz => ?_,
    ((hR1.clm (ContinuousLinearMap.compL ℝ (Fin 3 → ℝ) C₇ (Fin 3 → ℝ) Lh)).add
      ((hF1.comp hφ).clm (ContinuousLinearMap.compL ℝ (Fin 3 → ℝ) C₇ (Fin 3 → ℝ) (-Lh)))).congr
        fun k => ae_restrict_of_forall_mem hK.measurableSet fun z hz => ?_⟩
  · rw [hYO k z (hKO hz)]
    simp [Lh, UF, c, sub_eq_add_neg]
  · have hev : Y k =ᶠ[𝓝 z] fun y => Lh (Rw k y) + (-Lh) (UF (φ k) y) :=
      eventually_of_mem (hO.mem_nhds (hKO hz)) fun y hy => by
        rw [hYO k y hy]
        simp [Lh, sub_eq_add_neg]
    have hd1 := ((((hRwC k).differentiableOn (by simp)).differentiableAt
      ((isOpen_slab ℓ).mem_nhds (hsub1 (hKO hz).1))).hasFDerivAt)
    have hd2 := (hUFd (φ k) z (hKO hz)).hasFDerivAt
    rw [hev.fderiv_eq]
    exact ((Lh.hasFDerivAt.comp z hd1).add ((-Lh).hasFDerivAt.comp z hd2)).fderiv.symm


/-- **The capped monopoles subconverge.** -/
theorem exists_subseq_unitary_cap (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hU : IsCollar he u V τ) (hΦ : ∀ a, IsNeckCoordinates he u (U a) τ (Φ a) (L a) (A a))
    (hUV : ∀ a, U a ⊆ V) (hcov : ∀ x ∈ V, |τ x| < 1 / 4 → ∃ a, x ∈ U a) {r : ℝ} (hr : 0 ≤ r)
    {η : ℝ → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hηeq : ∀ m n x, neckScale V τ (cappedProfile m) x = neckScale V τ (cappedProfile n) x →
      η m x = η n x)
    {N : ℕ → ℕ} (hN4 : ∀ i, 4 ≤ N i) (hNs : StrictMono N)
    (hgap : ∀ i, stripDepth (N i) + 5 ≤ stripDepth (N (i + 1)))
    (hη : ∀ x ∈ V, |τ x| < 1 / 4 → ∀ k, η (N 9) x
      ![flatField (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (N 9))) u (k + 1) x,
        flatField (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (N 9))) u
          (k + 2) x] =
        r * (Pi.single 0 1 : Fin 3 → ℝ) k)
    (hηL : ∀ k : Fin 3, MemLp (fun x => η (N 9) x
      ![stretchFrame V τ (cappedProfile (N 9)) e (k + 1) x,
        stretchFrame V τ (cappedProfile (N 9)) e (k + 2) x]) 2
      (frameVolume (stretchFrame V τ (cappedProfile (N 9)) e)))
    {n : ℕ → ℝ} (hn : ∀ k, (N 9 : ℝ) ≤ n k) {v : ℕ → M → C₇}
    (hv : ∀ k, ContMDiff I 𝓘(ℝ, C₇) ∞ (v k))
    (hsol : ∀ k x, seibergWittenAt (hU.isLocalFrameOn_stretchFrame
      (isNeckProfile_cappedProfile (n k))) u (η (n k)) x
        (v k x, fun i => frameDeriv (stretchFrame V τ (cappedProfile (n k)) e) i (v k) x) = 0)
    (hα : ∀ k, ∀ x ∈ V, |τ x| < 1 / N 0 → alphaSq (flatReading he u (v k) x).1 ≠ 0)
    {δ : ℝ} (hUF : ∀ a k (y : Fin 3 → ℝ), 1 / (N 9 : ℝ) < |neckTime (cappedProfile (N 9)) (y 2)| →
      |y 2| < neckLength (N 9) - stripDepth (N 0) →
        pairing (readingUnitaryField he u r (neckChart (Φ a) (N 9)) (v k) y)
          (readingUnitaryField he u r (neckChart (Φ a) (N 9)) (v k) y) ≤ δ ∧
        DifferentiableAt ℝ (readingUnitaryField he u r (neckChart (Φ a) (N 9)) (v k)) y)
    (hUFc : ∀ a (p R : ℝ), 0 ≤ R → (∀ t ∈ Icc (p - R) (p + R),
        stripDepth (N 1) ≤ neckLength (N 9) - |t| ∧ neckLength (N 9) - |t| ≤ stripDepth (N 7)) →
      SquareMeanCauchy (volume.restrict (A a '' neckBox (p - R) (p + R)))
          (fun k => readingUnitaryField he u r (neckChart (Φ a) (N 9)) (v k)) ∧
        SquareMeanCauchy (volume.restrict (A a '' neckBox (p - R) (p + R)))
          fun k => fderiv ℝ (readingUnitaryField he u r (neckChart (Φ a) (N 9)) (v k))) :
    ∃ (φ : ℕ → ℕ) (g : ℕ → M → ℂ), StrictMono φ ∧ (∀ k, ContMDiff I 𝓘(ℝ, ℂ) ∞ (g k)) ∧
      (∀ k x, ‖g k x‖ = 1) ∧
      (∀ ε > 0, ∃ K, ∀ i ≥ K, ∀ j ≥ K,
        ∫ x in (V ∩ τ ⁻¹' Icc (-(1 / (N 5 : ℝ))) (1 / N 5))ᶜ,
          ‖((gaugeField (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (N 9))) u
              (g i) (v (φ i)) x -
            gaugeField (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (N 9))) u
              (g j) (v (φ j)) x,
            fun l => frameDeriv (stretchFrame V τ (cappedProfile (N 9)) e) l (fun z =>
              gaugeField (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (N 9))) u
                (g i) (v (φ i)) z -
              gaugeField (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (N 9))) u
                (g j) (v (φ j)) z) x) : C₇ × (Fin 3 → C₇))‖ ^ 2
          ∂frameVolume (stretchFrame V τ (cappedProfile (N 9)) e) ≤ ε) ∧
      ∀ a, ∃ Y : ℕ → (Fin 3 → ℝ) → Fin 3 → ℝ,
        (∀ k (y : Fin 3 → ℝ), |y 2| < neckLength (N 9) - stripDepth (N 1) → ∀ i,
          (conj (g k (neckChart (Φ a) (N 9) y) *
              conj (unitaryPhase (flatReading he u (v (φ k)) (neckChart (Φ a) (N 9) y)).1)) *
            fderiv ℝ (fun z => g k (neckChart (Φ a) (N 9) z) *
              conj (unitaryPhase (flatReading he u (v (φ k)) (neckChart (Φ a) (N 9) z)).1)) y
              (Pi.single i 1)).im = Y k y i) ∧
        (∃ B, ∀ k, ∫ y in A a '' neckBox (-(neckLength (N 9) - stripDepth (N 2)))
          (neckLength (N 9) - stripDepth (N 2)), ‖Y k y‖ ^ 2 ≤ B) ∧
        ∀ p R : ℝ, 0 ≤ R → (∀ t ∈ Icc (p - R) (p + R), stripDepth (N 2) ≤ neckLength (N 9) - |t| ∧
            neckLength (N 9) - |t| ≤ stripDepth (N 5) - 1) →
          SquareMeanCauchy (volume.restrict (A a '' neckBox (p - R) (p + R))) Y ∧
            SquareMeanCauchy (volume.restrict (A a '' neckBox (p - R) (p + R)))
              fun k => fderiv ℝ (Y k) := by
  classical
  set m : ℝ := (N 9 : ℝ) with hm_def
  obtain ⟨hN4', hlt, hq, hle⟩ := levels hN4 hNs
  have hN : ∀ {i j : ℕ}, i ≤ j → (N i : ℝ) ≤ N j := fun h => (hle h).1
  have hdep : ∀ {i j : ℕ}, i ≤ j → stripDepth (N i) ≤ stripDepth (N j) := fun h => (hle h).2
  have hpos : ∀ i, (0 : ℝ) < 1 / N i := fun i => one_div_pos.2 (by linarith [hN4' i])
  have hρ := isNeckProfile_cappedProfile m
  set he₀ := hU.isLocalFrameOn_stretchFrame hρ
  set e₀ := stretchFrame V τ (cappedProfile m) e
  have hdir₀ : direction he₀ u = direction he u := hU.direction_stretchFrame hρ
  have hread : ∀ p : M → C₇, flatReading he₀ u p = flatReading he u p := fun p => funext fun x => by
    simp only [flatReading, hdir₀]
  set ℓ := neckLength m
  have hlev : ∀ {i : ℕ}, i ≤ 9 → ∀ t : ℝ,
      (|neckTime (cappedProfile m) t| < 1 / N i ↔ |t| < ℓ - stripDepth (N i)) ∧
      (|neckTime (cappedProfile m) t| ≤ 1 / N i ↔ |t| ≤ ℓ - stripDepth (N i)) := fun hi t =>
    ⟨abs_neckTime_lt_iff (hN4' _) (hN hi), abs_neckTime_le_iff (hN4' _) (hN hi)⟩
  have hreg : ∀ b : ℝ, IsOpen {x ∈ V | |τ x| < b} := fun b =>
    hU.contMDiffOn.continuousOn.abs.isOpen_inter_preimage hU.isOpen isOpen_Iio
  have hchart : ∀ (a : ι) {y : Fin 3 → ℝ}, y ∈ slab ℓ → neckChart (Φ a) m y ∈ V ∧
      τ (neckChart (Φ a) m y) = neckTime (cappedProfile m) (y 2) := fun a y hy =>
    ⟨hUV a ((hΦ a).neckChart_mem hy).1, ((hΦ a).neckChart_mem hy).2⟩
  have hsl : ∀ i : ℕ, i ≤ 9 → ∀ y : Fin 3 → ℝ, |y 2| < ℓ - stripDepth (N i) → y ∈ slab ℓ :=
    fun i hi y hy => by
      rw [mem_slab]
      exact (abs_neckTime_lt m).1 (((hlev hi _).1.2 hy).trans_le (hq i))
  -- cut-offs
  obtain ⟨ζP, hζP, -, hζP1, hζP0⟩ := hU.exists_stripCutoff (hpos 1)
    (show (1 / (N 1 : ℝ)) < (1 / N 1 + 1 / N 0) / 2 by linarith [hlt (show 0 < 1 by norm_num)])
    (by linarith [hq 0, hq 1])
  obtain ⟨ζχ, hζχ, hζχI, hζχ1, hζχ0⟩ :=
    hU.exists_stripCutoff (hpos 8) (hlt (show 7 < 8 by norm_num)) (hq 7)
  obtain ⟨ζξ, hζξ, hζξI, hζξ1, hζξ0⟩ :=
    hU.exists_stripCutoff (hpos 6) (hlt (show 5 < 6 by norm_num)) (hq 5)
  -- the phases
  set P : ℕ → M → ℂ := fun k x => unitaryPhase (flatReading he u (v k) x).1
  set Q₁ : ℕ → M → ℂ := fun k x => ((ζP x : ℝ) : ℂ) * P k x
  have hP : ∀ k, ∀ x ∈ V, |τ x| < 1 / N 0 → ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (P k) x := fun k x hx h0 =>
    (contDiffAt_unitaryPhase (hα k x hx h0)).contMDiffAt.comp x
      ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contDiff.contMDiff.contMDiffAt.comp x
        ((hU.toIsRotatedFlatRegion.contMDiffOn_flatReading hu.1 hu.2
          (hv k).contMDiffOn).contMDiffAt (hU.isOpen.mem_nhds hx)))
  have hQ₁ : ∀ k, ContMDiff I 𝓘(ℝ, ℂ) ∞ (Q₁ k) := fun k x => by
    by_cases hx : x ∈ V ∧ |τ x| < 1 / N 0
    · exact ((hζP x).smul (hP k x hx.1 hx.2)).congr_of_eventuallyEq
        (.of_forall fun z => Complex.real_smul.symm)
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have hs : (1 / (N 1 : ℝ) + 1 / N 0) / 2 < 1 / N 0 := by
        linarith [hlt (show 0 < 1 by norm_num)]
      filter_upwards [(hU.isClosed_inter_preimage (r := (1 / (N 1 : ℝ) + 1 / N 0) / 2)
        (by linarith [hq 0, hq 1])).isOpen_compl.mem_nhds (notMem_strip_iff.2 fun hxV =>
          hs.trans_le (not_lt.1 fun h => hx ⟨hxV, h⟩))] with z hz
      simp [Q₁, hζP0 z fun hzV => (notMem_strip_iff.1 hz hzV).le]
  have hQP : ∀ k, ∀ x ∈ V, |τ x| ≤ 1 / N 1 → Q₁ k x = P k x := fun k x hx h1 => by
    simp [Q₁, hζP1 x hx h1]
  have hP1 : ∀ k, ∀ x ∈ V, |τ x| < 1 / N 0 → ‖P k x‖ = 1 := fun k x hx h0 =>
    norm_unitaryPhase (hα k x hx h0)
  set C₀ : M → C₇ := fun _ => (((2 * √r : ℝ) : ℍ[ℝ]), 0)
  set R : ℕ → M → C₇ := fun k => gaugeField he₀ u (fun x => conj (Q₁ k x)) C₀
  set χ : M → ℝ := fun x => 1 - ζχ x
  set R₁ : Set M := {x ∈ V | |τ x| < 1 / N 1}
  have hR₁ : IsOpen R₁ := hreg _
  have hcQ : ∀ k, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => conj (Q₁ k x) := fun k =>
    Complex.conjCLE.toContinuousLinearMap.contMDiff.comp (hQ₁ k)
  have hcQ1 : ∀ k, ∀ x ∈ R₁, ‖conj (Q₁ k x)‖ = 1 := fun k x hx => by
    rw [Complex.norm_conj, hQP k x hx.1 hx.2.le, hP1 k x hx.1 (hx.2.trans (hlt one_pos))]
  have hR : ∀ k, ContMDiffOn I 𝓘(ℝ, C₇) ∞ (R k) R₁ := fun k =>
    contMDiffOn_gaugeField he₀ hu (hcQ k) (hcQ1 k) contMDiff_const
  -- the readings on the necks
  have hslab₁ : ∀ a, MapsTo (neckChart (Φ a) m) (slab (ℓ - stripDepth (N 1))) (R₁ ∩ U a) :=
    fun a y hy => by
      have hys := hsl 1 (by norm_num) y (mem_slab.1 hy)
      refine ⟨⟨(hchart a hys).1, ?_⟩, ((hΦ a).neckChart_mem hys).1⟩
      rw [(hchart a hys).2]
      exact (hlev (show 1 ≤ 9 by norm_num) _).1.2 (mem_slab.1 hy)
  have hPc : ∀ a k (y : Fin 3 → ℝ), y ∈ slab (ℓ - stripDepth (N 1)) →
      (fun z => conj (Q₁ k (neckChart (Φ a) m z))) =ᶠ[𝓝 y]
        fun z => (P k (neckChart (Φ a) m z))⁻¹ := fun a k y hy => by
    filter_upwards [(isOpen_slab _).mem_nhds hy] with z hz
    obtain ⟨⟨hzV, hz1⟩, -⟩ := hslab₁ a hz
    rw [hQP k _ hzV hz1.le, Complex.inv_eq_conj (hP1 k _ hzV (hz1.trans (hlt one_pos)))]
  have hRread : ∀ a k (y : Fin 3 → ℝ), y ∈ slab (ℓ - stripDepth (N 1)) →
      flatReading he u (R k) (neckChart (Φ a) m y) =
        gaugedFlat (fun z => conj (Q₁ k (neckChart (Φ a) m z))) (addReference r 0) y :=
    fun a k y hy => by
      refine ((hΦ a).flatReading_gaugeField hU (hUV a) (hsl 1 (by norm_num) y (mem_slab.1 hy))
        ((hcQ k).mdifferentiableAt (by simp)) C₀).trans (gaugedFlat_congr EventuallyEq.rfl ?_)
      simp only [C₀, flatReading_const]
      simp [addReference]
  have hvread : ∀ a k (y : Fin 3 → ℝ), y ∈ slab (ℓ - stripDepth (N 1)) →
      flatReading he u (v k) (neckChart (Φ a) m y) =
        gaugedFlat (fun z => conj (Q₁ k (neckChart (Φ a) m z)))
          (addReference r (readingUnitaryField he u r (neckChart (Φ a) m) (v k))) y := by
    intro a k y hy
    rw [gaugedFlat_congr (hPc a k y hy) rfl]
    have hys := hsl 1 (by norm_num) y (mem_slab.1 hy)
    have hc : ContDiffOn ℝ ∞ (fun z => (flatReading he u (v k) (neckChart (Φ a) m z)).1)
        (slab ℓ) := (contMDiffOn_iff_contDiffOn.1 ((hU.toIsRotatedFlatRegion.contMDiffOn_flatReading
          hu.1 hu.2 (hv k).contMDiffOn).comp ((hΦ a).isTorusCollar_neckChart m).contMDiffOn
          fun z hz => (hchart a hz).1)).fst
    refine eq_gaugedFlat_unitaryField r (f := fun z => flatReading he u (v k) (neckChart (Φ a) m z))
      ?_ ?_
    · filter_upwards [(isOpen_slab ℓ).mem_nhds hys] with z hz
      exact (hc.differentiableOn (by simp)).differentiableAt ((isOpen_slab ℓ).mem_nhds hz)
    · filter_upwards [(isOpen_slab _).mem_nhds hy] with z hz
      obtain ⟨⟨hzV, hz1⟩, -⟩ := hslab₁ a hz
      exact hα k _ hzV (hz1.trans (hlt one_pos))
  have hcapread : ∀ a k (y : Fin 3 → ℝ), y ∈ slab (ℓ - stripDepth (N 1)) → ∀ c : ℝ,
      flatReading he u (fun x => c • v k x + (1 - c) • R k x) (neckChart (Φ a) m y) =
        gaugedFlat (fun z => conj (Q₁ k (neckChart (Φ a) m z)))
          (addReference r (c • readingUnitaryField he u r (neckChart (Φ a) m) (v k))) y := by
    intro a k y hy c
    rw [flatReading_combination, hvread a k y hy, hRread a k y hy, gaugedFlat_combination]
  -- the equations of the capped configurations
  have hsol₀ : ∀ k x, x ∈ (V ∩ τ ⁻¹' Icc (-(1 / m)) (1 / m))ᶜ →
      seibergWittenAt he₀ u (η m) x (v k x, fun i => frameDeriv e₀ i (v k) x) = 0 := by
    intro k x hx
    have hmn : (2 : ℝ) ≤ m := by linarith [hN4' 9]
    rw [← hU.seibergWittenAt_stretchFrame_eq hu hηeq hmn (hn k) hx, show
      (fun i => frameDeriv e₀ i (v k) x) = fun i =>
        frameDeriv (stretchFrame V τ (cappedProfile (n k)) e) i (v k) x from funext fun i =>
          (frameDeriv_cappedProfile_eq (by linarith) (hn k) hx i (v k)).symm]
    exact hsol k x
  set η₀ := frameTwoForm isLocalFrameOn_stdFrame fun (_ : Fin 3 → ℝ) =>
    r • (Pi.single 0 1 : Fin 3 → ℝ)
  have hη₀ : ∀ y k, η₀ y ![stdFrame (k + 1) y, stdFrame (k + 2) y] =
      r * (Pi.single 0 1 : Fin 3 → ℝ) k := fun y k => by
    rw [frameTwoForm_apply_succ]
    rfl
  have hRsol : ∀ k, ∀ x ∈ R₁, χ x ≠ 1 →
      seibergWittenAt he₀ u (η m) x (R k x, fun i => frameDeriv e₀ i (R k) x) = 0 := by
    intro k x hx _
    obtain ⟨a, hxa⟩ := hcov x hx.1 (hx.2.trans_le (hq 1))
    obtain ⟨y, hy, rfl⟩ := (hΦ a).exists_neckChart_eq m hxa (hx.2.trans_le (hq 1))
    have hy1 : y ∈ slab (ℓ - stripDepth (N 1)) := mem_slab.2 ((hlev (show 1 ≤ 9 by norm_num) _).1.1
      (by rw [← (hchart a hy).2]; exact hx.2))
    have hsub : slab (ℓ - stripDepth (N 1)) ⊆ slab ℓ := fun z hz =>
      hsl 1 (by norm_num) z (mem_slab.1 hz)
    have hT := (hΦ a).isTorusCollar_neckChart m
    refine ((hU.isRotatedFlatRegion_stretchFrame hρ).mono hR₁ fun z hz => hz.1)
      |>.seibergWittenAt_eq_zero
      hu.1 hu.2 (isOpen_slab _) (hT.contMDiffOn.mono hsub) (fun z hz => (hslab₁ a hz).1)
      (fun z hz j => (hΦ a).mfderiv_neckChart hU (hUV a) (hsub hz) j) (hR k) hy1 (η₀ := η₀)
      (fun j => by rw [hη₀, hη _ hx.1 (hx.2.trans_le (hq 1)) j]) ?_
    have hev : (fun z => flatReading he₀ u (R k) (neckChart (Φ a) m z)) =ᶠ[𝓝 y]
        gaugedFlat (fun z => conj (Q₁ k (neckChart (Φ a) m z))) (addReference r 0) := by
      filter_upwards [(isOpen_slab _).mem_nhds hy1] with z hz
      rw [hread]
      exact hRread a k z hz
    simp only [hev.eq_of_nhds, hev.fderiv_eq]
    exact seibergWittenAt_gaugedFlat_const hr (hη₀ y) (isOpen_slab _) hy1
      (contMDiffOn_iff_contDiffOn.1 ((hcQ k).comp_contMDiffOn (hT.contMDiffOn.mono hsub)))
      fun z hz => hcQ1 k _ (hslab₁ a hz).1
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ := contMDiff_const.sub hζχ
  have hχ1 : ∀ x, (x ∈ V → 1 / (N 7 : ℝ) ≤ |τ x|) → χ x = 1 := fun x hx => by
    simp [χ, hζχ0 x hx]
  have hone : ∀ x ∉ R₁, ∀ᶠ y in 𝓝 x, χ y = 1 := fun x hx => by
    filter_upwards [(hU.isClosed_inter_preimage (r := 1 / (N 7 : ℝ))
      (by linarith [hq 7])).isOpen_compl.mem_nhds (notMem_strip_iff.2 fun hxV =>
        (hlt (show 1 < 7 by norm_num)).trans_le (not_lt.1 fun h => hx ⟨hxV, h⟩))] with z hz
    exact hχ1 z fun hzV => (notMem_strip_iff.1 hz hzV).le
  have hχ0 : ∀ x, χ x ≠ 0 → x ∈ (V ∩ τ ⁻¹' Icc (-(1 / (N 8 : ℝ))) (1 / N 8))ᶜ := fun x hx =>
    notMem_strip_iff.2 fun hxV => lt_of_not_ge fun h => hx (by simp [χ, hζχ1 x hxV h])
  have hχ89 : ∀ x, χ x ≠ 0 → x ∈ (V ∩ τ ⁻¹' Icc (-(1 / m)) (1 / m))ᶜ := fun x hx =>
    compl_strip_subset (by linarith [hN4' 8]) (hN (show 8 ≤ 9 by norm_num)) (hχ0 x hx)
  have hb : ∀ k, ∀ x ∈ R₁, (χ x ∈ Ioo (0 : ℝ) 1 ∨ ∃ i, frameDeriv e₀ i χ x ≠ 0) →
      ‖v k x - R k x‖ ≤ √δ := by
    intro k x hx hc
    have h8 : 1 / (N 8 : ℝ) ≤ |τ x| := not_lt.1 fun h => by
      have h0 : ∀ z ∈ {z ∈ V | |τ z| < 1 / (N 8 : ℝ)}, χ z = 0 := fun z hz => by
        simp [χ, hζχ1 z hz.1 hz.2.le]
      rcases hc with hc | ⟨i, hi⟩
      · rw [h0 x ⟨hx.1, h⟩] at hc
        exact lt_irrefl _ hc.1
      · exact hi (frameDeriv_eq_zero_of_eqOn (hreg _) h0 ⟨hx.1, h⟩ i)
    obtain ⟨a, hxa⟩ := hcov x hx.1 (hx.2.trans_le (hq 1))
    obtain ⟨y, hy, rfl⟩ := (hΦ a).exists_neckChart_eq m hxa (hx.2.trans_le (hq 1))
    rw [(hchart a hy).2] at h8
    have hy1 : |y 2| < ℓ - stripDepth (N 1) := (hlev (show 1 ≤ 9 by norm_num) _).1.1
      (by rw [← (hchart a hy).2]; exact hx.2)
    have hp := (hU.pairing_flatReading (fun z => v k z - R k z) (hchart a hy).1)
    rw [flatReading_sub, hvread a k y (mem_slab.2 hy1), hRread a k y (mem_slab.2 hy1)] at hp
    refine Real.le_sqrt_of_sq_le ((norm_sq_le_pairing (v k (neckChart (Φ a) m y) -
      R k (neckChart (Φ a) m y))).trans ?_)
    rw [← hp]
    set W := readingUnitaryField he u r (neckChart (Φ a) m) (v k) y
    set z := (conj (Q₁ k (neckChart (Φ a) m y)))⁻¹
    rw [show gaugedFlat (fun z => conj (Q₁ k (neckChart (Φ a) m z)))
          (addReference r (readingUnitaryField he u r (neckChart (Φ a) m) (v k))) y -
        gaugedFlat (fun z => conj (Q₁ k (neckChart (Φ a) m z))) (addReference r 0) y =
        (spinorSMul (Pi.single 0 1) z W.1, W.2) by
      refine Prod.ext ?_ (funext fun i => ?_)
      · simp only [gaugedFlat, addReference, spinorSMul, Prod.fst_sub, Pi.zero_apply,
          Prod.fst_zero, add_zero, ← sub_mul, z, W]
        congr 1
        abel
      · simp [gaugedFlat, addReference, W],
      pairing_spinorSMul (by rw [norm_inv, hcQ1 k _ hx, inv_one])]
    exact (hUF a k y ((hlt (show 8 < 9 by norm_num)).trans_le h8)
      (hy1.trans_le (by linarith [hdep (show 0 ≤ 1 by norm_num)]))).1
  set ξ : M → ℝ := fun x => 1 - ζξ x
  have hξ : IsBoundedCutoff e₀ ξ := isBoundedCutoff_of_hasCompactSupport (he := he₀)
    (contMDiff_const.sub hζξ) (HasCompactSupport.of_compactSpace _)
  have hξχ : ∀ x, ξ x ≠ 0 → (χ x = 0 ∨ χ x = 1) ∧ ∀ i, frameDeriv e₀ i χ x = 0 := fun x hx => by
    have hx6 : x ∈ (V ∩ τ ⁻¹' Icc (-(1 / (N 6 : ℝ))) (1 / N 6))ᶜ :=
      notMem_strip_iff.2 fun hxV => lt_of_not_ge fun h => hx (by simp [ξ, hζξ1 x hxV h])
    have h1 : ∀ z ∈ (V ∩ τ ⁻¹' Icc (-(1 / (N 6 : ℝ))) (1 / N 6))ᶜ, χ z = 1 := fun z hz =>
      hχ1 z fun hzV => ((hlt (show 6 < 7 by norm_num)).trans (notMem_strip_iff.1 hz hzV)).le
    exact ⟨Or.inr (h1 x hx6), fun i => frameDeriv_eq_zero_of_eqOn
      (hU.isClosed_inter_preimage (by linarith [hq 6])).isOpen_compl h1 hx6 i⟩
  obtain ⟨φ, g, w, hw, c₀, B, hφ, hg, hg1, hwg, hwB, hwlim⟩ := exists_subseq_tendsto_cap
    (e := e₀) (he := he₀) hE hu hηL hR₁ hχ
    (fun x => ⟨sub_nonneg.2 (hζχI x).2, sub_le_self _ (hζχI x).1⟩) hone hv hR
    (fun k x hx => hsol₀ k x (hχ89 x hx)) hRsol hb hξ hξχ
  have hw' : ∀ k x, w k x = gaugeField he₀ u (g k)
      (fun x => χ x • v (φ k) x + (1 - χ x) • R (φ k) x) x := hwg
  have hO5 : IsOpen (V ∩ τ ⁻¹' Icc (-(1 / (N 5 : ℝ))) (1 / N 5))ᶜ :=
    (hU.isClosed_inter_preimage (by linarith [hq 5])).isOpen_compl
  have hξ1 : ∀ z ∈ (V ∩ τ ⁻¹' Icc (-(1 / (N 5 : ℝ))) (1 / N 5))ᶜ, ξ z = 1 := fun z hz => by
    simp [ξ, hζξ0 z fun hzV => (notMem_strip_iff.1 hz hzV).le]
  have hdiff := setIntegral_jet_sub_le_of_cauchySeq (he := he₀) hξ hO5 hξ1 hw hwlim.cauchySeq
  refine ⟨φ, g, hφ, hg, hg1, fun ε hε => ?_, fun a => ?_⟩
  · obtain ⟨K, hK⟩ := hdiff ε hε
    refine ⟨K, fun i hi j hj => le_of_eq_of_le (setIntegral_congr_fun hO5.measurableSet
      fun x hx => ?_) (hK i hi j hj)⟩
    have hev : ∀ k, (fun z => gaugeField he₀ u (g k) (v (φ k)) z) =ᶠ[𝓝 x] w k := fun k => by
      filter_upwards [hO5.mem_nhds hx] with z hz
      have h1 : χ z = 1 := hχ1 z fun hzV =>
        ((hlt (show 5 < 7 by norm_num)).trans (notMem_strip_iff.1 hz hzV)).le
      rw [hw' k z]
      simp only [gaugeField, h1, one_smul, sub_self, zero_smul, add_zero]
    have hd : (fun z => gaugeField he₀ u (g i) (v (φ i)) z -
        gaugeField he₀ u (g j) (v (φ j)) z) =ᶠ[𝓝 x] fun z => w i z - w j z := (hev i).sub (hev j)
    show ‖_‖ ^ 2 = ‖_‖ ^ 2
    congr 2
    exact Prod.ext hd.eq_of_nhds (funext fun l => by
      simp only [frameDeriv, hd.mfderiv_eq]; rfl)
  -- the angular forms
  set c := neckChart (Φ a) m
  set L₁ := ℓ - stripDepth (N 1)
  set Q : ℕ → (Fin 3 → ℝ) → ℂ := fun k z => g k (c z) * conj (P (φ k) (c z))
  set UF : ℕ → (Fin 3 → ℝ) → C₇ := fun k => readingUnitaryField he u r c (v k)
  set X : ℕ → (Fin 3 → ℝ) → C₇ := fun k z => χ (c z) • UF (φ k) z
  set Rw : ℕ → (Fin 3 → ℝ) → C₇ := fun k z => flatReading he u (w k) (c z)
  set Y : ℕ → (Fin 3 → ℝ) → Fin 3 → ℝ := fun k z i =>
    (conj (Q k z) * fderiv ℝ (Q k) z (Pi.single i 1)).im
  have hsub1 : slab L₁ ⊆ slab ℓ := fun z hz => hsl 1 (by norm_num) z (mem_slab.1 hz)
  have hT := (hΦ a).isTorusCollar_neckChart m
  have hQC : ∀ k, ContDiffOn ℝ ∞ (Q k) (slab L₁) := fun k => fun z hz => by
    obtain ⟨⟨hzV, hz1⟩, -⟩ := hslab₁ a hz
    exact (((contMDiffAt_iff_contDiffAt.1 ((hg k).contMDiffAt.comp z
      (hT.contMDiffAt (hsub1 hz)))).mul (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt
        |>.comp z (contMDiffAt_iff_contDiffAt.1 ((hP (φ k) _ hzV
          (hz1.trans (hlt one_pos))).comp z (hT.contMDiffAt (hsub1 hz)))))) :
            ContDiffAt ℝ ∞ (Q k) z).contDiffWithinAt
  have hQ1 : ∀ k, ∀ z ∈ slab L₁, ‖Q k z‖ = 1 := fun k z hz => by
    obtain ⟨⟨hzV, hz1⟩, -⟩ := hslab₁ a hz
    simp [Q, c, hg1, hP1 (φ k) _ hzV (hz1.trans (hlt one_pos))]
  have hYC : ∀ k, ContinuousOn (Y k) (slab L₁) := fun k => continuousOn_pi.2 fun i =>
    Complex.continuous_im.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn (hQC k).continuousOn).mul
        (((hQC k).continuousOn_fderiv_of_isOpen (isOpen_slab _) (by simp)).clm_apply
          continuousOn_const))
  have hYeq : ∀ k, ∀ z ∈ slab L₁, ∀ i, Y k z i = ((Rw k z).2 i - (X k z).2 i) / 2 := by
    intro k z hz i
    have hzs := hsub1 hz
    obtain ⟨⟨hzV, hz1⟩, -⟩ := hslab₁ a hz
    set zP : (Fin 3 → ℝ) → ℂ := fun y => conj (Q₁ (φ k) (c y))
    have hzP : DifferentiableAt ℝ zP z := (contMDiffAt_iff_contDiffAt.1
      ((hcQ (φ k)).contMDiffAt.comp z (hT.contMDiffAt hzs))).differentiableAt (by simp)
    have hgd : DifferentiableAt ℝ (fun y => g k (c y)) z := (contMDiffAt_iff_contDiffAt.1
      ((hg k).contMDiffAt.comp z (hT.contMDiffAt hzs))).differentiableAt (by simp)
    have hzP0 : zP z ≠ 0 := fun h0 => by
      have := hcQ1 (φ k) _ (hslab₁ a hz).1
      simp [zP, c] at h0
      simp [h0] at this
    have hev : (fun y => zP y * g k (c y)) =ᶠ[𝓝 z] Q k := by
      filter_upwards [(isOpen_slab _).mem_nhds hz] with y hy
      obtain ⟨⟨hyV, hy1⟩, -⟩ := hslab₁ a hy
      simp only [zP, Q, c, hQP (φ k) _ hyV hy1.le]
      ring
    have h : Rw k z = gaugedFlat (Q k) (addReference r (χ (c z) • UF (φ k))) z := by
      have h2 := (hΦ a).flatReading_gaugeField hU (hUV a) hzs ((hg k).mdifferentiableAt (by simp))
        (fun x => χ x • v (φ k) x + (1 - χ x) • R (φ k) x)
      rw [show gaugeField he₀ u (g k) (fun x => χ x • v (φ k) x + (1 - χ x) • R (φ k) x) = w k from
        funext fun x => (hw' k x).symm] at h2
      refine h2.trans ?_
      rw [gaugedFlat_congr (z' := fun y => g k (c y)) (f' := gaugedFlat zP
          (addReference r (χ (c z) • UF (φ k)))) EventuallyEq.rfl (by
        rw [← hcapread a (φ k) z hz (χ (c z))]
        rfl),
        gaugedFlat_gaugedFlat _ hzP hgd hzP0 (fun h0 => by simpa [h0] using hg1 k (c z)),
        gaugedFlat_congr hev rfl]
    rw [h]
    simp only [gaugedFlat, addReference, X, Pi.smul_apply, Y, Complex.inv_eq_conj (hQ1 k z hz)]
    ring
  refine ⟨Y, fun k y _ i => rfl, angularForm_of_capped hu hU (hΦ a) (hUV a) hN4 hNs hgap 
    (hUF a) (hUFc a) hφ (fun x => ⟨sub_nonneg.2 (hζχI x).2, sub_le_self _ (hζχI x).1⟩) hχ0 hχ1 hw
    hwB hdiff hYC hYeq⟩

end SeibergWitten.Cylinder

end
