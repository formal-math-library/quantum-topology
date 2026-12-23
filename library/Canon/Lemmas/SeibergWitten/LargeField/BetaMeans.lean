/-
The derivatives of the part of a solution that is opposite to the field, in the mean.
-/
import Canon.Lemmas.FurtherProofs.Manifold.FrameDerivLocal
import Canon.Lemmas.SeibergWitten.LargeField.CoefficientBound
import Canon.Lemmas.SeibergWitten.LargeField.FamilyBounds
import Canon.Lemmas.SeibergWitten.LargeField.PartsAt
import Canon.Lemmas.SeibergWitten.LargeField.VacuumMeans

/-!
# The derivatives of the part that is opposite to the field

Let `β` be the part of the spinor of a solution on which the field acts opposite to the direction.
Off the zeros of the field the integral of `|∇β|²` is at most `C / r` times the norm of the
curvature, for a large perturbation `r v`.

## Main results

* `SeibergWitten.LargeField.exists_integral_mul_gradientNorm_sq_betaPath_le`
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology
open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set

noncomputable section

namespace SeibergWitten.LargeField

theorem norm_betaPart_le {V n : Fin 3 → ℝ} (hV : V ⬝ᵥ V = 1) (hn : n ⬝ᵥ n = 1) (φ : ℍ[ℝ]) :
    ‖betaPart V n φ‖ ≤ ‖φ‖ :=
  abs_le_of_sq_le_sq' (by linarith [norm_sq_eq (φ := φ) hV hn, sq_nonneg ‖alphaPart V n φ‖])
    (norm_nonneg _) |>.2

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

section Point

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {V : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hV : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ V) {z : ℝ → MonopoleFloer.Field Y}
  (hz : MonopoleFloer.IsSmoothFamily z) (t : ℝ) (y : Y)
include hdir hn hV hz

/-- The derivatives of the part `β`. -/
theorem covariantPath_betaPath (i : Option (Fin 3)) :
    covariantPath he u (fun t => (z t).1) i (betaPath he u V z) t y =
      betaPart (V y) (direction he u y)
          (covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y) +
        (1 / 2 : ℝ) • (unitDeriv he i (fun y => imQ (V y)) y * (z t).2 y *
          imQ (direction he u y)) := by
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.2
  have hV' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (V y) := imQCLM.contMDiff.comp hV
  have hVφ : IsSmoothFunctionFamily fun t y => imQ (V y) * (z t).2 y :=
    isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) (isSmoothFunctionFamily_const hV') hφ
  have hVφn : IsSmoothFunctionFamily
      fun t y => imQ (V y) * (z t).2 y * imQ (direction he u y) :=
    isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) hVφ
      (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
  change covariantPath he u (fun t => (z t).1) i (fun t y => (1 / 2 : ℝ) • ((z t).2 y +
    imQ (V y) * (z t).2 y * imQ (direction he u y))) t y = _
  rw [covariantPath_const_smul _ i (hφ.add hVφn), covariantPath_add i hφ hVφn,
    covariantPath_mul_direction hdir hn i hVφ, covariantPath_mul_left i hV' hφ, betaPart]
  simp only [add_mul, smul_add]
  abel

/-- The derivatives of the part `β` are bounded by those of the spinor. -/
theorem norm_covariantPath_betaPath_le (hV1 : V y ⬝ᵥ V y = 1) {U : ℝ}
    (i : Option (Fin 3)) (hU : ‖unitDeriv he i (fun y => imQ (V y)) y‖ ≤ U) :
    ‖covariantPath he u (fun t => (z t).1) i (betaPath he u V z) t y‖ ≤
      gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y + U * ‖(z t).2 y‖ := by
  rw [covariantPath_betaPath hdir hn hV hz]
  refine (norm_add_le _ _).trans (add_le_add ((norm_betaPart_le hV1 (hn y) _).trans
    (norm_covariantPath_le i t y)) ?_)
  rw [norm_smul, norm_mul, norm_mul, norm_imQ (hn y), mul_one]
  have := mul_le_mul_of_nonneg_right hU (norm_nonneg ((z t).2 y))
  norm_num
  linarith [norm_nonneg (unitDeriv he i (fun y => imQ (V y)) y * (z t).2 y),
    norm_mul (unitDeriv he i (fun y => imQ (V y)) y) ((z t).2 y)]

/-- The length of the derivatives of the part `β`. -/
theorem gradientNorm_betaPath_le (hV1 : V y ⬝ᵥ V y = 1) {U : ℝ}
    (hU : ∀ i, ‖unitDeriv he i (fun y => imQ (V y)) y‖ ≤ U) :
    gradientNorm he u (fun t => (z t).1) (betaPath he u V z) t y ≤
      2 * (gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y + U * ‖(z t).2 y‖) := by
  have h1 (i : Option (Fin 3)) := norm_covariantPath_betaPath_le hdir hn hV hz t y hV1 i (hU i)
  have h2 := (norm_nonneg _).trans (h1 none)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [gradientNorm_sq]
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h1 i) 2).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
  ring

end Point

section Family

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} {V b : W → Y → Fin 3 → ℝ} [CompactSpace Y]
  (hE : IsFrameFamily e)
  (hdir : ∀ w, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he w) (u w)))
  (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1) (hM : IsCompact M)
  (hV : IsSmoothFunctionFamily V)
include hE hdir hn hM hV

/-- The derivatives of the part `β` are bounded by the Laplacian of `|β|²`. -/
theorem exists_two_mul_gradientNorm_sq_betaPath_le (hb : IsSmoothFunctionFamily b) :
    ∃ C, 0 ≤ C ∧ ∀ w ∈ M, ∀ r, 0 ≤ r → ∀ v x, IsPath (he w) (u w) v (b w) r (fun _ => x) →
      ∀ y (s : ℝ), 0 ≤ s → V w y ⬝ᵥ V w y = 1 → v y = s • V w y →
        2 * gradientNorm (he w) (u w) (fun _ => x.1)
            (betaPath (he w) (u w) (V w) fun _ => x) 0 y ^ 2 ≤
          pathLaplacian (e w) (fun _ y => ‖betaPath (he w) (u w) (V w) (fun _ => x) 0 y‖ ^ 2) 0 y +
            C * ‖betaPath (he w) (u w) (V w) (fun _ => x) 0 y‖ *
              (‖x.2 y‖ + gradientNorm (he w) (u w) (fun _ => x.1) (fun _ => x.2) 0 y) := by
  have hV' : IsSmoothFunctionFamily fun w y => imQ (V w y) := hV.clm_comp imQCLM
  obtain ⟨K, hK, hR⟩ := (isLowerOrderOn_laplacianRemainder hE hdir hn hM hb).bound 0
  obtain ⟨U, hU, h₁⟩ := exists_norm_le_of_isCompact hM (hE.unitDeriv he hV')
  obtain ⟨U', hU', h₂⟩ := exists_norm_le_of_isCompact hM fun i =>
    hE.unitDeriv he (hE.unitDeriv he hV' i) i
  set ρ := 1 + U + U' with hρ'
  have hρ : 1 ≤ ρ := by linarith
  refine ⟨(8 * K + 8) * (ρ ^ 2 + ρ * (5 + 4 * U)), by positivity,
    fun w hw r hr v x hx y s hs hV1 hv => ?_⟩
  have hx' := (isPath_const_iff.1 hx).1
  have hz : MonopoleFloer.IsSmoothFamily fun _ => x :=
    ⟨isSmoothFunctionFamily_const (P := ℝ) hx'.1, isSmoothFunctionFamily_const (P := ℝ) hx'.2⟩
  have h1 := (abs_pathLaplacian_sub_le_at (hdir w) (hn w) (hx.isPathAt 0 y) hK
    (hR w hw (fun _ => x.1) (fun _ => x.2) hz.1 hz.2 0 y) (hV.contMDiff w) hV1 hv hρ
      (fun i => (h₁ i w hw y).trans (by linarith))
        fun i => (h₂ i w hw y).trans (by nlinarith)).2
  have h2 := gradientNorm_betaPath_le (hdir w) (hn w) (hV.contMDiff w) hz 0 y hV1
    fun i => h₁ i w hw y
  have h3 := gradientNorm_sub_le (he := he w) (u := u w) (a := fun _ => x.1) (f := fun _ => x.2)
    hz.2 (isSmoothFunctionFamily_betaPath (hdir w) (hV.contMDiff w) hz) 0 y
  have h4 : (fun t y => x.2 y - betaPath (he w) (u w) (V w) (fun _ => x) t y) =
      alphaPath (he w) (u w) (V w) fun _ => x := by
    funext t y
    rw [sub_eq_iff_eq_add, alphaPath_add_betaPath]
  rw [h4] at h3
  set A := gradientNorm (he w) (u w) (fun _ => x.1) (alphaPath (he w) (u w) (V w) fun _ => x) 0 y
  set B := gradientNorm (he w) (u w) (fun _ => x.1) (betaPath (he w) (u w) (V w) fun _ => x) 0 y
  set G := gradientNorm (he w) (u w) (fun _ => x.1) (fun _ => x.2) 0 y
  have hG : 0 ≤ G := gradientNorm_nonneg _ _
  set β := ‖betaPath (he w) (u w) (V w) (fun _ => x) 0 y‖
  have h5 : ρ ^ 2 * ‖x.2 y‖ + ρ * (A + B) ≤ (ρ ^ 2 + ρ * (5 + 4 * U)) * (‖x.2 y‖ + G) := by
    have h6 : A + B ≤ (5 + 4 * U) * (‖x.2 y‖ + G) := by
      have : 0 ≤ 4 * U * G := by positivity
      have : 0 ≤ 5 * ‖x.2 y‖ := by positivity
      linarith
    have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ ρ)
    have h8 : 0 ≤ ρ ^ 2 * G := by positivity
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ (8 * K + 8) * β)
  have h7 : 0 ≤ r * (‖x.2 y‖ ^ 2 + s) * β ^ 2 := by positivity
  have h8 := (abs_le.1 h1).1
  have h9 : (fun t y => ‖betaPath (he w) (u w) (V w) (fun _ => x) t y‖ ^ 2) =
      fun _ y => ‖betaPath (he w) (u w) (V w) (fun _ => x) 0 y‖ ^ 2 := rfl
  rw [h9] at h8
  linarith

/-- **The derivatives of the part `β` in the mean**, with a cut-off near the zeros of the field. -/
theorem exists_integral_mul_gradientNorm_sq_betaPath_le [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] {v : W → Y → Fin 3 → ℝ} (hv : IsSmoothFunctionFamily v)
    (hvol : ∃ C, ∀ w ∈ M, ∀ ε > 0,
      (frameVolume (e w)).real {y | √(v w y ⬝ᵥ v w y) ≤ ε} ≤ C * ε ^ 2) {χ : Y → ℝ}
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ) (hχ0 : ∀ y, 0 ≤ χ y) {c : ℝ} (hc : 0 < c)
    (hcχ : ∀ w ∈ M, ∀ y ∈ tsupport χ, c ≤ √(v w y ⬝ᵥ v w y))
    (hVv : ∀ w ∈ M, ∀ y ∈ tsupport χ, V w y = (√(v w y ⬝ᵥ v w y))⁻¹ • v w y) :
    ∃ C, 0 < C ∧ ∀ w ∈ M, ∀ r, C ≤ r → ∀ x, IsPath (he w) (u w) (v w) 0 r (fun _ => x) →
      ∫ y, χ y * gradientNorm (he w) (u w) (fun _ => x.1)
          (betaPath (he w) (u w) (V w) fun _ => x) 0 y ^ 2 ∂frameVolume (e w) ≤
        C / r * (∫ y, r * ‖spinorVector (direction (he w) (u w) y) (x.2 y) - v w y‖
          ∂frameVolume (e w) + 1) := by
  have hχ' : IsSmoothFunctionFamily fun _ : W => χ := isSmoothFunctionFamily_const hχ
  obtain ⟨C₀, hC₀, h₀⟩ := exists_two_mul_gradientNorm_sq_betaPath_le (he := he) hE hdir hn hM hV
    (b := fun _ => 0) contMDiff_const
  obtain ⟨C₁, hC₁, h₁⟩ := exists_mul_norm_sq_betaPart_le (he := he) hE hdir hn hM hv hc hcχ
  obtain ⟨C₂, hC₂, h₂⟩ := exists_integral_gradientNorm_sq_le (he := he) hE hdir hn hM hv hvol
  obtain ⟨B, hB, h₃⟩ := exists_norm_sq_spinor_le_const (he := he) hE hdir hn hM hv
  obtain ⟨U, hU, h₄⟩ := exists_norm_le_of_isCompact hM (hE.unitDeriv he (hV.clm_comp imQCLM))
  obtain ⟨N, hN, h₅⟩ := exists_norm_le_of_isCompact hM fun i =>
    (hE.frameDeriv hχ' i).add ((hE.frameDivergence (he := he) i).smul hχ')
  obtain ⟨N', hN', h₆⟩ := exists_norm_le_of_isCompact hM fun _ : Unit => hχ'
  obtain ⟨Q, hQ, hVol⟩ := hE.exists_frameVolume_le he hM
  set C₃ := C₀ * N' + 12 * N * (1 + U)
  refine ⟨1 + C₁ + C₃ * (C₁ * (1 + Q) + B * Q + C₂), by positivity, fun w hw r hr x hx => ?_⟩
  have hr1 : 1 ≤ r := le_trans (by
    have : 0 ≤ C₁ + C₃ * (C₁ * (1 + Q) + B * Q + C₂) := by positivity
    linarith) hr
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hrC : C₁ ≤ r := le_trans (by
    have : 0 ≤ 1 + C₃ * (C₁ * (1 + Q) + B * Q + C₂) := by positivity
    linarith) hr
  have hx' := (isPath_const_iff.1 hx).1
  have hz : MonopoleFloer.IsSmoothFamily fun _ => x :=
    ⟨isSmoothFunctionFamily_const (P := ℝ) hx'.1, isSmoothFunctionFamily_const (P := ℝ) hx'.2⟩
  have hβs := isSmoothFunctionFamily_betaPath (hdir w) (hV.contMDiff w) hz
  set β : Y → ℝ := fun y => ‖betaPath (he w) (u w) (V w) (fun _ => x) 0 y‖
  set D : Y → ℝ := gradientNorm (he w) (u w) (fun _ => x.1)
    (betaPath (he w) (u w) (V w) fun _ => x) 0
  set g := gradientNorm (he w) (u w) (fun _ => x.1) (fun _ => x.2) 0
  have hp : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => β y ^ 2 :=
    (isSmoothFunctionFamily_norm_sq hβs).contMDiff 0
  have hd (i : Fin 3) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) :
      ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (frameDeriv (e w) i f) :=
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn (he w) i) hf
  set I := ∫ y, r * ‖spinorVector (direction (he w) (u w) y) (x.2 y) - v w y‖ ∂frameVolume (e w)
  set Z : Y → ℝ := fun y =>
    C₁ * (r * ‖spinorVector (direction (he w) (u w) y) (x.2 y) - v w y‖ + 1) + ‖x.2 y‖ ^ 2 + g y ^ 2
  have hZ (y : Y) : 0 ≤ Z y := by positivity
  have hχd (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y =>
      χ y * frameDeriv (e w) i (fun y => β y ^ 2) y := hχ.mul (hd i hp)
  set F : Fin 3 → Y → ℝ := fun i y =>
    frameDeriv (e w) i (fun y => χ y * frameDeriv (e w) i (fun y => β y ^ 2) y) y +
      frameDivergence (he w) i y • (χ y * frameDeriv (e w) i (fun y => β y ^ 2) y) with hF
  have hFc (i : Fin 3) : Continuous (F i) := (hd i (hχd i)).continuous.add
    ((contMDiff_frameDivergence (he w) i).continuous.smul (hχd i).continuous)
  have h7 : ∫ y, ∑ i, F i y ∂frameVolume (e w) = 0 := by
    rw [integral_finsetSum _ fun i _ => integrable_frameVolume (he w) (hFc i)]
    exact Finset.sum_eq_zero fun i _ => integral_frameDeriv_add_frameDivergence_smul (he w) i
      ((hχd i).of_le (by simp)) (.of_compactSpace _)
  have h8 (y : Y) : χ y * D y ^ 2 ≤ C₃ / r * Z y + ∑ i, F i y := by
    have h9 (i : Fin 3) : F i y = χ y * frameDeriv (e w) i (frameDeriv (e w) i fun y => β y ^ 2) y +
        (frameDeriv (e w) i χ y + frameDivergence (he w) i y • χ y) *
          frameDeriv (e w) i (fun y => β y ^ 2) y := by
      simp only [hF, smul_eq_mul]
      rw [frameDeriv_fun_mul (e w) i (hχ.mdifferentiableAt (x := y) (by simp))
        ((hd i hp).mdifferentiableAt (x := y) (by simp))]
      ring
    simp only [h9, Finset.sum_add_distrib, ← Finset.mul_sum]
    by_cases hy : y ∈ tsupport χ
    · have hs : 0 < √(v w y ⬝ᵥ v w y) := hc.trans_le (hcχ w hw y hy)
      have hss : v w y ⬝ᵥ v w y = √(v w y ⬝ᵥ v w y) * √(v w y ⬝ᵥ v w y) :=
        (Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)).symm
      have hV1 : V w y ⬝ᵥ V w y = 1 := by
        rw [hVv w hw y hy, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        nth_rw 3 [hss]
        field_simp
      have h10 := h₀ w hw r hr0.le (v w) x hx y _ hs.le hV1 (by
        rw [hVv w hw y hy, smul_inv_smul₀ hs.ne'])
      rw [pathLaplacian_const] at h10
      have h11 : β y * (‖x.2 y‖ + g y) ≤ Z y / r := by
        have := h₁ w hw r hrC x hx y hy _ (hVv w hw y hy)
        rw [le_div_iff₀ hr0]
        change r ^ 2 * β y ^ 2 ≤ _ at this
        simp only [Z]
        nlinarith [sq_nonneg (r * β y - ‖x.2 y‖), sq_nonneg (r * β y - g y), sq_nonneg ‖x.2 y‖,
          sq_nonneg (g y)]
      have h12 := gradientNorm_betaPath_le (hdir w) (hn w) (hV.contMDiff w) hz 0 y hV1
        fun i => h₄ i w hw y
      have h13 : |∑ i, (frameDeriv (e w) i χ y + frameDivergence (he w) i y • χ y) *
          frameDeriv (e w) i (fun y => β y ^ 2) y| ≤ ∑ _i : Fin 3, N * (2 * (β y * D y)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (h₅ i w hw y) (abs_pathDeriv_norm_sq_le (a := fun _ => x.1) (hdir w) (hn w)
          hβs (some i) 0 y) (abs_nonneg _) hN
      have h14 := mul_le_mul_of_nonneg_left h10 (hχ0 y)
      have h15 : χ y ≤ N' := (Real.le_norm_self _).trans (h₆ () w hw y)
      have hb : 0 ≤ β y := norm_nonneg _
      have hg : 0 ≤ g y := gradientNorm_nonneg _ _
      have h16 : β y * D y ≤ 2 * (1 + U) * (β y * (‖x.2 y‖ + g y)) := by
        have h17 : D y ≤ 2 * (1 + U) * (‖x.2 y‖ + g y) := by
          have : 0 ≤ U * g y := by positivity
          change D y ≤ 2 * (g y + U * ‖x.2 y‖) at h12
          linarith [norm_nonneg (x.2 y)]
        exact (mul_le_mul_of_nonneg_left h17 hb).trans_eq (by ring)
      have h17 : χ y * (C₀ * β y * (‖x.2 y‖ + g y)) ≤ N' * (C₀ * β y * (‖x.2 y‖ + g y)) := by gcongr
      have h18 := mul_le_mul_of_nonneg_left h16 hN
      have h19 := mul_le_mul_of_nonneg_left h11 (by positivity : 0 ≤ C₃)
      have h20 : 0 ≤ χ y * D y ^ 2 := mul_nonneg (hχ0 y) (sq_nonneg _)
      have h21 := neg_le_of_abs_le h13
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h21
      push_cast at h21
      have h22 : C₃ / r * Z y = C₃ * (Z y / r) := by ring
      have h23 : C₃ * (β y * (‖x.2 y‖ + g y)) = C₀ * N' * (β y * (‖x.2 y‖ + g y)) +
        12 * N * (1 + U) * (β y * (‖x.2 y‖ + g y)) := by ring
      change χ y * (2 * D y ^ 2) ≤ χ y * (_ + C₀ * β y * (‖x.2 y‖ + g y)) at h14
      rw [h22]
      linarith
    · have hy0 : χ =ᶠ[𝓝 y] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hy
      have h10 (i : Fin 3) : frameDeriv (e w) i χ y = 0 := by
        rw [frameDeriv_eq_of_eventuallyEq hy0, FrameHodge.frameDeriv_constant]
      simp only [h10, hy0.self_of_nhds, zero_mul, smul_zero, add_zero, Finset.sum_const_zero]
      have := hZ y
      positivity
  have hDc : Continuous fun y => D y ^ 2 := ((isSmoothFunctionFamily_gradientNorm_sq (he := he w)
    (a := fun _ => x.1) (hdir w) hz.1 hβs).contMDiff 0).continuous
  have hgc : Continuous fun y => g y ^ 2 := ((isSmoothFunctionFamily_gradientNorm_sq (he := he w)
    (a := fun _ => x.1) (f := fun _ => x.2) (hdir w) hz.1 hz.2).contMDiff 0).continuous
  have hqc : Continuous fun y => ‖spinorVector (direction (he w) (u w) y) (x.2 y) - v w y‖ :=
    ((continuous_pi fun k => ((isSmoothFunctionFamily_spinorVector (f := fun _ => x.2) (hdir w) hz.2
      k).contMDiff 0).continuous).sub (hv.contMDiff w).continuous).norm
  have hxc : Continuous fun y => ‖x.2 y‖ ^ 2 := hx'.2.continuous.norm.pow 2
  have hZc : Continuous Z := ((continuous_const.mul ((continuous_const.mul hqc).add
    continuous_const)).add hxc).add hgc
  have hI0 : 0 ≤ I := integral_nonneg fun y => by positivity
  have hfin := isFiniteMeasure_frameVolume (he w)
  have h9 : ∫ y, Z y ∂frameVolume (e w) ≤ (C₁ * (1 + Q) + B * Q + C₂) * (I + 1) := by
    have h10 : ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (e w) ≤ B * Q := by
      refine (integral_mono (integrable_frameVolume (he w) hxc) (integrable_const B)
        (h₃ w hw r hr1 x hx)).trans ?_
      rw [integral_const, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hVol w hw) hB
    have h11 : ∫ y, C₁ * (r * ‖spinorVector (direction (he w) (u w) y) (x.2 y) - v w y‖ + 1)
        ∂frameVolume (e w) ≤ C₁ * (I + Q) := by
      rw [integral_const_mul, integral_add (integrable_frameVolume (he w) (by fun_prop))
        (integrable_const 1), integral_const, smul_eq_mul, mul_one]
      gcongr
      exact hVol w hw
    have h12 : ∫ y, Z y ∂frameVolume (e w) =
        ∫ y, C₁ * (r * ‖spinorVector (direction (he w) (u w) y) (x.2 y) - v w y‖ + 1)
          ∂frameVolume (e w) + ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (e w) +
            ∫ y, g y ^ 2 ∂frameVolume (e w) := by
      rw [← integral_add, ← integral_add]
      · exact integrable_frameVolume (he w) (by fun_prop)
      · exact integrable_frameVolume (he w) hgc
      · exact integrable_frameVolume (he w) (by fun_prop)
      · exact integrable_frameVolume (he w) hxc
    rw [h12]
    have h13 : C₁ * (I + Q) ≤ C₁ * ((1 + Q) * (I + 1)) := by
      gcongr
      nlinarith
    have h14 : B * Q ≤ B * Q * (I + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith [h₂ w hw r hr1 x hx]
  calc ∫ y, χ y * D y ^ 2 ∂frameVolume (e w) ≤
      ∫ y, (C₃ / r * Z y + ∑ i, F i y) ∂frameVolume (e w) :=
        integral_mono (integrable_frameVolume (he w) (hχ.continuous.mul hDc))
          (integrable_frameVolume (he w) ((continuous_const.mul hZc).add
            (continuous_finsetSum _ fun i _ => hFc i))) h8
    _ = C₃ / r * ∫ y, Z y ∂frameVolume (e w) := by
      rw [integral_add, h7, integral_const_mul, add_zero]
      · exact integrable_frameVolume (he w) (continuous_const.mul hZc)
      · exact integrable_frameVolume (he w) (continuous_finsetSum _ fun i _ => hFc i)
    _ ≤ C₃ / r * ((C₁ * (1 + Q) + B * Q + C₂) * (I + 1)) := by gcongr
    _ = C₃ * (C₁ * (1 + Q) + B * Q + C₂) / r * (I + 1) := by ring
    _ ≤ _ := by
      gcongr
      linarith

end Family

end SeibergWitten.LargeField
