/-
The functional and the degree of solutions with a large perturbation that has zeros.
-/
import Canon.Lemmas.MonopoleFloer.Levels.SolutionValue
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.ZerosFlow
import Canon.Lemmas.SeibergWitten.LargeField.ZerosGradient
import Canon.Lemmas.SeibergWitten.LargeField.ZerosGradientMean
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The functional and the degree for fields with zeros

For solutions of the monopole equations with the perturbation `r v - b` for large `r`, where the
field `v` is small near curves only, the functional of Chern and Simons and the degree are nearly
proportional to each other.  The error is small against the energy, with one constant for the times
in a compact set.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_abs_chernSimonsDirac_add_le_of_zeros`
-/

open scoped ContDiff Quaternion RealInnerProductSpace
open Set Manifold MonopoleFloer MeasureTheory SeibergWitten SeibergWitten.FlowAsymptotics
open SeibergWitten.LargeField FarTopology.InstantonClosed

noncomputable section

namespace SeibergWitten.FlowAsymptotics

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} {r c : ℝ}
  {x : MonopoleFloer.Field Y} {y : Y}

/-- The exterior derivative of the form of a solution. -/
private theorem abs_frameCurl_le_add (hx : IsPath he u v b r fun _ => x) (hr : 0 ≤ r) (k : Fin 3)
    (hb : |b y k| ≤ c) (hA : |areaComponent e (direction he u) (k + 1) (k + 2) y| ≤ c) :
    |frameCurl he (fun k y => x.1 y k) k y| ≤
      r * ‖spinorVector (direction he u y) (x.2 y) - v y‖ + 2 * c := by
  have h1 : frameCurl he (fun k y => x.1 y k) k y =
      starCurvature he u x.1 y k + areaComponent e (direction he u) (k + 1) (k + 2) y := by
    simp only [frameCurl, starCurvature, SeibergWitten.curvature, areaComponent]
    ring
  rw [h1, (isPath_const_iff.1 hx).2.1 y k]
  have h2 := mul_le_mul_of_nonneg_left
    (norm_le_pi_norm (spinorVector (direction he u y) (x.2 y) - v y) k) hr
  rw [Real.norm_eq_abs, ← abs_of_nonneg hr, ← abs_mul, abs_of_nonneg hr] at h2
  have h3 := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h2 hb)) hA)
  exact h3.trans_eq (by ring)

/-- The twisted derivative of a large spinor. -/
private theorem norm_twistedDeriv_smul_sq_le (hx : IsSmoothField x) (hr : 0 ≤ r) (k : Fin 3)
    (hS : ‖spinCoeff he k y‖ ≤ c) (hQ : ‖baseConnection he u k y‖ ≤ c) :
    ‖twistedDeriv e (fun y => imQ (direction he u y)) (fun k y => x.1 y k / 2) k (√r • x.2) y‖ ^ 2 ≤
      r * (2 * gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y ^ 2 +
        8 * c ^ 2 * ‖x.2 y‖ ^ 2) := by
  have h3 : twistedDeriv e (fun y => imQ (direction he u y)) (fun k y => x.1 y k / 2) k
      (√r • x.2) y = √r • twistedDeriv e (fun y => imQ (direction he u y))
        (fun k y => x.1 y k / 2) k x.2 y := by
    have h4 : frameDeriv e k (√r • x.2) y = √r • frameDeriv e k x.2 y :=
      frameDeriv_clm_apply e k (√r • ContinuousLinearMap.id ℝ ℍ[ℝ])
        (hx.2.mdifferentiableAt (by simp))
    rw [twistedDeriv, h4, twistedDeriv, smul_sub, Pi.smul_apply, smul_mul_assoc, smul_comm]
  rw [h3, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr]
  refine mul_le_mul_of_nonneg_left ?_ hr
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (norm_twistedDeriv_le (x := x) (u := u) k hS hQ) 2
  nlinarith [sq_nonneg (gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y - 2 * c * ‖x.2 y‖)]

/-- The integrand of the flow for a solution. -/
private theorem integrand_le {r κ S c s N X G w : ℝ} {A T : Fin 3 → ℝ} (hr : 0 < r) (hκ : 0 ≤ κ)
    (hs : 0 ≤ s) (hsS : s ≤ S) (hw : w = s + r ^ (-(2 / 3) : ℝ)) (hr1 : 1 ≤ r)
    (hN : N ≤ √s + κ * r ^ (-(1 / 3) : ℝ)) (hX : |N - √s| ≤ 2 * X)
    (hA : ∀ k, |A k| ≤ r * X + 2 * c)
    (hT : ∀ k, T k ≤ r * (2 * G ^ 2 + 8 * c ^ 2 * N)) :
    |r * √s - r * N| + ∑ k, (|A k| + T k / (r * w ^ (3 / 8 : ℝ))) ≤
      5 * (r * X) + 6 * (G ^ 2 / w ^ (3 / 8 : ℝ)) + (6 * c + 24 * c ^ 2 * ((1 + κ) * (S + 1))) := by
  set δ := r ^ (-(1 / 3) : ℝ)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hr _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)
  have hδ2 : r ^ (-(2 / 3) : ℝ) = δ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num
  rw [hδ2] at hw
  have hw0 : 0 < w := by rw [hw]; positivity
  have hw8 : 0 < w ^ (3 / 8 : ℝ) := Real.rpow_pos_of_pos hw0 _
  have h1 : N ≤ (1 + κ) * √w := by
    have h2 : √s ≤ √w := Real.sqrt_le_sqrt (by rw [hw]; nlinarith)
    have h3 : δ ≤ √w := Real.le_sqrt_of_sq_le (by rw [hw]; linarith)
    nlinarith
  have h2 : N / w ^ (3 / 8 : ℝ) ≤ (1 + κ) * (S + 1) := by
    rw [div_le_iff₀ hw8]
    refine h1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h3 : √w = w ^ (1 / 8 : ℝ) * w ^ (3 / 8 : ℝ) := by
      rw [← Real.rpow_add hw0, Real.sqrt_eq_rpow]
      norm_num
    rw [h3]
    refine mul_le_mul_of_nonneg_right ?_ hw8.le
    have h4 : w ≤ S + 1 := by rw [hw]; nlinarith
    rcases le_total w 1 with h5 | h5
    · exact (Real.rpow_le_one hw0.le h5 (by norm_num)).trans (by linarith)
    · refine (Real.rpow_le_rpow_of_exponent_le h5 (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans ?_
      rwa [Real.rpow_one]
  have h3 : |r * √s - r * N| ≤ 2 * (r * X) := by
    rw [← mul_sub, abs_mul, abs_of_pos hr, abs_sub_comm]
    linarith [mul_le_mul_of_nonneg_left hX hr.le]
  have h4 (k : Fin 3) : |A k| + T k / (r * w ^ (3 / 8 : ℝ)) ≤
      r * X + 2 * c + (2 * (G ^ 2 / w ^ (3 / 8 : ℝ)) + 8 * c ^ 2 * ((1 + κ) * (S + 1))) := by
    refine add_le_add (hA k) ?_
    rw [div_le_iff₀ (by positivity)]
    refine (hT k).trans ?_
    have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 8 * c ^ 2)
    have h6 : 2 * G ^ 2 + 8 * c ^ 2 * N = (2 * (G ^ 2 / w ^ (3 / 8 : ℝ)) +
        8 * c ^ 2 * (N / w ^ (3 / 8 : ℝ))) * w ^ (3 / 8 : ℝ) := by field_simp
    rw [h6, mul_left_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine (add_le_add h3 (Finset.sum_le_sum fun k _ => h4 k)).trans_eq ?_
  simp
  ring

end SeibergWitten.FlowAsymptotics

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]

/-- The length of a family of fields changes slowly near the zeros. -/
private theorem exists_abs_frameDeriv_le {e : ℝ → Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (hE : IsFrameFamily e) {M : Set ℝ} (hM : IsCompact M) {v : ℝ → Y → Fin 3 → ℝ}
    (hv : IsSmoothFunctionFamily v) : ∃ K, 0 ≤ K ∧ ∀ t ∈ M, (∀ y, v t y ⬝ᵥ v t y ≤ K) ∧
      ∀ k y, |frameDeriv (e t) k (fun y => v t y ⬝ᵥ v t y) y| ≤ K * √(v t y ⬝ᵥ v t y) := by
  have hN : IsSmoothFunctionFamily fun t y => imQ (v t y) := hv.clm_comp imQCLM
  obtain ⟨A, hA0, hA⟩ := exists_norm_le_of_isCompact hM (hE.frameDeriv hN)
  obtain ⟨B, hB0, hB⟩ := exists_norm_le_of_isCompact hM (ι := Unit) fun _ => hN
  have hs (t : ℝ) (y : Y) : v t y ⬝ᵥ v t y = ⟪imQ (v t y), imQ (v t y)⟫ := by
    rw [real_inner_self_eq_norm_sq, norm_imQ_eq, Real.sq_sqrt]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  refine ⟨2 * A + B ^ 2, by positivity, fun t ht => ⟨fun y => ?_, fun k y => ?_⟩⟩
  · rw [hs, real_inner_self_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hB () t ht y) 2).trans (by linarith)
  · have h1 := ((hN.contMDiff t).mdifferentiableAt (x := y) (by simp))
    have h2 : frameDeriv (e t) k (fun y => ⟪imQ (v t y), imQ (v t y)⟫) y =
        ⟪frameDeriv (e t) k (fun y => imQ (v t y)) y, imQ (v t y)⟫ +
          ⟪imQ (v t y), frameDeriv (e t) k (fun y => imQ (v t y)) y⟫ :=
      frameDeriv_fun_bilin (e t) k (innerSL ℝ) h1 h1
    simp only [← hs] at h2
    rw [h2, real_inner_comm, ← two_mul, abs_mul, abs_two, ← norm_imQ_eq]
    have h3 := (abs_real_inner_le_norm (imQ (v t y)) (frameDeriv (e t) k (fun y => imQ (v t y)) y))
    have h4 := mul_le_mul_of_nonneg_left (hA k t ht y) (norm_nonneg (imQ (v t y)))
    have h5 : 0 ≤ B ^ 2 * ‖imQ (v t y)‖ := by positivity
    linarith

variable [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]

set_option maxHeartbeats 400000 in
/-- The estimates for the solutions at the times of a compact set. -/
private theorem exists_bounds (P : DataPath Y) {M : Set ℝ} (hM : IsCompact M)
    {v b : ℝ → Y → Fin 3 → ℝ} (hv : IsSmoothFunctionFamily v) (hb : IsSmoothFunctionFamily b)
    (hvol : ∃ C, ∀ t ∈ M, ∀ ε > 0,
      (frameVolume (P.frame t)).real {y | √(v t y ⬝ᵥ v t y) ≤ ε} ≤ C * ε ^ 2) :
    ∃ K > 0, ∀ t ∈ M, ∀ r ≥ 1, ∀ (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (y : Y) → TangentSpace (𝓡 3) y), e = P.frame t → u = (P.datum t).field →
      ∀ x : MonopoleFloer.Field Y, IsPath he u (v t) (b t) r (fun _ => (x.1, (√r)⁻¹ • x.2)) →
        (∀ k y, |frameCurl he (fun k y => x.1 y k) k y| ≤ K * r) ∧
        (∀ y, ‖x.2 y‖ ^ 2 ≤ K * (r * √(v t y ⬝ᵥ v t y) + r ^ (2 / 3 : ℝ))) ∧
        (∀ k y, ‖twistedDeriv e (fun y => imQ (SeibergWitten.direction he u y))
          (fun k y => x.1 y k / 2) k x.2 y‖ ^ 2 ≤
            K * (r ^ 2 * (v t y ⬝ᵥ v t y) + r ^ (4 / 3 : ℝ))) ∧
        1 + ∫ y, (|r * √(v t y ⬝ᵥ v t y) - ‖x.2 y‖ ^ 2| +
          ∑ k, (|frameCurl he (fun k y => x.1 y k) k y| +
            ‖twistedDeriv e (fun y => imQ (SeibergWitten.direction he u y))
              (fun k y => x.1 y k / 2) k x.2 y‖ ^ 2 /
                (r * (v t y ⬝ᵥ v t y + r ^ (-(2 / 3) : ℝ)) ^ (3 / 8 : ℝ)))) ∂frameVolume e ≤
          K * (∫ y, r * ‖spinorVector (SeibergWitten.direction he u y) (((√r)⁻¹ • x.2) y) - v t y‖
            ∂frameVolume e + 1) := by
  have hE : IsFrameFamily P.frame := ⟨_, P.isLocalFrameOn 0, P.contMDiff_frameMatrix 0⟩
  have hn (t : ℝ) := SeibergWitten.contMDiff_direction (P.isLocalFrameOn t) (P.datum t).field
    (P.datum t).contMDiff_field (P.datum t).field_ne_zero
  have hn1 (t : ℝ) (y : Y) := dotProduct_direction_self (P.isLocalFrameOn t) (P.datum t).field
    ((P.datum t).field_ne_zero y)
  have hn' : IsSmoothFunctionFamily fun t =>
      SeibergWitten.direction (P.isLocalFrameOn t) (P.datum t).field := by
    have h0 := hn 0
    simp_rw [funext (direction_datum (P := P) _)] at h0 ⊢
    exact isSmoothFunctionFamily_const h0
  obtain ⟨κ₁, hκ₁, h₁⟩ := exists_norm_sq_spinor_le_sqrt_family hE hn hn1 hM hv hb
  obtain ⟨κ₂, hκ₂, h₂⟩ := exists_gradientNorm_sq_le_add_family hE hn hn1 hM hv hb
  obtain ⟨κ₃, hκ₃, h₃⟩ := exists_integral_gradientNorm_sq_div_le_family hE hn hn1 hM hv hb hvol
  obtain ⟨S, hS0, hS⟩ := exists_norm_le_of_isCompact hM (hE.spinCoeff P.isLocalFrameOn)
  have hN : IsSmoothFunctionFamily fun t y =>
      imQ (SeibergWitten.direction (P.isLocalFrameOn t) (P.datum t).field y) :=
    hn'.clm_comp imQCLM
  obtain ⟨Q, hQ0, hQ⟩ := exists_norm_le_of_isCompact hM
    (f := fun k t => baseConnection (P.isLocalFrameOn t) (P.datum t).field k) fun k =>
      (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hE.frameDeriv hN k)
        hN).const_smul (-(1 / 2))
  obtain ⟨A, hA0, hA⟩ := exists_norm_le_of_isCompact hM
    (f := fun (p : Fin 3 × Fin 3) t => areaComponent (P.frame t)
      (SeibergWitten.direction (P.isLocalFrameOn t) (P.datum t).field) p.1 p.2)
    fun p => contMDiff_dotProduct hn'
      (contMDiff_cross (hE.frameDeriv hn' p.1) (hE.frameDeriv hn' p.2))
  obtain ⟨B, hB0, hB⟩ := exists_norm_le_of_isCompact hM (f := fun k t y => b t y k)
    (contMDiff_pi_space.1 hb)
  obtain ⟨V, hV0, hV⟩ := exists_norm_le_of_isCompact hM (f := fun _ : Unit => v) fun _ => hv
  obtain ⟨D, hD0, hD⟩ := hE.exists_frameVolume_le P.isLocalFrameOn hM
  set c := S + Q + A + B
  have hc : 0 ≤ c := by positivity
  set F := 6 * c + 24 * c ^ 2 * ((1 + κ₁) * (4 * V ^ 2 + 1))
  have hF : 0 ≤ F := by positivity
  set K₁ := 3 * V + κ₁ + 2 * c
  set K₃ := 2 * κ₂ + 8 * c ^ 2 * (2 * V + κ₁)
  set K₄ := 6 + 6 * κ₃ + F * D
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₃ : 0 ≤ K₃ := by positivity
  have hK₄ : 0 ≤ K₄ := by positivity
  refine ⟨1 + κ₁ + K₁ + K₃ + K₄, by positivity, fun t ht r hr e he u h1 h2 x hx => ?_⟩
  subst h1 h2
  have hr0 : 0 < r := by linarith
  set φ : Y → ℍ[ℝ] := (√r)⁻¹ • x.2
  have hφ : x.2 = √r • φ := (smul_inv_smul₀ (Real.sqrt_pos.2 hr0).ne' _).symm
  have hxs : IsSmoothField ((x.1, φ) : MonopoleFloer.Field Y) := (isPath_const_iff.1 hx).1
  obtain ⟨C, hC, -⟩ := exists_slice_le (hn t) hx
  set n := SeibergWitten.direction (P.isLocalFrameOn t) (P.datum t).field
  set X : Y → ℝ := fun y => ‖spinorVector (n y) (φ y) - v t y‖
  set G := gradientNorm (P.isLocalFrameOn t) (P.datum t).field (fun _ => x.1) (fun _ => φ) 0
  have hvV (y : Y) : √(v t y ⬝ᵥ v t y) ≤ 2 * V := by
    rw [← norm_imQ_eq]
    exact norm_imQ_le_of_abs_le fun k => (norm_le_pi_norm (v t y) k).trans (hV () t ht y)
  have hN (y : Y) : ‖φ y‖ ^ 2 ≤ √(v t y ⬝ᵥ v t y) + κ₁ * r ^ (-(1 / 3) : ℝ) :=
    h₁ t ht r hr _ C hx (fun _ => hC) 0 y
  have hδ : r ^ (-(1 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)
  have hN' (y : Y) : ‖φ y‖ ^ 2 ≤ 2 * V + κ₁ :=
    (hN y).trans (add_le_add (hvV y) (mul_le_of_le_one_right hκ₁.le hδ))
  have hs (y : Y) : 0 ≤ v t y ⬝ᵥ v t y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hx2 (y : Y) : ‖x.2 y‖ ^ 2 = r * ‖φ y‖ ^ 2 := by
    rw [hφ, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr0.le]
  have hcurl (k : Fin 3) (y : Y) := abs_frameCurl_le_add hx hr0.le k (c := c) (y := y)
    ((hB k t ht y).trans (by linarith)) ((hA (k + 1, k + 2) t ht y).trans (by linarith))
  have htw (k : Fin 3) (y : Y) := norm_twistedDeriv_smul_sq_le hxs hr0.le k (c := c) (y := y)
    ((hS k t ht y).trans (by linarith)) ((hQ k t ht y).trans (by linarith))
  rw [← hφ] at htw
  have hX (y : Y) : X y ≤ 3 * V + κ₁ := by
    have h5 : ‖spinorVector (n y) (φ y)‖ ≤ ‖φ y‖ ^ 2 :=
      (pi_norm_le_iff_of_nonneg (sq_nonneg _)).2 fun k => abs_spinorVector_le (hn1 t y) (φ y) k
    exact (norm_sub_le _ _).trans (by linarith [hN' y, hV () t ht y])
  have hr3 {p q : ℝ} (h : q = 1 + p) : r ^ q = r * r ^ p := by
    rw [h, Real.rpow_add hr0, Real.rpow_one]
  refine ⟨fun k y => ?_, fun y => ?_, fun k y => ?_, ?_⟩
  · have h5 := mul_le_mul_of_nonneg_left (hX y) hr0.le
    have h6 := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * c) hr
    have h7 : 0 ≤ (1 + κ₁ + K₃ + K₄) * r := by positivity
    exact (hcurl k y).trans (by linarith)
  · have h5 := mul_le_mul_of_nonneg_left (hN y) hr0.le
    rw [hx2, hr3 (p := -(1 / 3)) (by norm_num)]
    have h6 : 0 ≤ (κ₁ + K₁ + K₃ + K₄) * (r * √(v t y ⬝ᵥ v t y)) := by positivity
    have h7 : 0 ≤ (1 + K₁ + K₃ + K₄) * (r * r ^ (-(1 / 3) : ℝ)) := by positivity
    linarith
  · have h5 := mul_le_mul_of_nonneg_left (h₂ t ht r hr _ hx y) (by positivity : 0 ≤ 2 * r)
    have h6 := mul_le_mul_of_nonneg_left (hN' y) (by positivity : 0 ≤ r * (8 * c ^ 2))
    have h7 : r ≤ r ^ (4 / 3 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (1 : ℝ) ≤ 4 / 3)
    have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 8 * c ^ 2 * (2 * V + κ₁))
    have h9 := mul_nonneg (sq_nonneg r) (hs y)
    have h10 : 0 ≤ (1 + κ₁ + K₁ + K₄ + 8 * c ^ 2 * (2 * V + κ₁)) * (r ^ 2 * (v t y ⬝ᵥ v t y)) := by
      positivity
    have h11 : 0 ≤ (1 + κ₁ + K₁ + K₄) * r ^ (4 / 3 : ℝ) := by positivity
    have h12 : r ^ (4 / 3 : ℝ) = r * r ^ (1 / 3 : ℝ) := hr3 (by norm_num)
    refine (htw k y).trans ?_
    rw [h12] at h8 h11 ⊢
    linarith
  · have hvs (y : Y) : v t y ⬝ᵥ v t y ≤ 4 * V ^ 2 := by
      have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hvV y) 2
      rw [Real.sq_sqrt (hs y)] at h5
      linarith
    have hvc : Continuous (v t) := (hv.contMDiff t).continuous
    have hw0 (y : Y) : 0 < v t y ⬝ᵥ v t y + r ^ (-(2 / 3) : ℝ) :=
      add_pos_of_nonneg_of_pos (hs y) (Real.rpow_pos_of_pos hr0 _)
    have i1 : Integrable (fun y => r * X y) (frameVolume (P.frame t)) := by
      refine integrable_frameVolume (P.isLocalFrameOn t) (Continuous.const_mul (Continuous.norm
        (Continuous.sub (continuous_pi fun k => ?_) hvc)) r)
      exact ((isSmoothFunctionFamily_spinorVector (hn t) (isSmoothFunctionFamily_const hxs.2)
        k).contMDiff (0 : ℝ)).continuous
    have i2 : Integrable (fun y => G y ^ 2 / (v t y ⬝ᵥ v t y + r ^ (-(2 / 3) : ℝ)) ^ (3 / 8 : ℝ))
        (frameVolume (P.frame t)) := by
      refine integrable_frameVolume (P.isLocalFrameOn t) (Continuous.div
        ((isSmoothFunctionFamily_gradientNorm_sq (hn t) (isSmoothFunctionFamily_const hxs.1)
          (isSmoothFunctionFamily_const hxs.2)).contMDiff (0 : ℝ)).continuous
        (((hvc.dotProduct hvc).add continuous_const).rpow_const fun y => .inl (hw0 y).ne')
        fun y => (Real.rpow_pos_of_pos (hw0 y) _).ne')
    have := isFiniteMeasure_frameVolume (P.isLocalFrameOn t)
    have h5 := (((i1.const_mul 5).fun_add (i2.const_mul 6)).fun_add (integrable_const F))
    have h6 := integral_add ((i1.const_mul 5).fun_add (i2.const_mul 6)) (integrable_const F)
    rw [integral_add (i1.const_mul 5) (i2.const_mul 6), integral_const_mul 5, integral_const_mul 6,
      integral_const, smul_eq_mul] at h6
    have h7 := h₃ t ht r hr _ hx
    dsimp only at h7
    change ∫ y, G y ^ 2 / _ ∂_ ≤ κ₃ * (∫ y, r * X y ∂_ + 1) at h7
    have h8 := mul_le_mul_of_nonneg_right (hD t ht) hF
    have h9 : 0 ≤ ∫ y, r * X y ∂frameVolume (P.frame t) := integral_nonneg fun y => by positivity
    simp only [hx2]
    refine (add_le_add_right (integral_mono_of_nonneg (.of_forall fun y => ?_) h5
      (.of_forall fun y => integrand_le (κ := κ₁) hr0 hκ₁.le (hs y) (hvs y) rfl hr (hN y)
        (abs_norm_sq_sub_sqrt_le (hn1 t y) (φ y) (v t y)) (fun k => hcurl k y)
        fun k => htw k y)) 1).trans ?_
    · have := hw0 y
      positivity
    · rw [h6]
      change _ ≤ _ * (∫ y, r * X y ∂_ + 1)
      have h10 : 0 ≤ (κ₁ + K₁ + K₃) * (∫ y, r * X y ∂frameVolume (P.frame t) + 1) := by positivity
      have h11 : 0 ≤ F * D * ∫ y, r * X y ∂frameVolume (P.frame t) := by positivity
      linarith

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem le_mul_of_le_mul_add {L C R J B : ℝ} (h : L ≤ C * (R * J) + B) (hR : 1 ≤ R)
    (hJ : 1 ≤ J) : L ≤ (1 + |C| + |B|) * (R * J) := by
  have h1 := one_le_mul_of_one_le_of_one_le hR hJ
  have h2 := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith : 0 ≤ R * J)
  have h3 := le_mul_of_one_le_right (abs_nonneg B) h1
  linarith [le_abs_self B]

/-- The functional and the degree of pairs whose spinors are small near the zeros of a function. -/
private theorem exists_abs_chernSimonsDirac_add_le_of_small {o : Manifold.Orientation (𝓡 3) Y}
    (e : InstantonFloer.Closed.OrientedFrame o) {n : Y → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (K : ℝ) :
    ∃ C ≥ 1, ∀ (P : DataPath Y) τ (e' : InstantonFloer.Closed.OrientedFrame o),
      e'.toFun = P.frame τ → IsComparable e.isFrame (P.isLocalFrameOn τ) K →
      SeibergWitten.direction (P.isLocalFrameOn τ) (P.datum τ).field = n →
      ∀ s : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ s → (∀ y, 0 ≤ s y ∧ s y ≤ K) →
        (∀ k y, |frameDeriv (P.frame τ) k s y| ≤ K * √(s y)) →
        (∀ ε > 0, (frameVolume (P.frame τ)).real {y | √(s y) ≤ ε} ≤ K * ε ^ 2) →
      ∀ r ≥ C, ∀ x, IsSmoothField x →
        (∀ k y, |frameCurl (P.isLocalFrameOn τ) (fun k y => x.1 y k) k y| ≤ K * r) →
        (∀ y, ‖x.2 y‖ ^ 2 ≤ K * (r * √(s y) + r ^ (2 / 3 : ℝ))) →
        (∀ k y, ‖twistedDeriv (P.frame τ) (fun y => imQ (n y)) (fun k y => x.1 y k / 2) k x.2 y‖ ^ 2
          ≤ K * (r ^ 2 * s y + r ^ (4 / 3 : ℝ))) →
        ∀ T ∈ symmOps _, ‖T - (P.datum τ).zeroPart x‖ ≤ K → ∀ m, (P.datum τ).HasFlow T m →
          |chernSimonsDirac (P.isLocalFrameOn τ) (P.datum τ).field (x.1, 0) + 2 * Real.pi ^ 2 * m| ≤
            C * (r ^ (23 / 24 : ℝ) * (1 + ∫ y, (|r * √(s y) - ‖x.2 y‖ ^ 2| +
              ∑ k, (|frameCurl (P.isLocalFrameOn τ) (fun k y => x.1 y k) k y| +
              ‖twistedDeriv (P.frame τ) (fun y => imQ (n y)) (fun k y => x.1 y k / 2) k x.2 y‖ ^ 2 /
                (r * (s y + r ^ (-(2 / 3) : ℝ)) ^ (3 / 8 : ℝ)))) ∂frameVolume (P.frame τ))) := by
  borelize Y
  obtain ⟨C, h1⟩ := exists_abs_boundedFlow_sub_le_of_zeros e hn K
  obtain ⟨s₀, B, h2⟩ := exists_abs_flow_zero_le e hn K
  refine ⟨1 + |C| + |B|, by linarith [abs_nonneg C, abs_nonneg B], fun P τ e' he' => ?_⟩
  have h2 := h2 P τ e' he'
  obtain ⟨E, hE, hpos⟩ := e'
  obtain rfl : E = P.frame τ := he'
  intro hK hd s hs hs1 hs2 hs3 r hr x hx hx1 hx2 hx3 T hT hTZ m hm
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK.matrix_le (Classical.arbitrary Y) 0 0)
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hr1 : 1 ≤ r := by linarith [abs_nonneg C, abs_nonneg B]
  refine le_mul_of_le_mul_add (hm.abs_add_le hT (h1 ⟨_, hE, hpos⟩ hK (P.datum τ).field
    (P.datum τ).contMDiff_field (P.datum τ).field_ne_zero hd h0 s hs hs1 hs2 hs3 r
      (by linarith [le_abs_self C, abs_nonneg B]) (P.datum τ).perturbation (P.datum τ).isTame x hx
        hx1 hx2 hx3 (norm_perturbationOperator (P.datum τ).isTame.smooth rfl hx hK0) _ _
          (SliceDatum.isZeroPart_zeroPart (D := (P.datum τ).unperturbed) h0)
            (SliceDatum.isZeroPart_zeroPart (D := P.datum τ) hx) T hT hTZ)
              (h2 hK hd).1 (h2 hK hd).2) (Real.one_le_rpow hr1 (by norm_num))
    (le_add_of_nonneg_right (integral_nonneg fun y => ?_))
  have := (hs1 y).1
  positivity

/-- **The functional and the degree** of solutions for a field with zeros. -/
theorem exists_abs_chernSimonsDirac_add_le_of_zeros (P : DataPath Y) {M : Set ℝ}
    (hM : IsCompact M) {v b : ℝ → Y → Fin 3 → ℝ} (hv : IsSmoothFunctionFamily v)
    (hb : IsSmoothFunctionFamily b) (hvol : ∃ C, ∀ t ∈ M, ∀ ε > 0,
      (frameVolume (P.frame t)).real {y | √(v t y ⬝ᵥ v t y) ≤ ε} ≤ C * ε ^ 2) :
    ∃ C > 0, ∀ t ∈ M, ∀ r ≥ C, ∀ (P' : DataPath Y) τ, P'.frame τ = P.frame t →
      P'.direction = P.direction → ∀ x, IsSmoothField x →
      IsPath (P'.isLocalFrameOn τ) (P'.datum τ).field (v t) (b t) r
        (fun _ => (x.1, (√r)⁻¹ • x.2)) →
      ∀ T ∈ symmOps _, ‖T - (P'.datum τ).zeroPart x‖ ≤ 1 → ∀ m, (P'.datum τ).HasFlow T m →
        |chernSimonsDirac (P'.isLocalFrameOn τ) (P'.datum τ).field (x.1, 0) +
          2 * Real.pi ^ 2 * m| ≤ C * (r ^ (23 / 24 : ℝ) * (∫ y, r * ‖spinorVector
            (SeibergWitten.direction (P'.isLocalFrameOn τ) (P'.datum τ).field y)
              (((√r)⁻¹ • x.2) y) - v t y‖ ∂frameVolume (P'.frame τ) + 1)) := by
  obtain ⟨n, hn, hdir⟩ : ∃ n : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n ∧
      ∀ (P' : DataPath Y) τ, P'.direction = P.direction →
        SeibergWitten.direction (P'.isLocalFrameOn τ) (P'.datum τ).field = n :=
    ⟨_, SeibergWitten.contMDiff_direction (P.isLocalFrameOn 0) _ (P.datum 0).contMDiff_field
      (P.datum 0).field_ne_zero, fun P' τ h => (funext (direction_datum τ)).trans
        (by rw [h, ← funext (direction_datum 0)])⟩
  obtain ⟨K₁, hK₁, h₁⟩ := P.exists_bounds hM hv hb hvol
  obtain ⟨K₂, h₂⟩ := P.exists_isComparable hM
  obtain ⟨K₃, hK₃, h₃⟩ := exists_abs_frameDeriv_le
    ⟨_, P.isLocalFrameOn 0, P.contMDiff_frameMatrix 0⟩ hM hv
  obtain ⟨K₄, h₄⟩ := hvol
  obtain ⟨o, e, he⟩ := FrameHodge.exists_orientedFrame (P.isLocalFrameOn 0)
  obtain ⟨E, hE, hpos⟩ := e
  obtain rfl : E = P.frame 0 := he
  set K := 1 + K₁ + |K₂| + K₃ + |K₄|
  have hK₂ := abs_nonneg K₂
  have hK₄ := abs_nonneg K₄
  have hK₁K : K₁ ≤ K := by linarith
  obtain ⟨C, hC1, hC⟩ := exists_abs_chernSimonsDirac_add_le_of_small ⟨_, hE, hpos⟩ hn K
  refine ⟨C * (K₁ + 1), by positivity, fun t ht r hr P' τ hf hd x hs hx T hT hTZ m hm => ?_⟩
  have hrC : C ≤ r := le_trans (by nlinarith) hr
  have hr0 : 0 ≤ r := by linarith
  have hu : (P'.datum τ).field = (P.datum t).field := by
    change (fun y => ∑ k, P'.direction y k • P'.frame τ k y) = _
    rw [hf, hd]
    rfl
  obtain ⟨h5, h6, h7, h8⟩ := h₁ t ht r (hC1.trans hrC) _ (P'.isLocalFrameOn τ) _ hf hu x hx
  have hs0 (y : Y) : 0 ≤ v t y ⬝ᵥ v t y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hcomp (e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) (h : e' = P.frame t) :
      IsComparable (P.isLocalFrameOn 0) he' K := by
    subst h
    exact (h₂ t ht).mono (by linarith [le_abs_self K₂])
  rw [hdir P' τ hd] at h7 h8 ⊢
  refine (hC P' τ ⟨_, P'.isLocalFrameOn τ, fun y => (orientation_eq_of_det_frameMatrix_pos _ hE
    (P'.isLocalFrameOn τ) (hf ▸ P.det_frameMatrix_pos t 0 y)).trans (hpos y)⟩ rfl (hcomp _ _ hf)
    (hdir P' τ hd) (fun y => v t y ⬝ᵥ v t y)
    (contMDiff_dotProduct (hv.contMDiff t) (hv.contMDiff t))
    (fun y => ⟨hs0 y, ((h₃ t ht).1 y).trans (by linarith)⟩)
    (fun k y => by
      rw [hf]
      exact ((h₃ t ht).2 k y).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)))
    (fun ε hε => by
      rw [hf]
      exact (h₄ t ht ε hε).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self K₄])
        (sq_nonneg ε))) r hrC x hs
    (fun k y => (h5 k y).trans (mul_le_mul_of_nonneg_right hK₁K hr0))
    (fun y => (h6 y).trans (mul_le_mul_of_nonneg_right hK₁K (by positivity)))
    (fun k y => (h7 k y).trans (mul_le_mul_of_nonneg_right hK₁K (by have := hs0 y; positivity)))
    T hT (hTZ.trans (by linarith)) m hm).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 (by positivity))
    (by linarith)).trans ?_
  set I := ∫ y, r * ‖spinorVector (n y) (((√r)⁻¹ • x.2) y) - v t y‖ ∂frameVolume (P'.frame τ)
  have hI : 0 ≤ I := integral_nonneg fun y => by positivity
  have h9 : 0 ≤ C * (r ^ (23 / 24 : ℝ) * (I + 1)) := by positivity
  linarith

end FurtherProofs.MonopoleKnot.DataPath
