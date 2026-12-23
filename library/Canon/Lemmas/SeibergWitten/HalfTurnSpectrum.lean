/-
Small eigenvalues of the linearised Seiberg-Witten operator on the half-turn manifold.
-/
import Canon.Lemmas.Manifold.HalfTurnLift
import Canon.Lemmas.SeibergWitten.HalfTurnModel
import Canon.Lemmas.SeibergWitten.HalfTurnRotation
import Canon.Lemmas.SeibergWitten.TorusPrincipalGap

/-!
# Small eigenvalues on the half-turn manifold

On the half-turn manifold with its twisted frame, the eigenvectors of the linearised
Seiberg-Witten operator at the constant configuration with spinor `t / 4`, `0 ≤ t ≤ 1`, and
gauge field `A₀ + 8 i θ¹` for the eigenvalues in `[-1/2, 1/2]` are constant.

The proof works on the three-torus, the double cover.  Read in the coordinate frame, the
operator has a principal part with constant coefficients, which is at least `2 π` on functions
of mean zero, and a part of order zero bounded by `6` that only depends on the first
coordinate.  So the difference of a solution and its translate in a direction that fixes the
first coordinate vanishes, the Fourier coefficients of a solution vanish unless the frequency is
`(k, 0, 0)`, and the equation becomes an equation with constant coefficients in the twisted
frame for functions of the first coordinate.  Its modes with `|k| ≥ 2` vanish because the
principal part is at least `4 π` on them, and the modes with `k` odd are not invariant under
the half turn.

* `SeibergWitten.exists_const_of_halfTurnModel_add_principal_zero`: the problem for functions
  of the first coordinate.
* `SeibergWitten.ae_eq_zero_of_integral_halfTurnRot_eq_zero`: solutions whose mean in the
  coordinate frame vanishes are zero.
* `SeibergWitten.exists_const_of_halfTurnModel_add_principal`: the statement on the torus.
* `SeibergWitten.exists_const_of_linearizationSymbol_halfTurnFrame_eq_smul`: the statement on
  the half-turn manifold.
* `SpectralFlow.isSpectralFlow_of_eigenspace_eq_map_family`: the spectral flow through a finite
  diagonal window, when the embedding of the model depends on the parameter.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten

open Manifold.HalfTurn Manifold.FlatTorus

/-- The Euclidean square norm of a multiple. -/
theorem tripleNormSq_smul (a : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    tripleNormSq (a • v) = a ^ 2 * tripleNormSq v := by
  simp only [tripleNormSq, Prod.smul_fst, Prod.smul_snd, Quaternion.re_smul,
    Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The principal part along the first coordinate does not decrease the square norm. -/
theorem tripleNormSq_le_torusPrincipal_single (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    tripleNormSq v ≤ tripleNormSq (torusPrincipal (Pi.single 0 1) v) := by
  rw [tripleNormSq_torusPrincipal]
  have h1 : (Pi.single 0 1 : Fin 3 → ℝ) 1 = 0 := by simp
  have h2 : (Pi.single 0 1 : Fin 3 → ℝ) 2 = 0 := by simp
  have h0 : (Pi.single 0 1 : Fin 3 → ℝ) 0 = 1 := by simp
  rw [h0, h1, h2]
  have p1 := sq_nonneg (v.2.1 0)
  have p2 := sq_nonneg v.2.2
  nlinarith

/-- **No small eigenvalues at large frequencies in the first direction.**  If `157 ≤ κ²`, then
the system `N x + κ P y = μ x`, `N y - κ P x = μ y`, for the part of order zero `N` and the
principal part `P` along the first coordinate, has only the zero solution. -/
theorem eq_zero_of_halfTurnModel_add_smul_torusPrincipal {t μ κ : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hμ : |μ| ≤ 1 / 2) (hκ : 157 ≤ κ ^ 2)
    {x y : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    (h1 : halfTurnModel t x + κ • torusPrincipal (Pi.single 0 1) y = μ • x)
    (h2 : halfTurnModel t y - κ • torusPrincipal (Pi.single 0 1) x = μ • y) :
    x = 0 ∧ y = 0 := by
  have e1 : κ • torusPrincipal (Pi.single 0 1) y = μ • x - halfTurnModel t x :=
    eq_sub_of_add_eq' h1
  have e2 : κ • torusPrincipal (Pi.single 0 1) x = -(μ • y - halfTurnModel t y) := by
    rw [neg_sub, ← h2]
    abel
  have qx := tripleNormSq_nonneg x
  have qy := tripleNormSq_nonneg y
  have a1 : 157 * tripleNormSq y ≤ 150 * tripleNormSq x := by
    have h3 := tripleNormSq_smul_sub_halfTurnModel_le ht hμ x
    rw [← e1, tripleNormSq_smul] at h3
    have h4 := tripleNormSq_le_torusPrincipal_single y
    nlinarith
  have a2 : 157 * tripleNormSq x ≤ 150 * tripleNormSq y := by
    have h3 := tripleNormSq_smul_sub_halfTurnModel_le ht hμ y
    rw [← tripleNormSq_neg, ← e2, tripleNormSq_smul] at h3
    have h4 := tripleNormSq_le_torusPrincipal_single x
    nlinarith
  exact ⟨eq_zero_of_tripleNormSq_eq_zero (by linarith),
    eq_zero_of_tripleNormSq_eq_zero (by linarith)⟩

/-- **The one-dimensional problem.**  Let `F` be a square integrable function on the torus,
invariant under the half turn, whose Fourier coefficients vanish unless the frequency is
`(k, 0, 0)`, with weak derivative `g₀` along the first coordinate field, and which solves
`N_t F + P₀ g₀ = μ F` almost everywhere, `|μ| ≤ 1/2`.  Then `F` is almost everywhere a constant
`p` with `N_t p = μ p`. -/
theorem exists_const_of_halfTurnModel_add_principal_zero
    {t μ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hμ : |μ| ≤ 1 / 2)
    {F g₀ : FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    (hF : MemLp F 2 (haar 3)) (hg : MemLp g₀ 2 (haar 3))
    (hd : IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) 0 F g₀)
    (hsupp : ∀ n : Fin 3 → ℤ, (n 1 ≠ 0 ∨ n 2 ≠ 0) → cosCoeff n F = 0 ∧ sinCoeff n F = 0)
    (hσ : ∀ q, F (halfTurn q) = F q)
    (heq : ∀ᵐ q ∂haar 3,
      halfTurnModel t (F q) + torusPrincipal (Pi.single 0 1) (g₀ q) = μ • F q) :
    ∃ p, halfTurnModel t p = μ • p ∧ ∀ᵐ q ∂haar 3, F q = p := by
  have hAF : MemLp (fun q => halfTurnModelCLM t (F q)) 2 (haar 3) :=
    (halfTurnModelCLM t).comp_memLp' hF
  have hBg : MemLp (fun q => torusPrincipalCLM (Pi.single 0 1) (g₀ q)) 2 (haar 3) :=
    (torusPrincipalCLM (Pi.single 0 1)).comp_memLp' hg
  have heq' : (fun q => halfTurnModelCLM t (F q) + torusPrincipalCLM (Pi.single 0 1) (g₀ q))
      =ᵐ[haar 3] fun q => μ • F q := heq
  have key1 : ∀ n : Fin 3 → ℤ, halfTurnModel t (cosCoeff n F) +
      (2 * Real.pi * n 0) • torusPrincipal (Pi.single 0 1) (sinCoeff n F) =
        μ • cosCoeff n F := by
    intro n
    have e1 := cosCoeff_congr_ae heq' n
    rw [cosCoeff_add hAF hBg, cosCoeff_clm_comp _ hF, cosCoeff_clm_comp _ hg, cosCoeff_smul,
      cosCoeff_of_isWeakFrameDeriv hd, map_smul] at e1
    exact e1
  have key2 : ∀ n : Fin 3 → ℤ, halfTurnModel t (sinCoeff n F) -
      (2 * Real.pi * n 0) • torusPrincipal (Pi.single 0 1) (cosCoeff n F) =
        μ • sinCoeff n F := by
    intro n
    have e1 := sinCoeff_congr_ae heq' n
    rw [sinCoeff_add hAF hBg, sinCoeff_clm_comp _ hF, sinCoeff_clm_comp _ hg, sinCoeff_smul,
      sinCoeff_of_isWeakFrameDeriv hd, map_neg, map_smul, ← sub_eq_add_neg] at e1
    exact e1
  have hzero : ∀ n : Fin 3 → ℤ, n ≠ 0 → cosCoeff n F = 0 ∧ sinCoeff n F = 0 := by
    intro n hn
    by_cases h12 : n 1 ≠ 0 ∨ n 2 ≠ 0
    · exact hsupp n h12
    · rw [not_or, not_not, not_not] at h12
      have hn' : n = Pi.single 0 (n 0) := by
        funext j
        fin_cases j
        · simp
        · simpa using h12.1
        · simpa using h12.2
      have hk0 : n 0 ≠ 0 := by
        intro h0
        apply hn
        rw [hn', h0, Pi.single_zero]
      rcases Int.even_or_odd (n 0) with hev | hodd
      · obtain ⟨m, hm⟩ := hev
        have hm0 : m ≠ 0 := by
          rintro rfl
          exact hk0 (by simpa using hm)
        have hm1 : (1 : ℤ) ≤ m ^ 2 := by
          have := Int.one_le_abs hm0
          rw [← sq_abs]
          nlinarith
        have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hm1
        have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
        have hpi2 : (9.8596 : ℝ) < Real.pi ^ 2 := by nlinarith
        have hκ : 157 ≤ (2 * Real.pi * (n 0 : ℝ)) ^ 2 := by
          have e : (2 * Real.pi * (n 0 : ℝ)) ^ 2 = 16 * (Real.pi ^ 2 * (m : ℝ) ^ 2) := by
            rw [hm]
            push_cast
            ring
          rw [e]
          nlinarith
        exact eq_zero_of_halfTurnModel_add_smul_torusPrincipal ht hμ hκ (key1 n) (key2 n)
      · rw [hn']
        exact cosCoeff_single_eq_zero_of_comp_halfTurn hσ hodd
  refine ⟨cosCoeff 0 F, ?_, ae_eq_const_of_coeff_eq_zero hF hzero⟩
  have e := key1 0
  rw [sinCoeff_zero] at e
  simpa using e

/-- The rotation of the twisted frame of the half-turn manifold, lifted to the torus, in terms
of the cosine `R 1 1` and the sine `R 1 2` of the angle. -/
theorem torusTwist_eq (q : FlatTorus 3) :
    torusTwist q = !![1, 0, 0; 0, torusTwist q 1 1, torusTwist q 1 2;
      0, -torusTwist q 1 2, torusTwist q 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torusTwist, twistMatrix]

/-- The cosine and the sine of the angle of the rotation lie on the unit circle. -/
theorem torusTwist_sq_add_sq (q : FlatTorus 3) :
    torusTwist q 1 1 ^ 2 + torusTwist q 1 2 ^ 2 = 1 := by
  simp [torusTwist, twistMatrix]

/-- The rotation is invariant under translations that fix the first coordinate. -/
theorem torusTwist_proj_add {y : EuclideanSpace ℝ (Fin 3)} (hy : y 0 = 0) (q : FlatTorus 3) :
    torusTwist (FlatTorus.proj y + q) = torusTwist q := by
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
  rw [← FlatTorus.proj_add, torusTwist_proj, torusTwist_proj]
  simp [hy]

/-- The vector `(1, cos 2πx₀, sin 2πx₀)` at a point of the torus: the coefficients of the
rotation from the twisted frame to the coordinate frame. -/
def halfTurnAngle (q : FlatTorus 3) : Fin 3 → ℝ :=
  ![1, torusTwist q 1 1, torusTwist q 1 2]

/-- The coefficients of the rotation are smooth. -/
theorem contMDiff_halfTurnAngle : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ halfTurnAngle := by
  rw [contMDiff_pi_space]
  intro i
  fin_cases i
  · exact contMDiff_const
  · exact contMDiff_torusTwist 1 1
  · exact contMDiff_torusTwist 1 2

/-- The derivatives of the coefficients of the rotation along the coordinate fields. -/
theorem frameDeriv_halfTurnAngle (m : Fin 3) (q : FlatTorus 3) :
    frameDeriv torusFrame m halfTurnAngle q =
      if m = 0 then (2 * Real.pi) • ![0, -torusTwist q 1 2, torusTwist q 1 1] else 0 := by
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) halfTurnAngle q :=
    (contMDiff_halfTurnAngle q).mdifferentiableAt (by simp)
  have h : ∀ k : Fin 3, frameDeriv torusFrame m halfTurnAngle q k =
      frameDeriv torusFrame m (fun y => halfTurnAngle y k) q := fun k =>
    (frameDeriv_clm_apply (e := torusFrame) (i := m)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k) hd).symm
  funext k
  rw [h k]
  fin_cases k
  · have h0 : (fun y : FlatTorus 3 => halfTurnAngle y 0) = fun _ => (1 : ℝ) := rfl
    simp only [Fin.zero_eta, h0]
    rw [frameDeriv_torusFrame_const]
    split_ifs <;> simp
  · have h1 : (fun y : FlatTorus 3 => halfTurnAngle y 1) = fun y => torusTwist y 1 1 := rfl
    simp only [Fin.mk_one, h1]
    rw [frameDeriv_torusTwist]
    split_ifs <;> simp [Fin.sum_univ_three, twistDeriv, torusTwist, twistMatrix]
  · have h2 : (fun y : FlatTorus 3 => halfTurnAngle y 2) = fun y => torusTwist y 1 2 := rfl
    simp only [Fin.reduceFinMk, h2]
    rw [frameDeriv_torusTwist]
    split_ifs <;> simp [Fin.sum_univ_three, twistDeriv, torusTwist, twistMatrix]

/-- **Solutions with vanishing rotated mean.**  On the torus let `F`, with the derivatives `g i`
along the lifted twisted frame, solve the eigenvalue equation `N_t F + ∑ P_i g_i = μ F` for
`|μ| ≤ 1/2`, and suppose that the mean of `F` read in the coordinate frame vanishes.  Then `F`
vanishes: in the coordinate frame the principal part has constant coefficients and is at least
`2 π` on functions of mean zero, while the rest of the operator is bounded by `6`. -/
theorem ae_eq_zero_of_integral_halfTurnRot_eq_zero {t μ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hμ : |μ| ≤ 1 / 2) {F : FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    {g : Fin 3 → FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    (hF : MemLp F 2 (haar 3)) (hg : ∀ i, MemLp (g i) 2 (haar 3))
    (hd : ∀ m, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) m F
      (fun q => ∑ i, torusTwist q i m • g i q))
    (heq : ∀ᵐ q ∂haar 3,
      halfTurnModel t (F q) + ∑ i, torusPrincipal (Pi.single i 1) (g i q) = μ • F q)
    (h0 : ∫ q, halfTurnRot (halfTurnAngle q) (F q) ∂haar 3 = 0) :
    ∀ᵐ q ∂haar 3, F q = 0 := by
  set dF : Fin 3 → FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ :=
    fun m q => ∑ i, torusTwist q i m • g i q with hdF
  set G : FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ :=
    fun q => halfTurnRotCLM (halfTurnAngle q) (F q) with hGdef
  set dG : Fin 3 → FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ := fun m q =>
    halfTurnRotCLM (halfTurnAngle q) (dF m q) +
      halfTurnRotCLM (frameDeriv torusFrame m halfTurnAngle q) (F q) with hdGdef
  have hAc : Continuous halfTurnAngle := contMDiff_halfTurnAngle.continuous
  have hA'c : ∀ m, Continuous (frameDeriv torusFrame m halfTurnAngle) := fun m =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn
      (isLocalFrameOn_torusFrame (d := 3)) m) contMDiff_halfTurnAngle).continuous
  have hdFm : ∀ m, MemLp (dF m) 2 (haar 3) := fun m =>
    memLp_finsetSum _ fun i _ => memLp_bilin_of_continuous
      (ContinuousLinearMap.lsmul ℝ ℝ) (contMDiff_torusTwist i m).continuous (hg i)
  have hGm : MemLp G 2 (haar 3) := memLp_bilin_of_continuous halfTurnRotCLM hAc hF
  have hdGm : ∀ m, MemLp (dG m) 2 (haar 3) := fun m =>
    (memLp_bilin_of_continuous halfTurnRotCLM hAc (hdFm m)).add
      (memLp_bilin_of_continuous halfTurnRotCLM (hA'c m) hF)
  have hFloc : LocallyIntegrable F (frameVolume (torusFrame (d := 3))) := by
    rw [frameVolume_torusFrame_eq_haar]
    exact hF.locallyIntegrable one_le_two
  have hweak : ∀ m, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) m G (dG m) :=
    fun m => (hd m).bilin_left halfTurnRotCLM contMDiff_halfTurnAngle hFloc
  have hmean : ∫ q, G q ∂haar 3 = 0 := by
    simp only [hGdef, halfTurnRotCLM_apply]
    exact h0
  have hgap := integral_tripleNormSq_principal_ge hGm hdGm hweak hmean
  have hGF : ∀ q, tripleNormSq (G q) = tripleNormSq (F q) := fun q => by
    simp only [hGdef, halfTurnRotCLM_apply, halfTurnAngle]
    exact tripleNormSq_halfTurnRot (torusTwist_sq_add_sq q) (F q)
  have hpt : ∀ᵐ q ∂haar 3,
      tripleNormSq (∑ m, torusPrincipal (Pi.single m 1) (dG m q)) ≤ 36 * tripleNormSq (F q) := by
    filter_upwards [heq] with q hq
    have key := tripleNormSq_principal_halfTurnRot_le (torusTwist_sq_add_sq q) ht hμ (F q)
      (fun i => g i q) hq
    rw [← torusTwist_eq q] at key
    have e : ∀ m : Fin 3, dG m q =
        halfTurnRot ![1, torusTwist q 1 1, torusTwist q 1 2] (∑ i, torusTwist q i m • g i q) +
          if m = 0 then (2 * Real.pi) •
            halfTurnRot ![0, -torusTwist q 1 2, torusTwist q 1 1] (F q) else 0 := by
      intro m
      simp only [hdGdef, hdF, frameDeriv_halfTurnAngle]
      rw [halfTurnRotCLM_apply]
      congr 1
      split_ifs with hm
      · rw [map_smul, smul_apply, halfTurnRotCLM_apply]
      · rw [map_zero, zero_apply]
    simp only [e]
    exact key
  have hI1 : Integrable (fun q => tripleNormSq (F q)) (haar 3) := integrable_tripleNormSq hF
  have hle : ∫ q, tripleNormSq (∑ m, torusPrincipal (Pi.single m 1) (dG m q)) ∂haar 3 ≤
      ∫ q, 36 * tripleNormSq (F q) ∂haar 3 :=
    integral_mono_of_nonneg (ae_of_all _ fun q => tripleNormSq_nonneg _) (hI1.const_mul 36) hpt
  rw [integral_const_mul] at hle
  simp only [hGF] at hgap
  have hnn : 0 ≤ ∫ q, tripleNormSq (F q) ∂haar 3 :=
    integral_nonneg fun q => tripleNormSq_nonneg _
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi2 : (9.8596 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hI0 : ∫ q, tripleNormSq (F q) ∂haar 3 = 0 := by
    have h1 := hgap.trans hle
    refine le_antisymm ?_ hnn
    nlinarith
  have hz := (integral_eq_zero_iff_of_nonneg (fun q => tripleNormSq_nonneg (F q)) hI1).1 hI0
  filter_upwards [hz] with q hq
  exact eq_zero_of_tripleNormSq_eq_zero hq

/-- **Solutions are invariant under the translations that fix the first coordinate.**  The
difference of a solution and its translate is a solution, and its mean in the coordinate frame
vanishes, because the rotation is invariant under these translations. -/
theorem ae_comp_add_eq_of_halfTurnModel_add_principal {t μ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hμ : |μ| ≤ 1 / 2) {F : FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    {g : Fin 3 → FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    (hF : MemLp F 2 (haar 3)) (hg : ∀ i, MemLp (g i) 2 (haar 3))
    (hd : ∀ m, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) m F
      (fun q => ∑ i, torusTwist q i m • g i q))
    (heq : ∀ᵐ q ∂haar 3,
      halfTurnModel t (F q) + ∑ i, torusPrincipal (Pi.single i 1) (g i q) = μ • F q)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y 0 = 0) :
    ∀ᵐ q ∂haar 3, F (FlatTorus.proj y + q) = F q := by
  set a : FlatTorus 3 := FlatTorus.proj y with ha
  have hFa : MemLp (fun q => F (a + q) + (-1 : ℝ) • F q) 2 (haar 3) :=
    (memLp_comp_add hF a).add (hF.const_smul (-1 : ℝ))
  have hga : ∀ i, MemLp (fun q => g i (a + q) + (-1 : ℝ) • g i q) 2 (haar 3) := fun i =>
    (memLp_comp_add (hg i) a).add ((hg i).const_smul (-1 : ℝ))
  have hda : ∀ m, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) m
      (fun q => F (a + q) + (-1 : ℝ) • F q)
      (fun q => ∑ i, torusTwist q i m • (g i (a + q) + (-1 : ℝ) • g i q)) := by
    intro m
    refine ((isWeakFrameDeriv_comp_add (hd m) a).add ((hd m).const_smul (-1 : ℝ))).congr
      (ae_eq_refl _) (ae_of_all _ fun q => ?_)
    simp only [ha, torusTwist_proj_add hy, Finset.smul_sum, ← Finset.sum_add_distrib, smul_add]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_comm]
  have hL : ∀ᵐ q ∂haar 3, halfTurnSymbolCLM t (F q, fun i => g i q) = μ • F q := by
    filter_upwards [heq] with q hq
    rw [halfTurnSymbolCLM_apply]
    exact hq
  have hLa : ∀ᵐ q ∂haar 3,
      halfTurnSymbolCLM t (F (a + q), fun i => g i (a + q)) = μ • F (a + q) :=
    (measurePreserving_add_left_haar a).quasiMeasurePreserving.ae hL
  have heqa : ∀ᵐ q ∂haar 3, halfTurnModel t (F (a + q) + (-1 : ℝ) • F q) +
      ∑ i, torusPrincipal (Pi.single i 1) (g i (a + q) + (-1 : ℝ) • g i q) =
      μ • (F (a + q) + (-1 : ℝ) • F q) := by
    filter_upwards [hL, hLa] with q h1 h2
    have e : ((F (a + q) + (-1 : ℝ) • F q, fun i => g i (a + q) + (-1 : ℝ) • g i q) :
        (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) =
        (F (a + q), fun i => g i (a + q)) + (-1 : ℝ) • (F q, fun i => g i q) := rfl
    have h3 := halfTurnSymbolCLM_apply t
      (F (a + q) + (-1 : ℝ) • F q, fun i => g i (a + q) + (-1 : ℝ) • g i q)
    rw [← h3, e, map_add, map_smul, h1, h2, smul_add, smul_comm]
  have hGm : MemLp (fun q => halfTurnRotCLM (halfTurnAngle q) (F q)) 2 (haar 3) :=
    memLp_bilin_of_continuous halfTurnRotCLM contMDiff_halfTurnAngle.continuous hF
  have hAa : ∀ q, halfTurnAngle (a + q) = halfTurnAngle q := fun q => by
    simp only [halfTurnAngle, ha, torusTwist_proj_add hy]
  have h0 : ∫ q, halfTurnRot (halfTurnAngle q) (F (a + q) + (-1 : ℝ) • F q) ∂haar 3 = 0 := by
    have e : (fun q => halfTurnRot (halfTurnAngle q) (F (a + q) + (-1 : ℝ) • F q)) =
        fun q => (fun q' => halfTurnRotCLM (halfTurnAngle q') (F q')) (a + q) +
          (-1 : ℝ) • halfTurnRotCLM (halfTurnAngle q) (F q) := by
      funext q
      simp only [hAa]
      rw [← halfTurnRotCLM_apply, map_add, map_smul]
    have i1 : Integrable
        (fun q => (fun q' => halfTurnRotCLM (halfTurnAngle q') (F q')) (a + q)) (haar 3) :=
      (memLp_comp_add hGm a).integrable one_le_two
    have i2 : Integrable (fun q => (-1 : ℝ) • halfTurnRotCLM (halfTurnAngle q) (F q)) (haar 3) :=
      (hGm.integrable one_le_two).smul (-1 : ℝ)
    rw [e]
    refine (integral_add i1 i2).trans ?_
    rw [integral_smul,
      integral_add_left_haar (fun q' => halfTurnRotCLM (halfTurnAngle q') (F q')) a]
    simp
  filter_upwards [ae_eq_zero_of_integral_halfTurnRot_eq_zero ht hμ hFa hga hda heqa h0] with q hq
  rw [neg_one_smul, add_neg_eq_zero] at hq
  exact hq

/-- **The Fourier support of a solution.**  The Fourier coefficients of a solution vanish unless
the frequency is a multiple of the first basis vector: the solution is invariant under the
translation by half a period of the character in a direction that fixes the first coordinate,
which changes the sign of the coefficients. -/
theorem coeff_eq_zero_of_halfTurnModel_add_principal {t μ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hμ : |μ| ≤ 1 / 2) {F : FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    {g : Fin 3 → FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    (hF : MemLp F 2 (haar 3)) (hg : ∀ i, MemLp (g i) 2 (haar 3))
    (hd : ∀ m, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) m F
      (fun q => ∑ i, torusTwist q i m • g i q))
    (heq : ∀ᵐ q ∂haar 3,
      halfTurnModel t (F q) + ∑ i, torusPrincipal (Pi.single i 1) (g i q) = μ • F q)
    (n : Fin 3 → ℤ) (hn : n 1 ≠ 0 ∨ n 2 ≠ 0) :
    cosCoeff n F = 0 ∧ sinCoeff n F = 0 := by
  obtain ⟨j, hj0, hnj⟩ : ∃ j : Fin 3, j ≠ 0 ∧ n j ≠ 0 := by
    rcases hn with h | h
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
  have hnj' : (n j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hnj
  set y : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single j (1 / (2 * (n j : ℝ))) with hy
  have hy0 : y 0 = 0 := by
    simp [hy, hj0.symm]
  have hphase : torusPhase n (FlatTorus.proj y) = -1 := by
    rw [torusPhase_proj]
    have hsum : ∑ k, (n k : ℂ) * (y k : ℂ) = 1 / 2 := by
      rw [Finset.sum_eq_single j]
      · have hc : (n j : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hnj
        simp [hy]
        field_simp
      · intro k _ hk
        simp [hy, hk]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [hsum]
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * (1 / 2) = Real.pi * Complex.I := by ring
    rw [h2, Complex.exp_pi_mul_I]
  have hinv := ae_comp_add_eq_of_halfTurnModel_add_principal ht hμ hF hg hd heq hy0
  have hc := cosCoeff_comp_add hF n (FlatTorus.proj y)
  have hs := sinCoeff_comp_add hF n (FlatTorus.proj y)
  rw [cosCoeff_congr_ae hinv n, hphase] at hc
  rw [sinCoeff_congr_ae hinv n, hphase] at hs
  simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, neg_zero, zero_smul,
    add_zero, sub_zero, neg_smul, one_smul] at hc hs
  have key : ∀ x : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ, x = -x → x = 0 := fun x hx => by
    have h2 : (2 : ℝ) • x = 0 := by
      rw [two_smul]
      nth_rewrite 2 [hx]
      exact add_neg_cancel x
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  exact ⟨key _ hc, key _ hs⟩

/-- **Eigenfunctions for small eigenvalues on the torus, in the twisted frame.**  On the
three-torus let `F` be a square integrable function with values in triples, invariant under the
half turn, with square integrable derivatives `g i` along the lifted twisted frame (its weak
derivatives along the coordinate fields are `∑ i, R i m • g i`), which solves
`N_t F + ∑ P_i g_i = μ F` almost everywhere, for `0 ≤ t ≤ 1` and `|μ| ≤ 1/2`.  Then `F` is almost
everywhere a constant `p` with `N_t p = μ p`. -/
theorem exists_const_of_halfTurnModel_add_principal
    {t μ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hμ : |μ| ≤ 1 / 2)
    {F : FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ} {g : Fin 3 → FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    (hF : MemLp F 2 (haar 3)) (hg : ∀ i, MemLp (g i) 2 (haar 3))
    (hd : ∀ m, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) m F
      (fun q => ∑ i, torusTwist q i m • g i q))
    (hσ : ∀ q, F (halfTurn q) = F q)
    (heq : ∀ᵐ q ∂haar 3,
      halfTurnModel t (F q) + ∑ i, torusPrincipal (Pi.single i 1) (g i q) = μ • F q) :
    ∃ p, halfTurnModel t p = μ • p ∧ ∀ᵐ q ∂haar 3, F q = p := by
  have hsupp := coeff_eq_zero_of_halfTurnModel_add_principal ht hμ hF hg hd heq
  have hdFm : ∀ m, MemLp (fun q => ∑ i, torusTwist q i m • g i q) 2 (haar 3) := fun m =>
    memLp_finsetSum _ fun i _ => memLp_bilin_of_continuous
      (ContinuousLinearMap.lsmul ℝ ℝ) (contMDiff_torusTwist i m).continuous (hg i)
  have hzero : ∀ m : Fin 3, m ≠ 0 →
      (fun q => ∑ i, torusTwist q i m • g i q) =ᵐ[haar 3] 0 := by
    intro m hm
    refine ae_eq_zero_of_coeff_eq_zero (hdFm m) fun n => ?_
    rw [cosCoeff_of_isWeakFrameDeriv (hd m) n, sinCoeff_of_isWeakFrameDeriv (hd m) n]
    by_cases hnm : n m = 0
    · simp [hnm]
    · have hn : n 1 ≠ 0 ∨ n 2 ≠ 0 := by
        fin_cases m
        · exact absurd rfl hm
        · exact Or.inl hnm
        · exact Or.inr hnm
      obtain ⟨h1, h2⟩ := hsupp n hn
      simp [h1, h2]
  have hg12 : ∀ᵐ q ∂haar 3, g 1 q = 0 ∧ g 2 q = 0 := by
    filter_upwards [hzero 1 (by decide), hzero 2 (by decide)] with q h1 h2
    have e01 : torusTwist q 0 1 = 0 := by simp [torusTwist, twistMatrix]
    have e21 : torusTwist q 2 1 = -torusTwist q 1 2 := by simp [torusTwist, twistMatrix]
    have e02 : torusTwist q 0 2 = 0 := by simp [torusTwist, twistMatrix]
    have e22 : torusTwist q 2 2 = torusTwist q 1 1 := by simp [torusTwist, twistMatrix]
    simp only [Pi.zero_apply, Fin.sum_univ_three, e01, e21, e02, e22, zero_smul, zero_add]
      at h1 h2
    have hCS := torusTwist_sq_add_sq q
    have k1 : torusTwist q 1 1 • (torusTwist q 1 1 • g 1 q + -torusTwist q 1 2 • g 2 q) +
        torusTwist q 1 2 • (torusTwist q 1 2 • g 1 q + torusTwist q 1 1 • g 2 q) =
        (torusTwist q 1 1 ^ 2 + torusTwist q 1 2 ^ 2) • g 1 q := by module
    have k2 : -torusTwist q 1 2 • (torusTwist q 1 1 • g 1 q + -torusTwist q 1 2 • g 2 q) +
        torusTwist q 1 1 • (torusTwist q 1 2 • g 1 q + torusTwist q 1 1 • g 2 q) =
        (torusTwist q 1 1 ^ 2 + torusTwist q 1 2 ^ 2) • g 2 q := by module
    rw [h1, h2, hCS, one_smul, smul_zero, smul_zero, add_zero] at k1 k2
    exact ⟨k1.symm, k2.symm⟩
  have hd0 : IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) 0 F (g 0) := by
    have e : (fun q => ∑ i, torusTwist q i 0 • g i q) = g 0 := by
      funext q
      simp [Fin.sum_univ_three, torusTwist, twistMatrix]
    have h := hd 0
    rwa [e] at h
  have heq0 : ∀ᵐ q ∂haar 3,
      halfTurnModel t (F q) + torusPrincipal (Pi.single 0 1) (g 0 q) = μ • F q := by
    filter_upwards [heq, hg12] with q hq h12
    rw [Fin.sum_univ_three, h12.1, h12.2, torusPrincipal_apply_zero, torusPrincipal_apply_zero,
      add_zero, add_zero] at hq
    exact hq
  exact exists_const_of_halfTurnModel_add_principal_zero ht hμ hF (hg 0) hd0 hsupp hσ heq0

/-- **Eigenvectors for small eigenvalues on the half-turn manifold are constant.**  On the
half-turn manifold with its twisted frame let `J` be an element of `L²_1` on which the pointwise
operator of the constant configuration with spinor `t / 4`, `0 ≤ t ≤ 1`, and gauge field
`A₀ + 8 i θ¹` acts almost everywhere as multiplication by `μ`, `|μ| ≤ 1/2`.  Then `J` is almost
everywhere a constant `p`, an eigenvector for `μ` of the part of order zero. -/
theorem exists_const_of_linearizationSymbol_halfTurnFrame_eq_smul {t μ : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hμ : |μ| ≤ 1 / 2)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) isLocalFrameOn_frame))
    (h : ∀ᵐ Q ∂frameVolume frame,
      linearizationSymbol isLocalFrameOn_frame (frame 1) Q ((t / 4) • (1 : ℍ[ℝ])) ![0, 8, 0]
        (J.1 Q) = μ • (J.1 Q).1) :
    ∃ p, halfTurnModel t p = μ • p ∧ ∀ᵐ Q ∂frameVolume frame, (J.1 Q).1 = p := by
  have hJ : MemLp (fun Q => J.1 Q) 2 (frameVolume frame) := Lp.memLp J.1
  have hF : MemLp (fun Q => (J.1 Q).1) 2 (frameVolume frame) :=
    (ContinuousLinearMap.fst ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
      (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)).comp_memLp' hJ
  have hg : ∀ i, MemLp (fun Q => (J.1 Q).2 i) 2 (frameVolume frame) := fun i =>
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
      (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))).comp_memLp' hJ
  have hd := fun m => isWeakFrameDeriv_torusFrame_comp_mk hF hg (fun i => J.2 i) m
  have heq : ∀ᵐ q ∂haar 3, halfTurnModel t (((fun Q => (J.1 Q).1) ∘ mk) q) +
      ∑ i, torusPrincipal (Pi.single i 1) ((J.1 (mk q)).2 i) =
      μ • ((fun Q => (J.1 Q).1) ∘ mk) q := by
    refine (ae_comp_mk_iff (fun Q => halfTurnModel t (J.1 Q).1 +
      ∑ i, torusPrincipal (Pi.single i 1) ((J.1 Q).2 i) = μ • (J.1 Q).1)).2 ?_
    filter_upwards [h] with Q hQ
    rw [← linearizationSymbol_halfTurnFrame Q t (J.1 Q), hQ]
  obtain ⟨p, hp, hconst⟩ := exists_const_of_halfTurnModel_add_principal ht hμ
    (F := (fun Q => (J.1 Q).1) ∘ mk) (g := fun i q => (J.1 (mk q)).2 i)
    ((memLp_comp_mk_iff 2).2 hF) (fun i => (memLp_comp_mk_iff 2).2 (hg i)) hd
    (fun q => by simp only [Function.comp_apply, mk_halfTurn]) heq
  exact ⟨p, hp, (ae_comp_mk_iff (fun Q => (J.1 Q).1 = p)).1 hconst⟩

end SeibergWitten

namespace SpectralFlow

variable {V W ι : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- A gap level of the model family is one of `D` when the embedding of the window moves. -/
theorem IsGapLevel.of_eigenspace_eq_map_family {D : ℝ → (V →ₗ.[ℝ] V)} {T : ℝ → (W →ₗ.[ℝ] W)}
    {σ τ a : ℝ} (c : ℝ → W →ₗ[ℝ] V) (hc : ∀ t ∈ Set.Icc σ τ, Function.Injective (c t))
    (h : ∀ t ∈ Set.Icc σ τ, ∀ μ ∈ Set.Icc (-a) a,
      eigenspace (D t) μ = (eigenspace (T t) μ).map (c t))
    (hT : IsGapLevel T σ τ a) : IsGapLevel D σ τ a := by
  have hbot : ∀ t ∈ Set.Icc σ τ, ∀ μ ∈ Set.Icc (-a) a,
      eigenspace (T t) μ = ⊥ → eigenspace (D t) μ = ⊥ := fun t ht μ hμ hTμ => by
    rw [h t ht μ hμ, hTμ, Submodule.map_bot]
  have hbot' : ∀ t ∈ Set.Icc σ τ, ∀ μ ∈ Set.Icc (-a) a,
      eigenspace (D t) μ = ⊥ → eigenspace (T t) μ = ⊥ := fun t ht μ hμ hDμ => by
    rw [h t ht μ hμ] at hDμ
    exact (Submodule.map_injective_of_injective (hc t ht)).eq_iff.mp
      (hDμ.trans (Submodule.map_bot (c t)).symm)
  have hcount : ∀ t ∈ Set.Icc σ τ, ∀ s : Set ℝ, s ⊆ Set.Icc (-a) a →
      eigenCount (D t) s = eigenCount (T t) s := fun t ht s hs =>
    eigenCount_eq_of_forall_eigenspace (c t) (hc t ht) fun μ hμ => h t ht μ (hs hμ)
  have ha : 0 < a := hT.1
  have hmema : a ∈ Set.Icc (-a) a := ⟨by linarith, le_rfl⟩
  have hmemna : -a ∈ Set.Icc (-a) a := ⟨le_rfl, by linarith⟩
  refine ⟨ha, fun t ht => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := hT.2 t ht
  refine ⟨hbot t ht a hmema e1, hbot t ht (-a) hmemna e2, ?_, fun x hx y hy hxe hye => ?_⟩
  · rw [spectralSubspace_eq_map_of_forall_eigenspace (c t) (h t ht)]
    exact LinearEquiv.finiteDimensional (Submodule.equivMapOfInjective (c t) (hc t ht) _)
  · filter_upwards [e4 x hx y hy (hbot' t ht x hx hxe) (hbot' t ht y hy hye),
      self_mem_nhdsWithin] with s hs hsI
    rw [hcount s hsI _ (Set.Icc_subset_Icc hx.1 hy.2),
      hcount t ht _ (Set.Icc_subset_Icc hx.1 hy.2), hs]

/-- **Spectral flow through a finite diagonal window, moving embedding.**  As
`SpectralFlow.isSpectralFlow_of_eigenspace_eq_map`, but the injective linear map `c t` that
carries the eigenvectors of the diagonal model `T t` to those of `D t` may depend on `t`. -/
theorem isSpectralFlow_of_eigenspace_eq_map_family [Finite ι] (c : ℝ → W →ₗ[ℝ] V)
    (b : Module.Basis ι ℝ W) (T : ℝ → Module.End ℝ W)
    (d : ℝ → ι → ℝ) (hd : ∀ t i, T t (b i) = d t i • b i) (D : ℝ → (V →ₗ.[ℝ] V)) {α β a : ℝ}
    (hc : ∀ t ∈ Set.Icc α β, Function.Injective (c t))
    (hαβ : α ≤ β) (ha : 0 < a) (hda : ∀ t ∈ Set.Icc α β, ∀ i, |d t i| < a)
    (hcont : ∀ i, ContinuousOn (fun t => d t i) (Set.Icc α β))
    (h : ∀ t ∈ Set.Icc α β, ∀ μ ∈ Set.Icc (-a) a,
      eigenspace (D t) μ = ((T t).eigenspace μ).map (c t)) :
    IsSpectralFlow D α β
      ((Set.ncard {i | 0 ≤ d β i} : ℤ) - (Set.ncard {i | 0 ≤ d α i} : ℤ)) := by
  have hW : Module.Finite ℝ W := Module.Finite.of_basis b
  have hcount : ∀ t ∈ Set.Icc α β, ∀ s : Set ℝ, s ⊆ Set.Icc (-a) a →
      eigenCount (D t) s = Set.ncard {i | d t i ∈ s} := fun t ht s hs =>
    eigenCount_eq_ncard_of_eigenspace (c t) (hc t ht) b (T t) (d t) (hd t) (D t) s
      fun μ hμ => h t ht μ (hs hμ)
  have hnn : ∀ t ∈ Set.Icc α β, {i | d t i ∈ Set.Icc 0 a} = {i | 0 ≤ d t i} := by
    intro t ht
    ext i
    have := abs_lt.mp (hda t ht i)
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, and_iff_left_iff_imp]
    exact fun _ => this.2.le
  have hα : α ∈ Set.Icc α β := ⟨le_rfl, hαβ⟩
  have hβ : β ∈ Set.Icc α β := ⟨hαβ, le_rfl⟩
  have hsub : Set.Icc 0 a ⊆ Set.Icc (-a) a := Set.Icc_subset_Icc (by linarith) le_rfl
  have hgapT : IsGapLevel (fun t => (T t).toPMap ⊤) α β a := by
    rw [isGapLevel_diagonal_iff b T (fun i t => d t i) hd hcont]
    refine ⟨ha, fun t ht => ⟨fun i hi => ?_, fun i hi => ?_, Set.toFinite _⟩⟩
    · have := hda t ht i
      rw [hi, abs_of_pos ha] at this
      exact lt_irrefl _ this
    · have := hda t ht i
      rw [hi, abs_neg, abs_of_pos ha] at this
      exact lt_irrefl _ this
  have hgap : IsGapLevel D α β a :=
    hgapT.of_eigenspace_eq_map_family c hc fun t ht μ hμ => by
      rw [h t ht μ hμ, eigenspace_toPMap]
  have key := hgap.isSpectralFlow hαβ
  rw [hcount β hβ _ hsub, hcount α hα _ hsub, hnn β hβ, hnn α hα] at key
  exact key

end SpectralFlow
