/-
The spectral gap of the principal part of the linearised operator on the flat three-torus.
-/
import Canon.Lemmas.Manifold.TorusTranslation
import Canon.Lemmas.SeibergWitten.TorusSolve

/-!
# The spectral gap of the principal part on the flat three-torus

The principal part of the linearised Seiberg-Witten operator on the flat three-torus, the
operator `∑ m, P_m ∂_m` with `P_m = SeibergWitten.torusPrincipal (Pi.single m 1)`, acts on the
Fourier mode with frequency `n` through `SeibergWitten.torusPrincipal (2 π n)`, which increases
the Euclidean square norm by at least the factor `4 π² |n|²`.  By Parseval's identity it is
bounded below by `2 π` on the functions of mean zero.

* `SeibergWitten.integrable_tripleNormSq`: the Euclidean square norm of a square integrable
  function is integrable.
* `SeibergWitten.torusPrincipalCLM`: the principal part with a fixed vector as a continuous
  linear map.
* `SeibergWitten.hasSum_tripleNormSq_cosCoeff_add_sinCoeff`: Parseval's identity for functions
  with values in triples.
* `SeibergWitten.integral_tripleNormSq_principal_ge`: the spectral gap.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten

open Manifold.FlatTorus

/-- A continuous bilinear form evaluated twice on a square integrable function is integrable. -/
theorem integrable_bilin_self {α V : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ) {F : α → V}
    (hF : MemLp F 2 ν) : Integrable (fun q => B (F q) (F q)) ν := by
  have h2 : MemLp F ((2 : ℕ) : ENNReal) ν := by
    rwa [Nat.cast_ofNat]
  have hint : Integrable (fun q => ‖B‖ * ‖F q‖ ^ 2) ν :=
    (h2.integrable_norm_pow two_ne_zero).const_mul _
  refine hint.mono' (B.aestronglyMeasurable_comp₂ hF.1 hF.1) (ae_of_all _ fun q => ?_)
  calc ‖B (F q) (F q)‖ ≤ ‖B‖ * ‖F q‖ * ‖F q‖ := B.le_opNorm₂ _ _
    _ = ‖B‖ * ‖F q‖ ^ 2 := by ring

/-- The Euclidean square norm of a square integrable function with values in triples is
integrable. -/
theorem integrable_tripleNormSq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {F : α → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ} (hF : MemLp F 2 ν) :
    Integrable (fun q => tripleNormSq (F q)) ν := by
  have h := integrable_bilin_self tripleDotCLM hF
  simpa only [tripleDotCLM_apply, tripleDot_self] using h

/-- The principal part with a fixed vector as a continuous linear map. -/
def torusPrincipalCLM (c : Fin 3 → ℝ) :
    (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ :=
  LinearMap.toContinuousLinearMap (torusPrincipalEnd c)

/-- The principal part of the zero triple vanishes. -/
theorem torusPrincipal_apply_zero (c : Fin 3 → ℝ) : torusPrincipal c 0 = 0 :=
  map_zero (torusPrincipalEnd c)

/-- The principal part with the vector `c` is the sum of the principal parts with the
coordinate vectors, applied to the multiples `c m • v`. -/
theorem sum_torusPrincipal_single_smul (c : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    ∑ m, torusPrincipal (Pi.single m 1) (c m • v) = torusPrincipal c v := by
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h02 : (0 : Fin 3) + 2 = 2 := rfl
  have h11 : (1 : Fin 3) + 1 = 2 := rfl
  have h12 : (1 : Fin 3) + 2 = 0 := rfl
  have h21 : (2 : Fin 3) + 1 = 0 := rfl
  have h22 : (2 : Fin 3) + 2 = 1 := rfl
  rw [Fin.sum_univ_three]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [torusPrincipal, Prod.fst_add, Prod.smul_fst]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  · funext k
    fin_cases k <;>
      simp [torusPrincipal, Fin.sum_univ_three, h01, h02, h11, h12, h21, h22] <;> ring
  · simp [torusPrincipal, Fin.sum_univ_three]
    ring

/-- The vector `2 π n` for a non-zero integer vector `n` has square length at least `4 π²`. -/
theorem four_mul_pi_sq_le_sq_two_pi_mul (n : Fin 3 → ℤ) (hn : n ≠ 0) :
    4 * Real.pi ^ 2 ≤
      (2 * Real.pi * n 0) ^ 2 + (2 * Real.pi * n 1) ^ 2 + (2 * Real.pi * n 2) ^ 2 := by
  have hsum : (1 : ℤ) ≤ n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by
    by_contra hcon
    have h0 := sq_nonneg (n 0)
    have h1 := sq_nonneg (n 1)
    have h2 := sq_nonneg (n 2)
    have e0 : n 0 ^ 2 = 0 := by omega
    have e1 : n 1 ^ 2 = 0 := by omega
    have e2 : n 2 ^ 2 = 0 := by omega
    apply hn
    funext j
    fin_cases j
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp e0
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp e1
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp e2
  have hsumR : (1 : ℝ) ≤ (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 + (n 2 : ℝ) ^ 2 := by
    exact_mod_cast hsum
  nlinarith [sq_nonneg Real.pi]

/-- The Euclidean square norm of a triple is twice the sum of the squares of its adapted
coordinates. -/
theorem tripleNormSq_eq_two_mul_sum_sq (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    tripleNormSq v = 2 * ∑ j, tripleCoord v j ^ 2 := by
  simp only [tripleNormSq, tripleCoord, Fin.sum_univ_eight, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]
  simp
  ring

/-- **Parseval's identity** for triples: the sum of the Euclidean square norms of the cosine
and sine coefficients of a square integrable function on the flat three-torus is the integral
of its Euclidean square norm. -/
theorem hasSum_tripleNormSq_cosCoeff_add_sinCoeff {H : FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    (hH : MemLp H 2 (haar 3)) :
    HasSum (fun n : Fin 3 → ℤ => tripleNormSq (cosCoeff n H) + tripleNormSq (sinCoeff n H))
      (∫ q, tripleNormSq (H q) ∂haar 3) := by
  let L : Fin 8 → (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →L[ℝ] ℝ := fun j =>
    LinearMap.toContinuousLinearMap ((LinearMap.proj j).comp tripleCoord.toLinearMap)
  have hL : ∀ j v, L j v = tripleCoord v j := fun j v => rfl
  have hmem : ∀ j, MemLp (fun q => L j (H q)) 2 (haar 3) := fun j => (L j).comp_memLp' hH
  have h1 : ∀ j, HasSum
      (fun n : Fin 3 → ℤ => L j (cosCoeff n H) ^ 2 + L j (sinCoeff n H) ^ 2)
      (∫ q, L j (H q) ^ 2 ∂haar 3) := by
    intro j
    have h := hasSum_sq_cosCoeff_add_sinCoeff (hmem j)
    simpa only [cosCoeff_clm_comp (L j) hH, sinCoeff_clm_comp (L j) hH] using h
  have h2 := (hasSum_sum fun j (_ : j ∈ Finset.univ) => h1 j).mul_left 2
  have e1 : (fun n : Fin 3 → ℤ =>
      2 * ∑ j, (L j (cosCoeff n H) ^ 2 + L j (sinCoeff n H) ^ 2)) =
      fun n => tripleNormSq (cosCoeff n H) + tripleNormSq (sinCoeff n H) := by
    funext n
    rw [tripleNormSq_eq_two_mul_sum_sq, tripleNormSq_eq_two_mul_sum_sq, Finset.sum_add_distrib,
      mul_add]
    simp only [hL]
  have e2 : 2 * ∑ j, ∫ q, L j (H q) ^ 2 ∂haar 3 = ∫ q, tripleNormSq (H q) ∂haar 3 := by
    rw [← integral_finsetSum _ fun j _ => (hmem j).integrable_sq, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [tripleNormSq_eq_two_mul_sum_sq, hL]
  rw [e1, e2] at h2
  exact h2

/-- **The spectral gap of the principal part.**  For a square integrable function `G` on the
flat three-torus with square integrable weak derivatives `dG m` and with mean zero, the square
norm of the principal part is at least `4 π²` times the square norm of `G`. -/
theorem integral_tripleNormSq_principal_ge
    {G : FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ} {dG : Fin 3 → FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    (hG : MemLp G 2 (haar 3)) (hdG : ∀ m, MemLp (dG m) 2 (haar 3))
    (h : ∀ m, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) m G (dG m))
    (h0 : ∫ q, G q ∂haar 3 = 0) :
    4 * Real.pi ^ 2 * ∫ q, tripleNormSq (G q) ∂haar 3 ≤
      ∫ q, tripleNormSq (∑ m, torusPrincipal (Pi.single m 1) (dG m q)) ∂haar 3 := by
  let T : Fin 3 → (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ := fun m =>
    torusPrincipalCLM (Pi.single m 1)
  have hT : ∀ m v, T m v = torusPrincipal (Pi.single m 1) v := fun m v => rfl
  have hA : ∀ m, MemLp (fun q => T m (dG m q)) 2 (haar 3) := fun m => (T m).comp_memLp' (hdG m)
  have hA01 : MemLp (fun q => T 0 (dG 0 q) + T 1 (dG 1 q)) 2 (haar 3) := (hA 0).add (hA 1)
  have hPe : (fun q => ∑ m, torusPrincipal (Pi.single m 1) (dG m q)) =
      fun q => T 0 (dG 0 q) + T 1 (dG 1 q) + T 2 (dG 2 q) := by
    funext q
    simp only [Fin.sum_univ_three, hT]
  have hPmem : MemLp (fun q => ∑ m, torusPrincipal (Pi.single m 1) (dG m q)) 2 (haar 3) := by
    rw [hPe]
    exact hA01.add (hA 2)
  have hcos : ∀ n : Fin 3 → ℤ,
      cosCoeff n (fun q => ∑ m, torusPrincipal (Pi.single m 1) (dG m q)) =
        torusPrincipal (fun i => 2 * Real.pi * n i) (sinCoeff n G) := by
    intro n
    rw [hPe, cosCoeff_add hA01 (hA 2), cosCoeff_add (hA 0) (hA 1),
      cosCoeff_clm_comp (T 0) (hdG 0), cosCoeff_clm_comp (T 1) (hdG 1),
      cosCoeff_clm_comp (T 2) (hdG 2), cosCoeff_of_isWeakFrameDeriv (h 0),
      cosCoeff_of_isWeakFrameDeriv (h 1), cosCoeff_of_isWeakFrameDeriv (h 2),
      ← sum_torusPrincipal_single_smul, Fin.sum_univ_three]
    simp only [hT]
  have hsin : ∀ n : Fin 3 → ℤ,
      sinCoeff n (fun q => ∑ m, torusPrincipal (Pi.single m 1) (dG m q)) =
        -torusPrincipal (fun i => 2 * Real.pi * n i) (cosCoeff n G) := by
    intro n
    rw [hPe, sinCoeff_add hA01 (hA 2), sinCoeff_add (hA 0) (hA 1),
      sinCoeff_clm_comp (T 0) (hdG 0), sinCoeff_clm_comp (T 1) (hdG 1),
      sinCoeff_clm_comp (T 2) (hdG 2), sinCoeff_of_isWeakFrameDeriv (h 0),
      sinCoeff_of_isWeakFrameDeriv (h 1), sinCoeff_of_isWeakFrameDeriv (h 2),
      ← sum_torusPrincipal_single_smul, Fin.sum_univ_three]
    simp only [hT, torusPrincipal_neg, neg_add]
  refine hasSum_le (fun n => ?_)
    ((hasSum_tripleNormSq_cosCoeff_add_sinCoeff hG).mul_left (4 * Real.pi ^ 2))
    (hasSum_tripleNormSq_cosCoeff_add_sinCoeff hPmem)
  rw [hcos, hsin, tripleNormSq_neg, tripleNormSq_torusPrincipal, tripleNormSq_torusPrincipal]
  by_cases hn : n = 0
  · subst hn
    have hz : tripleNormSq (0 : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) = 0 := by simp [tripleNormSq]
    rw [cosCoeff_zero, sinCoeff_zero, h0, hz]
    simp
  · have hc := four_mul_pi_sq_le_sq_two_pi_mul n hn
    have p1 := tripleNormSq_nonneg (cosCoeff n G)
    have p2 := tripleNormSq_nonneg (sinCoeff n G)
    have p3 := mul_nonneg (sub_nonneg.2 hc) (add_nonneg p1 p2)
    have p4 : (0 : ℝ) ≤
        (2 * Real.pi * n 0) ^ 2 + (2 * Real.pi * n 1) ^ 2 + (2 * Real.pi * n 2) ^ 2 := by
      positivity
    have p5 := mul_nonneg p4 (sq_nonneg (sinCoeff n G).2.2)
    have p6 := mul_nonneg p4 (sq_nonneg (cosCoeff n G).2.2)
    have p7 := sq_nonneg (2 * Real.pi * n 0 * (sinCoeff n G).2.1 0 +
      2 * Real.pi * n 1 * (sinCoeff n G).2.1 1 + 2 * Real.pi * n 2 * (sinCoeff n G).2.1 2)
    have p8 := sq_nonneg (2 * Real.pi * n 0 * (cosCoeff n G).2.1 0 +
      2 * Real.pi * n 1 * (cosCoeff n G).2.1 1 + 2 * Real.pi * n 2 * (cosCoeff n G).2.1 2)
    linarith

end SeibergWitten
