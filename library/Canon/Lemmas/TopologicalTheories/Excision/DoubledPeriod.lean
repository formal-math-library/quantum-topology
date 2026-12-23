/-
Sobolev norms of functions with periods two on the coordinate space.
-/
import Canon.TopologicalTheories.Excision.Cobordism
import Canon.Lemmas.Analysis.EllipticTorus.SobolevIntegrals
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Sobolev norms of functions with periods two

Over compact sets the Sobolev norms of a smooth function with periods two are comparable to those of
the Fourier coefficients of the function with the coordinates halved.

## Main results

* `EllipticTorus.exists_normSq_le`, `EllipticTorus.exists_le_normSq`: the two estimates.
* `EllipticTorus.exists_enorm_iteratedFDeriv_le_sobNorm`: Sobolev's inequality.
-/

open scoped ContDiff ENNReal
open Set MeasureTheory InstantonWeb
open FarTopology.Excision (normSq)

noncomputable section

namespace EllipticTorus

/-- The derivatives of a function between two linear maps. -/
private theorem enorm_iteratedFDeriv_comp_le {A B F F' : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : B → F} (hf : ContDiff ℝ ∞ f)
    (L : A →L[ℝ] B) (R : F →L[ℝ] F') (j : ℕ) (z : A) :
    ‖iteratedFDeriv ℝ j (fun z => R (f (L z))) z‖ₑ ≤
      ‖R‖ₑ * ‖L‖ₑ ^ j * ‖iteratedFDeriv ℝ j f (L z)‖ₑ := by
  have h1 : ‖iteratedFDeriv ℝ j (fun z => R (f (L z))) z‖ ≤ ‖R‖ * ‖iteratedFDeriv ℝ j (f ∘ L) z‖ :=
    R.norm_iteratedFDeriv_comp_left (f := f ∘ L) (hf.comp L.contDiff).contDiffAt
      (by exact_mod_cast le_top)
  have h2 : ‖iteratedFDeriv ℝ j (f ∘ L) z‖ ≤ ‖iteratedFDeriv ℝ j f (L z)‖ * ‖L‖ ^ j := by
    rw [L.iteratedFDeriv_comp_right hf z (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
  rw [mul_assoc, mul_comm (‖L‖ ^ j)]
  gcongr

/-- The integrals of the squares of the derivatives in linear coordinates. -/
private theorem exists_setLIntegral_sq_le {A B F F' : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [MeasurableSpace B]
    [BorelSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (μ : Measure A) [μ.IsAddHaarMeasure] (ν : Measure B) [ν.IsAddHaarMeasure]
    (L : A ≃L[ℝ] B) (R : F →L[ℝ] F') (j : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (S : Set A) (f : B → F), ContDiff ℝ ∞ f →
      ∫⁻ z in S, ‖iteratedFDeriv ℝ j (fun z => R (f (L z))) z‖ₑ ^ 2 ∂μ ≤
        K * ∫⁻ y in L '' S, ‖iteratedFDeriv ℝ j f y‖ₑ ^ 2 ∂ν := by
  have : (μ.map L).IsAddHaarMeasure := L.isAddHaarMeasure_map μ
  have h := Measure.isAddLeftInvariant_eq_smul (μ.map L) ν
  generalize (μ.map L).addHaarScalarFactor ν = c at h
  have e : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  refine ⟨(‖R‖ₑ * ‖(L : A →L[ℝ] B)‖ₑ ^ j) ^ 2 * c, by finiteness, fun S f hf => ?_⟩
  generalize ha : ‖R‖ₑ * ‖(L : A →L[ℝ] B)‖ₑ ^ j = a
  have ha' : a ≠ ⊤ := by rw [← ha]; finiteness
  calc ∫⁻ z in S, ‖iteratedFDeriv ℝ j (fun z => R (f (L z))) z‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ z in S, a ^ 2 * ‖iteratedFDeriv ℝ j f (L z)‖ₑ ^ 2 ∂μ := by
        refine lintegral_mono fun z => ?_
        rw [← mul_pow, ← ha]
        exact pow_le_pow_left' (enorm_iteratedFDeriv_comp_le hf (L : A →L[ℝ] B) R j z) 2
    _ = a ^ 2 * ∫⁻ z in S, ‖iteratedFDeriv ℝ j f (L z)‖ₑ ^ 2 ∂μ :=
        lintegral_const_mul' _ _ (by finiteness)
    _ = a ^ 2 * (c * ∫⁻ y in L '' S, ‖iteratedFDeriv ℝ j f y‖ₑ ^ 2 ∂ν) := by
        rw [(⟨e.measurable, rfl⟩ : MeasurePreserving L μ (μ.map L)).setLIntegral_comp_emb e
          (fun y => ‖iteratedFDeriv ℝ j f y‖ₑ ^ 2), h, Measure.restrict_smul,
          lintegral_smul_measure]
        rfl
    _ = a ^ 2 * c * ∫⁻ y in L '' S, ‖iteratedFDeriv ℝ j f y‖ₑ ^ 2 ∂ν := (mul_assoc _ _ _).symm

/-- The coordinates, halved. -/
private def halve : Coord 4 ≃L[ℝ] (Fin 4 → ℝ) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).trans
    (LinearEquiv.smulOfNeZero ℝ (Fin 4 → ℝ) (2 : ℝ)⁻¹ (by simp)).toContinuousLinearEquiv

private theorem two_smul_halve (z : Coord 4) : (2 : ℝ) • halve z = z.ofLp := by
  simp [halve, smul_smul, PiLp.coe_continuousLinearEquiv]

private theorem normSq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ)
    (C : Set (Coord 4)) (v : Coord 4 → F) :
    normSq 0 k C v = ∑ j ∈ Finset.range (k + 1), ∫⁻ z in C, ‖iteratedFDeriv ℝ j v z‖ₑ ^ 2 := by
  simp [normSq]

/-- A component has the smaller norm. -/
theorem normSq_apply_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ)
    (C : Set (Coord 4)) {u : Coord 4 → Fin 4 → F} (hu : ContDiff ℝ ∞ u) (j : Fin 4) :
    normSq 0 k C (fun z => u z j) ≤ normSq 0 k C u := by
  simp only [normSq_zero]
  gcongr with i _ z
  have h : ‖(ContinuousLinearMap.proj j : (Fin 4 → F) →L[ℝ] F)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa using norm_le_pi_norm v j
  exact enorm_le_iff_norm_le.2 (((ContinuousLinearMap.proj j : (Fin 4 → F) →L[ℝ]
    F).norm_iteratedFDeriv_comp_left hu.contDiffAt (by exact_mod_cast le_top)).trans
      (mul_le_of_le_one_left (norm_nonneg _) h))

/-- The norm of a quadruple is bounded by those of the components. -/
theorem normSq_le_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ)
    (C : Set (Coord 4)) {u : Coord 4 → Fin 4 → F} (hu : ContDiff ℝ ∞ u) :
    normSq 0 k C u ≤ 4 * ∑ j, normSq 0 k C (fun z => u z j) := by
  have hd (j : Fin 4) : ContDiff ℝ ∞ fun z => u z j := contDiff_pi.1 hu j
  let T (j : Fin 4) : F →L[ℝ] Fin 4 → F := ContinuousLinearMap.single ℝ (fun _ => F) j
  have hT (j : Fin 4) : ‖T j‖ ≤ 1 := (T j).opNorm_le_bound zero_le_one fun v => by
    simp [T, Pi.norm_single]
  have h1 (i : ℕ) (z : Coord 4) :
      ‖iteratedFDeriv ℝ i u z‖ₑ ≤ ∑ j, ‖iteratedFDeriv ℝ i (fun z => u z j) z‖ₑ := by
    have e : u = fun z => ∑ j, T j (u z j) := funext fun z => by
      simp [T, Finset.univ_sum_single]
    have hs (j : Fin 4) : ContDiff ℝ ∞ fun z => T j (u z j) := (T j).contDiff.comp (hd j)
    rw [congrArg (fun g => ‖iteratedFDeriv ℝ i g z‖ₑ) e,
      iteratedFDeriv_sum fun j _ => (hs j).of_le (by exact_mod_cast le_top), Finset.sum_apply]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    simp only [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (((T j).norm_iteratedFDeriv_comp_left (f := fun z => u z j)
      (hd j).contDiffAt (by exact_mod_cast le_top)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hT j)))
  simp only [normSq_zero]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc ∫⁻ z in C, ‖iteratedFDeriv ℝ i u z‖ₑ ^ 2
      ≤ ∫⁻ z in C, 4 * ∑ j, ‖iteratedFDeriv ℝ i (fun z => u z j) z‖ₑ ^ 2 :=
        lintegral_mono fun z => (pow_le_pow_left' (h1 i z) 2).trans
          ((sq_sum_le_card_mul _ _).trans_eq (by simp))
    _ = _ := by
        rw [lintegral_const_mul' _ _ (by finiteness), lintegral_finsetSum]
        exact fun j _ => ((hd j).continuous_iteratedFDeriv
          (by exact_mod_cast le_top)).enorm.measurable.pow_const 2

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The norm over a compact set is bounded by that of the Fourier coefficients. -/
theorem exists_normSq_le (k : ℕ) {C : Set (Coord 4)} (hC : IsCompact C) (T : V →L[ℝ] E)
    (R : E →L[ℝ] V) (hR : ∀ v, R (T v) = v) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f : (Fin 4 → ℝ) → V,
      IsPeriodic (fun y => f ((2 : ℝ) • y)) → ContDiff ℝ ∞ f →
        normSq 0 k C (fun z => f z.ofLp) ≤
          K * sobNorm k (coeff fun y => T (f ((2 : ℝ) • y))) ^ 2 := by
  choose c hc hL using exists_setLIntegral_sq_le volume volume halve R
  obtain ⟨N, hN⟩ := exists_setLIntegral_le (hC.image halve.continuous).isBounded
  choose D hD hD' using exists_lintegral_sq_le (ι := Fin 4) (E := E)
  refine ⟨∑ j ∈ Finset.range (k + 1), c j * (N * D j), ENNReal.sum_ne_top.2 fun j _ => by
    have := hc j; have := hD j; finiteness, fun f hf hd => ?_⟩
  have h2 : (fun z : Coord 4 => f z.ofLp) = fun z => R (T (f ((2 : ℝ) • halve z))) := by
    funext z
    rw [hR, two_smul_halve]
  rw [normSq_zero, h2, Finset.sum_mul]
  have key (h : (Fin 4 → ℝ) → E) (hp : IsPeriodic h) (hh : ContDiff ℝ ∞ h) {j : ℕ} (hj : j ≤ k) :
      ∫⁻ z in C, ‖iteratedFDeriv ℝ j (fun z => R (h (halve z))) z‖ₑ ^ 2 ≤
        c j * (N * D j) * sobNorm k (coeff h) ^ 2 := by
    refine (hL j C h hh).trans ?_
    rw [mul_assoc, mul_assoc]
    gcongr
    refine (hN _ fun x n => ?_).trans ?_
    · rw [← iteratedFDeriv_comp_add_right, show (fun y => h (y + fun i => (n i : ℝ))) = h from
        funext fun y => hp y n]
    · gcongr
      refine (hD' j h hp hh).trans ?_
      gcongr
      exact sobNorm_mono (by exact_mod_cast hj) _
  exact Finset.sum_le_sum fun j hj => key _ (hf.comp T)
    (T.contDiff.comp (hd.comp (contDiff_id.const_smul _))) (Finset.mem_range_succ_iff.1 hj)

/-- The norm of the Fourier coefficients is bounded by that over a compact set. -/
theorem exists_le_normSq (k : ℕ) (T : V →L[ℝ] E) : ∃ C : Set (Coord 4), IsCompact C ∧
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f : (Fin 4 → ℝ) → V,
      IsPeriodic (fun y => f ((2 : ℝ) • y)) → ContDiff ℝ ∞ f →
        sobNorm k (coeff fun y => T (f ((2 : ℝ) • y))) ^ 2 ≤
          K * normSq 0 k C (fun z => f z.ofLp) := by
  choose c hc hL using exists_setLIntegral_sq_le volume volume halve.symm T
  obtain ⟨D, hD, hD'⟩ := exists_sobNorm_sq_le (ι := Fin 4) (E := E) k
  refine ⟨halve.symm '' Icc 0 1, isCompact_Icc.image halve.symm.continuous,
    D * ∑ j ∈ Finset.range (k + 1), c j, ENNReal.mul_ne_top hD (ENNReal.sum_ne_top.2 fun j _ =>
      hc j), fun f hf hd => ?_⟩
  have h2 : (fun y => T (f ((2 : ℝ) • y))) = fun y => T (f (halve.symm y).ofLp) := by
    funext y
    rw [← two_smul_halve, halve.apply_symm_apply]
  refine (hD' _ (hf.comp T) (T.contDiff.comp (hd.comp (contDiff_id.const_smul _)))).trans ?_
  rw [h2, mul_assoc, Finset.sum_mul]
  gcongr with j hj
  have h3 : ContDiff ℝ ∞ fun z : Coord 4 => f z.ofLp :=
    hd.comp (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).contDiff
  refine (lintegral_mono_set unitCube_subset_Icc).trans ((hL j _ _ h3).trans ?_)
  rw [normSq_zero]
  gcongr
  exact Finset.single_le_sum (f := fun j => ∫⁻ z in halve.symm '' Icc 0 1,
    ‖iteratedFDeriv ℝ j (fun z : Coord 4 => f z.ofLp) z‖ₑ ^ 2) (fun _ _ => zero_le) hj

/-- **Sobolev's inequality** for the derivatives of a smooth function with periods two. -/
theorem exists_enorm_iteratedFDeriv_le_sobNorm (j : ℕ) (T : V →L[ℝ] E) (R : E →L[ℝ] V)
    (hR : ∀ v, R (T v) = v) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f : (Fin 4 → ℝ) → V,
      IsPeriodic (fun y => f ((2 : ℝ) • y)) → ContDiff ℝ ∞ f → ∀ x,
        ‖iteratedFDeriv ℝ j f x‖ₑ ≤ K * sobNorm (j + 4) (coeff fun y => T (f ((2 : ℝ) • y))) := by
  obtain ⟨D, hD, hD'⟩ := exists_enorm_iteratedFDeriv_le (ι := Fin 4) (E := E) j
  let L : (Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ := (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ _
  refine ⟨‖R‖ₑ * ‖L‖ₑ ^ j * D, by finiteness, fun f hf hd x => ?_⟩
  have h1 : ContDiff ℝ ∞ fun y => T (f ((2 : ℝ) • y)) :=
    T.contDiff.comp (hd.comp (contDiff_id.const_smul _))
  have h2 : f = fun x => R (T (f ((2 : ℝ) • L x))) := by
    funext x
    simp [hR, L, smul_smul]
  have h3 := enorm_iteratedFDeriv_comp_le h1 L R j x
  rw [← h2] at h3
  refine h3.trans ?_
  rw [mul_assoc _ D]
  gcongr
  exact hD' _ (hf.comp T) h1 _

end EllipticTorus
