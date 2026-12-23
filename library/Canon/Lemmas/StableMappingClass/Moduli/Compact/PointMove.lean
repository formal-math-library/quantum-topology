/-
Almost conformal maps of the plane moving finitely many points.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.NearlyWithin
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Moving finitely many points of the plane

Finitely many points of the plane that move a little are carried along by a diffeomorphism that
is a translation near each of them, the identity away from them, and almost conformal.  With it
coverings whose branch values converge become coverings with fixed branch values.

## Main results

* `StableMappingClass.Moduli.hasDilatationLE_add`: the dilatation of a perturbed identity.
* `StableMappingClass.Moduli.exists_pointMove`: the map.
-/

open Function Set Metric Topology
open scoped Manifold ContDiff NNReal

noncomputable section

namespace StableMappingClass.Moduli

/-- The identity perturbed by a map with derivative at most `κ < 1` has dilatation at most
`κ / (1 - κ)`. -/
theorem hasDilatationLE_add {u : ℂ → ℂ} (hu : Differentiable ℝ u) {κ : ℝ}
    (hκ : ∀ w, ‖fderiv ℝ u w‖ ≤ κ) (h1 : κ < 1) :
    HasDilatationLE (fun w => w + u w) univ (κ / (1 - κ)) := by
  intro x _ L hL
  obtain rfl : L = ContinuousLinearMap.id ℝ ℂ + fderiv ℝ u x := by
    rw [hL, mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id x).add (hu x).hasFDerivAt).fderiv
  set A := fderiv ℝ u x
  have hA : ∀ v, ‖A v‖ ≤ κ * ‖v‖ := fun v =>
    (A.le_opNorm v).trans (mul_le_mul_of_nonneg_right (hκ x) (norm_nonneg v))
  have hinj : Injective (ContinuousLinearMap.id ℝ ℂ + A) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : v = -A v := by simpa [eq_neg_iff_add_eq_zero] using hv
    have : ‖v‖ ≤ κ * ‖v‖ := by
      conv_lhs => rw [hv', norm_neg]
      exact hA v
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg v])
  refine ⟨⟨hinj, LinearMap.surjective_of_injective
    (f := ((ContinuousLinearMap.id ℝ ℂ + A) : ℂ →ₗ[ℝ] ℂ)) hinj⟩, ?_⟩
  have hA1 := hA 1
  have hAI := hA Complex.I
  rw [norm_one, mul_one] at hA1
  rw [Complex.norm_I, mul_one] at hAI
  have e1 : (ContinuousLinearMap.id ℝ ℂ + A) 1 +
      Complex.I * (ContinuousLinearMap.id ℝ ℂ + A) Complex.I = A 1 + Complex.I * A Complex.I := by
    simp [mul_add, Complex.I_mul_I]
    ring
  have e2 : (ContinuousLinearMap.id ℝ ℂ + A) 1 -
      Complex.I * (ContinuousLinearMap.id ℝ ℂ + A) Complex.I =
      2 + (A 1 - Complex.I * A Complex.I) := by
    simp [mul_add, Complex.I_mul_I]
    ring
  rw [e1, e2]
  have hI : ‖Complex.I * A Complex.I‖ ≤ κ := by rwa [norm_mul, Complex.norm_I, one_mul]
  have hlo : 2 * (1 - κ) ≤ ‖2 + (A 1 - Complex.I * A Complex.I)‖ := by
    have := norm_sub_norm_le (2 : ℂ) (-(A 1 - Complex.I * A Complex.I))
    rw [norm_neg, sub_neg_eq_add, Complex.norm_two] at this
    linarith [norm_sub_le (A 1) (Complex.I * A Complex.I)]
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans hA1
  refine (norm_add_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hlo (div_nonneg hκ0 (sub_nonneg.2 h1.le))))
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 h1)]
  nlinarith

/-- **Moving finitely many points.**  Round points `p i` with disjoint discs of radius `2η` there
is a rule `T` that extends every small displacement of the points to a diffeomorphism which
translates the discs of radius `η` and fixes what is outside those of radius `2η`; for every `ε`
there is a `δ` such that displacements of at most `δ` give dilatation at most `ε`. -/
theorem exists_pointMove {ι : Type*} [Finite ι] (p : ι → ℂ) {η : ℝ} (hη : 0 < η)
    (hp : Pairwise (Disjoint on fun i => closedBall (p i) (2 * η))) :
    ∃ T : (ι → ℂ) → ℂ → ℂ, ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ c : ι → ℂ, (∀ i, ‖c i - p i‖ ≤ δ) →
      ∃ τ : ℂ ≃ₜ ℂ, ⇑τ = T c ∧ ContDiff ℝ ∞ τ ∧ HasDilatationLE τ univ ε ∧
        (∀ i, ∀ w ∈ closedBall (p i) η, τ w = w + (c i - p i)) ∧
        (∀ w, (∀ i, 2 * η ≤ ‖w - p i‖) → τ w = w) ∧ ∀ w, ‖τ w - w‖ ≤ ε := by
  classical
  have := Fintype.ofFinite ι
  let b : ∀ i, ContDiffBump (p i) := fun i =>
    { rIn := η, rOut := 2 * η, rIn_pos := hη, rIn_lt_rOut := by linarith }
  refine ⟨fun c w => w + ∑ i, (b i w) • (c i - p i), fun ε hε => ?_⟩
  have hbd : ∀ i, ∃ M, 0 ≤ M ∧ ∀ w, ‖fderiv ℝ (b i) w‖ ≤ M := fun i => by
    obtain ⟨M, hM⟩ := ((b i).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
      ((b i).contDiff.continuous_fderiv (n := 1) (by simp))
    exact ⟨max M 0, le_max_right _ _, fun w => (hM w).trans (le_max_left _ _)⟩
  choose M hM0 hM using hbd
  set S := ∑ i, M i + Fintype.card ι with hS
  have hS0 : 0 ≤ S := add_nonneg (Finset.sum_nonneg fun i _ => hM0 i) (Nat.cast_nonneg _)
  set δ := min ε 1 / (4 * (S + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun c hc => ?_⟩
  let u : ℂ → ℂ := fun w => ∑ i, (b i w) • (c i - p i)
  have hu : ContDiff ℝ ∞ u :=
    ContDiff.sum fun i _ => (b i).contDiff.smul contDiff_const
  have hud : ∀ w, HasFDerivAt u
      (∑ i, (fderiv ℝ (b i) w).smulRight (c i - p i)) w := fun w =>
    HasFDerivAt.fun_sum fun i _ =>
      (((b i).contDiff (n := 1)).differentiable one_ne_zero w).hasFDerivAt.smul_const _
  set κ := δ * S with hκdef
  have hκle : κ ≤ min ε 1 / 4 := by
    rw [hκdef, hδdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [lt_min hε one_pos]
  have hκ : ∀ w, ‖fderiv ℝ u w‖ ≤ κ := fun w => by
    rw [(hud w).fderiv]
    refine (norm_sum_le _ _).trans
      (le_trans (b := ∑ i, M i * δ) (Finset.sum_le_sum fun i _ => ?_) ?_)
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul (hM i w) (hc i) (norm_nonneg _) (hM0 i)
    · rw [← Finset.sum_mul, hκdef, mul_comm δ]
      have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_right (by rw [hS]; linarith) hδ.le
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ < 1 := by linarith [min_le_right ε 1]
  have hlip : LipschitzWith ⟨κ, hκ0⟩ u :=
    lipschitzWith_of_nnnorm_fderiv_le (hu.differentiable (by simp)) fun w => hκ w
  have happ : ApproximatesLinearOn (fun w => w + u w)
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) univ ⟨κ, hκ0⟩ := by
    intro x _ y _
    simpa [add_sub_add_comm, add_sub_cancel_left] using hlip.norm_sub_le x y
  have hc' : Subsingleton ℂ ∨
      (⟨κ, hκ0⟩ : ℝ≥0) < ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    refine Or.inr (NNReal.coe_lt_coe.1 ?_)
    rw [NNReal.coe_inv, coe_nnnorm]
    simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
      ContinuousLinearMap.norm_id, inv_one]
    exact hκ1
  refine ⟨happ.toHomeomorph _ hc', rfl, contDiff_id.add hu, ?_, fun i w hw => ?_, fun w hw => ?_,
    fun w => ?_⟩
  · refine (hasDilatationLE_add (hu.differentiable (by simp)) hκ hκ1).mono subset_rfl ?_
    rw [div_le_iff₀ (sub_pos.2 hκ1)]
    nlinarith [min_le_left ε 1, min_le_right ε 1]
  · change w + u w = _
    congr 1
    simp only [u]
    rw [Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h,
      (b i).one_of_mem_closedBall hw, one_smul]
    rw [(b j).zero_of_le_dist, zero_smul]
    by_contra! h
    exact disjoint_left.1 (hp hj) (mem_closedBall.2 h.le)
      (closedBall_subset_closedBall (by linarith) hw)
  · change w + u w = w
    simp only [u, add_eq_left]
    exact Finset.sum_eq_zero fun i _ => by
      rw [(b i).zero_of_le_dist (by rw [dist_eq_norm]; exact hw i), zero_smul]
  · change ‖w + u w - w‖ ≤ ε
    rw [add_sub_cancel_left]
    refine (norm_sum_le _ _).trans
      (le_trans (b := ∑ _i : ι, δ) (Finset.sum_le_sum fun i _ => ?_) ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (b i).nonneg]
      exact (mul_le_mul (b i).le_one (hc i) (norm_nonneg _) zero_le_one).trans_eq (one_mul δ)
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have : (Fintype.card ι : ℝ) * δ ≤ κ := by
        rw [hκdef, mul_comm δ]
        have hn : 0 ≤ ∑ i, M i := Finset.sum_nonneg fun i _ => hM0 i
        exact mul_le_mul_of_nonneg_right (by rw [hS]; linarith) hδ.le
      linarith [min_le_left ε 1]

end StableMappingClass.Moduli
