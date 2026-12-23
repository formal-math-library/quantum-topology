/-
The blow-up map of configurations in a Euclidean space.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogStates
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The blow-up map of configurations

At distinct points the scales of the clusters are positive, so the blow-up map and the logarithms
of the scales are smooth.  The normalised position of a cluster is invariant under dilation, so
its derivative is bounded on velocities which are a dilation of the cluster up to an error of the
size of the cluster.

## Main results

* `QuantisationTheory.BVBFV.contDiffAt_blowupMap`: smoothness at distinct points.
* `QuantisationTheory.BVBFV.norm_fderiv_blowupMap_snd_le`: the bound on velocities.
* `QuantisationTheory.BVBFV.norm_blowupMap_le`: the image is bounded.
-/

open scoped ContDiff RealInnerProductSpace
open FieldTheoryResults.BVBFV Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {D m : ℕ}

/-- The positions of the points of `S` relative to their mean, as a vector of the product with its
Euclidean norm, linearly in the positions. -/
def clusterCLM (S : Finset (Fin m)) :
    (Fin m → EuclideanSpace ℝ (Fin D)) →L[ℝ] PiLp 2 fun _ : Fin m => EuclideanSpace ℝ (Fin D) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin m => EuclideanSpace ℝ (Fin D)).symm
    |>.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i => if i ∈ S then
        ContinuousLinearMap.proj i - (S.card : ℝ)⁻¹ • ∑ j ∈ S, ContinuousLinearMap.proj j
      else 0)

theorem clusterCLM_apply (S : Finset (Fin m)) (x : Fin m → EuclideanSpace ℝ (Fin D)) (i : Fin m) :
    clusterCLM S x i = centredPositions x S i := by
  by_cases h : i ∈ S <;> simp [clusterCLM, centredPositions, h]

/-- The scale is the norm of the relative positions. -/
theorem clusterScale_eq_norm (S : Finset (Fin m)) (x : Fin m → EuclideanSpace ℝ (Fin D)) :
    clusterScale x S = ‖clusterCLM S x‖ := by
  rw [clusterScale, PiLp.norm_eq_of_L2]
  simp [clusterCLM_apply]

/-- A set of at most one point has no relative positions. -/
theorem clusterCLM_eq_zero_of_card_le_one {S : Finset (Fin m)} (h : S.card ≤ 1) :
    clusterCLM (D := D) S = 0 := by
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
  rw [clusterCLM_apply]
  by_cases hi : i ∈ S
  · have hS : S = {i} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hi, fun j hj => Finset.card_le_one.1 h j hj i hi⟩
    simp [centredPositions, hS]
  · simp [centredPositions, hi]

/-- Two points of a cluster differ by twice the scale at most. -/
theorem norm_sub_le_two_mul_clusterScale {S : Finset (Fin m)}
    (x : Fin m → EuclideanSpace ℝ (Fin D)) {p q : Fin m} (hp : p ∈ S) (hq : q ∈ S) :
    ‖x p - x q‖ ≤ 2 * clusterScale x S := by
  have e : x p - x q = clusterCLM S x p - clusterCLM S x q := by
    simp [clusterCLM_apply, centredPositions, hp, hq]
  rw [e, clusterScale_eq_norm, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (PiLp.norm_apply_le _ p) (PiLp.norm_apply_le _ q))

/-- The scale of at least two distinct points is positive. -/
theorem clusterScale_pos {S : Finset (Fin m)} (hS : 2 ≤ S.card)
    {x : Fin m → EuclideanSpace ℝ (Fin D)} (hx : Injective x) : 0 < clusterScale x S := by
  obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.1 hS
  exact pos_of_mul_pos_right ((norm_pos_iff.2 (sub_ne_zero.2 (hx.ne hne))).trans_le
    (norm_sub_le_two_mul_clusterScale x hp hq)) zero_le_two

/-- The normalised position of a cluster, with values in the product with its Euclidean norm. -/
def clusterDirection (S : Finset (Fin m)) (x : Fin m → EuclideanSpace ℝ (Fin D)) :
    PiLp 2 fun _ : Fin m => EuclideanSpace ℝ (Fin D) :=
  ‖clusterCLM S x‖⁻¹ • clusterCLM S x

theorem blowupMap_snd_apply (x : Fin m → EuclideanSpace ℝ (Fin D)) (S : Finset (Fin m))
    (i : Fin m) : (blowupMap x).2 S i = clusterDirection S x i := by
  simp [blowupMap, clusterDirection, clusterScale_eq_norm, clusterCLM_apply]

/-- The normalised position is smooth at distinct points. -/
theorem contDiffAt_clusterDirection (S : Finset (Fin m)) {x : Fin m → EuclideanSpace ℝ (Fin D)}
    (hx : Injective x) : ContDiffAt ℝ ∞ (clusterDirection S) x := by
  rcases le_or_gt S.card 1 with h | h
  · have e : clusterDirection (D := D) S = fun _ => 0 := funext fun y => by
      simp [clusterDirection, clusterCLM_eq_zero_of_card_le_one h]
    rw [e]
    exact contDiffAt_const
  · have hne : clusterCLM S x ≠ 0 := fun h0 =>
      (clusterScale_pos h hx).ne' (by rw [clusterScale_eq_norm, h0, norm_zero])
    have hc : ContDiffAt ℝ ∞ (clusterCLM (D := D) S) x := (clusterCLM S).contDiff.contDiffAt
    exact (((contDiffAt_norm ℝ hne).comp x hc).inv (norm_ne_zero_iff.2 hne)).smul hc

/-- The blow-up map is smooth at distinct points. -/
theorem contDiffAt_blowupMap {x : Fin m → EuclideanSpace ℝ (Fin D)} (hx : Injective x) :
    ContDiffAt ℝ ∞ blowupMap x := by
  refine contDiffAt_id.prodMk (contDiffAt_pi.2 fun S => contDiffAt_pi.2 fun i => ?_)
  have h : ContDiffAt ℝ ∞ (fun y => clusterDirection S y i) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => EuclideanSpace ℝ (Fin D)) i).contDiff.contDiffAt.comp x
      (contDiffAt_clusterDirection S hx)
  simpa [← blowupMap_snd_apply, blowupMap] using h

/-- The logarithm of the scale is smooth at distinct points. -/
theorem contDiffAt_log_clusterScale {S : Finset (Fin m)} (hS : 2 ≤ S.card)
    {x : Fin m → EuclideanSpace ℝ (Fin D)} (hx : Injective x) :
    ContDiffAt ℝ ∞ (fun y => Real.log (clusterScale y S)) x := by
  have hne : clusterCLM S x ≠ 0 := fun h0 =>
    (clusterScale_pos hS hx).ne' (by rw [clusterScale_eq_norm, h0, norm_zero])
  simp only [clusterScale_eq_norm]
  exact (((contDiffAt_norm ℝ hne).comp x (clusterCLM S).contDiff.contDiffAt)).log
    (norm_ne_zero_iff.2 hne)

/-- The product of the logarithms of the scales is smooth at distinct points. -/
theorem contDiffAt_logarithmicMonomial (p : Finset (Fin m) → ℕ)
    {x : Fin m → EuclideanSpace ℝ (Fin D)} (hx : Injective x) :
    ContDiffAt ℝ ∞ (fun y => logarithmicMonomial y p) x :=
  contDiffAt_prod fun _S hS =>
    (contDiffAt_log_clusterScale (Finset.mem_filter.1 hS).2 hx).pow _

/-- The blow-up map is bounded by the positions and one. -/
theorem norm_blowupMap_le (x : Fin m → EuclideanSpace ℝ (Fin D)) :
    ‖blowupMap x‖ ≤ max ‖x‖ 1 := by
  refine max_le_max le_rfl ?_
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun S =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [blowupMap_snd_apply]
  refine (PiLp.norm_apply_le _ i).trans ?_
  rw [clusterDirection, norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)

/-- Along a dilation of the relative positions up to `e` the derivative of the normalised position
is at most twice the size of `e` over the scale. -/
theorem norm_fderiv_clusterDirection_le {S : Finset (Fin m)} (hS : 2 ≤ S.card)
    {x : Fin m → EuclideanSpace ℝ (Fin D)} (hx : Injective x)
    (v : Fin m → EuclideanSpace ℝ (Fin D)) (lam : ℝ) :
    ‖fderiv ℝ (clusterDirection S) x v‖ ≤
      2 * ‖clusterCLM S v - lam • clusterCLM S x‖ / clusterScale x S := by
  have hne : clusterCLM S x ≠ 0 := fun h0 =>
    (clusterScale_pos hS hx).ne' (by rw [clusterScale_eq_norm, h0, norm_zero])
  rw [clusterScale_eq_norm]
  set u := clusterCLM S x with hu
  set e := clusterCLM S v - lam • u with he
  have h1 : HasFDerivAt (fun w => ‖clusterCLM S w‖)
      ((‖u‖⁻¹ • innerSL ℝ u).comp (clusterCLM S)) x := by
    have h0 := (hasStrictFDerivAt_norm_sq (clusterCLM S x)).hasFDerivAt.comp x
      (clusterCLM S).hasFDerivAt
    have hsq := h0.sqrt (show ‖clusterCLM S x‖ ^ 2 ≠ 0 from
      pow_ne_zero 2 (norm_ne_zero_iff.2 hne))
    refine (hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w =>
      (Real.sqrt_sq (norm_nonneg _)).symm)).congr_fderiv ?_
    ext w
    simp only [Function.comp_apply, ← hu, Real.sqrt_sq (norm_nonneg u), smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat]
    field_simp
  have h3 := ((hasDerivAt_inv (norm_ne_zero_iff.2 hne)).comp_hasFDerivAt x h1).smul
    (clusterCLM S).hasFDerivAt
  have h4 : fderiv ℝ (clusterDirection S) x v =
      ‖u‖⁻¹ • e - (‖u‖⁻¹ ^ 3 * ⟪u, e⟫) • u := by
    have hsplit : clusterCLM S v = lam • u + e := by rw [he]; abel
    rw [show clusterDirection (D := D) S = ((fun a : ℝ => a⁻¹) ∘
      fun w => ‖clusterCLM (D := D) S w‖) • ⇑(clusterCLM (D := D) S) from rfl, (h3 :).fderiv]
    simp only [Function.comp_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, hsplit,
      inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, ← hu, smul_eq_mul]
    have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hne
    match_scalars <;> field_simp
    all_goals ring
  have hpos : 0 < ‖u‖ := norm_pos_iff.2 hne
  rw [h4]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_eq_abs, abs_mul, abs_pow, abs_inv,
    abs_norm, two_mul, add_div]
  refine add_le_add (le_of_eq (by ring)) ?_
  calc ‖u‖⁻¹ ^ 3 * |⟪u, e⟫| * ‖u‖ ≤ ‖u‖⁻¹ ^ 3 * (‖u‖ * ‖e‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u e)
          (by positivity)) hpos.le
    _ = ‖e‖ / ‖u‖ := by field_simp

/-- **The derivative of a normalised cluster is bounded on near dilations**: if the differences
of the velocities in the cluster are `lam` times those of the positions up to `C` times the scale,
it is at most `2 m C`. -/
theorem norm_fderiv_blowupMap_snd_le {S : Finset (Fin m)}
    {x v : Fin m → EuclideanSpace ℝ (Fin D)} (hx : Injective x) {C lam : ℝ} (hC : 0 ≤ C)
    (h : ∀ p ∈ S, ∀ q ∈ S, ‖(v p - v q) - lam • (x p - x q)‖ ≤ C * clusterScale x S) (i : Fin m) :
    ‖(fderiv ℝ blowupMap x v).2 S i‖ ≤ 2 * m * C := by
  have hd := (contDiffAt_blowupMap hx).differentiableAt (by simp)
  have hcl := (contDiffAt_clusterDirection S hx).differentiableAt (by simp)
  let L : BlowupSpace D m →L[ℝ] EuclideanSpace ℝ (Fin D) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => EuclideanSpace ℝ (Fin D)) i).comp
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Finset (Fin m) => Fin m → EuclideanSpace ℝ (Fin D)) S).comp
        (ContinuousLinearMap.snd ℝ _ _))
  have e : (fderiv ℝ blowupMap x v).2 S i = fderiv ℝ (clusterDirection S) x v i := by
    have h1 := (L.hasFDerivAt.comp x hd.hasFDerivAt).unique
      (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => EuclideanSpace ℝ (Fin D)) i).hasFDerivAt.comp x
        hcl.hasFDerivAt).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => (blowupMap_snd_apply y S i :)))
    exact congrArg (fun T => T v) h1
  rw [e]
  refine (PiLp.norm_apply_le _ i).trans ?_
  rcases le_or_gt S.card 1 with hc | hc
  · rw [show clusterDirection (D := D) S = fun _ => 0 from funext fun y => by
      simp [clusterDirection, clusterCLM_eq_zero_of_card_le_one hc]]
    simp only [fderiv_const_apply, zero_apply, norm_zero]
    positivity
  refine (norm_fderiv_clusterDirection_le hc hx v lam).trans ?_
  rw [div_le_iff₀ (clusterScale_pos hc hx)]
  refine le_trans ?_ (le_of_eq (by ring : 2 * ((m : ℝ) * (C * clusterScale x S)) = _))
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have hb : ∀ j, ‖(clusterCLM S v - lam • clusterCLM S x) j‖ ≤ C * clusterScale x S := fun j => by
    by_cases hj : j ∈ S
    · have e : (clusterCLM S v - lam • clusterCLM S x) j =
          (S.card : ℝ)⁻¹ • ∑ q ∈ S, ((v j - v q) - lam • (x j - x q)) := by
        have hc0 : (S.card : ℝ) ≠ 0 := by positivity
        simp only [PiLp.sub_apply, PiLp.smul_apply, clusterCLM_apply, centredPositions, hj,
          if_true, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_const,
          ← Nat.cast_smul_eq_nsmul ℝ]
        match_scalars <;> field_simp
      rw [e, norm_smul, norm_inv, Real.norm_natCast,
        inv_mul_le_iff₀ (by positivity : (0 : ℝ) < S.card)]
      exact (norm_sum_le_of_le _ fun q hq => h j hj q hq).trans_eq (by simp)
    · simp only [PiLp.sub_apply, PiLp.smul_apply, clusterCLM_apply, centredPositions, hj,
        if_false, smul_zero, sub_zero, norm_zero, clusterScale_eq_norm]
      positivity
  calc ‖clusterCLM S v - lam • clusterCLM S x‖
      ≤ ∑ j, ‖(clusterCLM S v - lam • clusterCLM S x) j‖ := by
        rw [PiLp.norm_eq_of_L2]
        exact Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩
    _ ≤ ∑ _j : Fin m, C * clusterScale x S := Finset.sum_le_sum fun j _ => hb j
    _ = m * (C * clusterScale x S) := by simp

end QuantisationTheory.BVBFV

end
