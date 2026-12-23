/-
The master equation of the state with the residual action.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleActionBracket
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Forms
import Canon.Lemmas.FieldTheoryResults.BVBFV.StateFormal

/-!
# The master equation on a space of residual fields

The Laplacian of the residual action is zero and so is its bracket with itself, as the
differential squares to zero.  So the sum over graphs times the exponential of the action solves
the master equation, order by order in the vertex variable.

## Main results

* `QuantisationTheory.BVBFV.bracket_residualAction`
* `QuantisationTheory.BVBFV.master_state_eq_zero`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [DecidableEq ι] (W : ResidualSpace P)

/-- The Laplacian of the action has no term. -/
theorem residualAction_conjugate (i : ι) (r : W.Res)
    (m : List (W.gaugeData.variables ι).Point) :
    W.residualAction (residualPoint W.gaugeData false i r ::
      residualPoint W.gaugeData true i r :: m) = 0 := by
  rcases m with _ | ⟨z, m⟩
  · rw [residualPoint, residualPoint, residualAction_pair_constant]
    simp [ResidualSpace.actionCoefficient, W.differential_eq_zero r r (by omega),
      constantCoefficient, hbarMonomial]
  · exact residualAction_eq_zero_of W fun _ _ _ _ h => by simp at h

/-- Constants of one order add. -/
theorem sum_constantCoefficient {α : Type*} (s : Finset α) (f : α → ℂ) (e : ℤ) :
    ∑ r ∈ s, constantCoefficient (f r) e = constantCoefficient (∑ r ∈ s, f r) e := by
  simp [constantCoefficient, hbarMonomial, map_sum, Finset.sum_mul]

/-- A finite sum and the sum of a list commute. -/
theorem finset_sum_list_sum {α β R : Type*} [AddCommMonoid R] (s : Finset α) (L : List β)
    (g : α → β → R) :
    ∑ i ∈ s, (L.map (g i)).sum = (L.map fun x => ∑ i ∈ s, g i x).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [Finset.sum_add_distrib, ih]

variable [Fintype ι]

/-- The bracket of the action with itself, on a division of a list. -/
theorem bracket_residualAction_apply (S T : List (W.gaugeData.variables ι).Point) :
    ∑ i : ι, ∑ r : W.Res, koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (W.deg r : ℤ))) *
      (W.residualAction (residualPoint W.gaugeData true i r :: S) *
        W.residualAction (residualPoint W.gaugeData false i r :: T)) = 0 := by
  by_cases hS : ∀ x v, S ≠ [⟨Sum.inl x, v⟩]
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_
    rw [residualAction_eq_zero_of W (l := residualPoint W.gaugeData true i r :: S)
      fun _ y _ w h => hS y w (List.cons.inj h).2, zero_mul, mul_zero]
  by_cases hT : ∀ x v, T ≠ [⟨Sum.inl x, v⟩]
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_
    rw [residualAction_eq_zero_of W (l := residualPoint W.gaugeData false i r :: T)
      fun _ y _ w h => hT y w (List.cons.inj h).2, mul_zero, mul_zero]
  push Not at hS hT
  obtain ⟨⟨bx, j, t⟩, v, rfl⟩ := hS
  obtain ⟨⟨bb, k, s⟩, w, rfl⟩ := hT
  obtain ⟨v', hv⟩ : ∃ v' : ℝ, v' = v := ⟨v, rfl⟩
  obtain ⟨w', hw⟩ : ∃ w' : ℝ, w' = w := ⟨w, rfl⟩
  have e₁ : ∀ (i : ι) (r : W.Res), W.residualAction
      [residualPoint W.gaugeData true i r, ⟨Sum.inl (bx, j, t), v⟩] = constantCoefficient
        (Complex.I * ((v' * W.actionCoefficient (true, i, r) (bx, j, t) : ℝ) : ℂ)) (-1) :=
    fun i r => by
      rw [← one_mul v', hv]
      exact residualAction_pair_constant W (true, i, r) (bx, j, t) 1 v
  have e₂ : ∀ (i : ι) (r : W.Res), W.residualAction
      [residualPoint W.gaugeData false i r, ⟨Sum.inl (bb, k, s), w⟩] = constantCoefficient
        (Complex.I * ((w' * W.actionCoefficient (false, i, r) (bb, k, s) : ℝ) : ℂ)) (-1) :=
    fun i r => by
      rw [← one_mul w', hw]
      exact residualAction_pair_constant W (false, i, r) (bb, k, s) 1 w
  simp only [e₁, e₂, koszulSign_stateRing, constantCoefficient_mul, sum_constantCoefficient]
  refine Eq.trans (congrArg (constantCoefficient · _) ?_) (by simp [constantCoefficient, hbarMonomial] : constantCoefficient 0 _ = 0)
  cases bx
  swap
  · simp [ResidualSpace.actionCoefficient]
  cases bb
  · simp [ResidualSpace.actionCoefficient]
  rw [Finset.sum_eq_single j _ (by simp)]
  swap
  · intro i _ hi
    simp [ResidualSpace.actionCoefficient, Ne.symm hi]
  by_cases hjk : j = k
  swap
  · simp [ResidualSpace.actionCoefficient, hjk]
  subst hjk
  set g : ℕ → ℂ := fun p =>
    ((((1 * (1 + (n : ℤ) * (1 - (p : ℤ)))).negOnePow : ℤˣ) : ℤ) : ℂ) *
      (Complex.I * ((v' * (koszulSign ℝ (1 - (p : ℤ)) ((W.deg t : ℤ) - 2) *
        (((1 - (p : ℤ)) * ((n : ℤ) + 1 - p)).negOnePow : ℤ)) : ℝ) : ℂ) *
      (Complex.I * ((w' *
        (((1 - (W.deg s : ℤ)) * ((n : ℤ) + 1 - W.deg s)).negOnePow : ℤ) : ℝ) : ℂ))) with hg
  refine Eq.trans (Finset.sum_congr rfl fun r _ =>
    (?_ : _ = g (W.deg s + 1) * ((W.differential s r * W.differential r t : ℝ) : ℂ))) ?_
  · by_cases h1 : W.deg r = W.deg s + 1
    · rw [← h1, hg]
      simp only [ResidualSpace.actionCoefficient, if_true]
      push_cast
      ring
    · simp [ResidualSpace.actionCoefficient, W.differential_eq_zero s r h1]
  · rw [← Finset.mul_sum, ← Complex.ofReal_sum, differential_comp, Complex.ofReal_zero, mul_zero]

/-- **The bracket of the action with itself is zero.** -/
theorem bracket_residualAction :
    ∑ i : ι, ∑ r : W.Res, koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (W.deg r : ℤ))) •
      mul (insertion (residualPoint W.gaugeData true i r) W.residualAction)
        (insertion (residualPoint W.gaugeData false i r) W.residualAction) = 0 := by
  funext l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul, ← List.sum_map_mul_left,
    Pi.zero_apply]
  simp only [finset_sum_list_sum]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨s, _, rfl⟩ := List.mem_map.1 hx
  simp only [mul_left_comm (koszulSign StateRing 1 _) s.2.2, ← Finset.mul_sum, insertion]
  rw [bracket_residualAction_apply, mul_zero]

/-- The Laplacian of a product with the exponential of the action. -/
theorem residualLaplacian_mul_exp (F : List (W.gaugeData.variables ι).Point → StateRing)
    (l : List (W.gaugeData.variables ι).Point) :
    residualLaplacian W.gaugeData (mul (exp W.residualAction) F) l =
      mul (exp W.residualAction)
        (fun m => crossTerm W F m + residualLaplacian W.gaugeData F m) l := by
  have hterm : ∀ i r, mul (exp W.residualAction) F
      (residualPoint W.gaugeData false i r :: residualPoint W.gaugeData true i r :: l) = _ :=
    fun i r => mul_exp_apply_two (fun c => twist_residualAction W c) F (by
      have h := degree_residualPoint_add (G := W.gaugeData) i r
      rw [show (W.gaugeData.variables ι).degree (residualPoint W.gaugeData true i r).1 =
        -1 - (W.gaugeData.variables ι).degree (residualPoint W.gaugeData false i r).1 by omega]
      rw [show ∀ d : ℤ, d * (-1 - d) = -(d * (d + 1)) from fun d => by ring, even_neg]
      exact Int.even_mul_succ_self _) l
  have hlin : ∀ (X : ι → W.Res → List (W.gaugeData.variables ι).Point → StateRing)
      (κ : W.Res → StateRing), ∑ i, ∑ r, κ r * mul (exp W.residualAction) (X i r) l =
        mul (exp W.residualAction) (∑ i, ∑ r, κ r • X i r) l := fun X κ => by
    simp only [mul_finset_sum', mul_smul', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [residualLaplacian, hterm, hlin]
  refine congrArg (fun X => mul (exp W.residualAction) X l) (funext fun m => ?_)
  have h0 : ∀ (i : ι) (r : W.Res), insertion (residualPoint W.gaugeData true i r)
      (insertion (residualPoint W.gaugeData false i r) W.residualAction) = 0 := fun i r =>
    funext fun m => residualAction_conjugate W i r m
  have h1 : ∑ i : ι, ∑ r : W.Res, koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (W.deg r : ℤ))) •
      mul (insertion (residualPoint W.gaugeData true i r) W.residualAction)
        (mul (insertion (residualPoint W.gaugeData false i r) W.residualAction) F) = 0 := by
    simp only [← mul_assoc', ← BVBFV.smul_mul', ← finset_sum_mul']
    have hb := bracket_residualAction (ι := ι) W
    simp only [← BVBFV.smul_mul'] at hb
    rw [hb, zero_mul']
  have h1m := congrFun h1 m
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1m
  simp only [h0, zero_mul', zero_add, crossTerm, Finset.sum_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, mul_add, Finset.sum_add_distrib, h1m, insertion]

/-- **The state with the residual action solves the master equation.** -/
theorem master_state_eq_zero {V : Interaction n P.M ι} (hn : n ≠ 0) (hcme : V.SatisfiesCME)
    (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V W.gaugeData) :
    W.master V (W.state V) = 0 := by
  funext l
  set F := feynmanState V W.gaugeData P.orientation P.boundaryOrientation with hF
  have hform : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing :=
    feynmanState_mem_formalFunctionals W.deg_le (feynmanStateConverges W V)
  have hzero : (fun m => constantCoefficient 1 2 * crossTerm W F m + W.master V F m) = 0 := by
    funext m
    refine PowerSeries.ext fun K => ?_
    rw [crossTerm_eq_derivation W hform, add_comm]
    exact (coeff_master_feynmanState_add_derivation_eq_zero W hcme hV hhidden K m).trans
      (map_zero _).symm
  show constantCoefficient 1 2 * residualLaplacian W.gaugeData (mul (exp W.residualAction) F) l +
    boundaryOperator V W.gaugeData P.boundaryOrientation (mul (exp W.residualAction) F) l = 0
  rw [residualLaplacian_mul_exp, boundaryOperator_mul_left V P.isClopen_aPart hn _
    (isResidualOnly_exp_residualAction W) (hasDegree_exp_residualAction W),
    show ∀ (c : StateRing) X Y, c * mul (exp W.residualAction) X l +
        mul (exp W.residualAction) Y l = mul (exp W.residualAction) (c • X + Y) l from
      fun c X Y => by rw [mul_add', mul_smul']; rfl]
  refine (congrArg (fun X => mul (exp W.residualAction) X l)
    (Eq.trans (funext fun m => ?_) hzero)).trans (congrFun (mul_zero' _) l)
  show constantCoefficient 1 2 * (_ + _) + _ = _
  rw [mul_add, add_assoc]
  rfl

end QuantisationTheory.BVBFV
