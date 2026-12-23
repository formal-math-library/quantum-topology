/-
The residual action against the Laplacian.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Wick
import Canon.Lemmas.QuantisationTheory.BVBFV.ConstantCoefficient
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Forms
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleResidualDifferential
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleResidualFactor

/-!
# The residual action and the Laplacian

The bracket with the residual action is the derivation by the differential of the residual fields,
and the bracket of the action with itself and its Laplacian vanish, as the differential squares to
zero.  So the state with the exponential of the action solves the master equation.

## Main results

* `QuantisationTheory.BVBFV.crossTerm_eq_derivation`
* `QuantisationTheory.BVBFV.mul_exp_apply_two`
* `QuantisationTheory.BVBFV.master_state_eq_zero`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

/-- The second derivative of a product with the exponential of an even functional. -/
theorem mul_exp_apply_two {W : GradedSpace.{0}} {R : Type*} [CommRing R] [Algebra ℝ R]
    {A : List W.Point → R} (hA : ∀ c, twist c A = A) (F : List W.Point → R) {a b : W.Point}
    (hab : Even (W.degree a.1 * W.degree b.1)) (l : List W.Point) :
    mul (exp A) F (a :: b :: l) = mul (exp A)
      (mul (insertion b (insertion a A)) F + mul (insertion b A) (mul (insertion a A) F) +
        mul (insertion b A) (insertion a F) + mul (insertion a A) (insertion b F) +
        insertion b (insertion a F)) l := by
  have hins : ∀ (x : W.Point) (G : List W.Point → R),
      insertion x (mul (exp A) G) = mul (exp A) (mul (insertion x A) G + insertion x G) := by
    intro x G
    have h1 : insertion x (mul (exp A) G) = mul (insertion x (exp A)) G +
        mul (twist (W.degree x.1) (exp A)) (insertion x G) := funext fun m => mul_cons _ _ x m
    have h2 : insertion x (exp A) = mul (insertion x A) (exp A) := funext fun m => exp_cons hA x m
    rw [h1, h2, twist_exp hA, ← mul_comm_of_even (twist_exp hA) (insertion x A), mul_assoc',
      mul_add']
  have htw : twist (W.degree b.1) (insertion a A) = insertion a A := by
    rw [twist_insertion_of_twist (m := 0)
      (fun c => by rw [hA c, koszulSign_zero_right, one_smul]) a, add_zero, koszulSign, mul_comm,
      Int.negOnePow_even _ hab]
    simp
  have h3 : insertion b (mul (insertion a A) F) =
      mul (insertion b (insertion a A)) F + mul (insertion a A) (insertion b F) := by
    funext m
    show mul (insertion a A) F (b :: m) = _
    rw [mul_cons, htw]
    rfl
  show insertion b (insertion a (mul (exp A) F)) l = _
  rw [hins, hins, mul_add', show insertion b (mul (insertion a A) F + insertion a F) =
    insertion b (mul (insertion a A) F) + insertion b (insertion a F) from rfl, h3]
  rw [← mul_add', mul_add' (insertion b A)]
  exact congrArg (fun G => mul (exp A) G l) (by abel)

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type}

/-- Real multiples in the ring of states. -/
theorem real_smul_stateRing (c : ℝ) (s : StateRing) :
    c • s = constantCoefficient (c : ℂ) 0 * s := by
  refine PowerSeries.ext fun K => ?_
  rw [coeff_constantCoefficient_mul, LinearMap.map_smul_of_tower, hbarMonomial,
    LaurentPolynomial.T_zero, mul_one, ← LaurentPolynomial.smul_eq_C_mul, ← Complex.coe_smul]

/-- A function linear in a residual coordinate at its unit vector. -/
theorem apply_residual_constant {G : GaugeData n P.M P.N}
    {F : List (G.variables ι).Point → StateRing} (hF : F ∈ formalFunctionals (G.variables ι) StateRing)
    (b : Bool) (i : ι) (r : G.Res) (c : ℝ) (l : List (G.variables ι).Point) :
    F (⟨Sum.inl (b, i, r), c⟩ :: l) =
      constantCoefficient (c : ℂ) 0 * F (residualPoint G b i r :: l) := by
  have h := hF.2.1 [] l (Sum.inl (b, i, r)) c (1 : ℝ)
  rw [List.nil_append, List.nil_append, real_smul_stateRing] at h
  refine Eq.trans ?_ h
  exact congrArg (fun v : (G.variables ι).space (Sum.inl (b, i, r)) =>
    F (⟨Sum.inl (b, i, r), v⟩ :: l)) (mul_one c).symm

/-- The sign of the Laplacian, as a number. -/
theorem koszulSign_stateRing (a b : ℤ) :
    koszulSign StateRing a b = constantCoefficient ((((a * b).negOnePow : ℤˣ) : ℤ) : ℂ) 0 := by
  rw [constantCoefficient, hbarMonomial, LaurentPolynomial.T_zero, mul_one, koszulSign,
    map_intCast, map_intCast]

/-- The sign of a natural number, as a complex number. -/
theorem negOnePow_natCast_cast (a : ℕ) :
    ((((a : ℤ).negOnePow : ℤˣ) : ℤ) : ℝ) = ((-1 : ℝ) ^ a) := by
  rw [Int.negOnePow_def, zpow_natCast]
  simp

/-- The sign of the bracket of the action with an `A`-coordinate of form degree `p`. -/
theorem bracketSign_true (n p : ℕ) :
    (1 * (1 + (n : ℤ) * (1 - ((p + 1 : ℕ) : ℤ)))).negOnePow *
        ((1 - (p : ℤ)) * ((n : ℤ) + 1 - p)).negOnePow =
      ((n : ℤ) + 1).negOnePow * (1 - (p : ℤ)).negOnePow := by
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self (-(p : ℤ))
  rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
  exact ⟨m - n * p, by push_cast; linear_combination hm⟩

/-- The sign of the bracket of the action with a `B`-coordinate of form degree `p + 1`. -/
theorem bracketSign_false (n p : ℕ) :
    (1 * (1 + (n : ℤ) * (1 - (p : ℤ)))).negOnePow *
        (((1 - (p : ℤ)) * (((p + 1 : ℕ) : ℤ) - 2)).negOnePow *
          ((1 - (p : ℤ)) * ((n : ℤ) + 1 - p)).negOnePow) =
      ((n : ℤ) + 1).negOnePow * ((((p + 1 : ℕ) : ℤ) - 2).negOnePow *
        ((n + 1 + p : ℕ) : ℤ).negOnePow) := by
  rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add,
    Int.negOnePow_eq_iff]
  exact ⟨-(n : ℤ) * p - p, by push_cast; ring⟩

variable [Fintype ι] [DecidableEq ι] (W : ResidualSpace P)

/-- The terms of the Laplacian of a product with the action that differentiate both factors. -/
def crossTerm (F : List (W.gaugeData.variables ι).Point → StateRing)
    (l : List (W.gaugeData.variables ι).Point) : StateRing :=
  ∑ i : ι, ∑ r : W.Res, koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (W.deg r : ℤ))) *
    (mul (insertion (residualPoint W.gaugeData true i r) W.residualAction)
        (insertion (residualPoint W.gaugeData false i r) F) l +
      mul (insertion (residualPoint W.gaugeData false i r) W.residualAction)
        (insertion (residualPoint W.gaugeData true i r) F) l)

omit [Fintype ι] in
/-- The action after one coordinate and a variable is a constant. -/
theorem insertion_insertion_residualAction (x y : (W.gaugeData.variables ι).Point) :
    insertion y (insertion x W.residualAction) =
      W.residualAction [x, y] • (one : List (W.gaugeData.variables ι).Point → StateRing) := by
  funext m
  rcases m with _ | ⟨z, m⟩
  · simp [insertion, one]
  · show W.residualAction (x :: y :: z :: m) = _
    rw [residualAction_eq_zero_of W fun _ _ _ _ h => by simp at h]
    simp [one]

/-- One step of the induction on the list. -/
theorem crossTerm_cons {F : List (W.gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (x : (W.gaugeData.variables ι).Point) (l : List (W.gaugeData.variables ι).Point) :
    crossTerm W F (x :: l) =
      (∑ i : ι, ∑ r : W.Res, koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (W.deg r : ℤ))) *
        (W.residualAction [residualPoint W.gaugeData true i r, x] *
            F (residualPoint W.gaugeData false i r :: l) +
          W.residualAction [residualPoint W.gaugeData false i r, x] *
            F (residualPoint W.gaugeData true i r :: l))) +
      koszulSign StateRing (-1) ((W.gaugeData.variables ι).degree x.1) *
        crossTerm W (insertion x F) l := by
  simp only [crossTerm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
  set a := residualPoint W.gaugeData false i r
  set b := residualPoint W.gaugeData true i r
  set d := (W.gaugeData.variables ι).degree x.1
  have hsum : (W.gaugeData.variables ι).degree a.1 + (W.gaugeData.variables ι).degree b.1 = -1 :=
    degree_residualPoint_add (G := W.gaugeData) i r
  have key : ∀ u v : (W.gaugeData.variables ι).Point,
      (W.gaugeData.variables ι).degree u.1 + (W.gaugeData.variables ι).degree v.1 = -1 →
      mul (insertion u W.residualAction) (insertion v F) (x :: l) =
        W.residualAction [u, x] * F (v :: l) + koszulSign StateRing (-1) d *
          mul (insertion u W.residualAction) (insertion v (insertion x F)) l := by
    intro u v huv
    rw [mul_cons, insertion_insertion_residualAction, BVBFV.smul_mul', one_mul',
      twist_insertion_of_twist (m := 0)
        (fun c => by rw [twist_residualAction W c, koszulSign_zero_right, one_smul]) u,
      add_zero, BVBFV.smul_mul', insertion_insertion_comm hF v x, mul_smul']
    simp only [Pi.smul_apply, smul_eq_mul, insertion]
    rw [← mul_assoc (koszulSign StateRing d _), koszulSign_comm ((W.gaugeData.variables ι).degree v.1),
      ← koszulSign_add_right, huv, koszulSign_comm d]
  rw [key b a (by rw [add_comm]; exact hsum), key a b hsum]
  ring

/-- The head of the bracket at an `A`-coordinate. -/
theorem crossHead_true {F : List (W.gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) (j : ι) (s : W.Res) (v : ℝ)
    (l : List (W.gaugeData.variables ι).Point) :
    constantCoefficient 1 2 *
      (∑ i : ι, ∑ r : W.Res, koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (W.deg r : ℤ))) *
        (W.residualAction [residualPoint W.gaugeData true i r, ⟨Sum.inl (true, j, s), v⟩] *
            F (residualPoint W.gaugeData false i r :: l) +
          W.residualAction [residualPoint W.gaugeData false i r, ⟨Sum.inl (true, j, s), v⟩] *
            F (residualPoint W.gaugeData true i r :: l))) =
    constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
      (((residualDifferential W ι).apply ⟨Sum.inl (true, j, s), v⟩).map fun y => F (y :: l)).sum := by
  have hzero : ∀ (i : ι) (r : W.Res), W.residualAction
      [residualPoint W.gaugeData true i r, ⟨Sum.inl (true, j, s), v⟩] = 0 := fun i r => by
    rw [residualPoint, residualAction_pair_constant]
    simp [ResidualSpace.actionCoefficient, constantCoefficient, hbarMonomial]
  simp only [hzero, zero_mul, zero_add, GradedMap.apply, residualDifferential, List.map_map,
    Function.comp_def]
  rw [Finset.sum_map_toList, Finset.mul_sum, Finset.mul_sum, Finset.sum_eq_single j]
  · rw [Finset.mul_sum]
    refine ((Finset.sum_subset (Finset.filter_subset (fun r => W.deg r = W.deg s + 1) _)
      fun r _ hr => ?_).symm.trans ?_)
    · rw [residualPoint, residualAction_pair_constant]
      have : W.differential s r = 0 := W.differential_eq_zero s r (by simpa using hr)
      simp [ResidualSpace.actionCoefficient, this, constantCoefficient, hbarMonomial]
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hdeg : W.deg r = W.deg s + 1 := (Finset.mem_filter.1 hr).2
      refine Eq.trans ?_ (congrArg (_ * ·) (apply_residual_constant hF true j r _ l)).symm
      rw [koszulSign_stateRing, residualPoint, residualAction_pair_constant]
      simp only [← mul_assoc, constantCoefficient_mul]
      refine congrArg (· * _) (congrArg₂ constantCoefficient ?_ (by norm_num))
      have hs : ((W.gaugeData.variables ι).degree (Sum.inl (true, j, s))) = 1 - (W.deg s : ℤ) := rfl
      have key := congrArg (fun u : ℤˣ => (((u : ℤ) : ℝ) : ℂ)) (bracketSign_true n (W.deg s))
      simp only [Units.val_mul, Int.cast_mul, Complex.ofReal_mul] at key
      simp only [ResidualSpace.actionCoefficient, if_true, hdeg]
      show _ = _ * (((_ * v : ℝ)) : ℂ)
      rw [hs, show ((-1 : ℂ) ^ (n + 1)) = ((((((n : ℤ) + 1).negOnePow : ℤˣ) : ℤ) : ℝ) : ℂ) by
        rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, negOnePow_natCast_cast, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]]
      push_cast at key ⊢
      linear_combination (Complex.I * (v : ℂ) * (W.differential s r : ℂ)) * key
  · intro i _ hi
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [residualPoint, residualAction_pair_constant]
    simp [ResidualSpace.actionCoefficient, hi, constantCoefficient, hbarMonomial]
  · simp

/-- The head of the bracket at a `B`-coordinate. -/
theorem crossHead_false {F : List (W.gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) (j : ι) (s : W.Res) (v : ℝ)
    (l : List (W.gaugeData.variables ι).Point) :
    constantCoefficient 1 2 *
      (∑ i : ι, ∑ r : W.Res, koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (W.deg r : ℤ))) *
        (W.residualAction [residualPoint W.gaugeData true i r, ⟨Sum.inl (false, j, s), v⟩] *
            F (residualPoint W.gaugeData false i r :: l) +
          W.residualAction [residualPoint W.gaugeData false i r, ⟨Sum.inl (false, j, s), v⟩] *
            F (residualPoint W.gaugeData true i r :: l))) =
    constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
      (((residualDifferential W ι).apply ⟨Sum.inl (false, j, s), v⟩).map
        fun y => F (y :: l)).sum := by
  have hzero : ∀ (i : ι) (r : W.Res), W.residualAction
      [residualPoint W.gaugeData false i r, ⟨Sum.inl (false, j, s), v⟩] = 0 := fun i r => by
    rw [residualPoint, residualAction_pair_constant]
    simp [ResidualSpace.actionCoefficient, constantCoefficient, hbarMonomial]
  simp only [hzero, zero_mul, add_zero, GradedMap.apply, residualDifferential, List.map_map,
    Function.comp_def]
  rw [Finset.sum_map_toList, Finset.mul_sum, Finset.mul_sum, Finset.sum_eq_single j]
  · rw [Finset.mul_sum]
    refine ((Finset.sum_subset (Finset.filter_subset (fun r => W.deg r + 1 = W.deg s) _)
      fun r _ hr => ?_).symm.trans ?_)
    · rw [residualPoint, residualAction_pair_constant]
      have : W.differential r s = 0 :=
        W.differential_eq_zero r s fun h => hr (by simpa using h.symm)
      simp [ResidualSpace.actionCoefficient, this, constantCoefficient, hbarMonomial]
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hdeg : W.deg s = W.deg r + 1 := ((Finset.mem_filter.1 hr).2).symm
      refine Eq.trans ?_ (congrArg (_ * ·) (apply_residual_constant hF false j r _ l)).symm
      rw [koszulSign_stateRing, residualPoint, residualAction_pair_constant]
      simp only [← mul_assoc, constantCoefficient_mul]
      refine congrArg (· * _) (congrArg₂ constantCoefficient ?_ (by norm_num))
      have hs : ((W.gaugeData.variables ι).degree (Sum.inl (false, j, s))) = (W.deg s : ℤ) - 2 := rfl
      have key := congrArg (fun u : ℤˣ => (((u : ℤ) : ℝ) : ℂ)) (bracketSign_false n (W.deg r))
      simp only [Units.val_mul, Int.cast_mul, Complex.ofReal_mul, negOnePow_natCast_cast] at key
      simp only [ResidualSpace.actionCoefficient, if_true, koszulSign]
      show _ = _ * (((_ * v : ℝ)) : ℂ)
      rw [hs, show ((-1 : ℂ) ^ (n + 1)) = ((((((n : ℤ) + 1).negOnePow : ℤˣ) : ℤ) : ℝ) : ℂ) by
        rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, negOnePow_natCast_cast, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one], hdeg]
      push_cast at key ⊢
      linear_combination (Complex.I * (v : ℂ) * (W.differential r s : ℂ)) * key
  · intro i _ hi
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [residualPoint, residualAction_pair_constant]
    simp [ResidualSpace.actionCoefficient, Ne.symm hi, constantCoefficient, hbarMonomial]
  · simp

/-- **The bracket with the action is the derivation by the differential.** -/
theorem crossTerm_eq_derivation {F : List (W.gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (l : List (W.gaugeData.variables ι).Point) :
    constantCoefficient 1 2 * crossTerm W F l =
      constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
        derivation (residualDifferential W ι) F l := by
  induction l generalizing F with
  | nil =>
    simp [crossTerm, insertion, residualAction_eq_zero_of W (l := [_]) fun _ _ _ _ h => by simp at h]
  | cons x l ih =>
    rw [crossTerm_cons W hF, derivation_cons, mul_add, mul_left_comm, ih (insertion_mem hF x),
      mul_add, mul_left_comm (constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1)]
    refine congrArg (· + _) ?_
    obtain ⟨⟨_ | _, j, s⟩ | c, v⟩ := x
    · exact crossHead_false W hF j s v l
    · exact crossHead_true W hF j s v l
    · have hz : ∀ (b : Bool) (i : ι) (r : W.Res),
          W.residualAction [residualPoint W.gaugeData b i r, ⟨Sum.inr c, v⟩] = 0 := fun b i r =>
        residualAction_eq_zero_of W fun _ _ _ _ h => by
          cases congrArg Sigma.fst (List.cons.inj (List.cons.inj h).2).1
      simp [hz, GradedMap.apply, residualDifferential]

end QuantisationTheory.BVBFV
