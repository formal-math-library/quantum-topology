import Canon.Other.Proofs.Lemmas.FiniteType.KZ.EndpointTransport
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.Collapse
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.DisjointPairs
import Canon.Other.Proofs.Lemmas.Analysis.LinearExpansion
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.HalfTurn
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.PairSwap

/-!
# Transport along a half-turn

Let `s` be an involution that exchanges the two strands of a pair in the family and `H` the
tangential value of the pair at distance one. Transport of the KZ form along the counterclockwise
half-turn of the pair, followed by `s`, is `H s exp (π i C) H⁻¹`, where `C` is the chord of the
pair.
-/

noncomputable section

open Set Filter Topology NormedSpace
open Complex (I)

namespace Canon.NilpotentODE

open FiniteType.KZ (halfTurn)

variable {n : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {T : Fin (n + 1) → Fin (n + 1) → 𝔸}

/-- The centres of the base configuration `0, …, n` with the pair at `i` closed. -/
def halfTurnCentre (i : Fin n) (j : Fin n) : ℝ :=
  if j < i then (j : ℝ) else if j = i then (i : ℝ) + 2⁻¹ else (j : ℝ) + 1

/-- The centres increase. -/
theorem halfTurnCentre_mem (i : Fin n) : halfTurnCentre i ∈ orderedConfigs n := by
  intro a b hab
  have hab' : (a : ℕ) < b := hab
  have : (a : ℝ) + 1 ≤ (b : ℕ) := by exact_mod_cast hab'
  simp only [halfTurnCentre, Fin.lt_def, Fin.ext_iff]
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ <;> first
    | (exfalso; omega)
    | (rify at *; linarith)

/-- The base configuration is the pair at distance one about these centres. -/
theorem splitPair_halfTurnCentre (i : Fin n) :
    splitPair i (halfTurnCentre i) 1 = fun k : Fin (n + 1) => ((k : ℕ) : ℝ) := by
  funext k
  simp only [splitPair, halfTurnCentre, Pi.add_apply, Function.comp_apply, Pi.smul_apply,
    smul_eq_mul, one_mul, splitDir_val, Fin.lt_def, Fin.ext_iff, predAbove_val]
  repeat' split_ifs
  all_goals first
    | (exfalso; omega)
    | (push_cast [Nat.cast_sub (show 1 ≤ (k : ℕ) by omega)]; ring1)
    | (rw [show (k : ℕ) = i by omega]; ring)
    | (rw [show (k : ℕ) = i + 1 by omega]; push_cast; ring1)
    | simp_all

/-- The regular part of the connection in the complex distance of the pair. -/
def halfTurnField (i : Fin n) (T : Fin (n + 1) → Fin (n + 1) → 𝔸) (z : ℂ) : 𝔸 :=
  (2 : ℂ)⁻¹ • ∑ a, ∑ b, if i.predAbove a = i.predAbove b then 0 else
    (((splitDir i a - splitDir i b : ℝ) : ℂ) /
      (((halfTurnCentre i (i.predAbove a) - halfTurnCentre i (i.predAbove b) : ℝ) : ℂ) +
        z * ((splitDir i a - splitDir i b : ℝ) : ℂ))) • T a b

/-- The field lies in any space containing the family. -/
theorem halfTurnField_mem {J : Submodule ℂ 𝔸} (hJ : ∀ a b, T a b ∈ J) (i : Fin n) (z : ℂ) :
    halfTurnField i T z ∈ J := by
  refine J.smul_mem _ (J.sum_mem fun a _ => J.sum_mem fun b _ => ?_)
  split_ifs
  · exact J.zero_mem
  · exact J.smul_mem _ (hJ a b)

/-- A pair that meets another point has centres at least `3 / 2` apart from it. -/
theorem le_abs_centre_sub (i : Fin n) {a b : Fin (n + 1)} (h : i.predAbove a ≠ i.predAbove b)
    (hd : splitDir i a ≠ splitDir i b) :
    |splitDir i a - splitDir i b| = 2⁻¹ ∧
      3 / 2 ≤ |halfTurnCentre i (i.predAbove a) - halfTurnCentre i (i.predAbove b)| := by
  have ha := congrFun (splitPair_halfTurnCentre i) a
  have hb := congrFun (splitPair_halfTurnCentre i) b
  simp only [splitPair, Pi.add_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    at ha hb
  rw [← eq_sub_iff_add_eq] at ha hb
  rw [ha, hb]
  simp only [ne_eq, Fin.ext_iff, predAbove_val] at h
  rw [splitDir_val, splitDir_val] at hd ⊢
  split_ifs at hd ⊢ h <;> first | (exfalso; omega) | exact absurd rfl hd | skip
  all_goals
    refine ⟨by norm_num, le_abs.2 ?_⟩
    rcases (show (a : ℕ) + 2 ≤ b ∨ (b : ℕ) + 2 ≤ a ∨ (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a by omega)
      with h' | h' | h' | h' <;>
      first | (exfalso; omega) | (rify at h'; first | (left; linarith) | (right; linarith))

/-- The denominators of the field do not vanish within distance less than three. -/
theorem halfTurnField_den_ne_zero (i : Fin n) {z : ℂ} (hz : ‖z‖ < 3) {a b : Fin (n + 1)}
    (h : i.predAbove a ≠ i.predAbove b) :
    ((halfTurnCentre i (i.predAbove a) - halfTurnCentre i (i.predAbove b) : ℝ) : ℂ) +
      z * ((splitDir i a - splitDir i b : ℝ) : ℂ) ≠ 0 := by
  intro he
  by_cases hd : splitDir i a = splitDir i b
  · rw [hd, sub_self, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_eq_zero,
      sub_eq_zero] at he
    exact h ((halfTurnCentre_mem i).injective he)
  obtain ⟨h₁, h₂⟩ := le_abs_centre_sub i h hd
  have := congrArg (fun w : ℂ => ‖w‖) (eq_neg_of_add_eq_zero_left he)
  simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, h₁] at this
  linarith

/-- The field is holomorphic within distance three. -/
theorem differentiableOn_halfTurnField (i : Fin n) :
    DifferentiableOn ℂ (halfTurnField i T) (Metric.ball 0 3) := by
  have hsum : DifferentiableOn ℂ (fun z : ℂ => ∑ a, ∑ b, if i.predAbove a = i.predAbove b then 0
      else (((splitDir i a - splitDir i b : ℝ) : ℂ) /
      (((halfTurnCentre i (i.predAbove a) - halfTurnCentre i (i.predAbove b) : ℝ) : ℂ) +
        z * ((splitDir i a - splitDir i b : ℝ) : ℂ))) • T a b) (Metric.ball 0 3) := ?_
  · exact hsum.const_smul ((2 : ℂ)⁻¹)
  refine DifferentiableOn.fun_sum fun a _ => DifferentiableOn.fun_sum fun b _ => ?_
  by_cases h : i.predAbove a = i.predAbove b
  · simp only [if_pos h]
    exact differentiableOn_const _
  · simp only [if_neg h]
    exact ((differentiableOn_const _).div
      ((differentiableOn_const _).add (differentiableOn_id.mul_const _))
      fun z hz => halfTurnField_den_ne_zero i (by simpa using hz) h).smul_const _

/-- At a real distance the field is the regular part along the opening of the pair. -/
theorem halfTurnField_ofReal (i : Fin n) (w : ℝ) :
    halfTurnField i T w = pairRegular i T (halfTurnCentre i) w := by
  simp only [halfTurnField, pairRegular, crossForm, crossSum]
  rw [← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rfl
  · rw [← Complex.coe_smul, dlogSub]
    congr 1
    simp only [splitPair, Pi.add_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring

/-- An element exchanging the strands reflects the field. -/
theorem mul_halfTurnField_mul (i : Fin n) {e : 𝔸}
    (he : ∀ a b, e * T a b * e = T (pairSwap i a) (pairSwap i b))
    (z : ℂ) : e * halfTurnField i T z * e = -halfTurnField i T (-z) := by
  simp only [halfTurnField, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, ←
      smul_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Fintype.sum_equiv (pairSwap i) _ _ fun a => Fintype.sum_equiv (pairSwap i) _ _ fun b => ?_
  simp only [predAbove_pairSwap, splitDir_pairSwap]
  split_ifs
  · simp
  · rw [mul_smul_comm, smul_mul_assoc, he, ← neg_smul]
    congr 1
    push_cast
    rw [← neg_div]
    congr 1 <;> ring

/-- The coefficient of the KZ equation along the half-turn, for a family scaled by `1 / 2πi`. -/
def halfTurnRate (T : Fin (n + 1) → Fin (n + 1) → 𝔸) (i : Fin n) (s : ℝ) : 𝔸 :=
  ∑ p : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2},
    (derivWithin (fun u => halfTurn (n := n + 1) i u p.1.1 - halfTurn (n := n + 1) i u p.1.2)
        (Icc 0 1) s /
      (halfTurn (n := n + 1) i s p.1.1 - halfTurn (n := n + 1) i s p.1.2)) • T p.1.1 p.1.2

/-- Along the half-turn the points are the centres moved by the complex distance. -/
theorem halfTurn_eq_centre (i : Fin n) (s : ℝ) (k : Fin (n + 1)) :
    halfTurn (n := n + 1) i s k = ((halfTurnCentre i (i.predAbove k) : ℝ) : ℂ) +
      exp ((Real.pi * I : ℂ) * s) * ((splitDir i k : ℝ) : ℂ) := by
  have e : (Real.pi : ℂ) * s * I = (Real.pi * I : ℂ) * s := by ring
  have hc := congrFun (splitPair_halfTurnCentre i) k
  simp only [splitPair, Pi.add_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul, one_mul,
    ← eq_sub_iff_add_eq] at hc
  rw [hc, halfTurn, e, Complex.exp_eq_exp_ℂ]
  simp only [BraidGroup.left, BraidGroup.right, Fin.ext_iff, splitDir_val]
  split_ifs with h₁ h₂ h₃ <;> first
    | (exfalso; omega)
    | (rw [h₁]; push_cast; ring1)
    | (rw [h₃]; push_cast; ring1)
    | (push_cast; ring1)

/-- The half-turn rate is the value of the connection on the velocity of the complex distance. -/
theorem halfTurnRate_eq_radialCoeff (hT : IsInfinitesimalBraidFamily T) (i : Fin n) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    halfTurnRate T i s = radialCoeff (pairChord i T) (halfTurnField i T)
      (exp ((Real.pi * I : ℂ) * s)) ((Real.pi * I : ℂ) * exp ((Real.pi * I : ℂ) * s)) 1 := by
  set q : ℂ := exp ((Real.pi * I : ℂ) * s) with hq
  have hq0 : q ≠ 0 := by rw [hq, ← Complex.exp_eq_exp_ℂ]; exact Complex.exp_ne_zero _
  set c : Fin (n + 1) → Fin (n + 1) → ℂ := fun a b =>
    derivWithin (fun u => halfTurn (n := n + 1) i u a - halfTurn (n := n + 1) i u b) (Icc 0 1) s /
      (halfTurn (n := n + 1) i s a - halfTurn (n := n + 1) i s b) with hc_def
  have hd : ∀ k, HasDerivAt (fun u => halfTurn (n := n + 1) i u k)
      ((Real.pi * I : ℂ) * q * ((splitDir i k : ℝ) : ℂ)) s := fun k => by
    simp only [halfTurn_eq_centre]
    have := ((hasDerivAt_id s).ofReal_comp.const_mul (Real.pi * I : ℂ)).cexp
    simp only [Complex.exp_eq_exp_ℂ, id] at this
    refine ((this.mul_const ((splitDir i k : ℝ) : ℂ)).const_add _).congr_deriv ?_
    simp [hq, mul_comm]
  have hc : ∀ a b, c a b = (Real.pi * I : ℂ) * q * ((splitDir i a - splitDir i b : ℝ) : ℂ) /
      (((halfTurnCentre i (i.predAbove a) - halfTurnCentre i (i.predAbove b) : ℝ) : ℂ) +
        q * ((splitDir i a - splitDir i b : ℝ) : ℂ)) := fun a b => by
    simp only [hc_def]
    rw [((hd a).fun_sub (hd b)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one s hs),
      halfTurn_eq_centre, halfTurn_eq_centre, ← hq]
    push_cast
    ring
  -- the sum over pairs is half the sum over ordered pairs
  have hsym : ∑ p : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2}, c p.1.1 p.1.2 • T p.1.1 p.1.2 =
      (2 : ℂ)⁻¹ • ∑ a, ∑ b, c a b • T a b := by
    set F : Fin (n + 1) → Fin (n + 1) → 𝔸 := fun a b => c a b • T a b
    have hFs : ∀ a b, F a b = F b a := fun a b => by
      simp only [F, hT.symm a b, hc]
      congr 1
      rw [show ((splitDir i a - splitDir i b : ℝ) : ℂ) = -((splitDir i b - splitDir i a : ℝ) : ℂ) by
          push_cast; ring,
        show ((halfTurnCentre i (i.predAbove a) - halfTurnCentre i (i.predAbove b) : ℝ) : ℂ) =
          -((halfTurnCentre i (i.predAbove b) - halfTurnCentre i (i.predAbove a) : ℝ) : ℂ) by
          push_cast; ring, mul_neg, mul_neg, ← neg_add, neg_div_neg_eq]
    have hsplit : ∑ a, ∑ b, F a b =
        (∑ a, ∑ b, if a < b then F a b else 0) + ∑ a, ∑ b, if a < b then F a b else 0 := by
      conv_rhs => arg 2; rw [Finset.sum_comm]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rcases lt_trichotomy a b with h | rfl | h
      · simp [h, h.not_gt]
      · simp [F, hT.diag]
      · simp [h, h.not_gt, hFs a b]
    rw [hsplit, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul,
      ← Fintype.sum_prod_type', ← Finset.sum_filter]
    exact Finset.sum_bij (fun p _ => p.1) (fun p _ => by simpa using p.2)
      (fun p _ p' _ h => Subtype.ext h) (fun p hp => ⟨⟨p, by simpa using hp⟩, by simp, rfl⟩)
      fun p _ => rfl
  rw [show halfTurnRate T i s = _ from hsym, radialCoeff, Complex.ofReal_one, one_mul, mul_one,
    mul_div_cancel_right₀ _ hq0, halfTurnField, smul_comm _ (2 : ℂ)⁻¹]
  have hin := innerForm_pair i hT (splitDir i) (splitDir i)
  rw [innerForm, splitDir_succ, splitDir_castSucc, sub_neg_eq_add, div_self (by norm_num),
    one_smul] at hin
  rw [← hin, ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, smul_comm _ (2 : ℂ)⁻¹,
    ← smul_add, Finset.smul_sum (r := (Real.pi : ℂ) * I), Finset.smul_sum (r := _ * q),
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : i.predAbove a = i.predAbove b
  · rw [if_pos h, if_pos h, smul_zero, add_zero, hc, h, sub_self, Complex.ofReal_zero, zero_add]
    by_cases hd' : splitDir i a - splitDir i b = 0
    · simp [hd', dlogSub]
    · rw [dlogSub, div_self hd', one_smul, mul_div_assoc,
        div_mul_cancel_right₀ (Complex.ofReal_ne_zero.2 hd')]
      field_simp
  · rw [if_neg h, if_neg h, smul_zero, zero_add, smul_smul, hc, mul_div_assoc]

variable [CompleteSpace 𝔸] {J : Submodule ℂ 𝔸} {N : ℕ}

/-- Transport along the half-turn, exchanged, in terms of the tangential value at distance one. -/
theorem transport_halfTurn (hN : IsNilpotentSpace J N) (hT : IsInfinitesimalBraidFamily T)
    (hJ : ∀ a b, T a b ∈ J) (i : Fin n) {e : 𝔸} (he1 : e * e = 1)
    (he : ∀ a b, e * T a b * e = T (pairSwap i a) (pairSwap i b)) {g : ℝ → 𝔸}
    (hg : IsTangentialSolution (pairChord i T) (pairRegular i T (halfTurnCentre i)) g (3 / 2))
    {G : ℝ → 𝔸} (hG0 : G 0 = 1)
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt G (halfTurnRate T i s * G s) (Icc 0 1) s) :
    e * G 1 = g 1 * (e * exp ((Real.pi * I : ℂ) • pairChord i T)) * Ring.inverse (g 1) := by
  set C := pairChord i T
  set q : ℝ → ℂ := fun σ => exp ((Real.pi * I : ℂ) * σ) with hq_def
  have hqn : ∀ σ, ‖q σ‖ = 1 := fun σ => by
    simp only [q, ← Complex.exp_eq_exp_ℂ]
    rw [show (Real.pi * I : ℂ) * σ = ((Real.pi * σ : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hq0 : ∀ σ, q σ ≠ 0 := fun σ h => by simpa [h] using hqn σ
  have hqd : ∀ σ, HasDerivAt q ((Real.pi * I : ℂ) * q σ) σ := fun σ => by
    have := ((hasDerivAt_id σ).ofReal_comp.const_mul (Real.pi * I : ℂ)).cexp
    simp only [Complex.exp_eq_exp_ℂ, id] at this
    exact this.congr_deriv (by simp [q, mul_comm])
  have hLd : ∀ σ : ℝ, HasDerivAt (fun σ : ℝ => (Real.pi * I : ℂ) * σ)
      ((Real.pi * I : ℂ) * q σ / q σ) σ := fun σ => by
    rw [mul_div_cancel_right₀ _ (hq0 σ)]
    simpa using (hasDerivAt_id σ).ofReal_comp.const_mul (Real.pi * I : ℂ)
  have hseg : ∀ σ, ∀ t ∈ Ico (0 : ℝ) (3 / 2), (t : ℂ) * q σ ∈ Metric.ball (0 : ℂ) 3 :=
    fun σ t ht => by
      simp [hqn, abs_of_nonneg ht.1]
      linarith [ht.2]
  have hρI := halfTurnField_mem hJ i
  have hρ := differentiableOn_halfTurnField (T := T) i
  have hex : ∀ σ, ∃ f, IsTangentialSolution C (segmentRegular (halfTurnField i T) (q σ)) f (3 / 2)
      :=
    fun σ => exists_isTangentialSolution hN (by norm_num) (hJ _ _)
      (continuousOn_segmentRegular hρ.continuousOn (hseg σ)) fun t _ => segmentRegular_mem hρI _ t
  choose f hf using hex
  have hE := isSolutionOn_endpoint hN (hJ _ _) hρI Metric.isOpen_ball hρ
    (c := -1) (d := 2) (q := q) (fun σ _ => hqd σ)
    ((differentiable_const _).mul (fun σ => (hqd σ).differentiableAt)).differentiableOn
    (fun σ _ => hLd σ) (by norm_num : (1 : ℝ) < 3 / 2) (fun σ _ => hseg σ) (fun σ _ => hq0 σ)
    fun σ _ => hf σ
  set E : ℝ → 𝔸 := fun σ => f σ 1 * exp (((Real.pi * I : ℂ) * σ) • C)
  -- both are solutions along the half-turn
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-1) 2 := fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hq'd : ContinuousOn (fun σ => halfTurnRate T i σ) (Icc 0 1) :=
    continuousOn_finsetSum _ fun p _ =>
      (FiniteType.KZ.continuousOn_logVelocity_halfTurn (n := n + 1) i p.2.ne).smul
        continuousOn_const
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hq'd
  have hD : ∀ σ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun u => G u * E 0 - E u)
      ((1 : ℂ) • (halfTurnRate T i σ * (G σ * E 0 - E σ))) (Icc 0 1) σ := fun σ hσ => by
    refine ((hG σ hσ).mul_const (E 0) |>.sub (hE σ (hsub hσ)).hasDerivWithinAt).congr_deriv ?_
    rw [one_smul, mul_sub, mul_assoc, halfTurnRate_eq_radialCoeff hT i hσ]
  have h1 := (LinearExpansion.eq_zero_of_solution (1 : ℂ) hK hD (Or.inl (by simp [hG0]))).2
  -- the ends
  have h12 : (1 : ℝ) ∈ Ioo (0 : ℝ) (3 / 2) := by norm_num
  have hq00 : q 0 = 1 := by simp [q]
  have hq11 : q 1 = -1 := by simp [q, ← Complex.exp_eq_exp_ℂ, Complex.exp_pi_mul_I]
  have hf0 : f 0 1 = g 1 := (hf 0).eqOn hN (hJ _ _)
    (fun t _ => segmentRegular_mem hρI _ t) (by
      have : segmentRegular (halfTurnField i T) (q 0) = pairRegular i T (halfTurnCentre i) := by
        funext t
        rw [segmentRegular, hq00, one_smul, mul_one, halfTurnField_ofReal]
      rw [this]; exact hg) h12
  have heC : e * C * e = C := by
    rw [he, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact hT.symm _ _
  have hcomm : ∀ x, e * x * e = x → Commute e x := fun x hx => by
    have := congrArg (e * ·) hx
    simp only [← mul_assoc, he1, one_mul] at this
    exact this.symm
  have heg : IsTangentialSolution C (segmentRegular (halfTurnField i T) (-1))
      (fun t => e * g t * e) (3 / 2) := by
    refine ⟨fun t ht => (((hg.1 t ht).const_mul e).mul_const e).congr_deriv ?_, ?_⟩
    · have : poleCoeff C (segmentRegular (halfTurnField i T) (-1)) t * e =
          e * poleCoeff C (pairRegular i T (halfTurnCentre i)) t := by
        have hneg : -halfTurnField i T (-(t : ℂ)) * e = e * halfTurnField i T t := by
          rw [← mul_halfTurnField_mul i he, mul_assoc, he1, mul_one]
        simp only [poleCoeff, segmentRegular, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
          (hcomm C heC).eq]
        congr 1
        rw [← halfTurnField_ofReal, mul_neg_one, neg_one_smul, ← neg_mul, hneg]
      simp only [← mul_assoc]
      rw [← this]
    · have := (hg.2.const_mul e).mul_const e
      rw [mul_one, he1] at this
      refine this.congr fun t => ?_
      simp only [← mul_assoc]
      rw [show Commute e (logExp (-C) t) from ((hcomm C heC).neg_right.smul_right _).exp_right]
  have hf1 : f 1 1 = e * g 1 * e := (hf 1).eqOn hN (hJ _ _)
    (fun t _ => segmentRegular_mem hρI _ t) (by rw [hq11]; exact heg) h12
  have hu : IsUnit (g 1) := hg.isUnit hN (hJ _ _) (by
    have := continuousOn_segmentRegular hρ.continuousOn (hseg 0)
    refine this.congr fun t _ => ?_
    rw [segmentRegular, hq00, one_smul, mul_one, halfTurnField_ofReal]
    rfl)
    (fun t _ => crossSum_mem hJ _) h12
  simp only [E, hf0, hf1, Complex.ofReal_zero, mul_zero, zero_smul, exp_zero, mul_one,
    Complex.ofReal_one, sub_eq_zero] at h1
  calc e * G 1 = e * (G 1 * g 1) * Ring.inverse (g 1) := by
        rw [← mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
    _ = _ := by rw [h1]; simp only [← mul_assoc, he1, one_mul]

end Canon.NilpotentODE
