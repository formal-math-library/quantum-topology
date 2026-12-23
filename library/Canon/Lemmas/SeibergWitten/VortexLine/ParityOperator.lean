/-
Operators of Dirac type that respect the parity near vortex lines.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.ParityHessian

/-!
# Operators that respect the parity near vortex lines

The extended Hessian near a solution with vortex lines is large on even fields near the lines and
on all fields away from them. So a solution `V` of `L V = s - q`, where `q` is small compared with
`ρ V` and its odd part with the even part of `ρ V`, is odd near the lines up to order `ρ⁻¹`.

## Main definition

* `SeibergWitten.VortexLine.IsParityOperator`: these operators.

## Main results

* `SeibergWitten.VortexLine.IsParityOperator.mul_norm_sub_smulField_le`: the estimate away from the
  lines.
* `SeibergWitten.VortexLine.exists_mul_norm_evenField_le`: the estimate of the even part near them.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields jetNorm jetNorm_nonneg meanNorm systemApply)
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}

/-- The part of a field that the involution fixes. -/
def evenField : Module.End ℝ (FrameFields he SpinorPair) where
  toFun F := .mk he (fun y => evenPart (F y)) (evenPart.contMDiff.comp F.contMDiff)
  map_add' F G := FrameFields.ext' (funext fun y => map_add evenPart (F y) (G y))
  map_smul' c F := FrameFields.ext' (funext fun y => map_smul evenPart c (F y))

/-- The product of fields with a function. -/
def smulField {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    Module.End ℝ (FrameFields he SpinorPair) where
  toFun F := .mk he (fun y => f y • F y) (hf.smul F.contMDiff)
  map_add' F G := FrameFields.ext' (funext fun y => smul_add (f y) (F y) (G y))
  map_smul' c F := FrameFields.ext' (funext fun y => smul_comm (f y) c (F y))

/-- The derivative of fields along the frame. -/
def derivField (k : Fin 3) : Module.End ℝ (FrameFields he SpinorPair) where
  toFun F := .mk he (frameDeriv e k F) (contMDiff_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn he k) F.contMDiff)
  map_add' F G := FrameFields.ext' (funext fun y => frameDeriv_fun_add e k
    (F.contMDiff.mdifferentiableAt (by simp)) (G.contMDiff.mdifferentiableAt (by simp)))
  map_smul' c F := FrameFields.ext' (funext fun y => frameDeriv_const_smul k c
    (F.contMDiff.mdifferentiableAt (by simp)))

/-- An operator of Dirac type whose term of order zero is, where `χ` does not vanish, that of the
odd field `W` of size `ρ` up to a bounded term. It is bounded below by `ρ` on even fields there and
on all fields that vanish where `χ` is one. -/
structure IsParityOperator (K ρ : ℝ) (χ : Y → ℝ) (W : Y → SpinorPair)
    (T : Y → SpinorPair →L[ℝ] SpinorPair) (L : Module.End ℝ (FrameFields he SpinorPair)) :
    Prop where
  coe_apply (F : FrameFields he SpinorPair) : ⇑(L F) = systemApply sliceSymbol T e F
  contMDiff_cutoff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ
  cutoff_mem (y : Y) : χ y ∈ Set.Icc 0 1
  abs_frameDeriv_le (k : Fin 3) (y : Y) : |frameDeriv e k χ y| ≤ K
  contMDiff_field : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ W
  parity_field (y : Y) : parity (W y) = -W y
  norm_field_le (y : Y) : ‖W y‖ ≤ K * ρ ∧ ‖frameDeriv e 0 W y‖ ≤ K * ρ
  norm_sub_le (y : Y) (hy : y ∈ tsupport χ) (v : SpinorPair) :
    ‖T y v - pairTerm (W y) v‖ ≤ K * ‖v‖
  le_even (Z : FrameFields he SpinorPair) (hZ : ∀ y, parity (Z y) = Z y)
    (h0 : ∀ y ∉ tsupport χ, Z y = 0) : ρ * ‖Z‖ + jetNorm e 1 Z ≤ K * ‖L Z‖
  le_off (F : FrameFields he SpinorPair) (h0 : ∀ y, χ y = 1 → F y = 0) : ρ * ‖F‖ ≤ K * ‖L F‖

variable {K ρ : ℝ} {χ : Y → ℝ} {W : Y → SpinorPair} {T : Y → SpinorPair →L[ℝ] SpinorPair}
  {L : Module.End ℝ (FrameFields he SpinorPair)}

omit [T2Space Y] in
/-- The part of the operator that respects the parity. -/
theorem IsParityOperator.exists_eq_add (h : IsParityOperator K ρ χ W T L)
    (F : FrameFields he SpinorPair) (h0 : ∀ y ∉ tsupport χ, F y = 0) :
    ∃ P R : FrameFields he SpinorPair, L F = P + R ∧ (∀ y, ‖R y‖ ≤ K * ‖F y‖) ∧
      ∀ y, P y = ∑ k, sliceSymbol k (frameDeriv e k F y) + pairTerm (W y) (F y) := by
  have hf := contMDiff_totalSpace_of_isLocalFrameOn he
  set P : FrameFields he SpinorPair := .mk he (fun y => ∑ k, sliceSymbol k (frameDeriv e k F y) +
    pairTerm (W y) (F y)) ((contMDiff_finsetSum fun k _ => (sliceSymbol k).contMDiff.comp
      (contMDiff_frameDeriv (hf k) F.contMDiff)).add
        (contMDiff_bilin pairTerm h.contMDiff_field F.contMDiff)) with hP
  refine ⟨P, L F - P, (add_sub_cancel _ _).symm, fun y => ?_, fun y => rfl⟩
  have h2 : (L F - P) y = T y (F y) - pairTerm (W y) (F y) := by
    rw [FrameFields.coe_sub, Pi.sub_apply, h.coe_apply]
    show (∑ k, sliceSymbol k (frameDeriv e k F y)) + T y (F y) - (_ + _) = _
    abel
  rw [h2]
  by_cases hy : y ∈ tsupport χ
  · exact h.norm_sub_le y hy _
  · simp [h0 y hy]

/-- The operator on fields of different parity. -/
theorem exists_abs_inner_le_of_isParityOperator (hK : 0 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ρ χ W T (L : Module.End ℝ (FrameFields he SpinorPair)), 1 ≤ ρ →
      IsParityOperator K ρ χ W T L → ∀ X Z : FrameFields he SpinorPair,
      (∀ y, parity (X y) = -X y ∧ parity (Z y) = Z y) → (∀ y ∉ tsupport χ, X y = 0 ∧ Z y = 0) →
      |⟪L X, L Z⟫| ≤ C * ‖L Z‖ * (‖X‖ + ‖L X‖ / ρ) := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_abs_inner_le_of_parity he
  refine ⟨C₀ * (K + K * K) + K + K * K + K * K * K, by positivity,
    fun ρ χ W T L hρ h X Z hp hs => ?_⟩
  obtain ⟨P, R, h1, h2, h3⟩ := h.exists_eq_add X fun y hy => (hs y hy).1
  obtain ⟨P', R', h1', h2', h3'⟩ := h.exists_eq_add Z fun y hy => (hs y hy).2
  replace h2 := norm_le_mul_norm_of_forall hK h2
  replace h2' := norm_le_mul_norm_of_forall hK h2'
  have h4 := h0 X Z P P' W (K * ρ) (by positivity) h.contMDiff_field h.norm_field_le
    (fun y => ⟨(hp y).1, (hp y).2, h.parity_field y⟩) h3 h3'
  have h5 := h.le_even Z (fun y => (hp y).2) fun y hy => (hs y hy).2
  have h6 : 0 ≤ jetNorm e 1 Z := jetNorm_nonneg _ _
  have h7 : ⟪L X, L Z⟫ = ⟪P, P'⟫ + ⟪L X, R'⟫ + ⟪R, L Z⟫ - ⟪R, R'⟫ := by
    rw [h1, h1']
    simp only [inner_add_left, inner_add_right]
    ring
  have h8 := abs_real_inner_le_norm (L X) R'
  have h9 := abs_real_inner_le_norm R (L Z)
  have h10 := abs_real_inner_le_norm R R'
  have h11 : ρ * ‖Z‖ ≤ K * ‖L Z‖ := by linarith
  have h12 : ‖Z‖ ≤ K * ‖L Z‖ / ρ := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h13 : |⟪L X, L Z⟫| ≤ |⟪P, P'⟫| + |⟪L X, R'⟫| + |⟪R, L Z⟫| + |⟪R, R'⟫| := by
    rw [h7]
    exact (abs_sub _ _).trans (add_le_add (abs_add_three _ _ _) le_rfl)
  have hρ0 : 0 < ρ := by linarith
  have h14 : |⟪P, P'⟫| ≤ C₀ * ‖X‖ * (K * ‖L Z‖ + K * (K * ‖L Z‖)) := by
    refine h4.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
    · linarith [mul_nonneg hρ0.le (norm_nonneg Z)]
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h11 hK
  have h15 : |⟪L X, R'⟫| ≤ K * K * ‖L Z‖ * (‖L X‖ / ρ) := by
    refine h8.trans ((mul_le_mul_of_nonneg_left (h2'.trans
      (mul_le_mul_of_nonneg_left h12 hK)) (norm_nonneg _)).trans_eq ?_)
    ring
  have h16 : |⟪R, L Z⟫| ≤ K * ‖X‖ * ‖L Z‖ :=
    h9.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have h17 : |⟪R, R'⟫| ≤ K * ‖X‖ * (K * (K * ‖L Z‖)) :=
    h10.trans (mul_le_mul h2 (h2'.trans (mul_le_mul_of_nonneg_left (h12.trans
      (div_le_self (by positivity) hρ)) hK)) (norm_nonneg _) (by positivity))
  have h18 : 0 ≤ ‖L X‖ / ρ := by positivity
  have h19 := mul_nonneg (norm_nonneg (L Z)) h18
  nlinarith [mul_nonneg hC₀ (mul_nonneg hK h19), mul_nonneg hC₀ (mul_nonneg (mul_nonneg hK hK) h19),
    mul_nonneg hK h19, mul_nonneg (mul_nonneg hK (mul_nonneg hK hK)) h19,
    mul_nonneg (mul_nonneg hK hK) (mul_nonneg (norm_nonneg (L Z)) (norm_nonneg X))]

omit [T2Space Y] in
/-- Products with functions between zero and one are not longer. -/
theorem norm_smulField_le {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (h : ∀ y, f y ∈ Set.Icc 0 1) (F : FrameFields he SpinorPair) : ‖smulField hf F‖ ≤ ‖F‖ := by
  have h := norm_le_mul_norm_of_forall (U := smulField hf F) (V := F) zero_le_one fun y => by
    show ‖f y • F y‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (h y).1]
    exact mul_le_mul_of_nonneg_right (h y).2 (norm_nonneg _)
  rwa [one_mul] at h

omit [T2Space Y] in
/-- The even part of a field is not longer. -/
theorem norm_evenField_le (F : FrameFields he SpinorPair) : ‖evenField F‖ ≤ ‖F‖ := by
  have h := norm_le_mul_norm_of_forall (U := evenField F) (V := F) zero_le_one fun y => by
    rw [one_mul]
    exact norm_evenPart_le _
  rwa [one_mul] at h

omit [T2Space Y] in
/-- The odd part of a field is not longer. -/
theorem norm_sub_evenField_le (F : FrameFields he SpinorPair) : ‖F - evenField F‖ ≤ ‖F‖ := by
  have h := norm_le_mul_norm_of_forall (U := F - evenField F) (V := F) zero_le_one fun y => by
    rw [one_mul]
    exact norm_sub_evenPart_le _
  rwa [one_mul] at h

/-- The even part of a field that is supported where the operator respects the parity. -/
theorem exists_norm_sq_le_of_isParityOperator (hK : 0 ≤ K) : ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 1 ≤ ρ₀ ∧
    ∀ ρ χ W T (L : Module.End ℝ (FrameFields he SpinorPair)), ρ₀ ≤ ρ →
      IsParityOperator K ρ χ W T L → ∀ M : FrameFields he SpinorPair,
      (∀ y ∉ tsupport χ, M y = 0) → ‖L (evenField M)‖ ^ 2 ≤ 2 * ⟪L M, L (evenField M)⟫ +
        C * (‖M‖ + ‖L M‖ / ρ) * ‖L (evenField M)‖ := by
  obtain ⟨C, hC, h0⟩ := exists_abs_inner_le_of_isParityOperator (he := he) hK
  refine ⟨2 * C, 1 + 2 * C, by positivity, by linarith, fun ρ χ W T L hρ h M hM => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have h1 := h0 ρ χ W T L (by linarith) h (M - evenField M) (evenField M)
    (fun y => ⟨parity_sub_evenPart _, parity_evenPart _⟩) fun y hy => ⟨by
      show M y - evenPart (M y) = 0
      rw [hM y hy, map_zero, sub_zero], by
      show evenPart (M y) = 0
      rw [hM y hy, map_zero]⟩
  have h2 := norm_sub_evenField_le M
  generalize evenField M = Z at h1 h2 ⊢
  have h3 : ⟪L (M - Z), L Z⟫ = ⟪L M, L Z⟫ - ‖L Z‖ ^ 2 := by
    rw [map_sub, inner_sub_left, real_inner_self_eq_norm_sq]
  have h4 : ‖L (M - Z)‖ ≤ ‖L M‖ + ‖L Z‖ := by
    rw [map_sub]
    exact norm_sub_le _ _
  have h5 : ‖L (M - Z)‖ / ρ ≤ ‖L M‖ / ρ + ‖L Z‖ / ρ := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right h4 hρ0.le
  have h6 : C * ‖L Z‖ * (‖L Z‖ / ρ) ≤ 1 / 2 * ‖L Z‖ ^ 2 := by
    have h7 : C / ρ ≤ 1 / 2 := by
      rw [div_le_iff₀ hρ0]
      linarith
    calc _ = C / ρ * ‖L Z‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h7 (sq_nonneg _)
  rw [h3] at h1
  have h8 := (abs_le.1 h1).1
  have h9 := mul_le_mul_of_nonneg_left (add_le_add h2 h5) (mul_nonneg hC (norm_nonneg (L Z)))
  nlinarith

omit [T2Space Y] in
/-- The operator on a product with a function. -/
theorem IsParityOperator.norm_smulField_sub_le (h : IsParityOperator K ρ χ W T L) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hfK : ∀ k y, |frameDeriv e k f y| ≤ K)
    (F : FrameFields he SpinorPair) (y : Y) :
    ‖L (smulField hf F) y - f y • L F y‖ ≤ 3 * K * ‖F y‖ := by
  have h1 : L (smulField hf F) y - f y • L F y =
      ∑ k, sliceSymbol k (frameDeriv e k f y • F y) := by
    rw [h.coe_apply, h.coe_apply]
    show (∑ k, sliceSymbol k (frameDeriv e k (fun y => f y • F y) y)) + T y (f y • F y) -
      f y • ((∑ k, sliceSymbol k (frameDeriv e k F y)) + T y (F y)) = _
    rw [map_smul, smul_add, Finset.smul_sum, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [frameDeriv_fun_smul e k (hf.mdifferentiableAt (by simp))
      (F.contMDiff.mdifferentiableAt (by simp)), map_add, map_smul, map_smul]
    abel
  rw [h1]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]; rfl))
  rw [norm_sliceSymbol, norm_smul]
  exact mul_le_mul_of_nonneg_right (hfK k y) (norm_nonneg _)

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The derivatives of even and odd fields. -/
theorem frameDeriv_of_parity {X : Y → SpinorPair} (hX : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ X)
    {c : ℝ} (h : ∀ y, parity (X y) = c • X y) (k : Fin 3) (y : Y) :
    parity (frameDeriv e k X y) = c • frameDeriv e k X y := by
  rw [← frameDeriv_clm_apply e k parity (hX.mdifferentiableAt (by simp)), funext h]
  exact frameDeriv_const_smul k c (hX.mdifferentiableAt (by simp))

omit [T2Space Y] in
/-- The derivative of an odd field along the first frame field. -/
theorem IsParityOperator.norm_frameDeriv_le (h : IsParityOperator K ρ χ W T L)
    {X : FrameFields he SpinorPair} (hX : ∀ y, parity (X y) = -X y) (h0 : ∀ y ∉ tsupport χ, X y = 0)
    (y : Y) : ‖frameDeriv e 0 X y‖ ≤ ‖L X y - evenPart (L X y)‖ + K * ‖X y‖ := by
  obtain ⟨P, R, h1, h2, h3⟩ := h.exists_eq_add X h0
  have h4 : ∀ k, parity (frameDeriv e k X y) = -frameDeriv e k X y := fun k => by
    have := frameDeriv_of_parity (c := -1) (e := e) X.contMDiff
      (fun y => by rw [hX, neg_one_smul]) k y
    rwa [neg_one_smul] at this
  have h5 : P y - evenPart (P y) = sliceSymbol 0 (frameDeriv e 0 X y) := by
    have h6 : evenPart (sliceSymbol 0 (frameDeriv e 0 X y)) = 0 := evenPart_of_parity_neg (by
      rw [parity_sliceSymbol_zero, h4, map_neg])
    have h7 : ∀ k : Fin 3, k ≠ 0 → evenPart (sliceSymbol k (frameDeriv e k X y)) =
        sliceSymbol k (frameDeriv e k X y) := fun k hk => evenPart_of_parity (by
      rw [parity_sliceSymbol _ hk, h4, map_neg, neg_neg])
    have h8 : evenPart (pairTerm (W y) (X y)) = pairTerm (W y) (X y) := evenPart_of_parity (by
      rw [parity_pairTerm, h.parity_field, hX, map_neg, map_neg, _root_.neg_apply, neg_neg])
    rw [h3, Fin.sum_univ_three, map_add, map_add, map_add, h6, h7 1 (by decide), h7 2 (by decide),
      h8]
    abel
  have h6 : sliceSymbol 0 (frameDeriv e 0 X y) =
      (L X y - evenPart (L X y)) - (R y - evenPart (R y)) := by
    rw [← h5, h1, FrameFields.coe_add, Pi.add_apply, map_add]
    abel
  rw [← norm_sliceSymbol (v := frameDeriv e 0 X y) 0, h6]
  exact (_root_.norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sub_evenPart_le _).trans (h2 y)))

/-- The operator on even fields against a field. -/
theorem exists_abs_inner_le_of_parity_eq
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) : ∃ N : ℝ, 0 ≤ N ∧
    ∀ K ρ χ W T (L : Module.End ℝ (FrameFields he SpinorPair)), 0 ≤ K →
      IsParityOperator K ρ χ W T L → ∀ Q Z : FrameFields he SpinorPair,
      (∀ y, parity (Z y) = Z y) → (∀ y ∉ tsupport χ, Z y = 0) →
      |⟪Q, L Z⟫| ≤ ‖Q - evenField Q‖ * (‖L Z‖ + K * ‖Z‖) +
        ‖Z‖ * ((K + N) * ‖Q‖ + ‖derivField 0 Q‖) := by
  obtain ⟨N, hN⟩ := isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_frameDivergence he 0).continuous.continuousOn
  refine ⟨|N|, abs_nonneg _, fun K ρ χ W T L hK h Q Z hZ h0 => ?_⟩
  have hf := contMDiff_totalSpace_of_isLocalFrameOn he
  obtain ⟨P, R, h1, h2, h3⟩ := h.exists_eq_add Z h0
  set S : FrameFields he SpinorPair := .mk he (fun y => sliceSymbol 0 (frameDeriv e 0 Z y))
    ((sliceSymbol 0).contMDiff.comp (contMDiff_frameDeriv (hf 0) Z.contMDiff)) with hS
  set G : FrameFields he SpinorPair := .mk he (fun y => sliceSymbol 0 (frameDeriv e 0 Q y +
    frameDivergence he 0 y • Q y)) ((sliceSymbol 0).contMDiff.comp ((contMDiff_frameDeriv (hf 0)
      Q.contMDiff).add ((contMDiff_frameDivergence he 0).smul Q.contMDiff))) with hG
  have h4 : ∀ k y, parity (frameDeriv e k Z y) = frameDeriv e k Z y := fun k y => by
    have := frameDeriv_of_parity (c := 1) (e := e) Z.contMDiff (fun y => by rw [hZ, one_smul]) k y
    rwa [one_smul] at this
  have h5 : ⟪Q, S⟫ = ⟪Z, G⟫ := by
    rw [real_inner_comm]
    exact integral_inner_sliceSymbol he 0 Z.contMDiff Q.contMDiff
  have h6 : ⟪Q, P⟫ = ⟪Q, S⟫ + ⟪Q - evenField Q, P⟫ := by
    have h7 : ⟪evenField Q, P - S⟫ = 0 := by
      rw [FrameFields.inner_def]
      refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
      show ⟪evenPart (Q y), P y - S y⟫ = 0
      rw [real_inner_comm]
      refine inner_eq_zero_of_parity ?_ (parity_evenPart _)
      have h8 : P y - S y = sliceSymbol 1 (frameDeriv e 1 Z y) +
          sliceSymbol 2 (frameDeriv e 2 Z y) + pairTerm (W y) (Z y) := by
        rw [h3, Fin.sum_univ_three, hS, FrameFields.coe_mk]
        abel
      rw [h8, map_add, map_add, parity_sliceSymbol _ (by decide), parity_sliceSymbol _ (by decide),
        parity_pairTerm, h4, h4, hZ, h.parity_field, map_neg, _root_.neg_apply]
      abel
    have h9 : ⟪Q - evenField Q, S⟫ = 0 := by
      rw [FrameFields.inner_def]
      refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
      refine inner_eq_zero_of_parity (parity_sub_evenPart (Q y)) ?_
      rw [hS, FrameFields.coe_mk, parity_sliceSymbol_zero, h4]
    rw [inner_sub_right] at h7
    rw [inner_sub_left] at h9 ⊢
    linarith
  have h7 : ‖G‖ ≤ ‖derivField 0 Q‖ + |N| * ‖Q‖ := by
    have h8 := meanNorm_le_add he (f := G) (g := derivField 0 Q) (h := Q)
      (derivField 0 Q).contMDiff.continuous Q.contMDiff.continuous zero_le_one (abs_nonneg N)
      fun y => by
        rw [hG, FrameFields.coe_mk, norm_sliceSymbol, one_mul]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right ((hN y trivial).trans (le_abs_self _)) (norm_nonneg _)
    rwa [one_mul, ← FrameFields.norm_eq, ← FrameFields.norm_eq, ← FrameFields.norm_eq] at h8
  have h8 := norm_le_mul_norm_of_forall hK h2
  have h9 : ⟪Q, L Z⟫ = ⟪Z, G⟫ + ⟪Q - evenField Q, P⟫ + ⟪Q, R⟫ := by
    rw [h1, inner_add_right, h6, h5]
  have h10 : ‖P‖ ≤ ‖L Z‖ + K * ‖Z‖ := by
    rw [show P = L Z - R by rw [h1, add_sub_cancel_right]]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl h8)
  rw [h9]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add (abs_real_inner_le_norm _ _)
    (abs_real_inner_le_norm _ _)) (abs_real_inner_le_norm _ _)).trans ?_)
  have h11 := mul_le_mul_of_nonneg_left h7 (norm_nonneg Z)
  have h12 := mul_le_mul_of_nonneg_left h10 (norm_nonneg (Q - evenField Q))
  have h13 := mul_le_mul_of_nonneg_left h8 (norm_nonneg Q)
  nlinarith

omit [T2Space Y] in
/-- The operator on a product, for a solution of an equation. -/
theorem IsParityOperator.norm_add_smulField_le (h : IsParityOperator K ρ χ W T L) (hK : 0 ≤ K)
    {V s q : FrameFields he SpinorPair} (hV : L V = s - q) :
    ‖L (smulField h.contMDiff_cutoff V) + smulField h.contMDiff_cutoff q‖ ≤ 3 * K * ‖V‖ + ‖s‖ := by
  have h1 : L (smulField h.contMDiff_cutoff V) + smulField h.contMDiff_cutoff q =
      (L (smulField h.contMDiff_cutoff V) - smulField h.contMDiff_cutoff (L V)) +
        smulField h.contMDiff_cutoff s := by
    rw [hV, map_sub]
    abel
  rw [h1]
  exact (norm_add_le _ _).trans (add_le_add (norm_le_mul_norm_of_forall (by positivity) fun y =>
    h.norm_smulField_sub_le _ h.abs_frameDeriv_le V y) (norm_smulField_le _ h.cutoff_mem s))

omit [T2Space Y] in
/-- The part of a field away from the lines, for smaller values. -/
theorem norm_sub_smulField_le {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (h : ∀ y, f y ≤ 1)
    {V q : FrameFields he SpinorPair} {c : ℝ} (hc : 0 ≤ c) (hq : ∀ y, ‖q y‖ ≤ c * ‖V y‖) :
    ‖q - smulField hf q‖ ≤ c * ‖V - smulField hf V‖ := norm_le_mul_norm_of_forall hc fun y => by
  have h0 : 0 ≤ 1 - f y := sub_nonneg.2 (h y)
  have e1 : ∀ F : FrameFields he SpinorPair, (F - smulField hf F) y = (1 - f y) • F y := fun F => by
    rw [sub_smul, one_smul]
    rfl
  rw [e1, e1, norm_smul, norm_smul, Real.norm_of_nonneg h0]
  exact (mul_le_mul_of_nonneg_left (hq y) h0).trans_eq (by ring)

omit [T2Space Y] in
/-- The odd part near the lines, for smaller values. -/
theorem norm_smulField_sub_evenField_le {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {V q : FrameFields he SpinorPair} {c : ℝ} (hc : 0 ≤ c)
    (hq : ∀ y, f y ≠ 0 → ‖q y - evenPart (q y)‖ ≤ c * ‖evenPart (V y)‖) :
    ‖smulField hf q - evenField (smulField hf q)‖ ≤ c * ‖evenField (smulField hf V)‖ :=
  norm_le_mul_norm_of_forall hc fun y => by
    show ‖f y • q y - evenPart (f y • q y)‖ ≤ _ * ‖evenPart (f y • V y)‖
    rw [map_smul, map_smul, ← smul_sub, norm_smul, norm_smul]
    rcases eq_or_ne (f y) 0 with h3 | h3
    · simp [h3]
    · exact (mul_le_mul_of_nonneg_left (hq y h3) (norm_nonneg _)).trans_eq (by ring)

omit [T2Space Y] in
/-- Small solutions where the operator is large. -/
theorem IsParityOperator.mul_norm_sub_smulField_le (h : IsParityOperator K ρ χ W T L) (hK : 0 ≤ K)
    {V s q : FrameFields he SpinorPair} {ε : ℝ} (hV : L V = s - q) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (hεK : K * ε ≤ 1 / 2) (hq : ∀ y, ‖q y‖ ≤ ε * ρ * ‖V y‖) :
    ρ * ‖V - smulField h.contMDiff_cutoff V‖ ≤ 2 * K * (3 * K * ‖V‖ + 2 * ‖s‖) := by
  set M := smulField h.contMDiff_cutoff V with hM
  have b0 : ρ * ‖V - M‖ ≤ K * ‖L (V - M)‖ := h.le_off _ fun y hy => by
    show V y - χ y • V y = 0
    rw [hy, one_smul, sub_self]
  have b1 : ‖q - smulField h.contMDiff_cutoff q‖ ≤ ε * ρ * ‖V - M‖ :=
    norm_sub_smulField_le _ (fun y => (h.cutoff_mem y).2) (by positivity) hq
  have b3 : L (V - M) = s - (q - smulField h.contMDiff_cutoff q) -
      (L M + smulField h.contMDiff_cutoff q) := by
    rw [map_sub, hV]
    abel
  have b4 := h.norm_add_smulField_le hK hV
  have b5 : ‖L (V - M)‖ ≤ ‖s‖ + ε * ρ * ‖V - M‖ + (3 * K * ‖V‖ + ‖s‖) := by
    rw [b3]
    exact (_root_.norm_sub_le _ _).trans (add_le_add ((_root_.norm_sub_le _ _).trans
      (add_le_add le_rfl b1)) b4)
  have e3 := mul_le_mul_of_nonneg_right hεK (mul_nonneg hρ (norm_nonneg (V - M)))
  have e4 := mul_le_mul_of_nonneg_left b5 hK
  linarith

omit [T2Space Y] in
/-- The derivative of a product along the first frame field, for small right hand sides. -/
theorem IsParityOperator.norm_derivField_smulField_le (h : IsParityOperator K ρ χ W T L)
    (hK : 0 ≤ K) {V q : FrameFields he SpinorPair} {ε : ℝ} (hε : 0 ≤ ε)
    (hq : ∀ y, ‖q y‖ ≤ ε * ‖V y‖)
    (hq' : ∀ y, χ y ≠ 0 → ‖frameDeriv e 0 q y‖ ≤ ε * ‖frameDeriv e 0 V y‖) :
    ‖derivField 0 (smulField h.contMDiff_cutoff q)‖ ≤
      2 * K * ε * ‖V‖ + ε * ‖derivField 0 (smulField h.contMDiff_cutoff V)‖ := by
  have e1 := meanNorm_le_add he (f := derivField 0 (smulField h.contMDiff_cutoff q))
    V.contMDiff.continuous (derivField 0 (smulField h.contMDiff_cutoff V)).contMDiff.continuous
    (a := 2 * K * ε) (b := ε) (by positivity) hε fun y => ?_
  · rwa [← FrameFields.norm_eq, ← FrameFields.norm_eq, ← FrameFields.norm_eq] at e1
  have e2 := fun F : FrameFields he SpinorPair => frameDeriv_fun_smul e 0
    (h.contMDiff_cutoff.mdifferentiableAt (x := y) (by simp))
    (F.contMDiff.mdifferentiableAt (by simp))
  have e3 : ‖frameDeriv e 0 (fun y => χ y • q y) y‖ ≤
      2 * K * ε * ‖V y‖ + ε * ‖frameDeriv e 0 (fun y => χ y • V y) y‖ := by
    have h0 := (h.cutoff_mem y).1
    have h1 := h.abs_frameDeriv_le 0 y
    have h2 : ‖χ y • frameDeriv e 0 V y‖ ≤ ‖frameDeriv e 0 (fun y => χ y • V y) y‖ +
        K * ‖V y‖ := by
      rw [show χ y • frameDeriv e 0 V y = frameDeriv e 0 (fun y => χ y • V y) y -
        frameDeriv e 0 χ y • V y by rw [e2 V]; abel]
      refine (_root_.norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have h3 : ‖χ y • frameDeriv e 0 q y‖ ≤ ε * ‖χ y • frameDeriv e 0 V y‖ := by
      rcases eq_or_ne (χ y) 0 with h4 | h4
      · simp [h4]
      · rw [norm_smul, norm_smul, Real.norm_of_nonneg h0]
        exact (mul_le_mul_of_nonneg_left (hq' y h4) h0).trans_eq (by ring)
    have h4 : ‖frameDeriv e 0 χ y • q y‖ ≤ K * (ε * ‖V y‖) := by
      rw [norm_smul]
      exact mul_le_mul h1 (hq y) (norm_nonneg _) hK
    rw [e2 q]
    have h5 := mul_le_mul_of_nonneg_left h2 hε
    linarith [norm_add_le (χ y • frameDeriv e 0 q y) (frameDeriv e 0 χ y • q y),
      norm_add_le (frameDeriv e 0 χ y • q y) (χ y • frameDeriv e 0 q y)]
  exact e3

omit [T2Space Y] in
/-- The derivative of a field along the first frame field. -/
theorem IsParityOperator.norm_derivField_le (h : IsParityOperator K ρ χ W T L) (hK : 0 ≤ K)
    {M Q : FrameFields he SpinorPair} (hM : ∀ y ∉ tsupport χ, M y = 0) :
    ‖derivField 0 M‖ ≤ ‖derivField 0 (evenField M)‖ + ‖L (evenField M)‖ + ‖L M + Q‖ +
      ‖Q - evenField Q‖ + K * ‖M‖ := by
  have h1 : ∀ y ∉ tsupport χ, (M - evenField M) y = 0 := fun y hy => by
    show M y - evenPart (M y) = 0
    rw [hM y hy, map_zero, sub_zero]
  have h1' : ∀ y, parity ((M - evenField M) y) = -(M - evenField M) y := fun y =>
    parity_sub_evenPart (M y)
  set X := M - evenField M with hX
  have h2 := meanNorm_le_add he (f := derivField 0 X) (L X - evenField (L X)).contMDiff.continuous
    X.contMDiff.continuous zero_le_one hK fun y => by
      rw [one_mul]
      exact h.norm_frameDeriv_le h1' h1 y
  rw [one_mul, ← FrameFields.norm_eq (derivField 0 X), ← FrameFields.norm_eq X,
    ← FrameFields.norm_eq (L X - evenField (L X))] at h2
  have h0 : ∀ a b c : FrameFields he SpinorPair, a - b - evenField (a - b) =
      ((a + c) - evenField (a + c)) - (c - evenField c) - (b - evenField b) := fun a b c => by
    rw [map_sub evenField, map_add evenField]
    abel
  have h3 := h0 (L M) (L (evenField M)) Q
  rw [← map_sub L, ← hX] at h3
  have h4 : ‖L X - evenField (L X)‖ ≤ ‖L M + Q‖ + ‖Q - evenField Q‖ + ‖L (evenField M)‖ := by
    rw [h3]
    exact (_root_.norm_sub_le _ _).trans (add_le_add ((_root_.norm_sub_le _ _).trans (add_le_add
      (norm_sub_evenField_le _) le_rfl)) (norm_sub_evenField_le _))
  have h5 : derivField 0 M = derivField 0 (evenField M) + derivField 0 X := by
    rw [hX, map_sub, add_sub_cancel]
  rw [h5]
  have h6 := mul_le_mul_of_nonneg_left (norm_sub_evenField_le M) hK
  linarith [norm_add_le (derivField 0 (evenField M)) (derivField 0 X)]

omit [T2Space Y] in
/-- Derivatives are bounded by the jet norm. -/
theorem norm_derivField_le_jetNorm (k : Fin 3) (F : FrameFields he SpinorPair) :
    ‖derivField k F‖ ≤ jetNorm e 1 F := by
  have h1 := Finset.single_le_sum (f := fun k => meanNorm e (frameDeriv e k F))
    (fun k _ => ENNReal.toReal_nonneg) (Finset.mem_univ k)
  have h2 : 0 ≤ meanNorm e F := ENNReal.toReal_nonneg
  rw [FrameFields.norm_eq]
  simp only [jetNorm]
  exact h1.trans (le_add_of_nonneg_left h2)

/-- The inequalities between the norms in `exists_mul_norm_evenField_le`. -/
theorem mul_le_of_norm_bounds {K N C ε ρ A v σ z j j₀ a r q d m D I P l : ℝ} (hK : 0 ≤ K)
    (hN : 0 ≤ N) (hC : 0 ≤ C) (hε : 0 < ε) (hρ : 0 < ρ) (hA : 0 ≤ A) (hv : 0 ≤ v) (hσ : 0 ≤ σ)
    (hz : 0 ≤ z) (hj : 0 ≤ j) (hεK : ε * (1 + 4 * (K * (8 * K + N + 3))) = 1)
    (a1 : a ≤ 3 * K * v + σ) (a2 : r ≤ ε * ρ * z) (a3 : q ≤ ε * ρ * v)
    (a4 : d ≤ 2 * K * (ε * ρ) * v + ε * ρ * D)
    (a5 : D ≤ j₀ + A + a + r + K * m) (a6 : ρ * z + j ≤ K * A) (a7 : j₀ ≤ j)
    (a8 : I ≤ r * (A + K * z) + z * ((K + N) * q + d)) (a9 : A ^ 2 ≤ 2 * P + C * (m + l) * A)
    (a10 : m ≤ v) (a11 : z ≤ m) (a12 : P ≤ a * A + I) (a13 : l ≤ a + ε * v) :
    ρ * z ≤ K * (2 * (2 * (3 * K + 1) + C * (3 * K + 3)) + 1) * (v + σ) := by
  set S := v + σ with hS
  have hS0 : 0 ≤ S := by positivity
  have hvS : v ≤ S := by linarith
  have e1 : ε ≤ 1 := by
    linarith [mul_nonneg hε.le (show 0 ≤ 4 * (K * (8 * K + N + 3)) by positivity)]
  set t := ε * (K * A) with ht
  have ht0 : 0 ≤ t := by positivity
  have b0 : ρ * z ≤ K * A := by linarith
  have hρz := mul_nonneg hρ.le hz
  have b1 : ε * ρ * z ≤ t := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left b0 hε.le
  have b2 : t ≤ K * A := mul_le_of_le_one_left (by positivity) e1
  have b3 : a ≤ (3 * K + 1) * S := by linarith [mul_nonneg hK hσ]
  have b4 : D ≤ (2 * K + 1) * A + (4 * K + 1) * S := by
    have : K * m ≤ K * S := mul_le_mul_of_nonneg_left (a10.trans hvS) hK
    linarith
  have b5 : r * (A + K * z) ≤ t * (A + K * S) :=
    mul_le_mul (a2.trans b1) (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (a11.trans (a10.trans hvS)) hK)) (by positivity) ht0
  have b6 : (K + N) * q + d ≤ ε * ρ * ((3 * K + N) * S + ((2 * K + 1) * A + (4 * K + 1) * S)) := by
    have f1 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ K + N by positivity)
    have f2 := mul_le_mul_of_nonneg_left b4 (show 0 ≤ ε * ρ by positivity)
    have f3 := mul_le_mul_of_nonneg_left hvS (show 0 ≤ (3 * K + N) * (ε * ρ) by positivity)
    linarith
  have b7 : z * ((K + N) * q + d) ≤
      t * ((3 * K + N) * S + ((2 * K + 1) * A + (4 * K + 1) * S)) := by
    refine (mul_le_mul_of_nonneg_left b6 hz).trans ?_
    rw [← mul_assoc, mul_comm z]
    exact mul_le_mul_of_nonneg_right b1 (by positivity)
  have b8 : I ≤ t * ((8 * K + N + 3) * (A + S)) := by
    have : t * (A + K * S) + t * ((3 * K + N) * S + ((2 * K + 1) * A + (4 * K + 1) * S)) ≤
        t * ((8 * K + N + 3) * (A + S)) := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ ht0
      linarith [mul_nonneg hK hA, mul_nonneg hN hA]
    linarith
  have b9 : t * ((8 * K + N + 3) * (A + S)) ≤ 1 / 4 * (A * (A + S)) := by
    have : ε * (K * (8 * K + N + 3)) ≤ 1 / 4 := by linarith
    calc _ = ε * (K * (8 * K + N + 3)) * (A * (A + S)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
  have b10 : m + l ≤ (3 * K + 3) * S := by
    have := mul_le_of_le_one_left hv e1
    linarith
  have b11 : A ≤ (2 * (2 * (3 * K + 1) + C * (3 * K + 3)) + 1) * S := by
    rcases hA.eq_or_lt with h | h
    · rw [← h]
      positivity
    · have f1 := mul_le_mul_of_nonneg_right b3 hA
      have f2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b10 hC) hA
      refine le_of_mul_le_mul_right ?_ h
      linarith
  calc ρ * z ≤ K * A := b0
    _ ≤ K * ((2 * (2 * (3 * K + 1) + C * (3 * K + 3)) + 1) * S) := mul_le_mul_of_nonneg_left b11 hK
    _ = _ := by ring

/-- **Small solutions where the operator respects the parity** are odd up to a small part. -/
theorem exists_mul_norm_evenField_le (hK : 0 ≤ K)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) :
    ∃ C ε ρ₀ : ℝ, 0 ≤ C ∧ 0 < ε ∧ 1 ≤ ρ₀ ∧
      ∀ ρ χ W T (L : Module.End ℝ (FrameFields he SpinorPair)), ρ₀ ≤ ρ →
        ∀ (h : IsParityOperator K ρ χ W T L) (V s q : FrameFields he SpinorPair), L V = s - q →
        (∀ y, ‖q y‖ ≤ ε * ρ * ‖V y‖) →
        (∀ y, χ y ≠ 0 → ‖q y - evenPart (q y)‖ ≤ ε * ρ * ‖evenPart (V y)‖ ∧
          ‖frameDeriv e 0 q y‖ ≤ ε * ρ * ‖frameDeriv e 0 V y‖) →
        ρ * ‖evenField (smulField h.contMDiff_cutoff V)‖ ≤ C * (‖V‖ + ‖s‖) := by
  obtain ⟨N, hN, h1⟩ := exists_abs_inner_le_of_parity_eq he
  obtain ⟨C₁, ρ₀, hC₁, hρ₀, h2⟩ := exists_norm_sq_le_of_isParityOperator (he := he) hK
  refine ⟨K * (2 * (2 * (3 * K + 1) + C₁ * (3 * K + 3)) + 1), 1 / (1 + 4 * (K * (8 * K + N + 3))),
    ρ₀, by positivity, by positivity, hρ₀, fun ρ χ W T L hρ h V s q hV hq hq' => ?_⟩
  set ε : ℝ := 1 / (1 + 4 * (K * (8 * K + N + 3))) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε * (1 + 4 * (K * (8 * K + N + 3))) = 1 := by
    rw [hε]
    field_simp
  have hρ0 : 0 < ρ := by linarith
  set M := smulField h.contMDiff_cutoff V with hM
  set Q := smulField h.contMDiff_cutoff q with hQ
  have hM0 : ∀ y ∉ tsupport χ, M y = 0 := fun y hy => by
    show χ y • V y = 0
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  have hZ0 : ∀ y ∉ tsupport χ, evenField M y = 0 := fun y hy => by
    show evenPart (M y) = 0
    rw [hM0 y hy, map_zero]
  have hZp : ∀ y, parity (evenField M y) = evenField M y := fun y => parity_evenPart (M y)
  have a1 := h.norm_add_smulField_le hK hV
  have a2 : ‖Q - evenField Q‖ ≤ ε * ρ * ‖evenField M‖ :=
    norm_smulField_sub_evenField_le _ (by positivity) fun y hy => (hq' y hy).1
  have a3 : ‖Q‖ ≤ ε * ρ * ‖V‖ := (norm_smulField_le _ h.cutoff_mem q).trans
    (norm_le_mul_norm_of_forall (by positivity) hq)
  have a4 := h.norm_derivField_smulField_le hK (by positivity) hq fun y hy => (hq' y hy).2
  have a5 := h.norm_derivField_le (Q := Q) hK hM0
  have a6 := h.le_even _ hZp hZ0
  have a7 := norm_derivField_le_jetNorm 0 (evenField M)
  have a8 := h1 K ρ χ W T L hK h Q _ hZp hZ0
  have a9 := h2 ρ χ W T L hρ h M hM0
  have a10 := norm_smulField_le h.contMDiff_cutoff h.cutoff_mem V
  have a11 := norm_evenField_le M
  have a12 : ⟪L M, L (evenField M)⟫ ≤ ‖L M + Q‖ * ‖L (evenField M)‖ + |⟪Q, L (evenField M)⟫| := by
    have h3 := real_inner_le_norm (L M + Q) (L (evenField M))
    rw [inner_add_left] at h3
    linarith [neg_abs_le ⟪Q, L (evenField M)⟫]
  have a13 : ‖L M‖ / ρ ≤ ‖L M + Q‖ + ε * ‖V‖ := by
    have h3 := _root_.norm_sub_le (L M + Q) Q
    rw [add_sub_cancel_right] at h3
    rw [div_le_iff₀ hρ0]
    nlinarith [norm_nonneg (L M + Q)]
  exact mul_le_of_norm_bounds hK hN hC₁ hε0 hρ0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (jetNorm_nonneg _ _) hε1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13

end SeibergWitten.VortexLine
