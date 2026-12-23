import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.RelatorIdeal
import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.ParameterBound
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The differential of a handle relator

At a solution `(x, y, rest)` of a handle word with `x y ≠ y x`, the determinant equations and the
three entries `00`, `01`, `10` of the relator have independent differentials.
-/

open Matrix MvPolynomial TrivSqZeroExt
open scoped MatrixGroups

namespace Canon.CharacterVariety.Relator

universe u

variable {K : Type u} [Field K] [Algebra ℂ K]

/-- Evaluating in the dual numbers gives the value and the derivative in a direction. -/
theorem snd_aeval_inl_add_inr {ι : Type*} [Fintype ι] (φ v : ι → K) (f : MvPolynomial ι ℂ) :
    TrivSqZeroExt.fst (aeval (fun j => (inl (φ j) + v j • DualNumber.eps : DualNumber K)) f) =
        aeval φ f ∧
    TrivSqZeroExt.snd (aeval (fun j => (inl (φ j) + v j • DualNumber.eps : DualNumber K)) f) =
      ∑ j, v j * aeval φ (pderiv j f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => simp [algebraMap_eq_inl']
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    refine ⟨by simp [hp.1], ?_⟩
    simp only [map_mul, aeval_X, DualNumber.snd_mul, hp.1, hp.2, fst_add, snd_add, fst_inl,
      fst_smul, snd_smul, DualNumber.fst_eps, DualNumber.snd_eps, snd_inl, mul_one, zero_add,
      Derivation.leibniz, smul_eq_mul, map_add]
    simp only [mul_add, Finset.sum_add_distrib, mul_zero, add_zero, Finset.sum_mul]
    rw [Finset.sum_eq_single (f := fun j => v j * (aeval φ p * aeval φ (pderiv j (X i)))) i
      (fun j _ hj => by simp [pderiv_X_of_ne (Ne.symm hj)])
      (fun hi => absurd (Finset.mem_univ i) hi), pderiv_X_self, map_one, mul_one]
    rw [mul_comm (aeval φ p) (v i)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

/-- The inclusion of the constant matrices into those over the dual numbers. -/
noncomputable def constDual : SL(2, K) →* SL(2, DualNumber K) :=
  Matrix.SpecialLinearGroup.map (inlHom K K)

/-- The tangent element `1 + ε U` at the identity for a traceless `U`. -/
noncomputable def tangentOne (U : Matrix (Fin 2) (Fin 2) K) (hU : U.trace = 0) :
    SL(2, DualNumber K) :=
  ⟨Matrix.of fun a b => inl ((1 : Matrix (Fin 2) (Fin 2) K) a b) + U a b • DualNumber.eps, by
    rw [Matrix.trace_fin_two] at hU
    rw [Matrix.det_fin_two]
    refine TrivSqZeroExt.ext ?_ ?_ <;>
      simp [Matrix.one_apply, fst_mul]
    linear_combination hU⟩

omit [Algebra ℂ K] in
theorem coe_tangentOne {U : Matrix (Fin 2) (Fin 2) K} (hU : U.trace = 0) :
    (tangentOne U hU : Matrix (Fin 2) (Fin 2) (DualNumber K)) =
      Matrix.of fun a b => inl ((1 : Matrix (Fin 2) (Fin 2) K) a b) + U a b • DualNumber.eps :=
  rfl

omit [Algebra ℂ K] in
theorem coe_constDual (g : SL(2, K)) :
    (constDual g : Matrix (Fin 2) (Fin 2) (DualNumber K)) =
      (g : Matrix (Fin 2) (Fin 2) K).map inl :=
  rfl

omit [Algebra ℂ K] in
theorem tangentOne_mul {U V : Matrix (Fin 2) (Fin 2) K} (hU : U.trace = 0) (hV : V.trace = 0) :
    tangentOne U hU * tangentOne V hV =
      tangentOne (U + V) (by rw [Matrix.trace_add, hU, hV, add_zero]) := by
  ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [SpecialLinearGroup.coe_mul, coe_tangentOne, Matrix.mul_apply] <;> ring

omit [Algebra ℂ K] in
theorem tangentOne_inv {U : Matrix (Fin 2) (Fin 2) K} (hU : U.trace = 0) :
    (tangentOne U hU)⁻¹ = tangentOne (-U) (by rw [Matrix.trace_neg, hU, neg_zero]) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [tangentOne_mul]
  ext a b <;> fin_cases a <;> fin_cases b <;> simp [coe_tangentOne]

omit [Algebra ℂ K] in
theorem trace_conj {U : Matrix (Fin 2) (Fin 2) K} (hU : U.trace = 0) (g : SL(2, K)) :
    ((g : Matrix (Fin 2) (Fin 2) K) * U * ((g⁻¹ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K)).trace =
      0 := by
  rw [Matrix.trace_mul_cycle, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
    SpecialLinearGroup.coe_one, Matrix.one_mul, hU]

omit [Algebra ℂ K] in
theorem constDual_conj_tangentOne (g : SL(2, K)) {U : Matrix (Fin 2) (Fin 2) K}
    (hU : U.trace = 0) :
    constDual g * tangentOne U hU * (constDual g)⁻¹ =
      tangentOne ((g : Matrix (Fin 2) (Fin 2) K) * U *
        ((g⁻¹ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K)) (trace_conj hU g) := by
  rw [← map_inv]
  have hd := g.2
  rw [Matrix.det_fin_two] at hd
  ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [coe_tangentOne, coe_constDual, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply] <;> grobner

omit [Algebra ℂ K] in
/-- A matrix commuting with two non-commuting matrices is scalar. -/
theorem eq_smul_one_of_commute {C x y : Matrix (Fin 2) (Fin 2) K} (hx : C * x = x * C)
    (hy : C * y = y * C) (hxy : x * y ≠ y * x) : C = C 0 0 • 1 := by
  have e : ∀ a b : Fin 2, (x * y - y * x) a b * C 0 1 = 0 ∧ (x * y - y * x) a b * C 1 0 = 0 ∧
      (x * y - y * x) a b * (C 0 0 - C 1 1) = 0 := by
    have h00 := congrFun (congrFun hx 0) 0
    have h01 := congrFun (congrFun hx 0) 1
    have h10 := congrFun (congrFun hx 1) 0
    have k00 := congrFun (congrFun hy 0) 0
    have k01 := congrFun (congrFun hy 0) 1
    have k10 := congrFun (congrFun hy 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 k00 k01 k10
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta,
        Fin.mk_one] <;>
      refine ⟨?_, ?_, ?_⟩ <;> grobner
  obtain ⟨a, b, hab⟩ : ∃ a b, (x * y - y * x) a b ≠ 0 := by
    by_contra! h
    exact hxy (sub_eq_zero.1 (Matrix.ext h))
  obtain ⟨e1, e2, e3⟩ := e a b
  have e1' := (mul_eq_zero.1 e1).resolve_left hab
  have e2' := (mul_eq_zero.1 e2).resolve_left hab
  have e3' := sub_eq_zero.1 ((mul_eq_zero.1 e3).resolve_left hab)
  ext a b
  fin_cases a <;> fin_cases b <;> simp [e1', e2', e3']

omit [Algebra ℂ K] in
/-- A matrix orthogonal to all traceless matrices is scalar. -/
theorem eq_smul_one_of_trace_mul_eq_zero {M : Matrix (Fin 2) (Fin 2) K}
    (h : ∀ U : Matrix (Fin 2) (Fin 2) K, U.trace = 0 → (M * U).trace = 0) : M = M 0 0 • 1 := by
  have h1 := h !![0, 1; 0, 0] (by simp [Matrix.trace_fin_two])
  have h2 := h !![0, 0; 1, 0] (by simp [Matrix.trace_fin_two])
  have h3 := h !![1, 0; 0, -1] (by simp [Matrix.trace_fin_two])
  simp [Matrix.trace_fin_two, Matrix.mul_apply] at h1 h2 h3
  rw [← sub_eq_add_neg, sub_eq_zero] at h3
  ext a b
  fin_cases a <;> fin_cases b <;> simp [h1, h2, h3]

/-- No nonzero matrix kills the differential of the commutator at a non-commuting pair. -/
theorem eq_zero_of_trace_commutator_differential {C : Matrix (Fin 2) (Fin 2) K}
    (hC : C 1 1 = 0) {x y : SL(2, K)} (hxy : x * y ≠ y * x)
    (h : ∀ U V : Matrix (Fin 2) (Fin 2) K, U.trace = 0 → V.trace = 0 →
      (C * ((x : Matrix (Fin 2) (Fin 2) K) * (U + (y : Matrix (Fin 2) (Fin 2) K) *
        (V - U - ((x⁻¹ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) * V *
          (x : Matrix (Fin 2) (Fin 2) K)) *
        ((y⁻¹ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K)) *
        ((x⁻¹ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K))).trace = 0) : C = 0 := by
  set X := (x : Matrix (Fin 2) (Fin 2) K)
  set Y := (y : Matrix (Fin 2) (Fin 2) K)
  set X' := ((x⁻¹ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K)
  set Y' := ((y⁻¹ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K)
  have hX : X' * X = 1 := by rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
  have hY : Y' * Y = 1 := by rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
  have hX' : X * X' = 1 := by rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
  have hY' : Y * Y' = 1 := by rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
  set D := X' * C * X
  have hD : ∀ U V : Matrix (Fin 2) (Fin 2) K, U.trace = 0 → V.trace = 0 →
      ((D - Y' * D * Y) * U).trace + ((Y' * D * Y - X * (Y' * D * Y) * X') * V).trace = 0 := by
    intro U V hU hV
    have := h U V hU hV
    simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.trace_add, Matrix.trace_sub] at this
    have c1 : (C * (X * U * X')).trace = (D * U).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ X']; simp only [D, Matrix.mul_assoc]
    have c2 : ∀ W, (C * (X * (Y * W * Y') * X')).trace = (Y' * D * Y * W).trace := by
      intro W
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ X', ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ Y']
      simp only [D, Matrix.mul_assoc]
    have c3 : (Y' * D * Y * (X' * V * X)).trace = (X * (Y' * D * Y) * X' * V).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ X]; simp only [Matrix.mul_assoc]
    simp only [Matrix.sub_mul, Matrix.trace_sub]
    rw [c1, c2, c2, c2, c3] at this
    linear_combination this
  have traceConj : ∀ (g g' M : Matrix (Fin 2) (Fin 2) K), g' * g = 1 →
      (g * M * g').trace = M.trace := fun g g' M hg => by
    rw [Matrix.trace_mul_cycle, hg, Matrix.one_mul]
  have hzero : ∀ M : Matrix (Fin 2) (Fin 2) K, M.trace = 0 →
      (∀ U : Matrix (Fin 2) (Fin 2) K, U.trace = 0 → (M * U).trace = 0) → M = 0 := by
    intro M hM hU
    have hs := eq_smul_one_of_trace_mul_eq_zero hU
    rw [hs, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_eq_zero] at hM
    have h2 : (2 : K) ≠ 0 := by
      rw [← map_ofNat (algebraMap ℂ K) 2]
      exact (map_ne_zero (algebraMap ℂ K)).2 two_ne_zero
    rw [hs, hM.resolve_right (by simpa using h2), zero_smul]
  have e1 : D = Y' * D * Y := sub_eq_zero.1 (hzero _
    (by rw [Matrix.trace_sub, traceConj _ _ _ hY', sub_self])
    fun U hU => by simpa using hD U 0 hU (by simp))
  have e2 : Y' * D * Y = X * (Y' * D * Y) * X' := sub_eq_zero.1 (hzero _
    (by rw [Matrix.trace_sub, traceConj X X' _ hX, sub_self])
    fun V hV => by simpa using hD 0 V (by simp) hV)
  rw [← e1] at e2
  have hDx : D * X = X * D := by
    conv_lhs => rw [e2, Matrix.mul_assoc, hX, Matrix.mul_one]
  have hDy : D * Y = Y * D := by
    conv_rhs => rw [e1, Matrix.mul_assoc Y', ← Matrix.mul_assoc Y, hY', Matrix.one_mul]
  have hs := eq_smul_one_of_commute hDx hDy fun e => hxy (Subtype.ext e)
  have hCD : C = X * D * X' := by
    simp only [D, ← Matrix.mul_assoc, hX', Matrix.one_mul]
    rw [Matrix.mul_assoc, hX', Matrix.mul_one]
  rw [hs, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hX'] at hCD
  rw [hCD] at hC ⊢
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hC
  rw [hC, zero_smul]

omit [Algebra ℂ K] in
/-- The differential of the commutator at a pair of matrices. -/
theorem commutator_tangentOne (x y : SL(2, K)) {U V : Matrix (Fin 2) (Fin 2) K}
    (hU : U.trace = 0) (hV : V.trace = 0) :
    constDual x * tangentOne U hU * (constDual y * tangentOne V hV) *
        (constDual x * tangentOne U hU)⁻¹ * (constDual y * tangentOne V hV)⁻¹ *
        constDual (y * x * y⁻¹ * x⁻¹) =
      tangentOne ((x : Matrix (Fin 2) (Fin 2) K) * (U + (y : Matrix (Fin 2) (Fin 2) K) *
        (V - U - ((x⁻¹ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) * V *
          (x : Matrix (Fin 2) (Fin 2) K)) *
        ((y⁻¹ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K)) *
        ((x⁻¹ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K)) (trace_conj (by
          rw [Matrix.trace_add, hU, trace_conj ?_ y, add_zero]
          rw [Matrix.trace_sub, Matrix.trace_sub, hU, hV]
          simpa using trace_conj hV x⁻¹) x) := by
  have key : ∀ (G : Type u) [Group G] (a b u w : G),
      a * u * (b * w) * (a * u)⁻¹ * (b * w)⁻¹ * (b * a * b⁻¹ * a⁻¹) =
        a * (u * (b * (w * u⁻¹ * (a⁻¹ * w⁻¹ * a⁻¹⁻¹)) * b⁻¹)) * a⁻¹ := by
    intros; group
  simp only [map_mul, map_inv]
  rw [key, tangentOne_inv hU, tangentOne_inv hV, tangentOne_mul, ← map_inv constDual x,
    constDual_conj_tangentOne, tangentOne_mul, constDual_conj_tangentOne, tangentOne_mul,
    map_inv, constDual_conj_tangentOne]
  refine Subtype.ext ?_
  simp [coe_tangentOne, sub_eq_add_neg, add_assoc]

variable {τ : Type u} [Fintype τ]

/-- A vector that is orthogonal to the differentials of the determinant equations and of three
relator entries at a non-commuting solution of a handle word is zero. -/
theorem eq_zero_of_forall_differential {s : FreeGroup τ} {ρ : Fin 2 ⊕ τ → SL(2, K)}
    (h : FreeGroup.lift ρ (handleWord s) = 1)
    (hxy : ρ (Sum.inl 0) * ρ (Sum.inl 1) ≠ ρ (Sum.inl 1) * ρ (Sum.inl 0))
    (c : Fin 2 ⊕ τ → K) (d₀ d₁ d₂ : K)
    (hc : ∀ j, (∑ i, c i * evalTuple ℂ ρ (pderiv j ((entryMatrix ℂ i).det - 1))) +
      d₀ * evalTuple ℂ ρ (pderiv j (wordLift ℂ (handleWord s) 0 0 - 1)) +
      d₁ * evalTuple ℂ ρ (pderiv j (wordLift ℂ (handleWord s) 0 1)) +
      d₂ * evalTuple ℂ ρ (pderiv j (wordLift ℂ (handleWord s) 1 0)) = 0) :
    (∀ i, c i = 0) ∧ d₀ = 0 ∧ d₁ = 0 ∧ d₂ = 0 := by
  classical
  set φ : (Fin 2 ⊕ τ) × Fin 2 × Fin 2 → K :=
    fun x => (ρ x.1 : Matrix (Fin 2) (Fin 2) K) x.2.1 x.2.2
  set ψ := fun v : (Fin 2 ⊕ τ) × Fin 2 × Fin 2 → K =>
    aeval (R := ℂ) fun j => (inl (φ j) + v j • DualNumber.eps : DualNumber K)
  have hv : ∀ v, (∑ i, c i * TrivSqZeroExt.snd (ψ v ((entryMatrix ℂ i).det - 1))) +
      d₀ * TrivSqZeroExt.snd (ψ v (wordLift ℂ (handleWord s) 0 0 - 1)) +
      d₁ * TrivSqZeroExt.snd (ψ v (wordLift ℂ (handleWord s) 0 1)) +
      d₂ * TrivSqZeroExt.snd (ψ v (wordLift ℂ (handleWord s) 1 0)) = 0 := by
    intro v
    have := Finset.sum_eq_zero (s := Finset.univ) fun j _ =>
      (mul_eq_zero_of_right (v j) (hc j))
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib] at this
    simp only [ψ, (snd_aeval_inl_add_inr φ v _).2, Finset.mul_sum]
    rw [Finset.sum_comm] at this
    simpa only [mul_left_comm, evalTuple, φ] using this
  have hC : !![d₀, d₂; d₁, 0] = (0 : Matrix (Fin 2) (Fin 2) K) := by
    refine eq_zero_of_trace_commutator_differential (by simp) hxy fun U V hU hV => ?_
    set x := ρ (Sum.inl 0)
    set y := ρ (Sum.inl 1)
    set τ' : Fin 2 ⊕ τ → SL(2, DualNumber K) :=
      Sum.elim ![constDual x * tangentOne U hU, constDual y * tangentOne V hV]
        fun t => constDual (ρ (Sum.inr t))
    set v : (Fin 2 ⊕ τ) × Fin 2 × Fin 2 → K :=
      fun j => TrivSqZeroExt.snd ((τ' j.1 : Matrix (Fin 2) (Fin 2) (DualNumber K)) j.2.1 j.2.2)
    have hψ : ψ v = evalTuple ℂ τ' := by
      refine MvPolynomial.algHom_ext fun ⟨i, a, b⟩ => ?_
      rw [evalTuple_X]
      simp only [ψ, aeval_X]
      refine TrivSqZeroExt.ext ?_ (by simp [v])
      rcases i with i | t
      · fin_cases i <;> fin_cases a <;> fin_cases b <;>
          simp [τ', φ, x, y, coe_constDual, coe_tangentOne, SpecialLinearGroup.coe_mul,
            Matrix.mul_apply]
      · simp [τ', φ, coe_constDual]
    have hz : FreeGroup.lift (fun t => τ' (Sum.inr t)) s =
        constDual (y * x * y⁻¹ * x⁻¹) := by
      have hz0 : FreeGroup.lift (fun t => ρ (Sum.inr t)) s = y * x * y⁻¹ * x⁻¹ := by
        rw [lift_handleWord] at h
        rw [eq_inv_of_mul_eq_one_right h]
        simp only [x, y]
        group
      have e : (constDual (K := K)).comp (FreeGroup.lift fun t => ρ (Sum.inr t)) =
          FreeGroup.lift fun t => τ' (Sum.inr t) := FreeGroup.ext_hom _ _ (fun t => by simp [τ'])
      rw [← e, MonoidHom.comp_apply, hz0]
    have hlift := (lift_handleWord s τ').trans
      ((congrArg (constDual x * tangentOne U hU * (constDual y * tangentOne V hV) *
        (constDual x * tangentOne U hU)⁻¹ * (constDual y * tangentOne V hV)⁻¹ * ·) hz).trans
          (commutator_tangentOne x y hU hV))
    have h0 := hv v
    rw [hψ] at h0
    have hdet : ∀ i, evalTuple ℂ τ' ((entryMatrix ℂ i).det - 1) = 0 := fun i =>
      detIdeal_le_ker τ' (Ideal.subset_span ⟨i, rfl⟩)
    simp only [hdet, map_sub, map_one, evalTuple_wordLift, hlift, snd_zero, snd_sub, snd_one,
      sub_zero, mul_zero, Finset.sum_const_zero, zero_add] at h0
    rw [Matrix.trace_fin_two]
    simp [coe_tangentOne, Matrix.mul_apply] at h0 ⊢
    linear_combination h0
  have hd0 : d₀ = 0 := by simpa using congrFun (congrFun hC 0) 0
  have hd2 : d₂ = 0 := by simpa using congrFun (congrFun hC 0) 1
  have hd1 : d₁ = 0 := by simpa using congrFun (congrFun hC 1) 0
  refine ⟨fun i₀ => ?_, hd0, hd1, hd2⟩
  have h0 := hv fun j => if j.1 = i₀ then φ j else 0
  simp only [hd0, hd1, hd2, zero_mul, add_zero] at h0
  rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [ψ, entryMatrix, Matrix.det_fin_two, hi])
    (fun hi => absurd (Finset.mem_univ i₀) hi)] at h0
  have hdet := (ρ i₀).2
  rw [Matrix.det_fin_two] at hdet
  simp [ψ, φ, entryMatrix, Matrix.det_fin_two] at h0
  have h2 : (2 : K) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℂ K) 2]
    exact (map_ne_zero (algebraMap ℂ K)).2 two_ne_zero
  refine (h0.resolve_right fun e => h2 ?_)
  linear_combination e - 2 * hdet

end Canon.CharacterVariety.Relator
