import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.QuantumAffine.Trivial
import Canon.QuantumGroup.QuantumAffineRepGroup
import Mathlib.Tactic

/-!
# Small type 1 modules of quantum affine algebras

Sign modules, direct sums, one-dimensional modules and the evaluation modules of quantum affine
`sl(2)`, with the transport of highest ℓ-weight vectors along isomorphisms and the root of the
polynomial of an evaluation module.
-/

namespace QuantumGroup

namespace QuantumAffineExampleModules

open QuantumGroup.QuantumAffine TensorProduct Polynomial

/-- Weight vectors of different weights: a scalar determines the exponent when the parameter is
not a root of unity. -/
theorem zpow_injective {v : ℂˣ} (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) {m n : ℤ}
    (h : ((v ^ m : ℂˣ) : ℂ) = ((v ^ n : ℂˣ) : ℂ)) : m = n := by
  have h1 : v ^ (m - n) = 1 := by rw [zpow_sub, Units.ext h, mul_inv_cancel]
  by_contra hne
  have hd : (m - n).natAbs ≠ 0 := by omega
  rcases Int.natAbs_eq (m - n) with e | e <;> rw [e] at h1
  · exact hv _ hd (by rwa [zpow_natCast] at h1)
  · exact hv _ hd (by rwa [zpow_neg, zpow_natCast, inv_eq_one] at h1)

section Transport

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {V W : Type}
  [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V] [AddCommGroup W] [Module ℂ W]
  [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W]

/-- An isomorphism carries highest ℓ-weight vectors to highest ℓ-weight vectors. -/
theorem isHighestLWeightVector_map (e : V ≃ₗ[QuantumAffine C q] W) {π : I → ℂ[X]} {v : V}
    (h : IsHighestLWeightVector C q V π v) : IsHighestLWeightVector C q W π (e v) := by
  refine ⟨fun h0 => h.1 (e.map_eq_zero_iff.1 h0), by rw [← e.map_smul, h.2.1], fun i r => ?_,
    fun i => ?_⟩
  · rw [← e.map_smul, h.2.2.1 i r, map_zero]
  · obtain ⟨h0, Ψ, hΨ, h1, h2⟩ := h.2.2.2 i
    refine ⟨h0, Ψ, fun s n => ?_, h1, h2⟩
    rw [← e.map_smul, hΨ s n]
    exact (e.toLinearMap.map_smul_of_tower _ v)

end Transport

section Products

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- The direct sum of two type 1 modules. -/
noncomputable def prodModule (V W : TypeOneModule C q) : TypeOneModule C q where
  carrier := V × W
  typeOne := by
    refine ⟨fun v => Prod.ext (V.typeOne.1 v.1) (W.typeOne.1 v.2), ?_⟩
    rw [eq_top_iff]
    rintro ⟨v, w⟩ -
    have h1 : ((v, 0) : V × W) ∈ (⨆ y, weightSpace C q V y).map (LinearMap.inl ℂ V W) :=
      ⟨v, by rw [V.typeOne.2]; trivial, rfl⟩
    have h2 : ((0, w) : V × W) ∈ (⨆ y, weightSpace C q W y).map (LinearMap.inr ℂ V W) :=
      ⟨w, by rw [W.typeOne.2]; trivial, rfl⟩
    rw [Submodule.map_iSup] at h1 h2
    have e : ((v, w) : V × W) = (v, 0) + (0, w) := by simp
    rw [e]
    have m1 : (⨆ y, (weightSpace C q V y).map (LinearMap.inl ℂ V W)) ≤
        ⨆ y, weightSpace C q (V × W) y := iSup_mono fun y => by
      rintro _ ⟨u, hu, rfl⟩ i
      exact Prod.ext (hu i) (by simp)
    have m2 : (⨆ y, (weightSpace C q W y).map (LinearMap.inr ℂ V W)) ≤
        ⨆ y, weightSpace C q (V × W) y := iSup_mono fun y => by
      rintro _ ⟨u, hu, rfl⟩ i
      exact Prod.ext (by simp) (hu i)
    exact add_mem (m1 h1) (m2 h2)

end Products

section Evaluation

variable (C : CartanDatum (Fin 1)) (q a : ℂˣ)
  (hv : (qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ) ≠ 0)

/-- An element acts on the evaluation module by its matrix. -/
theorem eval_smul_of (z : QuantumAffine C q) (w : Fin 2 → ℂ) :
    z • RepModule.of (evalEnd C q a hv) w =
      RepModule.of (evalEnd C q a hv) ((evalRep C q a hv z).mulVec w) := rfl

/-- The action of the generator `k`. -/
theorem eval_k (w : Fin 2 → ℂ) :
    (evalRep C q a hv (k C q 1 0)).mulVec w =
      ![(qPow C q 0 : ℂ) * w 0, ((qPow C q 0)⁻¹ : ℂˣ) * w 1] := by
  funext j
  fin_cases j <;>
    simp [evalRep, k, freeK, evalGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The weight spaces: the first vector has weight `1`, the second `-1`. -/
theorem eval_mem_weightSpace (w : Fin 2 → ℂ) (y : Fin 1 → ℤ) :
    (RepModule.of (evalEnd C q a hv) w) ∈ QuantumAffine.weightSpace C q (RepModule (evalEnd C q a hv)) y ↔
      ![(qPow C q 0 : ℂ) * w 0, ((qPow C q 0)⁻¹ : ℂˣ) * w 1] =
        ((qPow C q 0 ^ y 0 : ℂˣ) : ℂ) • w := by
  constructor
  · intro h
    rw [← eval_k C q a hv w]
    have h0 := h 0
    rw [eval_smul_of, ← map_smul] at h0
    exact (RepModule.of (evalEnd C q a hv)).injective h0
  · intro h i
    rw [Fin.eq_zero i, eval_smul_of, eval_k, h, map_smul]

/-- The evaluation module is of type 1. -/
theorem eval_isTypeOne : QuantumAffine.IsTypeOne C q (RepModule (evalEnd C q a hv)) := by
  refine ⟨fun w => ?_, eq_top_iff.2 fun w _ => ?_⟩
  · obtain ⟨w, rfl⟩ := (RepModule.of (evalEnd C q a hv)).surjective w
    rw [eval_smul_of]
    simp [evalRep, cHalf, freeC, evalGen]
  · obtain ⟨u, rfl⟩ := (RepModule.of (evalEnd C q a hv)).surjective w
    have hw : u = ![u 0, 0] + ![0, u 1] := by funext j; fin_cases j <;> simp
    rw [hw, map_add]
    refine add_mem (Submodule.mem_iSup_of_mem (fun _ => 1) ?_)
      (Submodule.mem_iSup_of_mem (fun _ => -1) ?_) <;>
    · rw [eval_mem_weightSpace]
      funext j; fin_cases j <;> simp

/-- The action of `φ^s_{0, s n}` on the first basis vector. -/
theorem eval_phi (s : ℤˣ) (n : ℕ) :
    phi C q s 0 ((s : ℤ) * n) • RepModule.of (evalEnd C q a hv) ![1, 0] =
      (if n = 0 then ((qPow C q 0 ^ (s : ℤ) : ℂˣ) : ℂ)
        else ((s : ℤ) : ℂ) * ((qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ)) *
          ((a ^ (s : ℤ) : ℂˣ) : ℂ) ^ n) • RepModule.of (evalEnd C q a hv) ![1, 0] := by
  rw [RepModule.smul_of, ← map_smul]
  congr 1
  rw [evalEnd_apply, evalRep, phi, QuantumAffine.lift_mk, eval_freePhi,
    if_neg (by rcases Int.units_eq_one_or s with rfl | rfl <;> simp)]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, mul_zero, if_true]
    funext j
    fin_cases j <;> simp [evalGen, Matrix.mulVec_diagonal]
  · rw [if_neg (mul_ne_zero s.ne_zero (by simpa using hn)), if_neg hn]
    funext j
    fin_cases j <;>
      simp [Matrix.smul_mulVec, Matrix.mulVec_diagonal, zpow_mul, zpow_natCast]

/-- The first basis vector is a highest ℓ-weight vector of polynomial
`1 - a v⁻¹ u`: the monomial `Y_{a v⁻¹}`. -/
theorem eval_isHighestLWeightVector (i : Fin 1) :
    QuantumAffine.IsHighestLWeightVector C q (RepModule (evalEnd C q a hv))
      (fun j => if j = i then krPolynomial C q i 1 (a * (qPow C q 0)⁻¹) else 1)
      (RepModule.of (evalEnd C q a hv) ![1, 0]) := by
  obtain rfl := Fin.eq_zero i
  refine ⟨?_, (eval_isTypeOne C q a hv).1 _, fun j r => ?_, fun j => ?_⟩
  · intro h
    have := congrFun (show (![1, 0] : Fin 2 → ℂ) = 0 from h) 0
    simp at this
  · rw [Fin.eq_zero j, RepModule.smul_of]
    have : evalEnd C q a hv (x C q 1 0 r) ![1, 0] = 0 := by
      rw [evalEnd_apply]
      funext p
      fin_cases p <;> simp [evalRep, x, freeX, evalGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [this, map_zero]
  · rw [Fin.eq_zero j]
    set v := qPow C q 0 with hvdef
    have hP : krPolynomial C q 0 1 (a * v⁻¹) = 1 - Polynomial.C ((a : ℂ) * (v : ℂ)⁻¹) * X := by
      simp [krPolynomial]
    simp only [if_true, hP]
    refine ⟨by simp, fun s => PowerSeries.mk fun n => if n = 0 then ((v ^ (s : ℤ) : ℂˣ) : ℂ)
        else ((s : ℤ) : ℂ) * ((v : ℂ) - (v⁻¹ : ℂˣ)) * ((a ^ (s : ℤ) : ℂˣ) : ℂ) ^ n,
      fun s n => by rw [eval_phi, PowerSeries.coeff_mk], ?_, ?_⟩
    all_goals
      have hdeg : (1 - Polynomial.C ((a : ℂ) * (v : ℂ)⁻¹) * X : ℂ[X]).natDegree = 1 := by
        rw [show (1 : ℂ[X]) - Polynomial.C ((a : ℂ) * (v : ℂ)⁻¹) * X =
          Polynomial.C (-((a : ℂ) * (v : ℂ)⁻¹)) * X + Polynomial.C 1 by simp; ring,
          Polynomial.natDegree_linear (by simp)]
      have hc : ∀ c : ℂ, (1 - Polynomial.C ((a : ℂ) * (v : ℂ)⁻¹) * X : ℂ[X]).comp
          (Polynomial.C c * X) = Polynomial.C (-((a : ℂ) * (v : ℂ)⁻¹ * c)) * X + Polynomial.C 1 :=
        fun c => by simp; ring
      rw [hdeg, hc, hc]
    · ext n
      rcases n with _ | n
      · simp
      · rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_C,
          Polynomial.coe_X, mul_add, ← mul_assoc, map_add, PowerSeries.coeff_succ_mul_X]
        simp
        rcases n with _ | n
        · simp; field_simp; ring
        · simp; field_simp; ring
    · have hr : ∀ c : ℂ, c ≠ 0 → (Polynomial.C (-c) * X + Polynomial.C 1 : ℂ[X]).reverse =
          Polynomial.C 1 * X + Polynomial.C (-c) := by
        intro c hc0
        have hd : (Polynomial.C (-c) * X + Polynomial.C 1 : ℂ[X]).natDegree = 1 :=
          Polynomial.natDegree_linear (neg_ne_zero.2 hc0)
        ext n
        rw [Polynomial.coeff_reverse, hd]
        rcases n with _ | _ | n
        all_goals
          first
            | rw [Polynomial.revAt_le (Nat.zero_le 1)]
            | rw [Polynomial.revAt_le le_rfl]
            | rw [← Polynomial.revAtFun_eq, Polynomial.revAtFun, if_neg (by omega)]
        all_goals simp [Polynomial.coeff_one, Polynomial.coeff_X]
      rw [hr _ (by simp), hr _ (by simp)]
      ext n
      rcases n with _ | n
      · simp; field_simp
      · rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_C,
          Polynomial.coe_X, mul_add, ← mul_assoc, map_add, PowerSeries.coeff_succ_mul_X]
        rcases n with _ | n
        · simp
        · simp [PowerSeries.coeff_X, pow_succ, zpow_neg]; field_simp; ring

/-- The evaluation module is simple. -/
theorem eval_isSimpleModule :
    IsSimpleModule (QuantumAffine C q) (RepModule (evalEnd C q a hv)) := by
  have : Nontrivial (RepModule (evalEnd C q a hv)) := inferInstanceAs (Nontrivial (Fin 2 → ℂ))
  refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨inferInstance, fun w hw u => ?_⟩
  obtain ⟨w, rfl⟩ := (RepModule.of (evalEnd C q a hv)).surjective w
  obtain ⟨u, rfl⟩ := (RepModule.of (evalEnd C q a hv)).surjective u
  simp only [LinearMap.toSpanSingleton_apply, RepModule.smul_of, evalEnd_apply]
  have hE := fun z => (evalRep C q a hv).map_mul (x C q 1 0 0) z
  set E := x C q 1 0 0
  set F := x C q (-1) 0 0
  have hA : ∀ w : Fin 2 → ℂ, (evalRep C q a hv E).mulVec w = ![w 1, 0] ∧
      (evalRep C q a hv F).mulVec w = ![0, w 0] ∧
      (evalRep C q a hv (E * F)).mulVec w = ![w 0, 0] := by
    intro w
    refine ⟨?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;>
      simp [E, F, evalRep, x, freeX, evalGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.mul_apply]
  obtain ⟨z, hz⟩ : ∃ z, (evalRep C q a hv z).mulVec w = ![1, 0] := by
    by_cases h0 : w 0 = 0
    · have h1 : w 1 ≠ 0 := fun h1 => hw (by
        rw [show w = 0 from funext fun j => by fin_cases j <;> assumption, map_zero])
      exact ⟨(w 1)⁻¹ • E, by rw [map_smul, Matrix.smul_mulVec, (hA w).1]; simp [h1]⟩
    · exact ⟨(w 0)⁻¹ • (E * F), by rw [map_smul, Matrix.smul_mulVec, (hA w).2.2]; simp [h0]⟩
  refine ⟨(u 0 • (1 : QuantumAffine C q) + u 1 • F) * z, ?_⟩
  congr 1
  rw [map_mul, ← Matrix.mulVec_mulVec, hz, map_add, map_smul, map_smul, map_one, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, (hA _).2.1]
  funext j
  fin_cases j <;> simp

/-- A vector killed by `x^+_0` is a multiple of the first basis vector. -/
theorem eval_second_eq_zero {w : Fin 2 → ℂ}
    (h : x C q 1 0 0 • RepModule.of (evalEnd C q a hv) w = 0) : w 1 = 0 := by
  rw [RepModule.smul_of, evalEnd_apply] at h
  have := congrFun (show (evalRep C q a hv (x C q 1 0 0)).mulVec w = 0 from h) 0
  simpa [evalRep, x, freeX, evalGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this

end Evaluation

section Signs

variable {I : Type} (C : CartanDatum I) (q : ℂˣ) (ε : I → ℤˣ)

/-- The values of a sign module: `x, h ↦ 0`, `k_i ↦ ε_i`, `c^{1/2} ↦ 1`. -/
def signGen : Gen I → ℂ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl (_, i))) => ((ε i : ℤ) : ℂ)
  | .inr (.inr (.inr _)) => 1

/-- The central powers act by `1`. -/
theorem sign_freeCPow (n : ℤ) :
    FreeAlgebra.lift ℂ (signGen ε) (freeCPow n) = 1 := by
  unfold freeCPow freeC
  split <;> simp [signGen]

/-- The Cartan–Drinfeld elements act by `δ_{n,0} ε_i`. -/
theorem sign_freePhi (s : ℤˣ) (i : I) (n : ℤ) :
    FreeAlgebra.lift ℂ (signGen ε) (freePhi C q s i n) =
      if n = 0 then ((ε i : ℤ) : ℂ) else 0 := by
  rw [freePhi]
  split
  · next h =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [expCoeff_zero, freeK, signGen]
    · rw [if_neg hn, map_mul, map_expCoeff]
      have hz : ∀ (a : ℕ → ℂ) (N : ℕ), N ≠ 0 → (∀ m, a m = 0) → expCoeff a N = 0 := by
        intro a N hN ha
        refine Finset.sum_eq_zero fun l _ => ?_
        have : (PowerSeries.mk fun m => if m = 0 then 0 else a m) = 0 := by ext m; simp [ha]
        rw [this]
        rcases l with _ | l <;> simp [hN]
      rw [hz _ _ (by rcases Int.units_eq_one_or s with rfl | rfl <;> simp at h ⊢ <;> omega)
        (fun m => by split <;> simp [freeH, signGen]), mul_zero]
  · next h =>
    rw [map_zero, if_neg]
    rintro rfl
    simp at h

/-- The character with `k_i ↦ ε_i`. -/
noncomputable def signHom : QuantumAffine C q →ₐ[ℂ] ℂ :=
  QuantumAffine.lift (signGen ε) (by
    rintro u w (⟨s, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
      ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
      ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
      ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩)
    · simp [freeC, signGen]
    · simp [mul_comm]
    · rcases Int.units_eq_one_or (ε i) with h | h <;> simp [freeK, signGen, h]
    · simp [mul_comm]
    · simp [mul_comm]
    · simp [freeX, signGen]
    · split <;> simp [freeH, signGen, sign_freeCPow]
    · simp [freeH, freeX, signGen]
    · simp [freeX, signGen]
    · simp [freeX, signGen, sign_freePhi, sign_freeCPow]
    · simp [freeX, signGen]
    · simp [freeSerre, freeX, signGen])

/-- The values of the character on the generators `x` and `k`. -/
theorem signHom_values (s : ℤˣ) (i : I) (r : ℤ) :
    signHom C q ε (x C q s i r) = 0 ∧ signHom C q ε (k C q s i) = ((ε i : ℤ) : ℂ) := by
  constructor <;> simp [signHom, x, k, freeX, freeK, signGen]

/-- The value of the character on `φ^s_{i,n}`. -/
theorem signHom_phi (s : ℤˣ) (i : I) (n : ℤ) :
    signHom C q ε (phi C q s i n) = if n = 0 then ((ε i : ℤ) : ℂ) else 0 := by
  simp [signHom, phi, sign_freePhi]

/-- The sign representation on `ℂ`. -/
noncomputable def signEnd : QuantumAffine C q →ₐ[ℂ] Module.End ℂ ℂ :=
  (Algebra.lmul ℂ ℂ).comp (signHom C q ε)

/-- A sign character that is a weight gives a type 1 module. -/
noncomputable def signModule (y : I → ℤ)
    (hy : ∀ i, ((qPow C q i ^ y i : ℂˣ) : ℂ) = ((ε i : ℤ) : ℂ)) : TypeOneModule C q :=
  @TypeOneModule.mk I C q (RepModule (signEnd C q ε)) _ _ _ _
    (inferInstanceAs (Module.Finite ℂ ℂ)) (by
      refine ⟨fun w => ?_, eq_top_iff.2 fun w _ => Submodule.mem_iSup_of_mem y fun i => ?_⟩
      · change RepModule.of (signEnd C q ε) (signHom C q ε (cHalf C q 1) * (show ℂ from w)) = w
        simp [signHom, cHalf, freeC, signGen]
        exact congrArg _ (one_mul _)
      · change RepModule.of (signEnd C q ε) (signHom C q ε (k C q 1 i) * (show ℂ from w)) = _
        rw [(signHom_values C q ε 1 i 0).2, ← hy i]
        rfl)

/-- A sign module is trivial only for all signs `1`. -/
theorem isTrivialModule_signModule_iff (y : I → ℤ)
    (hy : ∀ i, ((qPow C q i ^ y i : ℂˣ) : ℂ) = ((ε i : ℤ) : ℂ)) :
    IsTrivialModule C q (signModule C q ε y hy) → ∀ i, ε i = 1 := by
  intro h i
  have h1 : signHom C q ε (k C q 1 i) * 1 = 1 := (h.2 (RepModule.of (signEnd C q ε) 1) i).1
  rw [(signHom_values C q ε 1 i 0).2, mul_one] at h1
  rcases Int.units_eq_one_or (ε i) with h2 | h2
  · exact h2
  · rw [h2] at h1
    norm_num at h1

/-- A sign module is simple. -/
theorem isSimpleModule_signModule (y : I → ℤ)
    (hy : ∀ i, ((qPow C q i ^ y i : ℂˣ) : ℂ) = ((ε i : ℤ) : ℂ)) :
    IsSimpleModule (QuantumAffine C q) (signModule C q ε y hy) := by
  have : Nontrivial (signModule C q ε y hy) := inferInstanceAs (Nontrivial ℂ)
  refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨inferInstance, fun w hw u => ?_⟩
  refine ⟨algebraMap ℂ (QuantumAffine C q) ((show ℂ from u) / (show ℂ from w)), ?_⟩
  rw [LinearMap.toSpanSingleton_apply, algebraMap_smul]
  exact div_mul_cancel₀ (show ℂ from u) hw

/-- The sign module of the signs `1`. -/
noncomputable def unitModule : TypeOneModule C q :=
  signModule C q (fun _ => 1) 0 (fun _ => by simp)

/-- The sign module of the signs `1` is trivial. -/
theorem isTrivialModule_unitModule : IsTrivialModule C q (unitModule C q) := by
  refine ⟨Module.finrank_self ℂ, fun v i => ⟨?_, fun s r => ?_⟩⟩
  · change (show ℂ from signHom C q (fun _ => 1) (k C q 1 i) * (show ℂ from v)) = _
    rw [(signHom_values C q _ 1 i 0).2]
    simp
    exact one_mul (show ℂ from v)
  · change (show ℂ from signHom C q (fun _ => 1) (x C q s i r) * (show ℂ from v)) = _
    rw [(signHom_values C q _ s i r).1]
    exact zero_mul _

section Characters

variable {C q}

/-- Every word on which `w` is built from lowering or raising generators is killed. -/
theorem map_foldr_wOperator [Fintype I] [DecidableEq I] (χ : QuantumAffine C q →ₐ[ℂ] ℂ)
    (hx : ∀ s i r, χ (x C q s i r) = 0) (l : List I) (s : ℤˣ) (z : QuantumAffine C q)
    (hz : χ z = 0) : χ (l.foldr (wOperator C q s) z) = 0 := by
  induction l with
  | nil => exact hz
  | cons a t ih => simp [wOperator, ih, hx]

/-- One-dimensional modules killed by all `x` tensor to the one with the product of the
characters. -/
theorem isTensorProduct_of_characters [Fintype I] [DecidableEq I]
    {l : List I} {j : I} (hp : IsHighestRootPath C l j) {V W T : TypeOneModule C q}
    (χV χW χT : QuantumAffine C q →ₐ[ℂ] ℂ) (eV : V ≃ₗ[ℂ] ℂ) (eW : W ≃ₗ[ℂ] ℂ) (eT : T ≃ₗ[ℂ] ℂ)
    (hV : ∀ z v, eV (z • v) = χV z * eV v) (hW : ∀ z w, eW (z • w) = χW z * eW w)
    (hT : ∀ z v, eT (z • v) = χT z * eT v)
    (hxV : ∀ s i r, χV (x C q s i r) = 0) (hxW : ∀ s i r, χW (x C q s i r) = 0)
    (hxT : ∀ s i r, χT (x C q s i r) = 0)
    (hk : ∀ s i, χT (k C q s i) = χV (k C q s i) * χW (k C q s i)) :
    IsTensorProduct C q V W T := by
  let φ : V ⊗[ℂ] W ≃ₗ[ℂ] T :=
    ((TensorProduct.congr eV eW).trans (TensorProduct.lid ℂ ℂ)).trans eT.symm
  have hφ : ∀ v w, eT (φ (v ⊗ₜ w)) = eV v * eW w := fun v w => by simp [φ]
  refine ⟨l, j, hp, φ, fun v w => ⟨fun i => ?_, fun i => ?_, fun s i => ?_, ?_, ?_⟩⟩
  all_goals apply eT.injective
  all_goals simp only [hT, map_add, hφ, hV, hW]
  all_goals simp only [eZero, fZero, map_mul, map_foldr_wOperator χV hxV l _ _ (hxV _ _ _),
    map_foldr_wOperator χW hxW l _ _ (hxW _ _ _), map_foldr_wOperator χT hxT l _ _ (hxT _ _ _),
    hxV, hxW, hxT, hk]
  all_goals ring

end Characters

end Signs

/-- The Cartan datum of type `A₁ × A₁`. -/
def typeA1A1 : CartanDatum (Fin 2) :=
  CartanDatum.ofSymm !![2, 0; 0, 2] (fun i => by fin_cases i <;> rfl)
    (fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢)
    (Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl)

/-- The decomposable datum `A₁ × A₁` has no highest root, hence no tensor products. -/
theorem not_isTensorProduct_A1A1 (q : ℂˣ) (V W T : TypeOneModule typeA1A1 q) :
    ¬ IsTensorProduct typeA1A1 q V W T := by
  rintro ⟨l, j, ⟨-, hp⟩, -⟩
  have hinv : ∀ β ∈ typeA1A1.roots, β 0 = 0 ∨ β 1 = 0 := by
    rintro β ⟨α, ⟨i, hi, hne⟩, hred⟩
    induction hred with
    | refl =>
      fin_cases i
      · exact Or.inr (hne 1 (by decide))
      · exact Or.inl (hne 0 (by decide))
    | tail _ h ih =>
      obtain ⟨k, hk, hk'⟩ := h
      fin_cases k
      · have := hk' 1 (by decide)
        simp [CartanDatum.toWeight, CartanDatum.simpleRoot, typeA1A1, CartanDatum.ofSymm,
          Fin.sum_univ_two] at hk
        omega
      · have := hk' 0 (by decide)
        simp [CartanDatum.toWeight, CartanDatum.simpleRoot, typeA1A1, CartanDatum.ofSymm,
          Fin.sum_univ_two] at hk
        omega
  have hroot : ∀ i : Fin 2, Pi.single i (1 : ℤ) ∈ typeA1A1.roots := fun i =>
    ⟨_, ⟨i, Pi.single_eq_same i 1, fun j hj => Pi.single_eq_of_ne hj 1⟩, .refl⟩
  have h0 : typeA1A1.highestRoot = 0 := by
    rw [CartanDatum.highestRoot, CartanDatum.greatestRoot, dif_neg]
    rintro ⟨θ, hθ, hmax⟩
    have h1 := hmax _ (hroot 0) 0
    have h2 := hmax _ (hroot 1) 1
    simp at h1 h2
    rcases hinv θ hθ with h | h <;> omega
  have := congrFun (hp.trans h0) j
  simp [pathSum] at this
  omega

/-- In `sl(2)` the parameter `q_i` is `q`. -/
theorem qPow_A1 (q : ℂˣ) : qPow (CartanDatum.typeA 1) q 0 = q := by
  simp [qPow, CartanDatum.typeA, CartanDatum.ofSymm]

/-- The evaluation module of quantum affine `sl(2)` as a type 1 module. -/
noncomputable def evalTwo (q a : ℂˣ) (hv : (qPow (CartanDatum.typeA 1) q 0 : ℂ) -
    ((qPow (CartanDatum.typeA 1) q 0)⁻¹ : ℂˣ) ≠ 0) : TypeOneModule (CartanDatum.typeA 1) q :=
  @TypeOneModule.mk _ _ q (RepModule (evalEnd (CartanDatum.typeA 1) q a hv)) _ _ _ _
    (inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ))) (eval_isTypeOne _ q a hv)

/-- A one-dimensional type 1 module is trivial when no `q_i` is a root of unity. -/
theorem isTrivialModule_of_finrank_one {I : Type} (C : CartanDatum I) (q : ℂˣ)
    (hq : ∀ i, ∀ n : ℕ, n ≠ 0 → qPow C q i ^ n ≠ 1) (V : TypeOneModule C q)
    (h1 : Module.finrank ℂ V = 1) : IsTrivialModule C q V := by
  obtain ⟨e, he0, hspan⟩ := finrank_eq_one_iff'.1 h1
  obtain ⟨y, hy⟩ : ∃ y, weightSpace C q V y ≠ ⊥ := by
    by_contra hall
    push Not at hall
    have htop := V.typeOne.2
    simp [hall] at htop
    exact he0 (Submodule.mem_bot ℂ |>.1 (htop ▸ Submodule.mem_top))
  have hyall : ∀ v : V, v ∈ weightSpace C q V y := by
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hy
    intro v
    obtain ⟨c, rfl⟩ := hspan v
    obtain ⟨d, rfl⟩ := hspan u
    have hd : d ≠ 0 := fun h => hu0 (by simp [h])
    have := Submodule.smul_mem (weightSpace C q V y) (c * d⁻¹) hu
    rwa [smul_smul, mul_assoc, inv_mul_cancel₀ hd, mul_one] at this
  have hk : ∀ (v : V) i, k C q 1 i • v = ((qPow C q i ^ y i : ℂˣ) : ℂ) • v :=
    fun v i => hyall v i
  have hz1 : ∀ i (m : ℤ), qPow C q i ^ m = 1 ↔ m = 0 := fun i m =>
    ⟨fun h => zpow_injective (hq i) (by rw [h, zpow_zero]),
      fun h => by rw [h, zpow_zero]⟩
  have hx : ∀ (v : V) s i r, x C q s i r • v = 0 := by
    intro v s i r
    by_contra hne
    have h2 := congrArg (fun z : QuantumAffine C q => z • v) (k_mul_x (C := C) (q := q) s i i r)
    simp only [mul_smul, smul_assoc, hk] at h2
    rw [smul_comm (x C q s i r) ((_ : ℂˣ) : ℂ) v, smul_smul, C.cartan_diag] at h2
    have h3 := smul_left_injective ℂ hne h2
    rw [← Units.val_mul, Units.val_inj, right_eq_mul, hz1] at h3
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp at h3
  refine ⟨h1, fun v i => ⟨?_, fun s r => hx v s i r⟩⟩
  have hc := congrArg (fun z : QuantumAffine C q => z • v) (x_zero_commutator (C := C) (q := q) i)
  simp only [sub_smul, mul_smul, hx, sub_zero, smul_assoc] at hc
  have hv0 : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := by
    intro h0
    refine hq i 2 two_ne_zero ?_
    rw [sub_eq_zero, Units.val_inj] at h0
    rw [pow_two]
    nth_rw 1 [h0]
    exact inv_mul_cancel _
  rw [eq_comm, smul_eq_zero_iff_right (inv_ne_zero hv0), sub_eq_zero] at hc
  have hm : k C q (-1) i • k C q 1 i • v = v := by
    rw [← mul_smul]
    have := k_mul_k_neg (C := C) (q := q) (-1) i
    rw [neg_neg] at this
    rw [this, one_smul]
  have hkk : k C q 1 i • k C q 1 i • v = v := by
    have h4 : k C q (-1) i • k C q 1 i • v = k C q 1 i • k C q 1 i • v := by
      rw [hk v i, smul_comm (k C q (-1) i), ← hc, hk v i, smul_comm (k C q 1 i)]
      rw [hk v i]
    rw [← h4, hm]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rw [hk v i, smul_comm, hk v i, smul_smul] at hkk
  have h5 := smul_left_injective ℂ hv (hkk.trans (one_smul ℂ v).symm)
  rw [← Units.val_mul, Units.val_eq_one, ← zpow_add, hz1] at h5
  rw [hk v i, show y i = 0 by omega]
  simp

/-- The polynomial of every highest ℓ-weight vector of the evaluation module has the root of
`1 - a q⁻¹ u`, for `q` not a root of unity. -/
theorem isRoot_of_isHighestLWeightVector_eval (q a : ℂˣ)
    (hv : (qPow (CartanDatum.typeA 1) q 0 : ℂ) -
      ((qPow (CartanDatum.typeA 1) q 0)⁻¹ : ℂˣ) ≠ 0) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {π : Fin 1 → ℂ[X]} {w : evalTwo q a hv}
    (h : IsHighestLWeightVector (CartanDatum.typeA 1) q (evalTwo q a hv) π w) :
    (π 0).IsRoot ((q : ℂ) * (a : ℂ)⁻¹) := by
  obtain ⟨w, rfl⟩ := (RepModule.of (evalEnd (CartanDatum.typeA 1) q a hv)).surjective w
  obtain ⟨hne, -, hx, hpsi⟩ := h
  obtain ⟨hc0, Ψ, hΨ, hmul, -⟩ := hpsi 0
  have hw1 := eval_second_eq_zero (CartanDatum.typeA 1) q a hv (hx 0 0)
  have hw : w = w 0 • ![(1 : ℂ), 0] := by
    funext j
    fin_cases j <;> simp [hw1]
  have hw0 : w 0 ≠ 0 := fun h0 => hne (by rw [hw, h0, zero_smul, map_zero]; rfl)
  have hqv := qPow_A1 q
  have hΨn : ∀ n, PowerSeries.coeff n (Ψ 1) =
      if n = 0 then (q : ℂ) else ((q : ℂ) - (q⁻¹ : ℂˣ)) * (a : ℂ) ^ n := by
    intro n
    have h1 : phi (CartanDatum.typeA 1) q 1 0 (((1 : ℤˣ) : ℤ) * n) •
        RepModule.of (evalEnd (CartanDatum.typeA 1) q a hv) w =
        PowerSeries.coeff n (Ψ 1) • RepModule.of (evalEnd (CartanDatum.typeA 1) q a hv) w :=
      hΨ 1 n
    rw [hw, map_smul, smul_comm, eval_phi, smul_smul, smul_smul,
      ← map_smul, ← map_smul] at h1
    have h2 := congrFun ((RepModule.of (evalEnd (CartanDatum.typeA 1) q a hv)).injective h1) 0
    simp [hqv] at h2
    refine mul_left_cancel₀ hw0 (Eq.trans ?_ (Eq.trans h2.symm ?_))
    · rw [mul_comm]
    · split <;> simp
  have hgeo : Ψ 1 * (1 - PowerSeries.C (a : ℂ) * PowerSeries.X) =
      PowerSeries.C (q : ℂ) - PowerSeries.C ((q : ℂ)⁻¹ * a) * PowerSeries.X := by
    ext n
    rw [mul_sub, mul_one, mul_comm (PowerSeries.C (a : ℂ)), ← mul_assoc]
    rcases n with _ | _ | n
    · simpa using hΨn 0
    · simp [hΨn, PowerSeries.coeff_C]
      ring
    · simp [hΨn]
      ring
  rw [hqv] at hmul
  set P := π 0 with hP
  have key : ((Polynomial.C (q : ℂ) - Polynomial.C ((q : ℂ)⁻¹ * a) * X) *
      P.comp (Polynomial.C (q : ℂ) * X) : ℂ[X]) =
      Polynomial.C ((q : ℂ) ^ P.natDegree) * P.comp (Polynomial.C ((q⁻¹ : ℂˣ) : ℂ) * X) *
        (1 - Polynomial.C (a : ℂ) * X) := by
    apply Polynomial.coe_inj.1
    rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_sub,
      Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_C,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one, ← hgeo, mul_right_comm]
    rw [hmul]
    simp
  have k0 := congrArg (Polynomial.eval 0) key
  have hP0 : P.eval 0 = 1 := (Polynomial.coeff_zero_eq_eval_zero P).symm.trans hc0
  simp [Polynomial.eval_comp, hP0] at k0
  have hdeg : P.natDegree = 1 := by
    have : (1 : ℤ) = (P.natDegree : ℤ) :=
      zpow_injective hq (by simpa using k0)
    omega
  have hPeq := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg.le
  rw [hc0] at hPeq
  have hev : ∀ u : ℂ, ((q : ℂ) - (q : ℂ)⁻¹ * a * u) * (P.coeff 1 * (q * u) + 1) =
      q * (P.coeff 1 * ((q : ℂ)⁻¹ * u) + 1) * (1 - a * u) := by
    intro u
    have := congrArg (Polynomial.eval u) key
    rw [hdeg] at this
    rw [hPeq] at this
    simpa using this
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  have ha0 : (a : ℂ) ≠ 0 := a.ne_zero
  have e1 := hev (q * (a : ℂ)⁻¹)
  have hne2 : (q : ℂ) ^ 2 - 1 ≠ 0 := by
    intro h0
    refine hq 2 two_ne_zero (Units.ext ?_)
    simpa [sub_eq_zero] using h0
  rw [Polynomial.IsRoot, hPeq]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  field_simp at e1
  have e2 : P.coeff 1 * q + a = 0 := by
    refine (mul_eq_zero.1 (?_ : ((q : ℂ) ^ 2 - 1) * (P.coeff 1 * q + a) = 0)).resolve_left hne2
    linear_combination e1
  field_simp
  linear_combination e2

/-- A tensor product has the product of the dimensions. -/
theorem finrank_of_isTensorProduct {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {q : ℂˣ} {V W T : TypeOneModule C q} (h : IsTensorProduct C q V W T) :
    Module.finrank ℂ T = Module.finrank ℂ V * Module.finrank ℂ W := by
  obtain ⟨-, -, -, φ, -⟩ := h
  rw [← φ.finrank_eq, Module.finrank_tensorProduct]

/-- The parameter `2`, which is not a root of unity. -/
noncomputable def two : ℂˣ :=
  Units.mk0 2 two_ne_zero

/-- `2` is not a root of unity. -/
theorem two_pow_ne_one (n : ℕ) (hn : n ≠ 0) : two ^ n ≠ 1 := by
  intro h
  have h1 := congrArg Units.val h
  simp only [two, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at h1
  have h2 : (2 : ℕ) ^ n = 1 := by exact_mod_cast h1
  exact absurd h2 (Nat.one_lt_two_pow hn).ne'

/-- The hypothesis of the evaluation modules at `2`. -/
theorem two_hv : (qPow (CartanDatum.typeA 1) two 0 : ℂ) -
    ((qPow (CartanDatum.typeA 1) two 0)⁻¹ : ℂˣ) ≠ 0 := by
  rw [qPow_A1]
  norm_num [two]

end QuantumAffineExampleModules

end QuantumGroup
