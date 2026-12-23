import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.Cocycle
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Trace

/-!
# Derivations at a character with full span are cocycles

Let the values of `ρ` span all matrices, say those at `e i` are a basis. Gram's formula gives the
coordinates of every value as functions of the traces, so a derivation at the character moves
them to first order. The failure of this motion to respect products is a two-cocycle of the
algebra of matrices, which is a coboundary for an explicit reason. So the derivation is the
velocity of a cocycle.

## Main results

* `exists_cocycle_of_pointDerivation`: every derivation at such a character comes from a cocycle;
* `exists_eq_coboundary`: a cocycle that moves no trace is a coboundary.
-/

noncomputable section

open Matrix TrivSqZeroExt
open scoped MatrixGroups

namespace Canon.CharacterVariety.Tangent

universe u

variable {π : Type u} [Group π] {ρ : π →* SL(2, ℂ)}

/-- The trace of a left multiplication of two-by-two matrices is twice the trace. -/
theorem trace_mulLeft (A : M₂) : LinearMap.trace ℂ M₂ (LinearMap.mulLeft ℂ A) = 2 * A.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ (Fin 2) (Fin 2))]
  simp [Matrix.trace, Fintype.sum_prod_type, Algebra.leftMulMatrix_eq_repr_mul,
    Fin.sum_univ_two, Matrix.stdBasis, Matrix.mul_apply]
  ring

/-- A matrix with zero trace against all values of a representation of full span is zero. -/
theorem eq_zero_of_forall_trace_mul (hρ : Submodule.span ℂ (Set.range fun g => (ρ g : M₂)) = ⊤)
    {M : M₂} (h : ∀ g, (M * (ρ g : M₂)).trace = 0) : M = 0 := by
  refine Matrix.ext fun i j => ?_
  have hall : ∀ N : M₂, (M * N).trace = 0 := fun N => by
    have hN : N ∈ Submodule.span ℂ (Set.range fun g => (ρ g : M₂)) := hρ ▸ Submodule.mem_top
    induction hN using Submodule.span_induction with
    | mem x hx => obtain ⟨g, rfl⟩ := hx; exact h g
    | zero => simp
    | add x y _ _ hx hy => simp [mul_add, trace_add, hx, hy]
    | smul c x _ hx => simp [trace_smul, hx]
  simpa [Matrix.trace_mul_single] using hall (Matrix.single j i 1)

/-- Some four values of a representation of full span are a basis. -/
theorem exists_basis (hρ : Submodule.span ℂ (Set.range fun g => (ρ g : M₂)) = ⊤) :
    ∃ (e : Fin 4 → π) (E : Module.Basis (Fin 4) ℂ M₂), ∀ i, E i = (ρ (e i) : M₂) := by
  obtain ⟨s, hs, hsp, hli⟩ := exists_linearIndependent ℂ (Set.range fun g => (ρ g : M₂))
  let B : Module.Basis s ℂ M₂ := Module.Basis.mk hli (by rw [Subtype.range_coe, hsp, hρ])
  have : Finite s := Module.Finite.finite_basis B
  have := Fintype.ofFinite s
  have hc : Fintype.card s = 4 := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_matrix]
    simp
  choose e he using fun i : Fin 4 => hs ((Fintype.equivFinOfCardEq hc).symm i).2
  exact ⟨e, B.reindex (Fintype.equivFinOfCardEq hc), fun i => by simp [B, he]⟩

/-- A matrix times a matrix unit of the first column. -/
private theorem mul_single_zero (A : M₂) (i : Fin 2) :
    A * Matrix.single i 0 1 = ∑ j, A j i • Matrix.single j 0 1 := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- A matrix unit of the first row times a matrix. -/
private theorem single_zero_mul (A : M₂) (j : Fin 2) :
    ∑ i, A j i • Matrix.single 0 i (1 : ℂ) = Matrix.single 0 j 1 * A := by
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The unit as a sum of products of matrix units. -/
private theorem sum_single_mul_single :
    (∑ i : Fin 2, Matrix.single i 0 (1 : ℂ) * Matrix.single 0 i 1) = (1 : M₂) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]

/-- The linear map whose inner derivation is a given derivation of matrices along a
representation. -/
theorem derivation_eq_commutator (hρ : Submodule.span ℂ (Set.range fun g => (ρ g : M₂)) = ⊤)
    (d : M₂ →ₗ[ℂ] M₂)
    (hd : ∀ g h, d ((ρ g : M₂) * (ρ h : M₂)) =
      d (ρ g : M₂) * (ρ h : M₂) + (ρ g : M₂) * d (ρ h : M₂)) :
    ∃ X : M₂, ∀ g, d (ρ g : M₂) = X * (ρ g : M₂) - (ρ g : M₂) * X := by
  refine ⟨∑ i, d (Matrix.single i 0 1) * Matrix.single 0 i 1, fun g => ?_⟩
  set A := (ρ g : M₂)
  have hA : ∀ c, d (A * c) = d A * c + A * d c := fun c => by
    have hc : c ∈ Submodule.span ℂ (Set.range fun h => (ρ h : M₂)) := hρ ▸ Submodule.mem_top
    induction hc using Submodule.span_induction with
    | mem x hx => obtain ⟨h, rfl⟩ := hx; exact hd g h
    | zero => simp
    | add x y _ _ hx hy => simp only [mul_add, map_add, hx, hy]; abel
    | smul c x _ hx => simp [map_smul, hx, smul_add]
  have e : ∑ i, d (A * Matrix.single i 0 1) * Matrix.single 0 i 1 =
      (∑ i, d (Matrix.single i 0 1) * Matrix.single 0 i 1) * A := by
    simp only [mul_single_zero, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, mul_assoc,
      ← single_zero_mul,
      Finset.mul_sum, mul_smul_comm]
    rw [Finset.sum_comm]
  rw [← e]
  simp only [hA, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [sum_single_mul_single, mul_one, add_sub_cancel_right]

/-- A cocycle that moves no trace is a coboundary. -/
theorem exists_eq_coboundary (hρ : Submodule.span ℂ (Set.range fun g => (ρ g : M₂)) = ⊤)
    {u : π → M₂} (hu : u ∈ cocycles ρ) (h : ∀ g, (u g * (ρ g : M₂)).trace = 0) :
    ∃ X, u = coboundary ρ X := by
  obtain ⟨e, E, hE⟩ := exists_basis hρ
  let d : M₂ →ₗ[ℂ] M₂ := E.constr ℂ fun i => u (e i) * (ρ (e i) : M₂)
  have hQ : ∀ x y, u (x * y) * (ρ (x * y) : M₂) =
      u x * (ρ x : M₂) * (ρ y : M₂) + (ρ x : M₂) * (u y * (ρ y : M₂)) := fun x y => by
    rw [hu.2, map_mul, SpecialLinearGroup.coe_mul, add_mul, ← mul_assoc (u x),
      ← mul_assoc (adjointAction (ρ x) (u y)), adjointAction_mul_coe, mul_assoc (ρ x : M₂)]
  have hpair : ∀ g k, (u g * (ρ g : M₂) * (ρ k : M₂)).trace =
      -((ρ g : M₂) * (u k * (ρ k : M₂))).trace := fun g k => by
    have := h (g * k)
    rw [hQ, trace_add] at this
    exact eq_neg_of_add_eq_zero_left this
  have hd : ∀ g, d (ρ g : M₂) = u g * (ρ g : M₂) := fun g => by
    refine sub_eq_zero.1 (eq_zero_of_forall_trace_mul hρ fun k => ?_)
    have hdi : ∀ i, (d (E i) * (ρ k : M₂)).trace = -(E i * (u k * (ρ k : M₂))).trace := fun i => by
      rw [Module.Basis.constr_basis, hE]
      exact hpair _ _
    rw [sub_mul, trace_sub, hpair, ← E.sum_repr (ρ g : M₂)]
    simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul, hdi,
      sub_neg_eq_add, ← Finset.sum_add_distrib, smul_neg, neg_add_cancel, Finset.sum_const_zero]
  obtain ⟨X, hX⟩ := derivation_eq_commutator hρ d fun g k => by
    rw [← SpecialLinearGroup.coe_mul, ← map_mul, hd, hd, hd, hQ]
  refine ⟨-X, funext fun g => ?_⟩
  have hg := (hd g).symm.trans (hX g)
  have := congrArg (· * ((ρ g)⁻¹ : SL(2, ℂ)).1) hg
  simp only [sub_mul, mul_assoc, coe_mul_coe_inv, mul_one] at this
  rw [coboundary_apply, map_neg, adjointAction_apply, mul_assoc, this]
  abel

section Gram

variable (e : Fin 4 → π)

/-- The trace form of the values at `e`, as functions on the characters. -/
def gramMatrix : Matrix (Fin 4) (Fin 4) (coordinateRing π) :=
  Matrix.of fun i j => regularTraceFunction π (e i * e j)

/-- The coordinates at `e` of the value at `g`, times the Gram determinant. -/
def cramerCoord (g : π) : Fin 4 → coordinateRing π :=
  (gramMatrix e).adjugate *ᵥ fun j => regularTraceFunction π (g * e j)

/-- Evaluation of functions at the character of a representation. -/
def evalPoint (σ : π →* SL(2, ℂ)) : coordinateRing π →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) (point σ)).comp (coordinateRing π).val

theorem coordinateRing_ext {f h : coordinateRing π}
    (hfh : ∀ σ : π →* SL(2, ℂ), evalPoint σ f = evalPoint σ h) : f = h := by
  refine Subtype.ext (funext fun χ => ?_)
  obtain ⟨_, σ, rfl⟩ := χ
  exact hfh σ

theorem regularTraceFunction_mul_comm (g h : π) :
    regularTraceFunction π (g * h) = regularTraceFunction π (h * g) :=
  coordinateRing_ext fun σ => by
    show (σ (g * h) : M₂).trace = (σ (h * g) : M₂).trace
    rw [map_mul, map_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, trace_mul_comm]

theorem regularTraceFunction_inv (g : π) :
    regularTraceFunction π g⁻¹ = regularTraceFunction π g :=
  coordinateRing_ext fun σ => by
    show (σ g⁻¹ : M₂).trace = (σ g : M₂).trace
    simp [SpecialLinearGroup.coe_inv, adjugate_fin_two, trace_fin_two, add_comm]

theorem cramerCoord_self (i j : Fin 4) :
    cramerCoord e (e j) i = if i = j then (gramMatrix e).det else 0 := by
  have h := congrFun (congrFun (adjugate_mul (gramMatrix e)) i) j
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  rw [← h, cramerCoord, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg _ (regularTraceFunction_mul_comm _ _)

/-- Cramer's rule at a representation whose values at `e` are a basis. -/
theorem eval_cramerCoord (σ : π →* SL(2, ℂ)) (hσ : evalPoint σ (gramMatrix e).det ≠ 0) :
    ∃ E : Module.Basis (Fin 4) ℂ M₂, (∀ i, E i = (σ (e i) : M₂)) ∧ ∀ g i,
      evalPoint σ (cramerCoord e g i) = evalPoint σ (gramMatrix e).det * E.repr (σ g : M₂) i := by
  set G : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => ((σ (e i) : M₂) * (σ (e j) : M₂)).trace
  have hG : (evalPoint σ).mapMatrix (gramMatrix e) = G := by
    ext i j
    show (σ (e i * e j) : M₂).trace = _
    rw [map_mul, SpecialLinearGroup.coe_mul]
    rfl
  have hdet : evalPoint σ (gramMatrix e).det = G.det := by rw [AlgHom.map_det, hG]
  have hli : LinearIndependent ℂ fun i => (σ (e i) : M₂) := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have h0 : G *ᵥ c = 0 := funext fun i => by
      have := congrArg (fun N => ((σ (e i) : M₂) * N).trace) hc
      simpa [Finset.mul_sum, trace_sum, trace_smul, G, Matrix.mulVec, dotProduct,
        mul_comm (c _)] using this
    exact congrFun ((Matrix.exists_mulVec_eq_zero_iff.not.2 (hdet ▸ hσ) |> fun h =>
      not_not.1 fun hne => h ⟨c, hne, h0⟩) : c = 0)
  let E : Module.Basis (Fin 4) ℂ M₂ :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [Module.finrank_matrix])
  have hE : ∀ i, E i = (σ (e i) : M₂) := fun i => by simp [E]
  refine ⟨E, hE, fun g i => ?_⟩
  have hv : (fun j => ((σ g : M₂) * (σ (e j) : M₂)).trace) =
      G *ᵥ fun i => E.repr (σ g : M₂) i := funext fun j => by
    rw [← trace_mul_comm (σ (e j) : M₂)]
    conv_lhs => rw [← E.sum_repr (σ g : M₂)]
    simp [hE, Finset.mul_sum, trace_sum, trace_smul, G, Matrix.mulVec, dotProduct,
      mul_comm (E.repr _ _)]
  have hm : (fun i => evalPoint σ (cramerCoord e g i)) =
      G.adjugate *ᵥ fun j => ((σ g : M₂) * (σ (e j) : M₂)).trace := by
    rw [← hG, ← AlgHom.map_adjugate]
    funext i
    simp only [cramerCoord, Matrix.mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => congrArg₂ _ rfl ?_
    show (σ (g * e j) : M₂).trace = _
    rw [map_mul, SpecialLinearGroup.coe_mul]
  rw [congrFun hm i, hv, mulVec_mulVec, adjugate_mul, ← hdet, smul_mulVec, one_mulVec]
  rfl

theorem cramerCoord_mul (g h : π) (k : Fin 4) :
    (gramMatrix e).det * ((gramMatrix e).det * (gramMatrix e).det * cramerCoord e (g * h) k) =
      (gramMatrix e).det *
        ∑ i, ∑ j, cramerCoord e g i * cramerCoord e h j * cramerCoord e (e i * e j) k := by
  refine coordinateRing_ext fun σ => ?_
  simp only [map_mul, map_sum]
  by_cases hσ : evalPoint σ (gramMatrix e).det = 0
  · simp [hσ]
  obtain ⟨E, hE, hc⟩ := eval_cramerCoord e σ hσ
  simp only [hc, map_mul, SpecialLinearGroup.coe_mul]
  have hgh : E.repr ((σ g : M₂) * (σ h : M₂)) k =
      ∑ i, ∑ j, E.repr (σ g : M₂) i * E.repr (σ h : M₂) j *
        E.repr ((σ (e i) : M₂) * (σ (e j) : M₂)) k := by
    conv_lhs => rw [← E.sum_repr (σ g : M₂), ← E.sum_repr (σ h : M₂)]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul,
      Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hE]
    rw [Finset.sum_comm]
  rw [hgh]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem two_mul_trace_eq (g : π) :
    (gramMatrix e).det * ((gramMatrix e).det * ((2 : ℂ) • regularTraceFunction π g)) =
      (gramMatrix e).det * ∑ i, cramerCoord e (g * e i) i := by
  refine coordinateRing_ext fun σ => ?_
  simp only [map_mul, map_sum, map_smul]
  by_cases hσ : evalPoint σ (gramMatrix e).det = 0
  · simp [hσ]
  obtain ⟨E, hE, hc⟩ := eval_cramerCoord e σ hσ
  simp only [hc, map_mul, SpecialLinearGroup.coe_mul, ← hE, ← Finset.mul_sum]
  have htr : ∑ i, E.repr ((σ g : M₂) * E i) i = 2 * (σ g : M₂).trace := by
    rw [← trace_mulLeft, LinearMap.trace_eq_matrix_trace ℂ E]
    simp [Matrix.trace, Algebra.leftMulMatrix_eq_repr_mul]
  rw [htr]
  rfl

end Gram

/-- At a character of full span every derivation is the velocity of the traces along a cocycle. -/
theorem exists_cocycle_of_pointDerivation
    (hρ : Submodule.span ℂ (Set.range fun g => (ρ g : M₂)) = ⊤)
    {D : Module.Dual ℂ (coordinateRing π)} (hD : D ∈ pointDerivations (point ρ)) :
    ∃ u ∈ cocycles ρ, ∀ g, D (regularTraceFunction π g) = (u g * (ρ g : M₂)).trace := by
  obtain ⟨e, E, hE⟩ := exists_basis hρ
  have hF : evalPoint ρ (gramMatrix e).det ≠ 0 := by
    rw [AlgHom.map_det]
    intro h0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hX : ∑ i, c i • E i = 0 := eq_zero_of_forall_trace_mul hρ fun g => by
      rw [← E.sum_repr (ρ g : M₂), Finset.mul_sum, trace_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj := congrFun hc j
      rw [mul_smul_comm, trace_smul, Finset.sum_mul, trace_sum]
      convert smul_zero (E.repr (ρ g : M₂) j) using 2
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hj
      rw [← hj]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, trace_smul, smul_eq_mul, mul_comm, trace_mul_comm, hE, hE,
        ← SpecialLinearGroup.coe_mul, ← map_mul]
      rfl
    exact hc0 (funext (Fintype.linearIndependent_iff.1 E.linearIndependent c hX))
  let ψ : coordinateRing π →+* DualNumber ℂ :=
    { toFun := fun f => inl (evalPoint ρ f) + D f • DualNumber.eps
      map_one' := by simp [pointDerivation_one hD]
      map_mul' := fun f h => by
        refine TrivSqZeroExt.ext (by simp) ?_
        simp [hD f h, evalPoint]
        ring
      map_zero' := by simp
      map_add' := fun f h => by ext <;> simp }
  have hψ1 : ∀ f, fst (ψ f) = evalPoint ρ f := fun f => by simp [ψ]
  have hψ2 : ∀ f, snd (ψ f) = D f := fun f => by simp [ψ]
  set w := ψ (gramMatrix e).det
  have hw : IsUnit w := isUnit_iff_isUnit_fst.2 (by rw [hψ1]; exact hF.isUnit)
  obtain ⟨v, hv⟩ := hw.exists_right_inv
  let C : π → Fin 4 → DualNumber ℂ := fun g i => v * ψ (cramerCoord e g i)
  have hCmul : ∀ g h k, C (g * h) k = ∑ i, ∑ j, C g i * C h j * C (e i * e j) k := fun g h k => by
    have := congrArg ψ (cramerCoord_mul e g h k)
    simp only [map_mul, map_sum] at this
    have this := hw.mul_left_cancel this
    simp only [C]
    calc v * ψ (cramerCoord e (g * h) k)
        = v * v * v * (w * w * ψ (cramerCoord e (g * h) k)) := by
          linear_combination (-(v * ψ (cramerCoord e (g * h) k)) * (w * v + 1)) * hv
      _ = _ := by
          rw [this, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have hCe : ∀ i j, C (e j) i = if i = j then 1 else 0 := fun i j => by
    simp only [C, cramerCoord_self]
    split_ifs
    · rw [mul_comm]; exact hv
    · rw [map_zero, mul_zero]
  have hCt : ∀ g, 2 * ψ (regularTraceFunction π g) = ∑ i, C (g * e i) i := fun g => by
    have := congrArg ψ (two_mul_trace_eq e g)
    rw [Algebra.smul_def] at this
    simp only [map_mul, map_sum, map_ofNat] at this
    have this := hw.mul_left_cancel this
    simp only [C, ← Finset.mul_sum, ← this]
    linear_combination (-2 * ψ (regularTraceFunction π g)) * hv
  have hc : ∀ g i, fst (C g i) = E.repr (ρ g : M₂) i := fun g i => by
    obtain ⟨E', hE', hc'⟩ := eval_cramerCoord e ρ hF
    obtain rfl : E' = E := Module.Basis.eq_of_apply_eq fun i => (hE' i).trans (hE i).symm
    have hv1 := congrArg fst hv
    simp only [w, fst_mul, hψ1, fst_one] at hv1
    simp only [C, fst_mul, hψ1, hc']
    linear_combination (E'.repr (ρ g : M₂) i) * hv1
  let q : π → M₂ := fun g => ∑ i, snd (C g i) • E i
  have hsum : ∀ g, ∑ i, fst (C g i) • E i = (ρ g : M₂) := fun g => by
    simp only [hc]; exact E.sum_repr _
  let K : M₂ →ₗ[ℂ] M₂ →ₗ[ℂ] M₂ :=
    E.constr ℂ fun i => E.constr ℂ fun j => q (e i * e j)
  have hK : ∀ g h, K (ρ g : M₂) (ρ h : M₂) =
      q (g * h) - q g * (ρ h : M₂) - (ρ g : M₂) * q h := fun g h => by
    have hq : q (g * h) = ∑ i, ∑ j, ((snd (C g i) * fst (C h j)) • (E i * E j) +
        (fst (C g i) * snd (C h j)) • (E i * E j) +
        (fst (C g i) * fst (C h j)) • q (e i * e j)) := by
      have hEE : ∀ i j, E i * E j = ∑ k, fst (C (e i * e j) k) • E k := fun i j => by
        rw [hsum, hE, hE, map_mul, SpecialLinearGroup.coe_mul]
      simp only [q, hEE, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul]
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [← Finset.sum_smul]
      congr 1
      rw [hCmul, snd_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [snd_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [DualNumber.snd_mul, fst_mul]
      ring
    conv_rhs => rw [hq, ← hsum g, ← hsum h]
    conv_lhs => rw [← hsum g, ← hsum h]
    simp only [q, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, K,
      Module.Basis.constr_basis, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum,
      smul_mul_smul_comm, smul_smul, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun x y => (snd (C g y) * fst (C h x)) • (E y * E x)),
      Finset.sum_comm (f := fun x y => (fst (C g y) * snd (C h x)) • (E y * E x))]
    conv_lhs => rw [Finset.sum_comm]
    simp only [← mul_assoc, mul_comm (fst (C h _)) (fst (C g _))]
    abel
  -- the two-cocycle identity, in the last argument linearly
  have hδ : ∀ g h (c : M₂), (ρ g : M₂) * K (ρ h : M₂) c - K ((ρ g : M₂) * (ρ h : M₂)) c +
      K (ρ g : M₂) ((ρ h : M₂) * c) - K (ρ g : M₂) (ρ h : M₂) * c = 0 := fun g h c => by
    have hcs : c ∈ Submodule.span ℂ (Set.range fun x => (ρ x : M₂)) := hρ ▸ Submodule.mem_top
    induction hcs using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      simp only [← SpecialLinearGroup.coe_mul, ← map_mul, hK]
      simp only [map_mul, SpecialLinearGroup.coe_mul, mul_assoc g h k]
      noncomm_ring
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [mul_add, map_add]
      linear_combination (norm := abel) hx + hy
    | smul a x _ hx =>
      simp only [mul_smul_comm, map_smul, ← smul_sub, ← smul_add, hx, smul_zero]
  let f : M₂ →ₗ[ℂ] M₂ :=
    ∑ i, LinearMap.mulRight ℂ (Matrix.single 0 i (1 : ℂ)) ∘ₗ K.flip (Matrix.single i 0 1)
  have hf : ∀ A, f A = ∑ i, K A (Matrix.single i 0 1) * Matrix.single 0 i 1 := fun A => by simp [f]
  let Q : π → M₂ := fun g => q g + f (ρ g : M₂)
  have hQ : ∀ g h, Q (g * h) = Q g * (ρ h : M₂) + (ρ g : M₂) * Q h := fun g h => by
    set A := (ρ g : M₂)
    set B := (ρ h : M₂)
    have e1 : ∑ i, K A (B * Matrix.single i 0 1) * Matrix.single 0 i 1 = f A * B := by
      simp only [hf, mul_single_zero, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, mul_assoc,
        ← single_zero_mul,
        Finset.mul_sum, mul_smul_comm]
      rw [Finset.sum_comm]
    have e2 : ∑ i : Fin 2, (A * K B (Matrix.single i 0 1) - K (A * B) (Matrix.single i 0 1) +
        K A (B * Matrix.single i 0 1) - K A B * Matrix.single i 0 1) * Matrix.single 0 i 1 = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hδ, zero_mul]
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum, e1, ← hf, sum_single_mul_single, mul_one] at e2
    show q (g * h) + f ((ρ (g * h) : SL(2, ℂ)) : M₂) = (q g + f A) * B + A * (q h + f B)
    rw [map_mul, SpecialLinearGroup.coe_mul, add_mul, mul_add]
    have hKg : K A B = q (g * h) - q g * B - A * q h := hK g h
    linear_combination (norm := abel) -hKg - e2
  have hQe : ∀ i, Q (e i) = f (E i) := fun i => by
    have : q (e i) = 0 := Finset.sum_eq_zero fun k _ => by
      rw [hCe]
      split_ifs <;> simp
    simp only [Q, this, zero_add, hE]
  have hQtr : ∀ g, D (regularTraceFunction π g) = (Q g).trace := fun g => by
    have ht := congrArg snd (hCt g)
    rw [two_mul, snd_add, hψ2, snd_sum, ← two_mul] at ht
    have hco : ∀ i, E.repr (Q (g * e i)) i =
        snd (C (g * e i) i) + E.repr (f ((ρ g : M₂) * E i)) i := fun i => by
      simp only [Q, map_add, Finsupp.add_apply, q, map_sum, map_smul, map_mul,
        SpecialLinearGroup.coe_mul, hE]
      congr 1
      rw [Finsupp.finsetSum_apply]
      simp [← hE, Finsupp.single_apply]
    have htr : ∀ l : M₂ →ₗ[ℂ] M₂, ∑ i, E.repr (l (E i)) i = LinearMap.trace ℂ M₂ l := fun l => by
      rw [LinearMap.trace_eq_matrix_trace ℂ E]
      simp [Matrix.trace, LinearMap.toMatrix_apply]
    have hL : ∑ i, E.repr (Q (g * e i)) i = 2 * (Q g).trace +
        LinearMap.trace ℂ M₂ (LinearMap.mulLeft ℂ (ρ g : M₂) * f) := by
      simp only [hQ, hQe, map_add, Finsupp.add_apply, Finset.sum_add_distrib, ← trace_mulLeft,
        ← htr, ← hE]
      rfl
    have hR : ∑ i, E.repr (f ((ρ g : M₂) * E i)) i =
        LinearMap.trace ℂ M₂ (f * LinearMap.mulLeft ℂ (ρ g : M₂)) := by
      rw [← htr]; rfl
    rw [Finset.sum_congr rfl fun i _ => hco i, Finset.sum_add_distrib, hR,
      LinearMap.trace_mul_comm ℂ (LinearMap.mulLeft ℂ (ρ g : M₂)) f, add_left_inj, ← ht] at hL
    exact mul_left_cancel₀ two_ne_zero hL
  let u : π → M₂ := fun g => Q g * ((ρ g)⁻¹ : SL(2, ℂ)).1
  have huQ : ∀ g, u g * (ρ g : M₂) = Q g := fun g => by
    rw [mul_assoc, coe_inv_mul_coe, mul_one]
  have hu : ∀ x y, u (x * y) = u x + adjointAction (ρ x) (u y) := fun x y => by
    simp only [u, hQ, map_mul, _root_.mul_inv_rev, SpecialLinearGroup.coe_mul, adjointAction_apply,
      add_mul, mul_assoc]
    rw [← mul_assoc (ρ y : M₂), coe_mul_coe_inv, one_mul]
  have hadd : ∀ x y, (u (x * y)).trace = (u x).trace + (u y).trace := fun x y => by
    rw [hu, trace_add, trace_adjointAction]
  have hu1 : u 1 = 0 := by simpa using hu 1 1
  have hzero : ∀ g, (ρ g : M₂).trace ≠ 0 → (u g).trace = 0 := fun g hg => by
    have hinv : u g⁻¹ * (ρ g⁻¹ : M₂) = -(((ρ g)⁻¹ : SL(2, ℂ)).1 * u g) := by
      have h := hu g⁻¹ g
      rw [inv_mul_cancel, hu1, map_inv] at h
      rw [map_inv, eq_neg_of_add_eq_zero_left h.symm, neg_mul, adjointAction_mul_coe]
    have h := (huQ g⁻¹).symm
    rw [hinv] at h
    have h2 := hQtr g⁻¹
    rw [regularTraceFunction_inv, hQtr, h, trace_neg, ← huQ, trace_mul_comm _ (u g),
      eq_neg_iff_add_eq_zero, ← trace_add, ← mul_add] at h2
    have hsplit : (ρ g : M₂) + ((ρ g)⁻¹ : SL(2, ℂ)).1 = (ρ g : M₂).trace • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [SpecialLinearGroup.coe_inv, adjugate_fin_two, trace_fin_two, add_comm]
    rw [hsplit, mul_smul_comm, mul_one, trace_smul, smul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left hg
  refine ⟨u, ⟨fun g => ?_, hu⟩, fun g => by rw [huQ, hQtr]⟩
  by_cases hg : (ρ g : M₂).trace = 0
  · have h := hzero (g * g) (by
      have hd : (ρ g : M₂) 0 0 * (ρ g : M₂) 1 1 - (ρ g : M₂) 0 1 * (ρ g : M₂) 1 0 = 1 :=
        (Matrix.det_fin_two _).symm.trans (ρ g).2
      rw [trace_fin_two] at hg
      simp only [map_mul, SpecialLinearGroup.coe_mul, trace_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two]
      intro h0
      exact two_ne_zero (α := ℂ) (by linear_combination -h0 - 2 * hd +
        ((ρ g : M₂) 0 0 + (ρ g : M₂) 1 1) * hg))
    rw [hadd, ← two_mul] at h
    exact (mul_eq_zero.1 h).resolve_left two_ne_zero
  · exact hzero g hg

end Canon.CharacterVariety.Tangent
