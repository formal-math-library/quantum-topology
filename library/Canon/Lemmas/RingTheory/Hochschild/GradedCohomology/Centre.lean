import Canon.Lemmas.RingTheory.Hochschild.GradedCohomology

/-!
# Hochschild cohomology of a graded algebra in degree zero

A cocycle of degree zero and internal degree `q` is given by its value `m` at the unit, an element
of degree `-q` with `m a = (-1)^{q |a|} a m` for all homogeneous `a`.
-/

universe u v

open TensorProduct

noncomputable section

namespace ComplementaryLemmas.GradedHochschildCohomology

open Algebra Algebra.GradedHochschildHomology Algebra.GradedHochschildCohomology
  FoundationalLemmas.HochschildKoszul

variable {R : Type u} [Ring R] {A M : Type v} [Ring A] [Module R A] [AddCommGroup M] [Module A M]
  [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] {σR σA σM : Type*} [SetLike σR R] [SetLike σA A]
  [AddSubgroupClass σA A] [SetLike σM M] [AddSubgroupClass σM M] {𝓡 : ℤ → σR} {𝒜 : ℤ → σA}
  [GradedRing 𝒜] {ℳ : ℤ → σM} {q : ℤ}

variable (𝒜 ℳ q) in
/-- The part of degree `-q` of the graded centre of a bimodule: the elements `m` with
`m a = (-1)^{q |a|} a m`. -/
def gradedCentre : AddSubgroup M where
  carrier := {m | m ∈ ℳ (-q) ∧ ∀ i, ∀ a ∈ 𝒜 i,
    MulOpposite.op a • m = Int.negOnePow (q * i) • a • m}
  zero_mem' := ⟨zero_mem _, fun i a _ => by rw [smul_zero, smul_zero, smul_zero]⟩
  add_mem' hm hn := ⟨add_mem hm.1 hn.1, fun i a ha => by
    rw [smul_add, smul_add, smul_add, hm.2 i a ha, hn.2 i a ha]⟩
  neg_mem' hm := ⟨neg_mem hm.1, fun i a ha => by
    rw [smul_neg, smul_neg, smul_neg, hm.2 i a ha]⟩

/-- A cocycle of degree zero has `φ(a) = (-1)^{q |a|} a φ(1) = φ(1) a`. -/
theorem cocycle_zero_apply {φ : (generators 𝒜 𝓡 0).carrier → M} (hφ : φ ∈ cocycles 𝓡 𝒜 ℳ 0 q)
    (i : ℤ) (a : 𝒜 i) :
    φ ⟨i, a⟩ = Int.negOnePow (q * i) • (a : A) • φ (unitGen 𝓡 𝒜) ∧
      φ ⟨i, a⟩ = MulOpposite.op (a : A) • φ (unitGen 𝓡 𝒜) := by
  have key {e : A ⊗[ℤ] Aᵐᵒᵖ} (he : e ∈ envelopingDegree 𝒜 i) (h : act A e (1 : A) = a) :
      φ ⟨i, a⟩ = act M (leftSign 𝒜 q e) (φ (unitGen 𝓡 𝒜)) := by
    let s : (generators 𝒜 𝓡 0).carrier := ⟨i, a⟩
    have h0 := extend_eq_zero_of_mem_kernel hφ
      (x := Finsupp.single s 1 - Finsupp.single (unitGen 𝓡 𝒜) e)
      (sub_mem (single_mem_freeDegree (zero_add i) (one_mem_envelopingDegree 𝒜))
        (single_mem_freeDegree (add_zero i) he)) (by
        rw [mem_kernel_zero_iff, map_sub, toEnveloping_single, toEnveloping_single, one_mul,
          show (((unitGen 𝓡 𝒜).2 : A) ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ)) = 1 from rfl, mul_one, act_sub, h, act_tmul,
          one_smul, smul_eq_mul, mul_one, sub_self])
    rw [map_sub, extend_single, extend_single, leftSign_one, map_one, sub_eq_zero] at h0
    exact h0
  constructor
  · rw [key (tmul_mem_envelopingDegree (add_zero i) a.2 SetLike.GradedOne.one_mem) (by
      rw [act_tmul, MulOpposite.op_one, one_smul, smul_eq_mul, mul_one]), act_leftSign_tmul a.2,
      MulOpposite.op_one, one_smul]
  · rw [key (tmul_mem_envelopingDegree (zero_add i) SetLike.GradedOne.one_mem a.2) (by
      rw [act_tmul, one_smul, op_smul_eq_mul, one_mul]), act_leftSign_one_tmul]

/-- The value at the unit of a cocycle of degree zero is in the graded centre. -/
theorem apply_unitGen_mem_gradedCentre {φ : (generators 𝒜 𝓡 0).carrier → M}
    (hφ : φ ∈ cocycles 𝓡 𝒜 ℳ 0 q) : φ (unitGen 𝓡 𝒜) ∈ gradedCentre 𝒜 ℳ q :=
  ⟨zero_sub q ▸ hφ.1 (unitGen 𝓡 𝒜), fun i a ha => by
    have h := cocycle_zero_apply hφ i ⟨a, ha⟩
    rw [← h.1, ← h.2]⟩

/-- A cocycle of degree zero is determined by its value at the unit. -/
theorem cocycle_zero_ext {φ : (generators 𝒜 𝓡 0).carrier → M} (hφ : φ ∈ cocycles 𝓡 𝒜 ℳ 0 q)
    (h : φ (unitGen 𝓡 𝒜) = 0) : φ = 0 := by
  funext ⟨i, a⟩
  rw [(cocycle_zero_apply hφ i a).2, h, smul_zero]
  rfl

/-- Every element of the graded centre is the value at the unit of a cocycle. -/
theorem exists_cocycle_zero [SetLike.GradedSMul (opGrading 𝒜) ℳ] {m : M}
    (hm : m ∈ gradedCentre 𝒜 ℳ q) :
    ∃ φ ∈ cocycles 𝓡 𝒜 ℳ 0 q, φ (unitGen 𝓡 𝒜) = m := by
  let φ : (generators 𝒜 𝓡 0).carrier → M := fun s => MulOpposite.op (s.2 : A) • m
  have h (x : (generators 𝒜 𝓡 0).carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ) :
      extend 𝒜 q φ x = MulOpposite.op (act A (toEnveloping 𝓡 𝒜 x) (1 : A)) • m := by
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, act_zero, MulOpposite.op_zero, zero_smul]
    | add x y hx hy => rw [map_add, map_add, act_add, MulOpposite.op_add, add_smul, hx, hy]
    | single s e =>
      rw [extend_single, toEnveloping_single]
      induction e using enveloping_induction 𝒜 with
      | zero => rw [map_zero, act_zero, zero_mul, act_zero, MulOpposite.op_zero, zero_smul]
      | tmul i a ha b =>
        obtain ⟨b, rfl⟩ := MulOpposite.op_surjective b
        have h : (a * (s.2 : A)) • (MulOpposite.op b * 1) • (1 : A) = a * (s.2 * b) := by
          simp [mul_assoc]
        rw [act_leftSign_tmul ha, Algebra.TensorProduct.tmul_mul_tmul, act_tmul, h,
          MulOpposite.op_mul, mul_smul, hm.2 i a ha, smul_comm (MulOpposite.op _) (Int.negOnePow _),
          ← smul_comm a (MulOpposite.op ((s.2 : A) * b)) m, MulOpposite.op_mul, mul_smul]
      | add x y hx hy =>
        rw [map_add, act_add, hx, hy, add_mul, act_add, MulOpposite.op_add, add_smul]
  refine ⟨φ, ⟨fun s => ?_, funext fun t => ?_⟩, one_smul Aᵐᵒᵖ m⟩
  · exact SetLike.GradedSMul.smul_mem (A := opGrading 𝒜) (i := s.1) (ai := MulOpposite.op (s.2 : A))
      s.2.2 hm.1
  · show extend 𝒜 q φ t.2.1 = 0
    rw [h, mem_kernel_zero_iff.1 t.2.2.2, MulOpposite.op_zero, zero_smul]

end ComplementaryLemmas.GradedHochschildCohomology
