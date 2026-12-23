import Canon.Lemmas.RingTheory.Hochschild.GradedCohomology

/-!
# Vanishing of the Hochschild cohomology of a separable graded algebra

If the canonical resolution splits in one step, it splits in all later ones, and the cohomology is
zero above that degree.  It splits in step zero if `A ⊗ Aᵐᵒᵖ` has an element `e` of degree zero with
product one and `a e = e a` for all `a`: so it does for the ground ring and for matrix rings.
-/

universe u v

open TensorProduct

noncomputable section

namespace ComplementaryLemmas.GradedHochschildCohomology

open Algebra Algebra.GradedHochschildHomology Algebra.GradedHochschildCohomology
  FoundationalLemmas.HochschildKoszul

section Splitting

variable {R : Type u} [Ring R] {A M : Type v} [Ring A] [Module R A] [AddCommGroup M] [Module A M]
  [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] {σR σA σM : Type*} [SetLike σR R] [SetLike σA A]
  [AddSubgroupClass σA A] [SetLike σM M] [AddSubgroupClass σM M] {𝓡 : ℤ → σR} {𝒜 : ℤ → σA}

variable [GradedRing 𝒜]

variable (𝓡 𝒜) in
/-- A homogeneous projection of step `p` of the resolution onto the kernel, up to the relations for
the scalars. -/
structure Splitting (p : ℕ) where
  /-- The images of the generators. -/
  toFun : (generators 𝒜 𝓡 p).carrier → ((generators 𝒜 𝓡 p).carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ)
  /-- The degree is kept. -/
  mem_freeDegree : ∀ s, toFun s ∈ freeDegree 𝒜 (generators 𝒜 𝓡 p) ((generators 𝒜 𝓡 p).deg s)
  /-- The images lie in the kernel. -/
  mem_kernel : ∀ s, toFun s ∈ (generators 𝒜 𝓡 p).kernel
  /-- The elements of the kernel are kept, up to the relations for the scalars. -/
  sub_mem_scalarRelations : ∀ x ∈ (generators 𝒜 𝓡 p).kernel,
    x - Finsupp.linearCombination (A ⊗[ℤ] Aᵐᵒᵖ) toFun x ∈ scalarRelations 𝓡 (generators 𝒜 𝓡 p)

namespace Splitting

variable {p : ℕ} (S : Splitting 𝓡 𝒜 p)

/-- The generator of the next step at the projection of a generator. -/
def lift (s : (generators 𝒜 𝓡 p).carrier) : (generators 𝒜 𝓡 (p + 1)).carrier :=
  ⟨(generators 𝒜 𝓡 p).deg s, S.toFun s, S.mem_freeDegree s, S.mem_kernel s⟩

omit [AddSubgroupClass σA A] [GradedRing 𝒜] in
/-- The lifted generator has the same degree. -/
theorem deg_lift (s : (generators 𝒜 𝓡 p).carrier) :
    (generators 𝒜 𝓡 (p + 1)).deg (S.lift s) = (generators 𝒜 𝓡 p).deg s :=
  rfl

omit [AddSubgroupClass σA A] [GradedRing 𝒜] in
/-- The lifted element goes to the projection. -/
theorem boundary_mapDomain_lift (x : (generators 𝒜 𝓡 p).carrier →₀ A ⊗[ℤ] Aᵐᵒᵖ) :
    boundary 𝓡 𝒜 p (Finsupp.mapDomain S.lift x) =
      Finsupp.linearCombination (A ⊗[ℤ] Aᵐᵒᵖ) S.toFun x := by
  induction x using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapDomain_zero, map_zero, map_zero]
  | add x y hx hy => rw [Finsupp.mapDomain_add, map_add, map_add, hx, hy]
  | single s e =>
    rw [Finsupp.mapDomain_single, boundary_single, Finsupp.linearCombination_single]
    rfl

/-- The next step splits too. -/
def next : Splitting 𝓡 𝒜 (p + 1) where
  toFun t := Finsupp.single t 1 - Finsupp.mapDomain S.lift t.2.1
  mem_freeDegree t := sub_mem (single_mem_freeDegree (zero_add t.1) (one_mem_envelopingDegree 𝒜))
    (mapDomain_mem_freeDegree S.deg_lift t.2.2.1)
  mem_kernel t := by
    rw [mem_kernel_succ_iff, map_sub, boundary_single, one_smul, boundary_mapDomain_lift]
    exact S.sub_mem_scalarRelations _ t.2.2.2
  sub_mem_scalarRelations x hx := by
    have h : x - Finsupp.linearCombination (A ⊗[ℤ] Aᵐᵒᵖ)
        (fun t : (generators 𝒜 𝓡 (p + 1)).carrier =>
          Finsupp.single t 1 - Finsupp.mapDomain S.lift t.2.1) x =
          Finsupp.mapDomain S.lift (boundary 𝓡 𝒜 p x) := by
      clear hx
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, map_add, Finsupp.mapDomain_add, ← hx, ← hy]
        abel
      | single t e =>
        rw [Finsupp.linearCombination_single, boundary_single, Finsupp.mapDomain_smul, smul_sub,
          Finsupp.smul_single, smul_eq_mul, mul_one, sub_sub_cancel]
    rw [h]
    exact mapDomain_mem_scalarRelations S.deg_lift (mem_kernel_succ_iff.1 hx)

variable {ℳ : ℤ → σM} {q : ℤ}

include S in
/-- If step `p` splits, then every cocycle of degree `p + 1` is a coboundary. -/
theorem cocycles_le_coboundaries : cocycles 𝓡 𝒜 ℳ (p + 1) q ≤ coboundaries 𝓡 𝒜 ℳ (p + 1) q := by
  intro ψ hψ
  refine ⟨ψ ∘ S.lift, fun s => hψ.1 (S.lift s), funext fun t => ?_⟩
  rw [cocycle_apply_eq_extend hψ t (mapDomain_mem_freeDegree S.deg_lift t.2.2.1) (by
    rw [boundary_mapDomain_lift]
    exact S.sub_mem_scalarRelations _ t.2.2.2), extend_mapDomain]
  rfl

end Splitting

/-- An element `e` of `A ⊗ Aᵐᵒᵖ` of degree zero with product one and with `a e = e a` for all `a`,
up to the relations for the scalars, splits step zero of the resolution. -/
def Splitting.ofSeparable (e : A ⊗[ℤ] Aᵐᵒᵖ) (he : e ∈ envelopingDegree 𝒜 0)
    (h1 : act A e (1 : A) = 1)
    (hc : ∀ a : A, Finsupp.single (unitGen 𝓡 𝒜)
      ((a ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ) - (1 : A) ⊗ₜ[ℤ] MulOpposite.op a) * e) ∈
        scalarRelations 𝓡 (generators 𝒜 𝓡 0)) : Splitting 𝓡 𝒜 0 where
  toFun s := Finsupp.single s 1 -
    Finsupp.single (unitGen 𝓡 𝒜) ((s.2 : A) ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ) * e)
  mem_freeDegree s := sub_mem (single_mem_freeDegree (zero_add s.1) (one_mem_envelopingDegree 𝒜))
    (single_mem_freeDegree ((add_zero _).trans (add_zero s.1)) (mul_mem_envelopingDegree
      (tmul_mem_envelopingDegree (add_zero s.1) s.2.2 SetLike.GradedOne.one_mem) he))
  mem_kernel s := by
    rw [mem_kernel_zero_iff, map_sub, toEnveloping_single, toEnveloping_single, one_mul,
      show (((unitGen 𝓡 𝒜).2 : A) ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ)) = 1 from rfl, mul_one, act_sub, act_mul, h1,
      sub_self]
  sub_mem_scalarRelations x hx := by
    have hz (z : A ⊗[ℤ] Aᵐᵒᵖ) : Finsupp.single (unitGen 𝓡 𝒜)
        ((z - (1 : A) ⊗ₜ[ℤ] MulOpposite.op (act A z (1 : A))) * e) ∈
          scalarRelations 𝓡 (generators 𝒜 𝓡 0) := by
      induction z using _root_.TensorProduct.induction_on with
      | zero =>
        rw [act_zero, MulOpposite.op_zero, _root_.TensorProduct.tmul_zero, sub_zero, zero_mul,
          Finsupp.single_zero]
        exact zero_mem _
      | tmul a b =>
        have h : a ⊗ₜ[ℤ] b - (1 : A) ⊗ₜ[ℤ] MulOpposite.op (act A (a ⊗ₜ[ℤ] b) (1 : A)) =
            (1 : A) ⊗ₜ[ℤ] b * (a ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ) - (1 : A) ⊗ₜ[ℤ] MulOpposite.op a) := by
          rw [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            act_tmul]
          simp
        rw [h, mul_assoc, ← smul_eq_mul, ← Finsupp.smul_single]
        exact Submodule.smul_mem _ _ (hc a)
      | add x y hx hy =>
        have h : (x + y - (1 : A) ⊗ₜ[ℤ] MulOpposite.op (act A (x + y) (1 : A))) * e =
            (x - (1 : A) ⊗ₜ[ℤ] MulOpposite.op (act A x (1 : A))) * e +
              (y - (1 : A) ⊗ₜ[ℤ] MulOpposite.op (act A y (1 : A))) * e := by
          rw [← add_mul, act_add, MulOpposite.op_add, _root_.TensorProduct.tmul_add,
            add_sub_add_comm]
        rw [h, Finsupp.single_add]
        exact add_mem hx hy
    have h : x - Finsupp.linearCombination (A ⊗[ℤ] Aᵐᵒᵖ) (fun s : (generators 𝒜 𝓡 0).carrier =>
        Finsupp.single s 1 - Finsupp.single (unitGen 𝓡 𝒜) ((s.2 : A) ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ) * e)) x =
          Finsupp.single (unitGen 𝓡 𝒜) (toEnveloping 𝓡 𝒜 x * e) := by
      clear hx
      induction x using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero, zero_mul, Finsupp.single_zero, sub_zero]
      | add x y hx hy =>
        rw [map_add, map_add, add_mul, Finsupp.single_add, ← hx, ← hy]
        abel
      | single s c =>
        rw [Finsupp.linearCombination_single, toEnveloping_single, smul_sub, Finsupp.smul_single,
          Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, sub_sub_cancel, mul_assoc]
    have h' := hz (toEnveloping 𝓡 𝒜 x)
    rwa [mem_kernel_zero_iff.1 hx, MulOpposite.op_zero, _root_.TensorProduct.tmul_zero, sub_zero,
      ← h] at h'

end Splitting

end ComplementaryLemmas.GradedHochschildCohomology
