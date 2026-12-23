/-
Transfers between the twisted cocentres of two rings along a bimodule.
-/
import Canon.Lemmas.StatementNotions.GenusOne.Trace

/-!
# Transfers of twisted traces

Lemmas only: a bimodule `P` over `B` and `A` that is finite and projective over `B` has a transfer
from the twisted cocentre of `A` to the twisted cocentre of `B`.

## Main definitions

* `StatementNotions.GenusOne.transfer`: the transfer along a bimodule.
* `StatementNotions.GenusOne.HomLeft`: the linear maps out of a bimodule, as a left module.

## Main results

* `StatementNotions.GenusOne.transfer_transfer_mkQ`: **the composite of two transfers is a trace.**
-/

namespace StatementNotions.GenusOne

open MulOpposite

variable (S : Type*) {A B : Type*} [CommRing S] [Ring A] [Algebra S A] [Ring B] [Algebra S B]

section Transfer

variable {P : Type*} [AddCommGroup P] [Module B P] [Module Aᵐᵒᵖ P] [SMulCommClass B Aᵐᵒᵖ P]

variable (B P) in
/-- Right multiplication on a bimodule. -/
def rightMul (a : A) : P →ₗ[B] P where
  toFun p := op a • p
  map_add' := smul_add _
  map_smul' b p := (smul_comm b (op a) p).symm

@[simp]
theorem rightMul_apply (a : A) (p : P) : rightMul B P a p = op a • p := rfl

variable (θ : A →+* A) (η : B →+* B) [Module S P] [IsScalarTower S B P]
  [IsScalarTower S Aᵐᵒᵖ P] [Module.Finite B P] [Module.Projective B P]

omit [Algebra S A] [IsScalarTower S Aᵐᵒᵖ P] in
theorem twistedTrace_rightMul_mul (σ : P →ₛₗ[η] P)
    (hσ : ∀ a p, σ (op a • p) = op (θ a) • σ p) (a b : A) :
    twistedTrace S η ((rightMul B P (θ a * b)).comp σ) =
      twistedTrace S η ((rightMul B P (b * a)).comp σ) := by
  have h₁ : (rightMul B P (θ a * b)).comp σ = ((rightMul B P b).comp σ).comp (rightMul B P a) :=
    LinearMap.ext fun p => by simp [hσ, mul_smul]
  have h₂ : (rightMul B P (b * a)).comp σ = (rightMul B P a).comp ((rightMul B P b).comp σ) :=
    LinearMap.ext fun p => by simp [mul_smul]
  rw [h₁, h₂, twistedTrace_comp_comm]

/-- The transfer along a bimodule `P` with an endomorphism `σ` that is semilinear on both sides:
the trace of `σ` followed by the right multiplication. -/
noncomputable def transfer (σ : P →ₛₗ[η] P)
    (hσ : ∀ a p, σ (op a • p) = op (θ a) • σ p) :
    A ⧸ twistedCommutators S θ →ₗ[S] B ⧸ twistedCommutators S η :=
  (twistedCommutators S θ).liftQ
    { toFun a := twistedTrace S η ((rightMul B P a).comp σ)
      map_add' a b := by
        rw [← map_add]
        exact congrArg _ (LinearMap.ext fun p => add_smul (op a) (op b) (σ p))
      map_smul' s a := by
        rw [RingHom.id_apply, ← map_smul]
        exact congrArg _ (LinearMap.ext fun p => smul_assoc s (op a) (σ p)) }
    (Submodule.span_le.mpr fun x ⟨⟨a, b⟩, hx⟩ => by
      subst hx
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact twistedTrace_rightMul_mul S θ η σ hσ a b)

theorem transfer_mkQ (σ : P →ₛₗ[η] P) (hσ : ∀ a p, σ (op a • p) = op (θ a) • σ p)
    (a : A) : transfer S θ η σ hσ ((twistedCommutators S θ).mkQ a) =
      twistedTrace S η ((rightMul B P a).comp σ) := rfl

end Transfer

/-- The `B`-linear maps from a bimodule to a left module, as a left module over `A` by the right
action of `A` on the source. -/
def HomLeft (_A B P N : Type*) [Ring B] [AddCommGroup P] [Module B P] [AddCommGroup N]
    [Module B N] : Type _ := P →ₗ[B] N

namespace HomLeft

section Basic

variable {P N : Type*} [AddCommGroup P] [Module B P] [AddCommGroup N] [Module B N]

instance : AddCommGroup (HomLeft A B P N) := inferInstanceAs (AddCommGroup (P →ₗ[B] N))

instance : FunLike (HomLeft A B P N) P N := inferInstanceAs (FunLike (P →ₗ[B] N) P N)

instance : AddMonoidHomClass (HomLeft A B P N) P N :=
  inferInstanceAs (AddMonoidHomClass (P →ₗ[B] N) P N)

instance : LinearMapClass (HomLeft A B P N) B P N :=
  inferInstanceAs (LinearMapClass (P →ₗ[B] N) B P N)

omit [Ring A] in
@[ext]
theorem ext {f g : HomLeft A B P N} (h : ∀ p, f p = g p) : f = g := LinearMap.ext h

omit [Ring A] in
@[simp]
theorem add_apply (f g : HomLeft A B P N) (p : P) : (f + g) p = f p + g p := rfl

omit [Ring A] in
@[simp]
theorem zero_apply (p : P) : (0 : HomLeft A B P N) p = 0 := rfl

omit [Ring A] in
@[simp]
theorem neg_apply (f : HomLeft A B P N) (p : P) : (-f) p = -f p := rfl

omit [Ring A] in
@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → HomLeft A B P N) (p : P) :
    (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := LinearMap.sum_apply s f p

/-- The action of a ring on the target. -/
instance {C : Type*} [Semiring C] [Module C N] [SMulCommClass B C N] :
    Module C (HomLeft A B P N) := inferInstanceAs (Module C (P →ₗ[B] N))

omit [Ring A] in
@[simp]
theorem smul_apply_right {C : Type*} [Semiring C] [Module C N] [SMulCommClass B C N] (c : C)
    (f : HomLeft A B P N) (p : P) : (c • f) p = c • f p := rfl

instance {C D : Type*} [Semiring C] [Module C N] [SMulCommClass B C N] [Semiring D] [Module D N]
    [SMulCommClass B D N] [SMul C D] [IsScalarTower C D N] :
    IsScalarTower C D (HomLeft A B P N) where
  smul_assoc c d f := ext fun p => smul_assoc c d (f p)

end Basic

variable {P N : Type*} [AddCommGroup P] [Module B P] [Module Aᵐᵒᵖ P] [SMulCommClass B Aᵐᵒᵖ P]
  [AddCommGroup N] [Module B N]

/-- The action on the left by the right action on the source. -/
instance : Module A (HomLeft A B P N) where
  smul a f := LinearMap.comp f (rightMul B P a)
  one_smul f := LinearMap.ext fun p => congrArg f (one_smul Aᵐᵒᵖ p)
  mul_smul a b f := LinearMap.ext fun p => congrArg f (mul_smul (op b) (op a) p)
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul a b f := LinearMap.ext fun p =>
    (congrArg f (add_smul (op a) (op b) p)).trans (map_add f _ _)
  zero_smul f := LinearMap.ext fun p => (congrArg f (zero_smul Aᵐᵒᵖ p)).trans (map_zero f)

@[simp]
theorem smul_apply (a : A) (f : HomLeft A B P N) (p : P) : (a • f) p = f (op a • p) := rfl

instance [Module S P] [IsScalarTower S B P] [IsScalarTower S Aᵐᵒᵖ P] [Module S N]
    [IsScalarTower S B N] : IsScalarTower S A (HomLeft A B P N) where
  smul_assoc s a f := ext fun p => by
    rw [smul_apply, op_smul, smul_assoc, smul_apply_right, smul_apply]
    exact LinearMap.map_smul_of_tower f s _

/-- Composition with linear maps on the left and on the right, as a semilinear map. -/
def conj (θ : A →+* A) {η : B →+* B} (hη : Function.Surjective η)
    (σ : N →ₛₗ[η] N) (τ : P →+ P) (hB : ∀ b p, τ (η b • p) = b • τ p)
    (hA : ∀ a p, τ (op (θ a) • p) = op a • τ p) :
    HomLeft A B P N →ₛₗ[θ] HomLeft A B P N where
  toFun f :=
    { toFun p := σ (f (τ p))
      map_add' p q := by simp
      map_smul' b p := by
        obtain ⟨b, rfl⟩ := hη b
        simp [hB] }
  map_add' f g := ext fun p => map_add σ _ _
  map_smul' a f := ext fun p => congrArg (fun q => σ (f q)) (hA a p).symm

@[simp]
theorem conj_apply (θ : A →+* A) {η : B →+* B} (hη : Function.Surjective η)
    (σ : N →ₛₗ[η] N) (τ : P →+ P) (hB : ∀ b p, τ (η b • p) = b • τ p)
    (hA : ∀ a p, τ (op (θ a) • p) = op a • τ p) (f : HomLeft A B P N) (p : P) :
    conj θ hη σ τ hB hA f p = σ (f (τ p)) := rfl

instance {C : Type*} [Semiring C] [Module C N] [SMulCommClass B C N] :
    SMulCommClass A C (HomLeft A B P N) where
  smul_comm _ _ _ := rfl

/-- Composition with a linear map on the target. -/
def compLeft {N' : Type*} [AddCommGroup N'] [Module B N'] (f : N →ₗ[B] N') :
    HomLeft A B P N →ₗ[A] HomLeft A B P N' where
  toFun X := LinearMap.comp f X
  map_add' X Y := ext fun p => map_add f (X p) (Y p)
  map_smul' _ _ := rfl

@[simp]
theorem compLeft_apply {N' : Type*} [AddCommGroup N'] [Module B N'] (f : N →ₗ[B] N')
    (X : HomLeft A B P N) (p : P) : compLeft f X p = f (X p) := rfl

/-- Composition with a bimodule map on the source. -/
def compRight {P' : Type*} [AddCommGroup P'] [Module B P'] [Module Aᵐᵒᵖ P']
    [SMulCommClass B Aᵐᵒᵖ P'] (g : P' →ₗ[B] P) (hg : ∀ (a : A) p, g (op a • p) = op a • g p) :
    HomLeft A B P N →ₗ[A] HomLeft A B P' N where
  toFun X := LinearMap.comp X g
  map_add' _ _ := rfl
  map_smul' a X := ext fun p => congrArg X (hg a p).symm

@[simp]
theorem compRight_apply {P' : Type*} [AddCommGroup P'] [Module B P'] [Module Aᵐᵒᵖ P']
    [SMulCommClass B Aᵐᵒᵖ P'] (g : P' →ₗ[B] P) (hg : ∀ (a : A) p, g (op a • p) = op a • g p)
    (X : HomLeft A B P N) (p : P') : compRight g hg X p = X (g p) := rfl

/-- The map of rank one given by a linear form and a vector. -/
def smulRight (q : HomLeft A B P B) (x : N) : HomLeft A B P N := LinearMap.smulRight q x

omit [Ring A] [Module Aᵐᵒᵖ P] [SMulCommClass B Aᵐᵒᵖ P] in
@[simp]
theorem smulRight_apply (q : HomLeft A B P B) (x : N) (p : P) : smulRight q x p = q p • x := rfl

/-- A dual basis of the dual of `P` and a dual basis of `N` give a dual basis of the maps from `P`
to `N`. -/
theorem sum_smulRight {ι κ : Type*} [Fintype ι] [Fintype κ] {x : ι → N} {f : ι → N →ₗ[B] B}
    (hx : ∀ p, ∑ j, f j p • x j = p) {y : κ → HomLeft A B P B} {g : κ → HomLeft A B P B →ₗ[A] A}
    (hy : ∀ q, ∑ k, g k q • y k = q) (X : HomLeft A B P N) :
    ∑ i : ι × κ, (g i.2 ∘ₗ compLeft (f i.1)) X • smulRight (y i.2) (x i.1) = X := by
  refine ext fun p => ?_
  have h : ∀ j, ∑ k, y k (op (g k (compLeft (f j) X)) • p) = f j (X p) := fun j => by
    simpa using congrArg (fun q : HomLeft A B P B => q p) (hy (compLeft (f j) X))
  simp [Fintype.sum_prod_type, ← Finset.sum_smul, h, hx]

end HomLeft

section Composite

variable (θ : A →+* A) {η : B →+* B} (hη : Function.Surjective η) {P N : Type*}
  [AddCommGroup P] [Module B P] [Module Aᵐᵒᵖ P] [SMulCommClass B Aᵐᵒᵖ P] [Module S P]
  [IsScalarTower S B P] [IsScalarTower S Aᵐᵒᵖ P] [AddCommGroup N] [Module B N] [Module Aᵐᵒᵖ N]
  [SMulCommClass B Aᵐᵒᵖ N] [Module S N] [IsScalarTower S B N] [IsScalarTower S Aᵐᵒᵖ N]
  [Module.Finite B N] [Module.Projective B N] [Module.Finite A (HomLeft A B P B)]
  [Module.Projective A (HomLeft A B P B)] [Module.Finite A (HomLeft A B P N)]
  [Module.Projective A (HomLeft A B P N)]

/-- The transfer to `B` along `N`, followed by the transfer back along the dual of `P`, is the trace
on the maps from `P` to `N`. -/
theorem transfer_transfer_mkQ (σ : N →ₛₗ[η] N)
    (hσ : ∀ a x, σ (op a • x) = op (θ a) • σ x) (τ : P →+ P) (hB : ∀ b p, τ (η b • p) = b • τ p)
    (hA : ∀ a p, τ (op (θ a) • p) = op a • τ p) (a : A) :
    transfer S η θ (HomLeft.conj θ hη η.toSemilinearMap τ hB hA)
        (fun b f => HomLeft.ext fun p => map_mul η (f (τ p)) b)
        (transfer S θ η σ hσ ((twistedCommutators S θ).mkQ a)) =
      twistedTrace S θ ((rightMul A (HomLeft A B P N) a).comp (HomLeft.conj θ hη σ τ hB hA)) := by
  obtain ⟨n, x, f, hx⟩ := exists_dualBasis B N
  obtain ⟨m, y, g, hy⟩ := exists_dualBasis A (HomLeft A B P B)
  rw [transfer_mkQ, twistedTrace_eq S η hx, transfer_mkQ, twistedTrace_eq S θ hy,
    twistedTrace_eq S θ (HomLeft.sum_smulRight hx hy), Fintype.sum_prod_type, Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  simp only [LinearMap.comp_apply, ← map_sum]
  refine congrArg _ (HomLeft.ext fun p => ?_)
  simp [Finset.mul_sum, ← smul_comm (η _) (op a)]

end Composite

end StatementNotions.GenusOne
