import Canon.Lemmas.Supergeometry.Fock.Space
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Products of Fock spaces
-/

open Module Function
open scoped TensorProduct

noncomputable section

namespace Fock

section Exterior

variable {V V₁ V₂ W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V₁] [Module ℝ V₁]
  [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W] [Module ℝ W]

theorem involute_ι (v : V) : CliffordAlgebra.involute (ExteriorAlgebra.ι ℝ v) =
    -ExteriorAlgebra.ι ℝ v :=
  CliffordAlgebra.involute_ι _

theorem involute_map (g : V →ₗ[ℝ] V₁) (z : ExteriorAlgebra ℝ V) :
    CliffordAlgebra.involute (ExteriorAlgebra.map g z) =
      ExteriorAlgebra.map g (CliffordAlgebra.involute z) := by
  induction z using induction with
  | one => simp
  | smul r x hx => simp [hx]
  | add x y hx hy => simp [hx, hy]
  | ι_mul v x hx => simp only [map_mul, ExteriorAlgebra.map_apply_ι, involute_ι, map_neg, hx]

theorem involute_contract (u : Dual ℝ V) (z : ExteriorAlgebra ℝ V) :
    CliffordAlgebra.involute (contract u z) = -contract u (CliffordAlgebra.involute z) := by
  induction z using induction with
  | one => simp
  | smul r x hx => simp [hx]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, neg_add]
  | ι_mul v x hx =>
    rw [contract_ι_mul, map_sub, map_smul, map_mul, map_mul, involute_ι, hx, neg_mul, neg_mul,
      map_neg, contract_ι_mul, mul_neg]
    abel

/-- A vector acts on the tensor product of the exterior algebras of two summands. -/
def splitOp (p : V →ₗ[ℝ] V₁) (q : V →ₗ[ℝ] V₂) :
    V →ₗ[ℝ] End ℝ (ExteriorAlgebra ℝ V₁ ⊗[ℝ] ExteriorAlgebra ℝ V₂) :=
  LinearMap.rTensorHom _ ∘ₗ LinearMap.mul ℝ (ExteriorAlgebra ℝ V₁) ∘ₗ ExteriorAlgebra.ι ℝ ∘ₗ p +
    TensorProduct.mapBilinear (.id ℝ) _ _ _ _ CliffordAlgebra.involute.toLinearMap ∘ₗ
      LinearMap.mul ℝ (ExteriorAlgebra ℝ V₂) ∘ₗ ExteriorAlgebra.ι ℝ ∘ₗ q

theorem splitOp_tmul (p : V →ₗ[ℝ] V₁) (q : V →ₗ[ℝ] V₂) (v : V) (z : ExteriorAlgebra ℝ V₁)
    (w : ExteriorAlgebra ℝ V₂) : splitOp p q v (z ⊗ₜ w) = (ExteriorAlgebra.ι ℝ (p v) * z) ⊗ₜ w +
      CliffordAlgebra.involute z ⊗ₜ (ExteriorAlgebra.ι ℝ (q v) * w) :=
  rfl

/-- The exterior algebra of a sum as a tensor product. -/
def split (p : V →ₗ[ℝ] V₁) (q : V →ₗ[ℝ] V₂) :
    ExteriorAlgebra ℝ V →ₗ[ℝ] ExteriorAlgebra ℝ V₁ ⊗[ℝ] ExteriorAlgebra ℝ V₂ :=
  LinearMap.applyₗ (1 ⊗ₜ 1) ∘ₗ (ExteriorAlgebra.lift ℝ ⟨splitOp p q, fun v =>
    TensorProduct.ext' fun z w => by
      rw [Module.End.mul_apply, splitOp_tmul, map_add, splitOp_tmul, splitOp_tmul, map_mul,
        involute_ι, ← mul_assoc, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
        zero_mul, zero_mul, TensorProduct.tmul_zero, TensorProduct.zero_tmul, neg_mul,
        TensorProduct.neg_tmul]
      simp⟩).toLinearMap

variable {p : V →ₗ[ℝ] V₁} {q : V →ₗ[ℝ] V₂} {i : V₁ →ₗ[ℝ] V} {j : V₂ →ₗ[ℝ] V}

theorem split_ι_mul (v : V) (z : ExteriorAlgebra ℝ V) :
    split p q (ExteriorAlgebra.ι ℝ v * z) = splitOp p q v (split p q z) := by
  rw [split, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, ExteriorAlgebra.lift_ι_apply]
  rfl

theorem split_mul (hpi : ∀ v, p (i v) = v) (hpj : ∀ v, p (j v) = 0) (hqi : ∀ v, q (i v) = 0)
    (hqj : ∀ v, q (j v) = v)
    (z : ExteriorAlgebra ℝ V₁) (w : ExteriorAlgebra ℝ V₂) :
    split p q (ExteriorAlgebra.map i z * ExteriorAlgebra.map j w) = z ⊗ₜ w := by
  induction z using induction with
  | one =>
    rw [map_one, one_mul]
    induction w using induction with
    | one => rw [map_one, split, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one]; rfl
    | smul r x hx => rw [map_smul, map_smul, hx, TensorProduct.tmul_smul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, TensorProduct.tmul_add]
    | ι_mul v x hx =>
      rw [map_mul, ExteriorAlgebra.map_apply_ι, split_ι_mul, hx, splitOp_tmul, hpj, hqj]
      simp
  | smul r x hx => rw [map_smul, smul_mul_assoc, map_smul, hx, TensorProduct.smul_tmul']
  | add x y hx hy => rw [map_add, add_mul, map_add, hx, hy, TensorProduct.add_tmul]
  | ι_mul v x hx =>
    rw [map_mul (ExteriorAlgebra.map i), ExteriorAlgebra.map_apply_ι, mul_assoc, split_ι_mul, hx,
      splitOp_tmul, hpi, hqi]
    simp

theorem ι_mul_comm (v : V) (z : ExteriorAlgebra ℝ V) :
    ExteriorAlgebra.ι ℝ v * z = CliffordAlgebra.involute z * ExteriorAlgebra.ι ℝ v := by
  induction z using induction with
  | one => simp
  | smul r x hx => simp [hx]
  | add x y hx hy => simp [mul_add, add_mul, hx, hy]
  | ι_mul w x hx =>
    have e := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℝ) v w)
    rw [map_mul, involute_ι, neg_mul, neg_mul, mul_assoc, ← hx, ← mul_assoc, ← mul_assoc, e,
      neg_mul]

theorem op_mul_left (q : V × Dual ℝ V) (z : ExteriorAlgebra ℝ V) {w : ExteriorAlgebra ℝ V}
    (hw : contract q.2 w = 0) : op q (z * w) = op q z * w := by
  rw [op_apply, op_apply, contract_mul, hw, mul_zero, add_zero, sub_mul, mul_assoc]

theorem op_mul_right (q : V × Dual ℝ V) {z : ExteriorAlgebra ℝ V} (hz : contract q.2 z = 0)
    (w : ExteriorAlgebra ℝ V) : op q (z * w) = CliffordAlgebra.involute z * op q w := by
  rw [op_apply, op_apply, contract_mul, hz, zero_mul, zero_add, mul_sub, ← mul_assoc, ι_mul_comm,
    mul_assoc]

/-- Linear maps on the exterior algebra of a sum are determined by their values on products. -/
theorem hom_ext_mul (h : ∀ v, i (p v) + j (q v) = v) {f g : ExteriorAlgebra ℝ V →ₗ[ℝ] W}
    (hfg : ∀ z w, f (ExteriorAlgebra.map i z * ExteriorAlgebra.map j w) =
      g (ExteriorAlgebra.map i z * ExteriorAlgebra.map j w)) : f = g := by
  let m : ExteriorAlgebra ℝ V₁ ⊗[ℝ] ExteriorAlgebra ℝ V₂ →ₗ[ℝ] ExteriorAlgebra ℝ V :=
    TensorProduct.lift ((LinearMap.mul ℝ _).compl₁₂ (ExteriorAlgebra.map i).toLinearMap
      (ExteriorAlgebra.map j).toLinearMap)
  have hm (z w) : m (z ⊗ₜ w) = ExteriorAlgebra.map i z * ExteriorAlgebra.map j w := rfl
  have key (z) : m (split p q z) = z := by
    induction z using induction with
    | one =>
      have : split p q 1 = 1 ⊗ₜ 1 := by
        rw [split, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one]; rfl
      rw [this, hm, map_one, map_one, one_mul]
    | smul r x hx => rw [map_smul, map_smul, hx]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | ι_mul v x hx =>
      have : m ∘ₗ splitOp p q v = LinearMap.mulLeft ℝ (ExteriorAlgebra.ι ℝ v) ∘ₗ m :=
        TensorProduct.ext' fun z w => by
          rw [LinearMap.comp_apply, splitOp_tmul, map_add, hm, hm, map_mul, map_mul,
            ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, ← involute_map, ← mul_assoc,
            ← ι_mul_comm, mul_assoc, mul_assoc, ← add_mul, ← map_add, h]
          rfl
      rw [split_ι_mul, ← LinearMap.comp_apply, this, LinearMap.comp_apply, hx]
      rfl
  have hfg' : f ∘ₗ m = g ∘ₗ m := TensorProduct.ext' hfg
  exact LinearMap.ext fun z => by rw [← key z]; exact LinearMap.congr_fun hfg' _

end Exterior

variable {X X₁ X₂ E E₁ E₂ : Type*} [InvolutiveNeg X] [InvolutiveNeg X₁] [InvolutiveNeg X₂]

/-- The grading involution of a Fock space. -/
def Space.parity (x : E → X) : Space x →ₗ[ℝ] Space x :=
  Submodule.mapQ _ _ CliffordAlgebra.involute.toLinearMap (relations_le (by
    rintro _ ⟨u, hu, rfl⟩ z
    refine (congrArg (· ∈ relations _) ?_).mpr (neg_mem (op_mem (mem_functionals hu)
      (CliffordAlgebra.involute z)))
    rw [LinearMap.inr_apply, op_zero_left, AlgHom.toLinearMap_apply, map_neg, involute_contract,
      op_zero_left]))

theorem Space.parity_mk (x : E → X) (z : ExteriorAlgebra ℝ (Chain X)) :
    Space.parity x (.mk x z) = .mk x (CliffordAlgebra.involute z) :=
  rfl

theorem Space.parity_parity {x : E → X} (z : Space x) :
    Space.parity x (Space.parity x z) = z := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
  exact congrArg (Space.mk x) (CliffordAlgebra.involute_involute z)

/-- Pieces `X` with ends `x` are the disjoint union of the pieces `X₁` with ends `x₁` and `X₂` with
ends `x₂`. -/
structure IsSum (i : X₁ → X) (j : X₂ → X) (α : E₁ → E) (β : E₂ → E) (x₁ : E₁ → X₁) (x₂ : E₂ → X₂)
    (x : E → X) : Prop where
  left_neg : ∀ ξ, i (-ξ) = -i ξ
  right_neg : ∀ ξ, j (-ξ) = -j ξ
  bijective : Bijective (Sum.elim i j)
  left_end : ∀ e, x (α e) = i (x₁ e)
  right_end : ∀ e, x (β e) = j (x₂ e)
  bijective_end : Bijective (Sum.elim α β)

namespace IsSum

variable {i : X₁ → X} {j : X₂ → X} {α : E₁ → E} {β : E₂ → E} {x₁ : E₁ → X₁} {x₂ : E₂ → X₂}
  {x : E → X} (h : IsSum i j α β x₁ x₂ x)

include h

/-- The inclusion of the chains of the first summand. -/
abbrev left : Chain X₁ →ₗ[ℝ] Chain X := Chain.map i h.left_neg

/-- The inclusion of the chains of the second summand. -/
abbrev right : Chain X₂ →ₗ[ℝ] Chain X := Chain.map j h.right_neg

theorem exists_proj : ∃ (p : Chain X →ₗ[ℝ] Chain X₁) (q : Chain X →ₗ[ℝ] Chain X₂),
    (∀ v, p (h.left v) = v) ∧ (∀ v, p (h.right v) = 0) ∧ (∀ v, q (h.left v) = 0) ∧
      (∀ v, q (h.right v) = v) ∧ ∀ v, h.left (p v) + h.right (q v) = v := by
  let e := Equiv.ofBijective _ h.bijective
  have hi (ξ) : e.symm (i ξ) = .inl ξ := e.symm_apply_apply (.inl ξ)
  have hj (ξ) : e.symm (j ξ) = .inr ξ := e.symm_apply_apply (.inr ξ)
  have hs (η) : (∃ ξ, i ξ = η) ∨ ∃ ξ, j ξ = η := by
    obtain ⟨ξ | ξ, rfl⟩ := h.bijective.2 η
    exacts [.inl ⟨ξ, rfl⟩, .inr ⟨ξ, rfl⟩]
  obtain ⟨p, hp⟩ : ∃ p : Chain X →ₗ[ℝ] Chain X₁, ∀ η,
      p (.of η) = Sum.elim Chain.of (fun _ => 0) (e.symm η) := by
    refine ⟨Chain.lift (fun η => Sum.elim Chain.of (fun _ => 0) (e.symm η)) fun η => ?_,
      Chain.lift_of _ _⟩
    obtain ⟨ξ, rfl⟩ | ⟨ξ, rfl⟩ := hs η
    · rw [← h.left_neg, hi, hi, Sum.elim_inl, Sum.elim_inl, Chain.of_neg]
    · rw [← h.right_neg, hj, hj, Sum.elim_inr, Sum.elim_inr, neg_zero]
  obtain ⟨q, hq⟩ : ∃ q : Chain X →ₗ[ℝ] Chain X₂, ∀ η,
      q (.of η) = Sum.elim (fun _ => 0) Chain.of (e.symm η) := by
    refine ⟨Chain.lift (fun η => Sum.elim (fun _ => 0) Chain.of (e.symm η)) fun η => ?_,
      Chain.lift_of _ _⟩
    obtain ⟨ξ, rfl⟩ | ⟨ξ, rfl⟩ := hs η
    · rw [← h.left_neg, hi, hi, Sum.elim_inl, Sum.elim_inl, neg_zero]
    · rw [← h.right_neg, hj, hj, Sum.elim_inr, Sum.elim_inr, Chain.of_neg]
  refine ⟨p, q, LinearMap.congr_fun (f := p ∘ₗ h.left) (g := .id) (Chain.hom_ext fun ξ => ?_),
    LinearMap.congr_fun (f := p ∘ₗ h.right) (g := 0) (Chain.hom_ext fun ξ => ?_),
    LinearMap.congr_fun (f := q ∘ₗ h.left) (g := 0) (Chain.hom_ext fun ξ => ?_),
    LinearMap.congr_fun (f := q ∘ₗ h.right) (g := .id) (Chain.hom_ext fun ξ => ?_),
    LinearMap.congr_fun (f := h.left ∘ₗ p + h.right ∘ₗ q) (g := .id) (Chain.hom_ext fun η => ?_)⟩
  · rw [LinearMap.comp_apply, Chain.map_of, hp, hi]; rfl
  · rw [LinearMap.comp_apply, Chain.map_of, hp, hj]; rfl
  · rw [LinearMap.comp_apply, Chain.map_of, hq, hi]; rfl
  · rw [LinearMap.comp_apply, Chain.map_of, hq, hj]; rfl
  · rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hp, hq]
    obtain ⟨ξ, rfl⟩ | ⟨ξ, rfl⟩ := hs η
    · rw [hi, Sum.elim_inl, Sum.elim_inl, map_zero, add_zero, Chain.map_of]; rfl
    · rw [hj, Sum.elim_inr, Sum.elim_inr, map_zero, zero_add, Chain.map_of]; rfl

/-- The product of representatives. -/
def preMul : ExteriorAlgebra ℝ (Chain X₁) →ₗ[ℝ] ExteriorAlgebra ℝ (Chain X₂) →ₗ[ℝ] Space x :=
  ((LinearMap.mul ℝ _).compl₁₂ (ExteriorAlgebra.map h.left).toLinearMap
    (ExteriorAlgebra.map h.right).toLinearMap).compr₂ (Space.mk x)

theorem preMul_apply (z : ExteriorAlgebra ℝ (Chain X₁)) (w : ExteriorAlgebra ℝ (Chain X₂)) :
    h.preMul z w = Space.mk x (ExteriorAlgebra.map h.left z * ExteriorAlgebra.map h.right w) :=
  rfl

theorem preMul_left {z : ExteriorAlgebra ℝ (Chain X₁)}
    (hz : z ∈ relations (functionals (vanishing x₁))) : h.preMul z = 0 := by
  obtain ⟨p, q, h₁, h₂, -, -, -⟩ := h.exists_proj
  refine relations_le (N := LinearMap.ker h.preMul) ?_ hz
  rintro _ ⟨u, hu, rfl⟩ z
  refine LinearMap.ext fun w => ?_
  have hu' : u ∘ₗ p ∈ vanishing x := fun e => by
    obtain ⟨e | e, rfl⟩ := h.bijective_end.2 e
    · rw [Sum.elim_inl, h.left_end, ← Chain.map_of i h.left_neg, LinearMap.comp_apply, h₁]
      exact hu e
    · rw [Sum.elim_inr, h.right_end, ← Chain.map_of j h.right_neg, LinearMap.comp_apply, h₂,
        map_zero]
  have e₁ : (u ∘ₗ p) ∘ₗ h.left = u := LinearMap.ext fun v => congrArg u (h₁ v)
  have e₂ : (u ∘ₗ p) ∘ₗ h.right = 0 := LinearMap.ext fun v =>
    (congrArg u (h₂ v)).trans (map_zero u)
  have := mk_contract hu' (ExteriorAlgebra.map h.left z * ExteriorAlgebra.map h.right w)
  rw [contract_mul, ← map_contract, ← map_contract, e₁, e₂, map_zero, LinearMap.zero_apply,
    map_zero, mul_zero, add_zero] at this
  rw [LinearMap.inr_apply, op_zero_left, map_neg, LinearMap.neg_apply, preMul_apply, this, neg_zero,
    LinearMap.zero_apply]

theorem preMul_right (z : ExteriorAlgebra ℝ (Chain X₁)) {w : ExteriorAlgebra ℝ (Chain X₂)}
    (hw : w ∈ relations (functionals (vanishing x₂))) : h.preMul z w = 0 := by
  obtain ⟨p, q, -, -, h₁, h₂, -⟩ := h.exists_proj
  refine relations_le (N := LinearMap.ker (h.preMul z)) ?_ hw
  rintro _ ⟨u, hu, rfl⟩ w
  have hu' : u ∘ₗ q ∈ vanishing x := fun e => by
    obtain ⟨e | e, rfl⟩ := h.bijective_end.2 e
    · rw [Sum.elim_inl, h.left_end, ← Chain.map_of i h.left_neg, LinearMap.comp_apply, h₁,
        map_zero]
    · rw [Sum.elim_inr, h.right_end, ← Chain.map_of j h.right_neg, LinearMap.comp_apply, h₂]
      exact hu e
  have e₁ : (u ∘ₗ q) ∘ₗ h.left = 0 := LinearMap.ext fun v =>
    (congrArg u (h₁ v)).trans (map_zero u)
  have e₂ : (u ∘ₗ q) ∘ₗ h.right = u := LinearMap.ext fun v => congrArg u (h₂ v)
  have := mk_contract hu' (ExteriorAlgebra.map h.left (CliffordAlgebra.involute z) *
    ExteriorAlgebra.map h.right w)
  rw [contract_mul, ← map_contract, ← map_contract, e₁, e₂, map_zero, LinearMap.zero_apply,
    map_zero, zero_mul, zero_add, involute_map, CliffordAlgebra.involute_involute] at this
  rw [LinearMap.mem_ker, LinearMap.inr_apply, op_zero_left, map_neg, preMul_apply, this, neg_zero]

/-- The product of Fock spaces. -/
def mul : Space x₁ →ₗ[ℝ] Space x₂ →ₗ[ℝ] Space x :=
  (Submodule.liftQ _ (Submodule.liftQ _ h.preMul fun _ => h.preMul_left).flip fun _ hw =>
    Submodule.linearMap_qext _ (LinearMap.ext fun z => h.preMul_right z hw)).flip

theorem mul_mk (z : ExteriorAlgebra ℝ (Chain X₁)) (w : ExteriorAlgebra ℝ (Chain X₂)) :
    h.mul (.mk x₁ z) (.mk x₂ w) =
      .mk x (ExteriorAlgebra.map h.left z * ExteriorAlgebra.map h.right w) :=
  rfl

/-- The Fock space of a disjoint union is a tensor product. -/
theorem existsUnique_mul {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f : Space x₁ →ₗ[ℝ] Space x₂ →ₗ[ℝ] W) :
    ∃! L : Space x →ₗ[ℝ] W, ∀ z w, L (h.mul z w) = f z w := by
  obtain ⟨p, q, h₁, h₂, h₃, h₄, h₅⟩ := h.exists_proj
  let F : ExteriorAlgebra ℝ (Chain X) →ₗ[ℝ] W :=
    TensorProduct.lift (f.compl₁₂ (Space.mk x₁) (Space.mk x₂)) ∘ₗ split p q
  have hF (z w) : F (ExteriorAlgebra.map h.left z * ExteriorAlgebra.map h.right w) =
      f (.mk x₁ z) (.mk x₂ w) := by
    rw [LinearMap.comp_apply, split_mul h₁ h₂ h₃ h₄, TensorProduct.lift.tmul]
    rfl
  refine ⟨Submodule.liftQ _ F (relations_le ?_), fun z w => ?_, fun L hL => ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ z
    refine LinearMap.congr_fun (hom_ext_mul h₅ fun z w => ?_ : F ∘ₗ op (0, u) = 0) z
    have hu₁ : u ∘ₗ h.left ∈ vanishing x₁ := fun e => by
      rw [LinearMap.comp_apply, Chain.map_of, ← h.left_end]
      exact hu _
    have hu₂ : u ∘ₗ h.right ∈ vanishing x₂ := fun e => by
      rw [LinearMap.comp_apply, Chain.map_of, ← h.right_end]
      exact hu _
    rw [LinearMap.comp_apply, op_zero_left, map_neg, contract_mul,
      ← map_contract, ← map_contract, involute_map, map_add, hF, hF, mk_contract hu₁,
      mk_contract hu₂, map_zero, map_zero, LinearMap.zero_apply, add_zero, neg_zero,
      LinearMap.zero_apply]
  · obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ w
    exact hF z w
  · refine Submodule.linearMap_qext _ (hom_ext_mul h₅ fun z w => ?_)
    exact (hL (.mk x₁ z) (.mk x₂ w)).trans (hF z w).symm

theorem bijective_lift_mul : Bijective (TensorProduct.lift h.mul) := by
  obtain ⟨L, hL, -⟩ := h.existsUnique_mul (TensorProduct.mk ℝ (Space x₁) (Space x₂))
  have h₁ : L ∘ₗ TensorProduct.lift h.mul = .id := TensorProduct.ext' fun z w => hL z w
  have h₂ : TensorProduct.lift h.mul ∘ₗ L = .id := (h.existsUnique_mul h.mul).unique
    (fun z w => (congrArg (TensorProduct.lift h.mul) (hL z w)).trans (TensorProduct.lift.tmul _ _))
      fun _ _ => rfl
  exact ⟨(LinearMap.congr_fun h₁ ·) |> Function.LeftInverse.injective,
    (LinearMap.congr_fun h₂ ·) |> Function.RightInverse.surjective⟩

/-- Linear maps on the Fock space of a disjoint union are determined by their values on products. -/
theorem hom_ext {W : Type*} [AddCommGroup W] [Module ℝ W] {f g : Space x →ₗ[ℝ] W}
    (hfg : ∀ z w, f (h.mul z w) = g (h.mul z w)) : f = g :=
  (h.existsUnique_mul (h.mul.compr₂ g)).unique hfg fun _ _ => rfl

section Act

variable [InvolutiveNeg E] [InvolutiveNeg E₁] [InvolutiveNeg E₂] {τ : E → ℝ} {τ₁ : E₁ → ℝ}
  {τ₂ : E₂ → ℝ}

omit [InvolutiveNeg E₂] in
/-- An end of the first summand acts on the first factor. -/
theorem act_left_mul (hx : IsEnds x τ) (hx₁ : IsEnds x₁ τ₁) {e : E₁} (hτ : τ (α e) = τ₁ e)
    (z : Space x₁) (w : Space x₂) :
    hx.act (.of (α e)) (h.mul z w) = h.mul (hx₁.act (.of e) z) w := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ w
  have hij (ξ ξ') : i ξ ≠ j ξ' := fun e => Sum.inl_ne_inr (h.bijective.1 e)
  have h₁ : Chain.coeff (i (x₁ e)) ∘ₗ h.left = Chain.coeff (x₁ e) := LinearMap.ext
    (Chain.coeff_map _ (fun _ _ e => Sum.inl_injective (h.bijective.1 e)) _)
  have h₂ : Chain.coeff (i (x₁ e)) ∘ₗ h.right = 0 :=
    LinearMap.ext (Chain.coeff_map_of_notMem _ fun _ => (hij _ _).symm)
  have h₃ := map_op h.left (.of (x₁ e)) (τ₁ e • Chain.coeff (i (x₁ e))) z
  rw [LinearMap.smul_comp, h₁, Chain.map_of, ← hx₁.pair_of] at h₃
  have h₄ : contract (τ₁ e • Chain.coeff (i (x₁ e))) (ExteriorAlgebra.map h.right w) = 0 := by
    rw [← map_contract, LinearMap.smul_comp, h₂, smul_zero, map_zero, LinearMap.zero_apply,
      map_zero]
  have h₅ := op_mul_left (.of (i (x₁ e)), τ₁ e • Chain.coeff (i (x₁ e)))
    (ExteriorAlgebra.map h.left z) h₄
  rw [← h₃, ← hτ, ← h.left_end, ← hx.pair_of] at h₅
  exact congrArg (Space.mk x) h₅

omit [InvolutiveNeg E₁] in
/-- An end of the second summand acts on the second factor, after the grading involution of the
first. -/
theorem act_right_mul (hx : IsEnds x τ) (hx₂ : IsEnds x₂ τ₂) {e : E₂} (hτ : τ (β e) = τ₂ e)
    (z : Space x₁) (w : Space x₂) :
    hx.act (.of (β e)) (h.mul z w) = h.mul (.parity x₁ z) (hx₂.act (.of e) w) := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ w
  have hij (ξ ξ') : i ξ ≠ j ξ' := fun e => Sum.inl_ne_inr (h.bijective.1 e)
  have h₁ : Chain.coeff (j (x₂ e)) ∘ₗ h.right = Chain.coeff (x₂ e) := LinearMap.ext
    (Chain.coeff_map _ (fun _ _ e => Sum.inr_injective (h.bijective.1 e)) _)
  have h₂ : Chain.coeff (j (x₂ e)) ∘ₗ h.left = 0 :=
    LinearMap.ext (Chain.coeff_map_of_notMem _ fun _ => hij _ _)
  have h₃ := map_op h.right (.of (x₂ e)) (τ₂ e • Chain.coeff (j (x₂ e))) w
  rw [LinearMap.smul_comp, h₁, Chain.map_of, ← hx₂.pair_of] at h₃
  have h₄ : contract (τ₂ e • Chain.coeff (j (x₂ e))) (ExteriorAlgebra.map h.left z) = 0 := by
    rw [← map_contract, LinearMap.smul_comp, h₂, smul_zero, map_zero, LinearMap.zero_apply,
      map_zero]
  have h₅ := op_mul_right (.of (j (x₂ e)), τ₂ e • Chain.coeff (j (x₂ e))) h₄
    (ExteriorAlgebra.map h.right w)
  rw [← h₃, ← hτ, ← h.right_end, ← hx.pair_of, involute_map] at h₅
  exact congrArg (Space.mk x) h₅

end Act

end IsSum

end Fock

end
