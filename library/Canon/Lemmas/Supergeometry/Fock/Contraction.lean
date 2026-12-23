import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Data.Real.Basic

/-!
# Quotients of exterior algebras by multiplications and contractions
-/

open Module

noncomputable section

namespace Fock

variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']

/-- The contraction of an element of the exterior algebra with a functional. -/
abbrev contract : Dual ℝ V →ₗ[ℝ] ExteriorAlgebra ℝ V →ₗ[ℝ] ExteriorAlgebra ℝ V :=
  CliffordAlgebra.contractLeft

theorem contract_ι_mul (f : Dual ℝ V) (v : V) (x : ExteriorAlgebra ℝ V) :
    contract f (ExteriorAlgebra.ι ℝ v * x) = f v • x - ExteriorAlgebra.ι ℝ v * contract f x :=
  CliffordAlgebra.contractLeft_ι_mul ..


theorem induction {C : ExteriorAlgebra ℝ V → Prop} (x : ExteriorAlgebra ℝ V) (one : C 1)
    (smul : ∀ (r : ℝ) x, C x → C (r • x)) (add : ∀ x y, C x → C y → C (x + y))
    (ι_mul : ∀ v x, C x → C (ExteriorAlgebra.ι ℝ v * x)) : C x :=
  CliffordAlgebra.left_induction 0
    (fun r => Algebra.algebraMap_eq_smul_one (A := ExteriorAlgebra ℝ V) r ▸ smul r 1 one)
      add (fun x v hx => ι_mul v x hx) x

theorem map_contract (g : V →ₗ[ℝ] V') (f : Dual ℝ V') (x : ExteriorAlgebra ℝ V) :
    ExteriorAlgebra.map g (contract (f ∘ₗ g) x) = contract f (ExteriorAlgebra.map g x) := by
  induction x using induction with
  | one => simp
  | smul r x hx => simp [hx]
  | add x y hx hy => simp [hx, hy]
  | ι_mul v x hx => simp [contract_ι_mul, hx]

/-- The operator on the exterior algebra that belongs to a vector and a functional. -/
def op : V × Dual ℝ V →ₗ[ℝ] ExteriorAlgebra ℝ V →ₗ[ℝ] ExteriorAlgebra ℝ V :=
  ((LinearMap.mul ℝ (ExteriorAlgebra ℝ V)).comp (ExteriorAlgebra.ι ℝ)).comp (.fst ℝ V _) -
    CliffordAlgebra.contractLeft.comp (.snd ℝ V _)

theorem op_apply (p : V × Dual ℝ V) (x : ExteriorAlgebra ℝ V) :
    op p x = ExteriorAlgebra.ι ℝ p.1 * x - contract p.2 x :=
  rfl

theorem op_zero_left (f : Dual ℝ V) (x : ExteriorAlgebra ℝ V) : op (0, f) x = -contract f x := by
  rw [op_apply, map_zero, zero_mul, zero_sub]

/-- The values of the operators of a set of vectors and functionals. -/
def relations (L : Submodule ℝ (V × Dual ℝ V)) : Submodule ℝ (ExteriorAlgebra ℝ V) :=
  ⨆ p : L, LinearMap.range (op p.1)

theorem op_mem {L : Submodule ℝ (V × Dual ℝ V)} {p : V × Dual ℝ V} (hp : p ∈ L)
    (x : ExteriorAlgebra ℝ V) : op p x ∈ relations L :=
  Submodule.mem_iSup_of_mem ⟨p, hp⟩ ⟨x, rfl⟩

theorem relations_le {L : Submodule ℝ (V × Dual ℝ V)} {N : Submodule ℝ (ExteriorAlgebra ℝ V)}
    (h : ∀ p ∈ L, ∀ x, op p x ∈ N) : relations L ≤ N :=
  iSup_le fun p => LinearMap.range_le_iff_comap.2 (Submodule.eq_top_iff'.2 (h p.1 p.2))

/-- The functionals, as pairs with the vector zero. -/
def functionals (Z : Submodule ℝ (Dual ℝ V)) : Submodule ℝ (V × Dual ℝ V) :=
  Z.map (.inr ℝ V _)

theorem mem_functionals {Z : Submodule ℝ (Dual ℝ V)} {z : Dual ℝ V} (hz : z ∈ Z) :
    (0, z) ∈ functionals Z :=
  ⟨z, hz, rfl⟩

section ChangeForm

variable (B : LinearMap.BilinForm ℝ V') (hB : ∀ v, B v v = 0)

/-- The automorphism of the exterior algebra given by an alternating form. -/
def twist : ExteriorAlgebra ℝ V' →ₗ[ℝ] ExteriorAlgebra ℝ V' :=
  CliffordAlgebra.changeForm (Q := 0) (Q' := 0) (B := B)
    (QuadraticMap.ext fun v => (hB v).trans (sub_self (0 : ℝ)).symm)

theorem twist_one : twist B hB 1 = 1 :=
  CliffordAlgebra.changeForm_one _

theorem twist_ι_mul (v : V') (x : ExteriorAlgebra ℝ V') :
    twist B hB (ExteriorAlgebra.ι ℝ v * x) =
      ExteriorAlgebra.ι ℝ v * twist B hB x - contract (B v) (twist B hB x) :=
  CliffordAlgebra.changeForm_ι_mul ..

theorem twist_contract (f : Dual ℝ V') (x : ExteriorAlgebra ℝ V') :
    twist B hB (contract f x) = contract f (twist B hB x) :=
  CliffordAlgebra.changeForm_contractLeft ..

theorem twist_neg_twist (x : ExteriorAlgebra ℝ V') :
    twist (-B) (fun v => by simp [hB v]) (twist B hB x) = x := by
  induction x using induction with
  | one => rw [twist_one, twist_one]
  | smul r x hx => rw [map_smul, map_smul, hx]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | ι_mul v x hx =>
    rw [twist_ι_mul, map_sub, twist_ι_mul, twist_contract, hx, LinearMap.neg_apply, map_neg,
      LinearMap.neg_apply, sub_neg_eq_add, add_sub_cancel_right]

end ChangeForm

section Reduction

variable (π : V' →ₗ[ℝ] V) (σ : V →ₗ[ℝ] V') (B : LinearMap.BilinForm ℝ V') (hB : ∀ v, B v v = 0)

/-- The twisted image. -/
def reduce : ExteriorAlgebra ℝ V' →ₗ[ℝ] ExteriorAlgebra ℝ V :=
  (ExteriorAlgebra.map π).toLinearMap.comp (twist B hB)

variable {π σ B} {L : Submodule ℝ (V' × Dual ℝ V')} {Z : Submodule ℝ (Dual ℝ V)}

theorem reduce_mem (h : ∀ p ∈ L, π p.1 = 0 ∧ ∃ z ∈ Z, p.2 + B p.1 = z ∘ₗ π)
    {x : ExteriorAlgebra ℝ V'} (hx : x ∈ relations L) :
    reduce π B hB x ∈ relations (functionals Z) := by
  refine (relations_le (N := (relations (functionals Z)).comap (reduce π B hB)) fun p hp x => ?_) hx
  obtain ⟨h₀, z, hz, e⟩ := h p hp
  have : reduce π B hB (op p x) = op (0, z) (reduce π B hB x) := by
    change ExteriorAlgebra.map π (twist B hB (op p x)) =
      op (0, z) (ExteriorAlgebra.map π (twist B hB x))
    rw [op_apply, map_sub, twist_ι_mul, twist_contract, sub_sub, ← LinearMap.add_apply, ← map_add,
      add_comm, e, map_sub, map_contract, map_mul, ExteriorAlgebra.map_apply_ι, h₀, op_apply]
  exact (congrArg (· ∈ relations (functionals Z)) this).mpr (op_mem (mem_functionals hz) _)

theorem twist_map (h : ∀ v w, B (σ v) (σ w) = 0) (x : ExteriorAlgebra ℝ V) :
    twist B hB (ExteriorAlgebra.map σ x) = ExteriorAlgebra.map σ x := by
  induction x using induction with
  | one => rw [map_one, twist_one]
  | smul r x hx => rw [map_smul, map_smul, hx]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | ι_mul v x hx =>
    have e : B (σ v) ∘ₗ σ = 0 := LinearMap.ext (h v)
    rw [map_mul, ExteriorAlgebra.map_apply_ι, twist_ι_mul, hx, ← map_contract, e, map_zero,
      LinearMap.zero_apply, map_zero, sub_zero]

theorem reduce_map (hσ : π ∘ₗ σ = .id) (h : ∀ v w, B (σ v) (σ w) = 0) (x : ExteriorAlgebra ℝ V) :
    reduce π B hB (ExteriorAlgebra.map σ x) = x := by
  change ExteriorAlgebra.map π (twist B hB _) = x
  rw [twist_map hB h, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hσ,
    ExteriorAlgebra.map_id, AlgHom.id_apply]

theorem map_mem (hσ : π ∘ₗ σ = .id) (h : ∀ z ∈ Z, (0, z ∘ₗ π) ∈ L) {x : ExteriorAlgebra ℝ V}
    (hx : x ∈ relations (functionals Z)) : ExteriorAlgebra.map σ x ∈ relations L := by
  refine (relations_le (N := (relations L).comap (ExteriorAlgebra.map σ).toLinearMap) ?_) hx
  rintro _ ⟨z, hz, rfl⟩ x
  have : ExteriorAlgebra.map σ (op (0, z) x) = op (0, z ∘ₗ π) (ExteriorAlgebra.map σ x) := by
    rw [op_apply, op_apply, ← map_contract, LinearMap.comp_assoc, hσ, LinearMap.comp_id]
    simp
  exact (congrArg (· ∈ relations L) this).mpr (op_mem (h z hz) _)

/-- A linear projection changes an element of the exterior algebra by multiples of vectors of its
kernel. -/
theorem sub_map_map_mem (hσ : π ∘ₗ σ = .id) {N : Submodule ℝ (ExteriorAlgebra ℝ V')}
    (hN : ∀ v, π v = 0 → ∀ x, ExteriorAlgebra.ι ℝ v * x ∈ N) (x : ExteriorAlgebra ℝ V') :
    x - ExteriorAlgebra.map σ (ExteriorAlgebra.map π x) ∈ N := by
  let J : Submodule ℝ (ExteriorAlgebra ℝ V') :=
    ⨆ v : LinearMap.ker π, LinearMap.range (LinearMap.mulLeft ℝ (ExteriorAlgebra.ι ℝ v.1))
  have hJ (v) (hv : π v = 0) (x) : ExteriorAlgebra.ι ℝ v * x ∈ J :=
    Submodule.mem_iSup_of_mem ⟨v, hv⟩ ⟨x, rfl⟩
  have hJN : J ≤ N := iSup_le fun v => by
    rintro _ ⟨x, rfl⟩
    exact hN v.1 v.2 x
  have hJ' (v : V') : J ≤ J.comap (LinearMap.mulLeft ℝ (ExteriorAlgebra.ι ℝ v)) :=
    iSup_le fun w => by
      rintro _ ⟨x, rfl⟩
      have e := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℝ) v w.1)
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← mul_assoc, e,
        neg_mul, mul_assoc]
      exact neg_mem (hJ _ w.2 _)
  refine hJN ?_
  induction x using induction with
  | one => simp
  | smul r x hx => simpa [← smul_sub] using Submodule.smul_mem _ r hx
  | add x y hx hy =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hx hy
  | ι_mul v x hx =>
    have hv : π (v - σ (π v)) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply, hσ, LinearMap.id_apply, sub_self]
    have := add_mem (hJ _ hv x) (hJ' (σ (π v)) hx)
    rwa [map_sub, sub_mul, LinearMap.mulLeft_apply, mul_sub, sub_add_sub_cancel,
      ← ExteriorAlgebra.map_apply_ι σ, ← ExteriorAlgebra.map_apply_ι π, ← map_mul,
      ← map_mul] at this

theorem sub_map_reduce_mem (hσ : π ∘ₗ σ = .id) (hσB : ∀ v w, B (σ v) (σ w) = 0)
    (h : ∀ p ∈ L, ∃ z ∈ Z, p.2 + B p.1 = z ∘ₗ π) (hπ : ∀ v, π v = 0 → ∃ f, (v, f) ∈ L)
    (hZ : ∀ z ∈ Z, (0, z ∘ₗ π) ∈ L) (x : ExteriorAlgebra ℝ V') :
    x - ExteriorAlgebra.map σ (reduce π B hB x) ∈ relations L := by
  have hB' : ∀ v, (-B) v v = 0 := fun v => by simp [hB v]
  have key := sub_map_map_mem hσ (N := (relations L).comap (twist (-B) hB')) (fun v hv y => by
    obtain ⟨f, hf⟩ := hπ v hv
    obtain ⟨z, hz, e⟩ := h _ hf
    have := sub_mem (op_mem hf (twist (-B) hB' y)) (op_mem (hZ z hz) (twist (-B) hB' y))
    rw [← LinearMap.sub_apply, ← map_sub, Prod.mk_sub_mk, ← e, sub_zero,
      sub_add_cancel_left] at this
    rwa [Submodule.mem_comap, twist_ι_mul, LinearMap.neg_apply]) (twist B hB x)
  rwa [Submodule.mem_comap, map_sub, twist_neg_twist, twist_map hB' fun v w => by simp [hσB]] at key

end Reduction

end Fock

end
