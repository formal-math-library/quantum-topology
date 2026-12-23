import Canon.Lemmas.StatementNotions.CompleteHopf.Completion
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Functions on finite sets with the discrete filtration

The functions on the product of two finite sets are the tensor product of the functions on the
sets, and for the discrete filtrations they are its completion.  An operation on a finite set
gives a comultiplication; its laws are those of the operation.

## Main results

* `StatementNotions.bijective_mul'_map`
* `StatementNotions.functions_coassoc`, `StatementNotions.functions_coassoc_discrete`
-/

open scoped TensorProduct

namespace StatementNotions

variable {k : Type*} [CommRing k]

section Discrete

variable {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- The tensor product of discrete filtrations is discrete. -/
theorem iSup_map₂_discrete (m : ℕ) :
    ⨆ q ∈ Finset.antidiagonal m, Submodule.map₂ (TensorProduct.mk k M N)
      (if q.1 = 0 then ⊤ else ⊥) (if q.2 = 0 then ⊤ else ⊥) = if m = 0 then ⊤ else ⊥ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [TensorProduct.map₂_mk_top_top_eq_top]
  · rw [if_neg hm.ne']
    refine le_bot_iff.1 (iSup₂_le fun q hq => ?_)
    have h := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    rcases Nat.eq_zero_or_pos q.1 with h1 | h1
    · rw [if_neg (by omega : q.2 ≠ 0), Submodule.map₂_bot_right]
    · rw [if_neg h1.ne', Submodule.map₂_bot_left]

/-- An element of a discrete filtration goes to one whenever zero does. -/
theorem mem_discrete_of_imp {m : ℕ} {x : M} {y : N} (h : x = 0 → y = 0)
    (hx : x ∈ if m = 0 then ⊤ else (⊥ : Submodule k M)) :
    y ∈ if m = 0 then ⊤ else (⊥ : Submodule k N) := by
  split_ifs at hx ⊢
  · trivial
  · exact h hx

/-- The multiplication respects the discrete filtration. -/
theorem mul_mem_discrete {A : Type*} [Ring A] [Algebra k A] {i j : ℕ} {x y : A}
    (hx : x ∈ if i = 0 then ⊤ else (⊥ : Submodule k A))
    (hy : y ∈ if j = 0 then ⊤ else (⊥ : Submodule k A)) :
    x * y ∈ if i + j = 0 then ⊤ else (⊥ : Submodule k A) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [zero_add]
    exact mem_discrete_of_imp (fun h => by rw [h, mul_zero]) hy
  · rw [if_neg hi.ne', Submodule.mem_bot] at hx
    rw [hx, zero_mul]
    exact zero_mem _

end Discrete

section Functions

variable {X Y Z : Type*}

/-- The value of a tensor of functions at a pair of points. -/
noncomputable def evalPair (y : Y) (z : Z) : (Y → k) ⊗[k] (Z → k) →ₗ[k] k :=
  LinearMap.mul' k k ∘ₗ TensorProduct.map (LinearMap.proj y) (LinearMap.proj z)

/-- A tensor of functions on finite sets is determined by its values. -/
theorem ext_evalPair [Finite Y] [Finite Z] {s t : (Y → k) ⊗[k] (Z → k)}
    (h : ∀ y z, evalPair y z s = evalPair y z t) : s = t := by
  classical
  refine ((Pi.basisFun k Y).tensorProduct (Pi.basisFun k Z)).ext_elem fun q => ?_
  have key : ∀ u, ((Pi.basisFun k Y).tensorProduct (Pi.basisFun k Z)).repr u q =
      evalPair q.1 q.2 u := fun u => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => rw [map_add, Finsupp.add_apply, hu, hv, map_add]
    | tmul f g =>
      obtain ⟨y, z⟩ := q
      rw [Module.Basis.tensorProduct_repr_tmul_apply]
      simp [evalPair, mul_comm]
  rw [key, key, h]

variable {l r Δ : (X → k) →ₐ[k] (X × X → k)} {μ : X → X → X}

/-- The function of two variables given by a tensor of functions. -/
theorem mul'_map_apply (hl : ∀ f p, l f p = f p.1) (hr : ∀ f p, r f p = f p.2)
    (t : (X → k) ⊗[k] (X → k)) (p : X × X) :
    (LinearMap.mul' k (X × X → k) ∘ₗ TensorProduct.map l.toLinearMap r.toLinearMap) t p =
      evalPair p.1 p.2 t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, Pi.add_apply, hs, ht, map_add]
  | tmul f g => exact congrArg₂ (· * ·) (hl f p) (hr g p)

/-- The functions of two variables are the tensors of functions. -/
theorem bijective_mul'_map [Finite X] (hl : ∀ f p, l f p = f p.1) (hr : ∀ f p, r f p = f p.2) :
    Function.Bijective
      (LinearMap.mul' k (X × X → k) ∘ₗ TensorProduct.map l.toLinearMap r.toLinearMap) := by
  classical
  have := Fintype.ofFinite X
  refine ⟨fun s t h => ext_evalPair fun y z => ?_, fun F => ?_⟩
  · rw [← mul'_map_apply hl hr s (y, z), h, mul'_map_apply hl hr]
  · refine ⟨∑ q : X × X, F q • (Pi.single q.1 1 ⊗ₜ Pi.single q.2 1), funext fun p => ?_⟩
    rw [mul'_map_apply hl hr, map_sum, Finset.sum_eq_single p]
    · simp [evalPair]
    · intro q _ hq
      rw [map_smul]
      rcases not_and_or.1 (mt Prod.ext_iff.2 hq.symm) with h | h <;>
        simp [evalPair, Pi.single_apply, h]
    · simp

/-- The values after a substitution in the first factor. -/
theorem evalPair_rTensor {φ : (X → k) →ₗ[k] (Y → k)} {y : Y} {x : X} (h : ∀ f, φ f y = f x) (z : Z)
    (t : (X → k) ⊗[k] (Z → k)) : evalPair y z (φ.rTensor (Z → k) t) = evalPair x z t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul f g => exact congrArg (· * g z) (h f)

/-- The values after a substitution in the second factor. -/
theorem evalPair_lTensor {φ : (X → k) →ₗ[k] (Z → k)} {z : Z} {x : X} (h : ∀ f, φ f z = f x) (y : Y)
    (t : (Y → k) ⊗[k] (X → k)) : evalPair y z (φ.lTensor (Y → k) t) = evalPair y x t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul f g => exact congrArg (f y * ·) (h g)

/-- The two ways to read a tensor of three functions. -/
theorem evalPair_assoc (hl : ∀ f p, l f p = f p.1) (hr : ∀ f p, r f p = f p.2) (x y z : X)
    (s : (X → k) ⊗[k] ((X → k) ⊗[k] (X → k))) :
    evalPair (x, y) z ((LinearMap.mul' k (X × X → k) ∘ₗ TensorProduct.map l.toLinearMap
      r.toLinearMap).rTensor (X → k) ((TensorProduct.assoc k _ _ _).symm s)) =
    evalPair x (y, z) ((LinearMap.mul' k (X × X → k) ∘ₗ TensorProduct.map l.toLinearMap
      r.toLinearMap).lTensor (X → k) s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul f t =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
    | tmul g h =>
      simp [evalPair, hl, hr, mul_assoc]

/-- **The comultiplication of an associative operation is coassociative.** -/
theorem functions_coassoc [Finite X] (hl : ∀ f p, l f p = f p.1) (hr : ∀ f p, r f p = f p.2)
    (hΔ : ∀ f p, Δ f p = f (μ p.1 p.2)) (hμ : ∀ x y z, μ (μ x y) z = μ x (μ y z)) {f : X → k}
    {t : (X → k) ⊗[k] (X → k)} {s : (X → k) ⊗[k] ((X → k) ⊗[k] (X → k))}
    (ht : Δ f = (LinearMap.mul' k (X × X → k) ∘ₗ TensorProduct.map l.toLinearMap r.toLinearMap) t)
    (hs : Δ.toLinearMap.lTensor (X → k) t = (LinearMap.mul' k (X × X → k) ∘ₗ
      TensorProduct.map l.toLinearMap r.toLinearMap).lTensor (X → k) s) :
    Δ.toLinearMap.rTensor (X → k) t = (LinearMap.mul' k (X × X → k) ∘ₗ TensorProduct.map
      l.toLinearMap r.toLinearMap).rTensor (X → k) ((TensorProduct.assoc k _ _ _).symm s) := by
  refine ext_evalPair fun ⟨x, y⟩ z => ?_
  rw [evalPair_assoc hl hr, ← hs, evalPair_rTensor fun g => hΔ g (x, y),
    evalPair_lTensor fun g => hΔ g (y, z)]
  rw [← mul'_map_apply hl hr t (_, z), ← mul'_map_apply hl hr t (x, _), ← ht, hΔ, hΔ]
  exact congrArg f (hμ x y z)

/-- The contraction of the first factor with the value at a point. -/
theorem lid_rTensor_apply {ε : (X → k) →ₗ[k] k} {e : X} (h : ∀ f, ε f = f e)
    (t : (X → k) ⊗[k] (X → k)) (x : X) :
    TensorProduct.lid k (X → k) (ε.rTensor (X → k) t) x = evalPair e x t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, Pi.add_apply, hs, ht]
  | tmul f g => exact congrArg (· * g x) (h f)

/-- The contraction of the second factor with the value at a point. -/
theorem rid_lTensor_apply {ε : (X → k) →ₗ[k] k} {e : X} (h : ∀ f, ε f = f e)
    (t : (X → k) ⊗[k] (X → k)) (x : X) :
    TensorProduct.rid k (X → k) (ε.lTensor (X → k) t) x = evalPair x e t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, Pi.add_apply, hs, ht]
  | tmul f g => exact (congrArg (· * f x) (h g)).trans (mul_comm _ _)

/-- The product of the factors after a substitution in the first. -/
theorem mul'_rTensor_apply {S : (X → k) →ₗ[k] (X → k)} {ι : X → X} (h : ∀ f x, S f x = f (ι x))
    (t : (X → k) ⊗[k] (X → k)) (x : X) :
    LinearMap.mul' k (X → k) (S.rTensor (X → k) t) x = evalPair (ι x) x t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, Pi.add_apply, hs, ht]
  | tmul f g => exact congrArg (· * g x) (h f x)

/-- The product of the factors after a linear map on the first. -/
theorem mul'_rTensor_eq_sum [Fintype X] [DecidableEq X] (S : (X → k) →ₗ[k] (X → k))
    (t : (X → k) ⊗[k] (X → k)) (x : X) :
    LinearMap.mul' k (X → k) (S.rTensor (X → k) t) x =
      ∑ y, S (Pi.single y 1) x * evalPair y x t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, Pi.add_apply, hs, ht, mul_add, Finset.sum_add_distrib]
  | tmul f g =>
    have h : S f x = ∑ y, f y * S (Pi.single y 1) x := by
      conv_lhs => rw [pi_eq_sum_univ' f, map_sum, Finset.sum_apply]
      simp
    change S f x * g x = ∑ y, S (Pi.single y 1) x * (f y * g x)
    rw [h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring

/-- The product of the factors after a substitution in the second. -/
theorem mul'_lTensor_apply {S : (X → k) →ₗ[k] (X → k)} {ι : X → X} (h : ∀ f x, S f x = f (ι x))
    (t : (X → k) ⊗[k] (X → k)) (x : X) :
    LinearMap.mul' k (X → k) (S.lTensor (X → k) t) x = evalPair x (ι x) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, Pi.add_apply, hs, ht]
  | tmul f g => exact congrArg (f x * ·) (h g x)

/-- The law of coassociativity to every order for the discrete filtrations. -/
theorem functions_coassoc_discrete [Finite X] (hl : ∀ f p, l f p = f p.1)
    (hr : ∀ f p, r f p = f p.2) (hΔ : ∀ f p, Δ f p = f (μ p.1 p.2))
    (hμ : ∀ x y z, μ (μ x y) z = μ x (μ y z)) (m : ℕ) (f : X → k) (t : (X → k) ⊗[k] (X → k))
    (s : (X → k) ⊗[k] ((X → k) ⊗[k] (X → k)))
    (ht : Δ f - (LinearMap.mul' k (X × X → k) ∘ₗ TensorProduct.map l.toLinearMap r.toLinearMap) t ∈
      if m = 0 then ⊤ else (⊥ : Submodule k (X × X → k)))
    (hs : Δ.toLinearMap.lTensor (X → k) t - (LinearMap.mul' k (X × X → k) ∘ₗ
      TensorProduct.map l.toLinearMap r.toLinearMap).lTensor (X → k) s ∈
        if m = 0 then ⊤ else (⊥ : Submodule k ((X → k) ⊗[k] (X × X → k)))) :
    Δ.toLinearMap.rTensor (X → k) t - (LinearMap.mul' k (X × X → k) ∘ₗ TensorProduct.map
      l.toLinearMap r.toLinearMap).rTensor (X → k) ((TensorProduct.assoc k _ _ _).symm s) ∈
        if m = 0 then ⊤ else (⊥ : Submodule k ((X × X → k) ⊗[k] (X → k))) := by
  split_ifs at ht hs ⊢
  · trivial
  · exact sub_eq_zero.2 (functions_coassoc hl hr hΔ hμ (sub_eq_zero.1 ht) (sub_eq_zero.1 hs))

/-- The law of a counit or an antipode to every order for the discrete filtrations. -/
theorem functions_law_discrete (hl : ∀ f p, l f p = f p.1) (hr : ∀ f p, r f p = f p.2)
    (hΔ : ∀ f p, Δ f p = f (μ p.1 p.2)) {m : ℕ} {f g h : X → k} {t : (X → k) ⊗[k] (X → k)}
    (ht : Δ f - (LinearMap.mul' k (X × X → k) ∘ₗ TensorProduct.map l.toLinearMap r.toLinearMap) t ∈
      if m = 0 then ⊤ else (⊥ : Submodule k (X × X → k))) {a b : X → X}
    (hg : ∀ x, g x = evalPair (a x) (b x) t) (hh : ∀ x, h x = f (μ (a x) (b x))) :
    g - h ∈ if m = 0 then ⊤ else (⊥ : Submodule k (X → k)) := by
  refine mem_discrete_of_imp (fun h0 => sub_eq_zero.2 (funext fun x => ?_)) ht
  rw [hg, hh, ← mul'_map_apply hl hr t (a x, b x), ← sub_eq_zero.1 h0, hΔ]

end Functions

end StatementNotions
