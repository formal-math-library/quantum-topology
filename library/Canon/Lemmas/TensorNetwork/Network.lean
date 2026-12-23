/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorNetwork.DualBases

/-!
# Closed networks of tetrahedra

An abstract network of the kind that a state sum on an oriented closed triangulated 3-manifold
gives: a finite set `T` of triangles, each carrying a module `X t` of vectors and a module `Y t`
of covectors, and a finite set of tetrahedra, each with four faces `f0, f1, f2, f3`, a sign, and
a weight that is linear in two vectors and two covectors.  A positive tetrahedron takes its
vectors from the faces `f1, f3` and its covectors from `f0, f2`; a negative one the other way
round.  The network is *closed* if every triangle is used exactly once as a vector and exactly
once as a covector.  Then the product of all weights is multilinear, and its contraction over a
dual pair of families at every triangle does not depend on the families
(`TensorNetwork.sum_prod_weight_eq`).
-/

open scoped BigOperators

namespace TensorNetwork

variable {k : Type*} [CommRing k]
variable {T Θ : Type*} {X Y : T → Type*}
  [∀ t, AddCommGroup (X t)] [∀ t, Module k (X t)] [∀ t, AddCommGroup (Y t)] [∀ t, Module k (Y t)]

section Weight

variable (pos : Θ → Prop) [DecidablePred pos] (f0 f1 f2 f3 : Θ → T)
  (wp : ∀ σ, X (f1 σ) →ₗ[k] X (f3 σ) →ₗ[k] Y (f0 σ) →ₗ[k] Y (f2 σ) →ₗ[k] k)
  (wn : ∀ σ, X (f0 σ) →ₗ[k] X (f2 σ) →ₗ[k] Y (f1 σ) →ₗ[k] Y (f3 σ) →ₗ[k] k)

/-- The weight of the tetrahedron `σ` at an assignment `x` of a vector and `y` of a covector to
every triangle. -/
def weight (σ : Θ) (x : ∀ t, X t) (y : ∀ t, Y t) : k :=
  if pos σ then wp σ (x (f1 σ)) (x (f3 σ)) (y (f0 σ)) (y (f2 σ))
  else wn σ (x (f0 σ)) (x (f2 σ)) (y (f1 σ)) (y (f3 σ))

/-- The triangle `t` is one of the two faces from which the tetrahedron `σ` takes a vector. -/
def IsVectorSlot (σ : Θ) (t : T) : Prop :=
  if pos σ then t = f1 σ ∨ t = f3 σ else t = f0 σ ∨ t = f2 σ

/-- The triangle `t` is one of the two faces from which the tetrahedron `σ` takes a covector. -/
def IsCovectorSlot (σ : Θ) (t : T) : Prop :=
  if pos σ then t = f0 σ ∨ t = f2 σ else t = f1 σ ∨ t = f3 σ

variable [DecidableEq T]

variable {pos f0 f1 f2 f3}

theorem weight_update_vector_of_not (σ : Θ) (t : T) (h : ¬ IsVectorSlot pos f0 f1 f2 f3 σ t)
    (x : ∀ t, X t) (y : ∀ t, Y t) (v : X t) :
    weight pos f0 f1 f2 f3 wp wn σ (Function.update x t v) y =
      weight pos f0 f1 f2 f3 wp wn σ x y := by
  unfold IsVectorSlot at h
  unfold weight
  by_cases hσ : pos σ
  · rw [if_pos hσ] at h
    rw [if_pos hσ, if_pos hσ]
    rw [not_or] at h
    rw [Function.update_of_ne (Ne.symm h.1), Function.update_of_ne (Ne.symm h.2)]
  · rw [if_neg hσ] at h
    rw [if_neg hσ, if_neg hσ]
    rw [not_or] at h
    rw [Function.update_of_ne (Ne.symm h.1), Function.update_of_ne (Ne.symm h.2)]

theorem weight_update_covector_of_not (σ : Θ) (t : T)
    (h : ¬ IsCovectorSlot pos f0 f1 f2 f3 σ t)
    (x : ∀ t, X t) (y : ∀ t, Y t) (w : Y t) :
    weight pos f0 f1 f2 f3 wp wn σ x (Function.update y t w) =
      weight pos f0 f1 f2 f3 wp wn σ x y := by
  unfold IsCovectorSlot at h
  unfold weight
  by_cases hσ : pos σ
  · rw [if_pos hσ] at h
    rw [if_pos hσ, if_pos hσ]
    rw [not_or] at h
    rw [Function.update_of_ne (Ne.symm h.1), Function.update_of_ne (Ne.symm h.2)]
  · rw [if_neg hσ] at h
    rw [if_neg hσ, if_neg hσ]
    rw [not_or] at h
    rw [Function.update_of_ne (Ne.symm h.1), Function.update_of_ne (Ne.symm h.2)]

theorem isLinearMap_weight_update_vector (hd : ∀ σ, f0 σ ≠ f2 σ ∧ f1 σ ≠ f3 σ) (σ : Θ) (t : T)
    (h : IsVectorSlot pos f0 f1 f2 f3 σ t) (x : ∀ t, X t) (y : ∀ t, Y t) :
    IsLinearMap k fun v : X t => weight pos f0 f1 f2 f3 wp wn σ (Function.update x t v) y := by
  unfold IsVectorSlot at h
  unfold weight
  by_cases hσ : pos σ
  · rw [if_pos hσ] at h
    simp only [if_pos hσ]
    rcases h with rfl | rfl
    · simp only [Function.update_self, Function.update_of_ne (hd σ).2.symm]
      exact ⟨fun a b => by simp, fun c a => by simp⟩
    · simp only [Function.update_self, Function.update_of_ne (hd σ).2]
      exact ⟨fun a b => by simp, fun c a => by simp⟩
  · rw [if_neg hσ] at h
    simp only [if_neg hσ]
    rcases h with rfl | rfl
    · simp only [Function.update_self, Function.update_of_ne (hd σ).1.symm]
      exact ⟨fun a b => by simp, fun c a => by simp⟩
    · simp only [Function.update_self, Function.update_of_ne (hd σ).1]
      exact ⟨fun a b => by simp, fun c a => by simp⟩

theorem isLinearMap_weight_update_covector (hd : ∀ σ, f0 σ ≠ f2 σ ∧ f1 σ ≠ f3 σ) (σ : Θ) (t : T)
    (h : IsCovectorSlot pos f0 f1 f2 f3 σ t) (x : ∀ t, X t) (y : ∀ t, Y t) :
    IsLinearMap k fun w : Y t => weight pos f0 f1 f2 f3 wp wn σ x (Function.update y t w) := by
  unfold IsCovectorSlot at h
  unfold weight
  by_cases hσ : pos σ
  · rw [if_pos hσ] at h
    simp only [if_pos hσ]
    rcases h with rfl | rfl
    · simp only [Function.update_self, Function.update_of_ne (hd σ).1.symm]
      exact ⟨fun a b => by simp, fun c a => by simp⟩
    · simp only [Function.update_self, Function.update_of_ne (hd σ).1]
      exact ⟨fun a b => by simp, fun c a => by simp⟩
  · rw [if_neg hσ] at h
    simp only [if_neg hσ]
    rcases h with rfl | rfl
    · simp only [Function.update_self, Function.update_of_ne (hd σ).2.symm]
      exact ⟨fun a b => by simp, fun c a => by simp⟩
    · simp only [Function.update_self, Function.update_of_ne (hd σ).2]
      exact ⟨fun a b => by simp, fun c a => by simp⟩

end Weight

/-- A product of scalar functions of `v`, one of which is linear while the others do not depend
on `v`, is linear in `v`. -/
theorem isLinearMap_prod_of_unique {M : Type*} [AddCommGroup M] [Module k M] [Fintype Θ]
    [DecidableEq Θ] (g : Θ → M → k) (σ₀ : Θ) (h₀ : IsLinearMap k (g σ₀))
    (h : ∀ σ, σ ≠ σ₀ → ∀ v v', g σ v = g σ v') : IsLinearMap k fun v => ∏ σ, g σ v := by
  have key : ∀ v, ∏ σ, g σ v = g σ₀ v * ∏ σ ∈ Finset.univ.erase σ₀, g σ 0 := by
    intro v
    rw [← Finset.mul_prod_erase Finset.univ (fun σ => g σ v) (Finset.mem_univ σ₀)]
    congr 1
    exact Finset.prod_congr rfl fun σ hσ => h σ (Finset.ne_of_mem_erase hσ) v 0
  refine ⟨fun a b => ?_, fun c a => ?_⟩
  · simp only [key, h₀.map_add, add_mul]
  · simp only [key, h₀.map_smul, smul_eq_mul, mul_assoc]

section Closed

variable [Fintype T] [DecidableEq T] [Fintype Θ] [DecidableEq Θ]
  (pos : Θ → Prop) [DecidablePred pos] (f0 f1 f2 f3 : Θ → T)
  (wp : ∀ σ, X (f1 σ) →ₗ[k] X (f3 σ) →ₗ[k] Y (f0 σ) →ₗ[k] Y (f2 σ) →ₗ[k] k)
  (wn : ∀ σ, X (f0 σ) →ₗ[k] X (f2 σ) →ₗ[k] Y (f1 σ) →ₗ[k] Y (f3 σ) →ₗ[k] k)

omit [Fintype T] in
/-- In a closed network the product of the weights of all tetrahedra is linear in the vector
at each triangle. -/
theorem isLinearMap_prod_weight_update_vector (hd : ∀ σ, f0 σ ≠ f2 σ ∧ f1 σ ≠ f3 σ)
    (hv : ∀ t, ∃! σ, IsVectorSlot pos f0 f1 f2 f3 σ t) (x : ∀ t, X t) (y : ∀ t, Y t) (t : T) :
    IsLinearMap k fun v : X t =>
      ∏ σ, weight pos f0 f1 f2 f3 wp wn σ (Function.update x t v) y := by
  obtain ⟨σ₀, hσ₀, huniq⟩ := hv t
  refine isLinearMap_prod_of_unique _ σ₀
    (isLinearMap_weight_update_vector wp wn hd σ₀ t hσ₀ x y) fun σ hσ v v' => ?_
  rw [weight_update_vector_of_not wp wn σ t (fun h => hσ (huniq σ h)),
    weight_update_vector_of_not wp wn σ t (fun h => hσ (huniq σ h))]

omit [Fintype T] in
/-- In a closed network the product of the weights of all tetrahedra is linear in the covector
at each triangle. -/
theorem isLinearMap_prod_weight_update_covector (hd : ∀ σ, f0 σ ≠ f2 σ ∧ f1 σ ≠ f3 σ)
    (hc : ∀ t, ∃! σ, IsCovectorSlot pos f0 f1 f2 f3 σ t) (x : ∀ t, X t) (y : ∀ t, Y t) (t : T) :
    IsLinearMap k fun w : Y t =>
      ∏ σ, weight pos f0 f1 f2 f3 wp wn σ x (Function.update y t w) := by
  obtain ⟨σ₀, hσ₀, huniq⟩ := hc t
  refine isLinearMap_prod_of_unique _ σ₀
    (isLinearMap_weight_update_covector wp wn hd σ₀ t hσ₀ x y) fun σ hσ w w' => ?_
  rw [weight_update_covector_of_not wp wn σ t (fun h => hσ (huniq σ h)),
    weight_update_covector_of_not wp wn σ t (fun h => hσ (huniq σ h))]

/-- The product of the weights of a closed network, as a map that is multilinear in the vectors
and in the covectors at all triangles. -/
def prodWeight (hd : ∀ σ, f0 σ ≠ f2 σ ∧ f1 σ ≠ f3 σ)
    (hv : ∀ t, ∃! σ, IsVectorSlot pos f0 f1 f2 f3 σ t)
    (hc : ∀ t, ∃! σ, IsCovectorSlot pos f0 f1 f2 f3 σ t) :
    MultilinearMap k X (MultilinearMap k Y k) where
  toFun x :=
    { toFun := fun y => ∏ σ, weight pos f0 f1 f2 f3 wp wn σ x y
      map_update_add' := by
        intro inst y t a b
        cases Subsingleton.elim inst ‹DecidableEq T›
        exact (isLinearMap_prod_weight_update_covector pos f0 f1 f2 f3 wp wn hd hc x y t).map_add
          a b
      map_update_smul' := by
        intro inst y t c a
        cases Subsingleton.elim inst ‹DecidableEq T›
        exact (isLinearMap_prod_weight_update_covector pos f0 f1 f2 f3 wp wn hd hc x y t).map_smul
          c a }
  map_update_add' := by
    intro inst x t a b
    cases Subsingleton.elim inst ‹DecidableEq T›
    ext y
    exact (isLinearMap_prod_weight_update_vector pos f0 f1 f2 f3 wp wn hd hv x y t).map_add a b
  map_update_smul' := by
    intro inst x t c a
    cases Subsingleton.elim inst ‹DecidableEq T›
    ext y
    exact (isLinearMap_prod_weight_update_vector pos f0 f1 f2 f3 wp wn hd hv x y t).map_smul c a

/-- **Basis independence of the partition function of a closed network.**  The sum over all
states (a choice of an index at every triangle) of the product of the weights of all
tetrahedra, evaluated on a dual pair of families at every triangle, is the same for all dual
pairs. -/
theorem sum_prod_weight_eq (hd : ∀ σ, f0 σ ≠ f2 σ ∧ f1 σ ≠ f3 σ)
    (hv : ∀ t, ∃! σ, IsVectorSlot pos f0 f1 f2 f3 σ t)
    (hc : ∀ t, ∃! σ, IsCovectorSlot pos f0 f1 f2 f3 σ t)
    (p : ∀ t, X t →ₗ[k] Y t →ₗ[k] k)
    {ι ι' : T → Type*} [∀ t, Fintype (ι t)] [∀ t, Fintype (ι' t)]
    (b : ∀ t, ι t → X t) (b' : ∀ t, ι t → Y t) (c : ∀ t, ι' t → X t) (c' : ∀ t, ι' t → Y t)
    (hb : ∀ t, IsDualPair (p t) (b t) (b' t)) (hc' : ∀ t, IsDualPair (p t) (c t) (c' t)) :
    ∑ s : ∀ t, ι t, ∏ σ, weight pos f0 f1 f2 f3 wp wn σ (fun t => b t (s t))
        (fun t => b' t (s t)) =
      ∑ m : ∀ t, ι' t, ∏ σ, weight pos f0 f1 f2 f3 wp wn σ (fun t => c t (m t))
        (fun t => c' t (m t)) :=
  sum_dualPair_eq p (prodWeight pos f0 f1 f2 f3 wp wn hd hv hc) b b' c c' hb hc'

end Closed

end TensorNetwork
