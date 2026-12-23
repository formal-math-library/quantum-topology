/-
Endomorphisms that raise the weights of a basis.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.IntegralRoots
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The order of an endomorphism for a weighted basis

A basis with integral weights filters the vector space by the spans of the members of large weight,
and the endomorphisms by how much they raise this filtration.  An endomorphism that multiplies the
members of the basis by their weights, up to an endomorphism of order one, acts on the graded pieces
of both filtrations by their weights; so on each piece of the filtration its roots are the weights.

## Main definitions

* `SatakeTheory.CoarseFunctor.Lambda.level`: the span of the members of weight at least `u`.
* `SatakeTheory.CoarseFunctor.Lambda.orderGE`: the endomorphisms of order at least `w`.
* `SatakeTheory.CoarseFunctor.Lambda.weightMap`: multiplication of the members by their weights.
* `SatakeTheory.CoarseFunctor.Lambda.commutatorHom`: the commutator with an endomorphism.

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.apply_sub_mem_level`,
  `SatakeTheory.CoarseFunctor.Lambda.lie_sub_mem_orderGE`
* `SatakeTheory.CoarseFunctor.Lambda.exists_applyRoots_mem`
-/

open Module SatakeTheory.CoarseFunctor.Point

namespace SatakeTheory.CoarseFunctor.Lambda

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] (b : Basis ι K V) (p : ι → ℤ)

/-- The vectors whose coordinates are zero at the members of weight less than `u`. -/
def level (u : ℤ) : Submodule K V where
  carrier := {v | ∀ i, b.repr v i ≠ 0 → u ≤ p i}
  add_mem' {v w} hv hw i h := by
    by_contra hi
    exact h (by rw [map_add, Finsupp.add_apply, not_not.1 fun h' => hi (hv i h'),
      not_not.1 fun h' => hi (hw i h'), add_zero])
  zero_mem' i h := (h (by rw [map_zero, Finsupp.zero_apply])).elim
  smul_mem' c v hv i h := hv i fun h' => h (by rw [map_smul, Finsupp.smul_apply, h', smul_zero])

variable {b p} {u w w' : ℤ} {v : V}

theorem level_anti (h : u ≤ w) : level b p w ≤ level b p u := fun _ hv i hi => h.trans (hv i hi)

theorem basis_mem_level (i : ι) (h : u ≤ p i) : b i ∈ level b p u := fun j hj => by
  classical
  rw [b.repr_self, Finsupp.single_apply] at hj
  obtain rfl := not_not.1 fun h' => hj (if_neg h')
  exact h

theorem eq_zero_of_mem_level (hu : ∀ i, p i < u) (hv : v ∈ level b p u) : v = 0 :=
  b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => not_not.1 fun h => (hu i).not_ge (hv i h))

theorem mem_level_of_forall_le (hu : ∀ i, u ≤ p i) : v ∈ level b p u := fun i _ => hu i

variable (b p) in
/-- The endomorphisms that raise the filtration by at least `w`. -/
def orderGE (w : ℤ) : Submodule K (V →ₗ[K] V) where
  carrier := {T | ∀ u, ∀ v ∈ level b p u, T v ∈ level b p (u + w)}
  add_mem' hS hT u v hv := add_mem (hS u v hv) (hT u v hv)
  zero_mem' _ _ _ := zero_mem _
  smul_mem' c _ hT u v hv := Submodule.smul_mem _ c (hT u v hv)

variable {S T : V →ₗ[K] V}

theorem apply_mem_level (hT : T ∈ orderGE b p w) (hv : v ∈ level b p u) :
    T v ∈ level b p (u + w) :=
  hT u v hv

/-- The order is that of the matrix entries. -/
theorem mem_orderGE_iff :
    T ∈ orderGE b p w ↔ ∀ i j, b.repr (T (b j)) i ≠ 0 → w ≤ p i - p j := by
  constructor
  · intro hT i j hij
    have := apply_mem_level hT (basis_mem_level (b := b) j le_rfl) i hij
    omega
  · intro hT u v hv
    rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine sum_mem fun j hj => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ fun i hi => ?_
    have h1 := hT i j hi
    have h2 := hv j (Finsupp.mem_support_iff.1 hj)
    omega

theorem orderGE_anti (h : w ≤ w') : orderGE b p w' ≤ orderGE b p w := fun _ hT u v hv =>
  level_anti (by omega) (hT u v hv)

theorem eq_zero_of_mem_orderGE (hw : ∀ i j, p i - p j < w) (hT : T ∈ orderGE b p w) : T = 0 :=
  b.ext fun j => b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i =>
    not_not.1 fun h => (hw i j).not_ge (mem_orderGE_iff.1 hT i j h))

theorem mem_orderGE_of_forall_le (hw : ∀ i j, w ≤ p i - p j) : T ∈ orderGE b p w :=
  mem_orderGE_iff.2 fun i j _ => hw i j

variable (b p) in
/-- The endomorphism that multiplies the members of the basis by their weights. -/
noncomputable def weightMap : V →ₗ[K] V :=
  b.constr K fun i => (p i : K) • b i

@[simp]
theorem repr_weightMap (v : V) (i : ι) : b.repr (weightMap b p v) i = p i * b.repr v i := by
  suffices h : b.coord i ∘ₗ weightMap b p = (p i : K) • b.coord i from LinearMap.congr_fun h v
  classical
  refine b.ext fun j => ?_
  simp only [weightMap, LinearMap.comp_apply, Basis.constr_basis, map_smul, Basis.coord_apply,
    Basis.repr_self, LinearMap.smul_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs with h
  · rw [h]
  · simp

theorem weightMap_sub_mem_level (hv : v ∈ level b p u) :
    weightMap b p v - u • v ∈ level b p (u + 1) := fun i hi => by
  rw [map_sub, Finsupp.sub_apply, repr_weightMap, map_zsmul, Finsupp.smul_apply, zsmul_eq_mul,
    ← sub_mul] at hi
  have h1 := hv i (right_ne_zero_of_mul hi)
  have h2 : p i ≠ u := fun h => left_ne_zero_of_mul hi (by rw [h, sub_self])
  omega

variable {h : V →ₗ[K] V}

/-- **The action on the graded pieces of the space.** -/
theorem apply_sub_mem_level (hh : h - weightMap b p ∈ orderGE b p 1) (hv : v ∈ level b p u) :
    h v - u • v ∈ level b p (u + 1) := by
  have := add_mem (apply_mem_level hh hv) (weightMap_sub_mem_level hv)
  rwa [LinearMap.sub_apply, sub_add_sub_cancel] at this

/-- **The action on the graded pieces of the endomorphisms.** -/
theorem lie_sub_mem_orderGE (hh : h - weightMap b p ∈ orderGE b p 1) (hT : T ∈ orderGE b p w) :
    ⁅h, T⁆ - w • T ∈ orderGE b p (w + 1) := fun u v hv => by
  have h1 := apply_sub_mem_level hh (hT u v hv)
  have h2 := hT _ _ (apply_sub_mem_level hh hv)
  have h3 := sub_mem h1 (show T (h v - u • v) ∈ level b p (u + w + 1) by
    rwa [show u + w + 1 = u + 1 + w by ring])
  rw [← add_assoc]
  convert h3 using 1
  rw [Ring.lie_def, LinearMap.sub_apply, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, map_sub, map_zsmul, LinearMap.smul_apply, add_smul]
  abel

/-- The commutator with an endomorphism. -/
def commutatorHom (h : V →ₗ[K] V) : (V →ₗ[K] V) →+ (V →ₗ[K] V) :=
  AddMonoidHom.mk' (fun T => ⁅h, T⁆) fun S T => by
    rw [Ring.lie_def, Ring.lie_def, Ring.lie_def, mul_add, add_mul, add_sub_add_comm]

/-- **The roots of an operator that acts on the graded pieces of a filtration by their indices.** -/
theorem exists_applyRoots_mem {M : Type*} [AddCommGroup M] {F : ℤ → AddSubgroup M} {T : M →+ M}
    (hT : ∀ w, ∀ v ∈ F w, T v - w • v ∈ F (w + 1)) {a c : ℤ} (hac : a ≤ c) :
    ∃ l : List ℤ, (∀ x ∈ l, a ≤ x ∧ x < c) ∧ ∀ v ∈ F a, applyRoots T l v ∈ F c := by
  obtain ⟨n, rfl⟩ := Int.le.dest hac
  clear hac
  induction n generalizing a with
  | zero => exact ⟨[], by simp, fun v hv => by simpa [applyRoots] using hv⟩
  | succ n ih =>
    obtain ⟨l, hl, h⟩ := ih (a := a + 1)
    refine ⟨a :: l, fun x hx => ?_, fun v hv => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · push_cast
        omega
      · have := hl x hx
        push_cast
        omega
    · have := h _ (hT a v hv)
      rwa [show a + 1 + (n : ℤ) = a + ((n + 1 : ℕ) : ℤ) by push_cast; ring] at this

end SatakeTheory.CoarseFunctor.Lambda
