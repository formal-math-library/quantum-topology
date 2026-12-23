/-
The operator on a tensor product of two objects of `Rep_q(G)` that multiplies the tensors of
homogeneous vectors by a function of their two degrees.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.Grading
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Scaling a tensor product of two objects of `Rep_q(G)` by the two degrees

Let `V`, `W` be objects of `Rep_q(G)` and `c` a function of two weights with values in the ring
of scalars.  Every vector of `V` has only finitely many non-zero homogeneous components
(`LusztigRep.finite_support_proj`), so that

`v ⊗ w ↦ ∑_(x, y) c x y • v_x ⊗ w_y`

is a linear endomorphism of `V ⊗ W`, `LusztigRep.bidegreeScale V W c`: it multiplies `v ⊗ w` by
`c x y` when `v` has degree `x` and `w` has degree `y` (`LusztigRep.bidegreeScale_tmul`).
-/

universe u

open TensorProduct

noncomputable section

namespace QuantumGroup

namespace LusztigRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  (V W : LusztigRep G k q)

/-- A vector of an object of `Rep_q(G)` has only finitely many non-zero homogeneous
components. -/
theorem finite_support_proj (v : V.V) : (Function.support fun x : Λ => V.proj x v).Finite := by
  classical
  have hv : v ∈ ⨆ x, V.weight x := by
    rw [V.iSup_weight]
    exact Submodule.mem_top
  refine Submodule.iSup_induction V.weight
    (motive := fun v => (Function.support fun x : Λ => V.proj x v).Finite) hv ?_ ?_ ?_
  · intro y w hw
    refine (Set.finite_singleton y).subset fun x hx => ?_
    by_contra hxy
    exact hx (V.proj_of_mem_of_ne hw (Ne.symm hxy))
  · refine Set.finite_empty.subset fun x hx => hx ?_
    exact map_zero _
  · intro a b ha hb
    refine (ha.union hb).subset fun x hx => ?_
    by_contra hcon
    rw [Set.mem_union, not_or, Function.mem_support, Function.mem_support, not_not,
      not_not] at hcon
    exact hx (by simp only [map_add, hcon.1, hcon.2, add_zero])

/-- The sum `∑_(x, y) c x y • v_x ⊗ w_y` over all pairs of weights is the sum over the pairs in
`s × t`, for finite sets `s`, `t` of weights that contain the degrees of the non-zero
homogeneous components of `v` and of `w`. -/
theorem finsum_smul_proj_tmul_proj (c : Λ → Λ → k) (v : V.V) (w : W.V) (s t : Finset Λ)
    (hs : (Function.support fun x : Λ => V.proj x v) ⊆ s)
    (ht : (Function.support fun y : Λ => W.proj y w) ⊆ t) :
    ∑ᶠ p : Λ × Λ, c p.1 p.2 • (V.proj p.1 v ⊗ₜ[k] W.proj p.2 w) =
      ∑ p ∈ s ×ˢ t, c p.1 p.2 • (V.proj p.1 v ⊗ₜ[k] W.proj p.2 w) := by
  refine finsum_eq_sum_of_support_subset _ fun p hp => ?_
  rw [Finset.coe_product, Set.mem_prod]
  refine ⟨hs fun h0 => hp ?_, ht fun h0 => hp ?_⟩
  · change c p.1 p.2 • (V.proj p.1 v ⊗ₜ[k] W.proj p.2 w) = 0
    rw [show V.proj p.1 v = 0 from h0, zero_tmul, smul_zero]
  · change c p.1 p.2 • (V.proj p.1 v ⊗ₜ[k] W.proj p.2 w) = 0
    rw [show W.proj p.2 w = 0 from h0, tmul_zero, smul_zero]

/-- The sum `∑_(x, y) c x y • v_x ⊗ w_y` is additive in `v`. -/
theorem finsum_smul_proj_tmul_proj_add_left (c : Λ → Λ → k) (v v' : V.V) (w : W.V) :
    ∑ᶠ p : Λ × Λ, c p.1 p.2 • (V.proj p.1 (v + v') ⊗ₜ[k] W.proj p.2 w) =
      ∑ᶠ p : Λ × Λ, c p.1 p.2 • (V.proj p.1 v ⊗ₜ[k] W.proj p.2 w) +
        ∑ᶠ p : Λ × Λ, c p.1 p.2 • (V.proj p.1 v' ⊗ₜ[k] W.proj p.2 w) := by
  classical
  have hs : ∀ u : V.V, (Function.support fun x : Λ => V.proj x u) ⊆
      ((V.finite_support_proj v).toFinset ∪ (V.finite_support_proj v').toFinset : Finset Λ) →
      ∑ᶠ p : Λ × Λ, c p.1 p.2 • (V.proj p.1 u ⊗ₜ[k] W.proj p.2 w) =
        ∑ p ∈ ((V.finite_support_proj v).toFinset ∪ (V.finite_support_proj v').toFinset) ×ˢ
          (W.finite_support_proj w).toFinset,
          c p.1 p.2 • (V.proj p.1 u ⊗ₜ[k] W.proj p.2 w) := fun u hu =>
    finsum_smul_proj_tmul_proj V W c u w _ _ hu (by rw [Set.Finite.coe_toFinset])
  rw [hs v (by rw [Finset.coe_union, Set.Finite.coe_toFinset]; exact Set.subset_union_left),
    hs v' (by
      rw [Finset.coe_union, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
      exact Set.subset_union_right),
    hs (v + v') (by
      rw [Finset.coe_union, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
      intro x hx
      by_contra hcon
      rw [Set.mem_union, not_or, Function.mem_support, Function.mem_support, not_not,
        not_not] at hcon
      exact hx (by simp only [map_add, hcon.1, hcon.2, add_zero])),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by rw [map_add, add_tmul, smul_add]

/-- The sum `∑_(x, y) c x y • v_x ⊗ w_y` is homogeneous in `v`. -/
theorem finsum_smul_proj_tmul_proj_smul_left (c : Λ → Λ → k) (a : k) (v : V.V) (w : W.V) :
    ∑ᶠ p : Λ × Λ, c p.1 p.2 • (V.proj p.1 (a • v) ⊗ₜ[k] W.proj p.2 w) =
      a • ∑ᶠ p : Λ × Λ, c p.1 p.2 • (V.proj p.1 v ⊗ₜ[k] W.proj p.2 w) := by
  classical
  have hsub : (Function.support fun x : Λ => V.proj x (a • v)) ⊆
      ((V.finite_support_proj v).toFinset : Finset Λ) := by
    rw [Set.Finite.coe_toFinset]
    intro x hx h0
    exact hx (by
      change V.proj x (a • v) = 0
      rw [map_smul, show V.proj x v = 0 from h0, smul_zero])
  rw [finsum_smul_proj_tmul_proj V W c (a • v) w _ (W.finite_support_proj w).toFinset hsub
      (by rw [Set.Finite.coe_toFinset]),
    finsum_smul_proj_tmul_proj V W c v w (V.finite_support_proj v).toFinset
      (W.finite_support_proj w).toFinset (by rw [Set.Finite.coe_toFinset])
      (by rw [Set.Finite.coe_toFinset]), Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [map_smul, ← smul_tmul', smul_comm]

/-- The sum `∑_(x, y) c x y • v_x ⊗ w_y` is additive in `w`. -/
theorem finsum_smul_proj_tmul_proj_add_right (c : Λ → Λ → k) (v : V.V) (w w' : W.V) :
    ∑ᶠ p : Λ × Λ, c p.1 p.2 • (V.proj p.1 v ⊗ₜ[k] W.proj p.2 (w + w')) =
      ∑ᶠ p : Λ × Λ, c p.1 p.2 • (V.proj p.1 v ⊗ₜ[k] W.proj p.2 w) +
        ∑ᶠ p : Λ × Λ, c p.1 p.2 • (V.proj p.1 v ⊗ₜ[k] W.proj p.2 w') := by
  classical
  have hs : ∀ u : W.V, (Function.support fun y : Λ => W.proj y u) ⊆
      ((W.finite_support_proj w).toFinset ∪ (W.finite_support_proj w').toFinset : Finset Λ) →
      ∑ᶠ p : Λ × Λ, c p.1 p.2 • (V.proj p.1 v ⊗ₜ[k] W.proj p.2 u) =
        ∑ p ∈ (V.finite_support_proj v).toFinset ×ˢ
          ((W.finite_support_proj w).toFinset ∪ (W.finite_support_proj w').toFinset),
          c p.1 p.2 • (V.proj p.1 v ⊗ₜ[k] W.proj p.2 u) := fun u hu =>
    finsum_smul_proj_tmul_proj V W c v u _ _ (by rw [Set.Finite.coe_toFinset]) hu
  rw [hs w (by rw [Finset.coe_union, Set.Finite.coe_toFinset]; exact Set.subset_union_left),
    hs w' (by
      rw [Finset.coe_union, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
      exact Set.subset_union_right),
    hs (w + w') (by
      rw [Finset.coe_union, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
      intro x hx
      by_contra hcon
      rw [Set.mem_union, not_or, Function.mem_support, Function.mem_support, not_not,
        not_not] at hcon
      exact hx (by simp only [map_add, hcon.1, hcon.2, add_zero])),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by rw [map_add, tmul_add, smul_add]

/-- The sum `∑_(x, y) c x y • v_x ⊗ w_y` is homogeneous in `w`. -/
theorem finsum_smul_proj_tmul_proj_smul_right (c : Λ → Λ → k) (a : k) (v : V.V) (w : W.V) :
    ∑ᶠ p : Λ × Λ, c p.1 p.2 • (V.proj p.1 v ⊗ₜ[k] W.proj p.2 (a • w)) =
      a • ∑ᶠ p : Λ × Λ, c p.1 p.2 • (V.proj p.1 v ⊗ₜ[k] W.proj p.2 w) := by
  classical
  have hsub : (Function.support fun y : Λ => W.proj y (a • w)) ⊆
      ((W.finite_support_proj w).toFinset : Finset Λ) := by
    rw [Set.Finite.coe_toFinset]
    intro x hx h0
    exact hx (by
      change W.proj x (a • w) = 0
      rw [map_smul, show W.proj x w = 0 from h0, smul_zero])
  rw [finsum_smul_proj_tmul_proj V W c v (a • w) (V.finite_support_proj v).toFinset _
      (by rw [Set.Finite.coe_toFinset]) hsub,
    finsum_smul_proj_tmul_proj V W c v w (V.finite_support_proj v).toFinset
      (W.finite_support_proj w).toFinset (by rw [Set.Finite.coe_toFinset])
      (by rw [Set.Finite.coe_toFinset]), Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [map_smul, tmul_smul, smul_comm]

/-- The bilinear map `(v, w) ↦ ∑_(x, y) c x y • v_x ⊗ w_y` on two objects `V`, `W` of
`Rep_q(G)`, where `v_x` and `w_y` are the homogeneous components of `v` and `w` of degrees `x`
and `y`; the sum has only finitely many non-zero terms. -/
def bidegreeScaleBilin (c : Λ → Λ → k) : V.V →ₗ[k] W.V →ₗ[k] V.V ⊗[k] W.V :=
  LinearMap.mk₂ k (fun v w => ∑ᶠ p : Λ × Λ, c p.1 p.2 • (V.proj p.1 v ⊗ₜ[k] W.proj p.2 w))
    (finsum_smul_proj_tmul_proj_add_left V W c) (finsum_smul_proj_tmul_proj_smul_left V W c)
    (finsum_smul_proj_tmul_proj_add_right V W c) (finsum_smul_proj_tmul_proj_smul_right V W c)

/-- The endomorphism of the tensor product `V ⊗ W` of two objects of `Rep_q(G)` that multiplies
by `c x y` the tensors `v ⊗ w` of a vector `v` of degree `x` with a vector `w` of degree `y`, for
a function `c` of two weights: `v ⊗ w ↦ ∑_(x, y) c x y • v_x ⊗ w_y`, where `v_x` and `w_y` are
the homogeneous components of `v` and `w`. -/
def bidegreeScale (c : Λ → Λ → k) : Module.End k (V.V ⊗[k] W.V) :=
  TensorProduct.lift (bidegreeScaleBilin V W c)

variable {V W}

/-- The operator `bidegreeScale V W c` multiplies `v ⊗ w` by `c x y` when `v` has degree `x` and
`w` has degree `y`. -/
theorem bidegreeScale_tmul (c : Λ → Λ → k) {x y : Λ} {v : V.V} {w : W.V} (hv : v ∈ V.weight x)
    (hw : w ∈ W.weight y) : bidegreeScale V W c (v ⊗ₜ[k] w) = c x y • v ⊗ₜ[k] w := by
  classical
  change ∑ᶠ p : Λ × Λ, c p.1 p.2 • (V.proj p.1 v ⊗ₜ[k] W.proj p.2 w) = _
  rw [finsum_smul_proj_tmul_proj V W c v w {x} {y}
      (fun z hz => by
        rw [Finset.coe_singleton, Set.mem_singleton_iff]
        by_contra hzx
        exact hz (V.proj_of_mem_of_ne hv (Ne.symm hzx)))
      (fun z hz => by
        rw [Finset.coe_singleton, Set.mem_singleton_iff]
        by_contra hzy
        exact hz (W.proj_of_mem_of_ne hw (Ne.symm hzy))),
    Finset.singleton_product_singleton, Finset.sum_singleton, V.proj_of_mem hv, W.proj_of_mem hw]

/-- Two linear maps from the tensor product of two objects of `Rep_q(G)` that agree on the
tensors of homogeneous vectors are equal. -/
theorem tensor_linearMap_ext {M : Type*} [AddCommGroup M] [Module k M]
    {f g : V.V ⊗[k] W.V →ₗ[k] M}
    (h : ∀ x y, ∀ v ∈ V.weight x, ∀ w ∈ W.weight y, f (v ⊗ₜ[k] w) = g (v ⊗ₜ[k] w)) : f = g := by
  refine TensorProduct.ext (V.linearMap_ext fun x v hv => W.linearMap_ext fun y w hw => ?_)
  exact h x y v hv w hw

/-- The composite of two of the operators `bidegreeScale V W c` is the one of the product of the
two functions. -/
theorem bidegreeScale_comp (c c' : Λ → Λ → k) :
    bidegreeScale V W c ∘ₗ bidegreeScale V W c' = bidegreeScale V W fun x y => c x y * c' x y := by
  refine tensor_linearMap_ext fun x y v hv w hw => ?_
  rw [LinearMap.comp_apply, bidegreeScale_tmul c' hv hw, map_smul, bidegreeScale_tmul c hv hw,
    bidegreeScale_tmul _ hv hw, smul_smul, mul_comm]

/-- The operator `bidegreeScale V W c` of the constant function `1` is the identity. -/
theorem bidegreeScale_one : (bidegreeScale V W fun _ _ => (1 : k)) = LinearMap.id := by
  refine tensor_linearMap_ext fun x y v hv w hw => ?_
  rw [bidegreeScale_tmul _ hv hw, one_smul, LinearMap.id_apply]

end LusztigRep

end QuantumGroup

end
