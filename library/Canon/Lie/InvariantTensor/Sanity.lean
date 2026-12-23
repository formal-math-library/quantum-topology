/-
Tests for symmetric invariant two-tensors of a Lie algebra.
-/
import Canon.Lie.InvariantTensor
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Tests for `LieAlgebra.IsSymmInvariantTensor`

* closure properties: zero, sums, negatives, scalar multiples; transport along an equivalence of
  Lie algebras; direct sums of Lie algebras;
* the predicate is membership in the invariants of the Lie module of symmetric tensors, with
  Mathlib's notion of invariants; when `2` is invertible the symmetric invariant tensors are the
  symmetrisations of invariant tensors;
* abelian Lie algebras: every symmetric tensor qualifies;
* the Casimir tensor `∑ i, e i ⊗ e' i` of a symmetric invariant bilinear form with dual families
  `e`, `e'` qualifies, in particular the one of a nondegenerate Killing form;
* the tensor `e ⊗ f + f ⊗ e + c • (h ⊗ h)` of an `sl₂`-triple spanning the Lie algebra qualifies
  when `2 c = 1`; for `sl₂` over a commutative ring it qualifies exactly when `2 c = 1`;
* the tensor `∑ i j, E i j ⊗ E j i` of `gl_n` qualifies;
* a symmetric tensor that is not invariant and an invariant tensor that is not symmetric;
* the product map `g ⊗ g → U(g)` sends an invariant tensor to a central element.
-/

namespace LieAlgebra

open scoped TensorProduct

section General

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

theorem isSymmInvariantTensor_zero : IsSymmInvariantTensor k (0 : g ⊗[k] g) :=
  ⟨map_zero _, fun x => lie_zero x⟩

theorem IsSymmInvariantTensor.add {s t : g ⊗[k] g} (hs : IsSymmInvariantTensor k s)
    (ht : IsSymmInvariantTensor k t) : IsSymmInvariantTensor k (s + t) :=
  ⟨by rw [map_add, hs.1, ht.1], fun x => by rw [lie_add, hs.2 x, ht.2 x, add_zero]⟩

theorem IsSymmInvariantTensor.neg {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t) :
    IsSymmInvariantTensor k (-t) :=
  ⟨by rw [map_neg, ht.1], fun x => by rw [lie_neg, ht.2 x, neg_zero]⟩

theorem IsSymmInvariantTensor.smul (c : k) {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t) :
    IsSymmInvariantTensor k (c • t) :=
  ⟨by rw [map_smul, ht.1], fun x => by rw [lie_smul, ht.2 x, smul_zero]⟩

/-- The invariance clause is membership in Mathlib's submodule of invariants of the Lie module
`g ⊗ g`. -/
theorem isSymmInvariantTensor_iff_mem_maxTrivSubmodule (t : g ⊗[k] g) :
    IsSymmInvariantTensor k t ↔
      TensorProduct.comm k g g t = t ∧ t ∈ LieModule.maxTrivSubmodule k g (g ⊗[k] g) := by
  rw [LieModule.mem_maxTrivSubmodule]
  exact Iff.rfl

/-- The exchange of the two factors commutes with the action of the Lie algebra. -/
theorem comm_lie_tensor (x : g) (t : g ⊗[k] g) :
    TensorProduct.comm k g g ⁅x, t⁆ = ⁅x, TensorProduct.comm k g g t⁆ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.LieModule.lie_tmul_right, map_add, TensorProduct.comm_tmul]
    rw [add_comm]
  | add s t hs ht => simp only [lie_add, map_add, hs, ht]

/-- Symmetrising an invariant tensor gives a symmetric invariant tensor. -/
theorem isSymmInvariantTensor_add_comm {s : g ⊗[k] g} (hs : ∀ x : g, ⁅x, s⁆ = 0) :
    IsSymmInvariantTensor k (s + TensorProduct.comm k g g s) := by
  refine ⟨?_, fun x => ?_⟩
  · have h : TensorProduct.comm k g g (TensorProduct.comm k g g s) = s := by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add s t hs ht => simp
    rw [map_add, h, add_comm]
  · rw [lie_add, ← comm_lie_tensor, hs x, map_zero, add_zero]

/-- When `2` is invertible every symmetric invariant tensor is the symmetrisation of an
invariant tensor. -/
theorem IsSymmInvariantTensor.exists_eq_add_comm [Invertible (2 : k)] {t : g ⊗[k] g}
    (ht : IsSymmInvariantTensor k t) :
    ∃ s : g ⊗[k] g, (∀ x : g, ⁅x, s⁆ = 0) ∧ t = s + TensorProduct.comm k g g s := by
  refine ⟨(⅟(2 : k)) • t, fun x => by rw [lie_smul, ht.2 x, smul_zero], ?_⟩
  rw [map_smul, ht.1, ← add_smul, ← two_mul, mul_invOf_self, one_smul]

/-- When `2` is invertible the symmetric invariant tensors are exactly the symmetrisations
`s + s'` of invariant tensors `s`, where `s'` is `s` with its two factors exchanged. -/
theorem isSymmInvariantTensor_iff_exists_eq_add_comm [Invertible (2 : k)] (t : g ⊗[k] g) :
    IsSymmInvariantTensor k t ↔
      ∃ s : g ⊗[k] g, (∀ x : g, ⁅x, s⁆ = 0) ∧ t = s + TensorProduct.comm k g g s :=
  ⟨fun h => h.exists_eq_add_comm, fun ⟨_, hs, ht⟩ => ht ▸ isSymmInvariantTensor_add_comm hs⟩

/-- The symmetric tensors, those fixed by the exchange of the two factors, form a Lie submodule
of `g ⊗ g`: the symmetric square of `g` inside its tensor square. -/
def symmetricTensors (k : Type*) [CommRing k] (g : Type*) [LieRing g] [LieAlgebra k g] :
    LieSubmodule k g (g ⊗[k] g) :=
  { LinearMap.eqLocus (TensorProduct.comm k g g).toLinearMap LinearMap.id with
    lie_mem := fun {x t} ht => by
      have h : TensorProduct.comm k g g t = t := ht
      change TensorProduct.comm k g g ⁅x, t⁆ = ⁅x, t⁆
      rw [comm_lie_tensor, h] }

theorem mem_symmetricTensors (t : g ⊗[k] g) :
    t ∈ symmetricTensors k g ↔ TensorProduct.comm k g g t = t :=
  Iff.rfl

/-- The predicate says that `t` is an invariant of the Lie module of symmetric tensors: it is
a symmetric tensor, and as an element of that Lie module it lies in Mathlib's submodule of
invariants. -/
theorem isSymmInvariantTensor_iff_mem_maxTrivSubmodule_symmetricTensors (t : g ⊗[k] g) :
    IsSymmInvariantTensor k t ↔
      ∃ h : t ∈ symmetricTensors k g,
        (⟨t, h⟩ : symmetricTensors k g) ∈
          LieModule.maxTrivSubmodule k g (symmetricTensors k g) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [LieModule.mem_maxTrivSubmodule]
    intro x
    exact Subtype.ext (h2 x)
  · rintro ⟨h1, h2⟩
    rw [LieModule.mem_maxTrivSubmodule] at h2
    exact ⟨h1, fun x => congrArg Subtype.val (h2 x)⟩

/-- Contracting a symmetric invariant tensor with two linear forms does not depend on their
order. -/
theorem IsSymmInvariantTensor.contract_comm {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t)
    (φ ψ : g →ₗ[k] k) :
    TensorProduct.lift (φ.smulRight ψ) t = TensorProduct.lift (ψ.smulRight φ) t := by
  have h : ∀ s : g ⊗[k] g, TensorProduct.lift (φ.smulRight ψ) (TensorProduct.comm k g g s) =
      TensorProduct.lift (ψ.smulRight φ) s := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mul_comm]
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [← h t, ht.1]

/-- The exchange of the two factors commutes with the tensor square of a linear map. -/
theorem comm_map_tensorSquare {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (f : M →ₗ[k] N) (s : M ⊗[k] M) :
    TensorProduct.comm k N N (TensorProduct.map f f s) =
      TensorProduct.map f f (TensorProduct.comm k M M s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add s t hs ht => simp only [map_add, hs, ht]

/-- Transport along an equivalence of Lie algebras. -/
theorem IsSymmInvariantTensor.map {g' : Type*} [LieRing g'] [LieAlgebra k g'] (e : g ≃ₗ⁅k⁆ g')
    {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t) :
    IsSymmInvariantTensor k
      (TensorProduct.map (e : g →ₗ⁅k⁆ g').toLinearMap (e : g →ₗ⁅k⁆ g').toLinearMap t) := by
  have hl : ∀ (x : g) (s : g ⊗[k] g), ⁅e x,
      TensorProduct.map (e : g →ₗ⁅k⁆ g').toLinearMap (e : g →ₗ⁅k⁆ g').toLinearMap s⁆ =
      TensorProduct.map (e : g →ₗ⁅k⁆ g').toLinearMap (e : g →ₗ⁅k⁆ g').toLinearMap ⁅x, s⁆ := by
    intro x s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add s t hs ht => simp only [map_add, lie_add, hs, ht]
  refine ⟨by rw [comm_map_tensorSquare, ht.1], fun y => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  exact (hl x t).trans (by rw [ht.2 x, map_zero])

end General

section Products

variable {k : Type*} [CommRing k] {g₁ g₂ : Type*} [LieRing g₁] [LieAlgebra k g₁] [LieRing g₂]
  [LieAlgebra k g₂]

/-- Direct sums: symmetric invariant tensors of two Lie algebras, pushed into the tensor square
of the product Lie algebra along the two inclusions, add up to a symmetric invariant tensor. -/
theorem IsSymmInvariantTensor.prod {t₁ : g₁ ⊗[k] g₁} {t₂ : g₂ ⊗[k] g₂}
    (h₁ : IsSymmInvariantTensor k t₁) (h₂ : IsSymmInvariantTensor k t₂) :
    IsSymmInvariantTensor k
      (TensorProduct.map (LinearMap.inl k g₁ g₂) (LinearMap.inl k g₁ g₂) t₁ +
        TensorProduct.map (LinearMap.inr k g₁ g₂) (LinearMap.inr k g₁ g₂) t₂) := by
  have hl : ∀ (x : g₁ × g₂) (s : g₁ ⊗[k] g₁),
      ⁅x, TensorProduct.map (LinearMap.inl k g₁ g₂) (LinearMap.inl k g₁ g₂) s⁆ =
        TensorProduct.map (LinearMap.inl k g₁ g₂) (LinearMap.inl k g₁ g₂) ⁅x.1, s⁆ := by
    intro x s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add s t hs ht => simp only [map_add, lie_add, hs, ht]
  have hr : ∀ (x : g₁ × g₂) (s : g₂ ⊗[k] g₂),
      ⁅x, TensorProduct.map (LinearMap.inr k g₁ g₂) (LinearMap.inr k g₁ g₂) s⁆ =
        TensorProduct.map (LinearMap.inr k g₁ g₂) (LinearMap.inr k g₁ g₂) ⁅x.2, s⁆ := by
    intro x s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add s t hs ht => simp only [map_add, lie_add, hs, ht]
  refine ⟨by rw [map_add, comm_map_tensorSquare, comm_map_tensorSquare, h₁.1, h₂.1],
    fun x => ?_⟩
  rw [lie_add, hl, hr, h₁.2, h₂.2, map_zero, map_zero, add_zero]

end Products

section Abelian

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- An abelian Lie algebra acts by zero on its tensor square. -/
theorem lie_tensor_eq_zero_of_isLieAbelian [IsLieAbelian g] (x : g) (t : g ⊗[k] g) :
    ⁅x, t⁆ = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [trivial_lie_zero]
  | add s t hs ht => rw [lie_add, hs, ht, add_zero]

/-- In an abelian Lie algebra every symmetric tensor is a symmetric invariant tensor. -/
theorem isSymmInvariantTensor_iff_of_isLieAbelian [IsLieAbelian g] (t : g ⊗[k] g) :
    IsSymmInvariantTensor k t ↔ TensorProduct.comm k g g t = t :=
  ⟨fun h => h.1, fun h => ⟨h, fun x => lie_tensor_eq_zero_of_isLieAbelian x t⟩⟩

theorem isSymmInvariantTensor_tmul_self [IsLieAbelian g] (x : g) :
    IsSymmInvariantTensor k (x ⊗ₜ[k] x) :=
  (isSymmInvariantTensor_iff_of_isLieAbelian _).2 (TensorProduct.comm_tmul k g g x x)

end Abelian

section DualBases

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- The Casimir tensor of a metrised Lie algebra: for a symmetric invariant bilinear form `B`
on `g`, a finite basis `e` of `g` and a family `e'` dual to it under `B`, the tensor
`∑ i, e i ⊗ e' i` is symmetric and invariant. -/
theorem isSymmInvariantTensor_sum_basis_tmul_dual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm k g) (hs : B.IsSymm) (hinv : B.lieInvariant g)
    (e : Module.Basis ι k g) (e' : ι → g)
    (hd : ∀ i j, B (e i) (e' j) = if i = j then 1 else 0) :
    IsSymmInvariantTensor k (∑ i, e i ⊗ₜ[k] e' i) := by
  have hsymm : ∀ x y : g, B x y = B y x := fun x y => hs.eq x y
  have hexp : ∀ v : g, v = ∑ j, B v (e' j) • e j := by
    intro v
    have hc : ∀ j, B v (e' j) = e.repr v j := by
      intro j
      have hv : B v (e' j) = B (∑ i, e.repr v i • e i) (e' j) := by rw [e.sum_repr]
      rw [hv]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hd, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [hc]
    exact (e.sum_repr v).symm
  have hexp' : ∀ v : g, v = ∑ i, B (e i) v • e' i := by
    intro v
    have h0 : ∀ m, B (v - ∑ i, B (e i) v • e' i) (e m) = 0 := by
      intro m
      have hd' : ∀ i, B (e' i) (e m) = if m = i then 1 else 0 := fun i => by
        rw [hsymm, hd]
      simp [hd', hsymm v (e m)]
    have h1 : ∀ w, B (v - ∑ i, B (e i) v • e' i) w = 0 := by
      intro w
      have hw : B (v - ∑ i, B (e i) v • e' i) w =
          B (v - ∑ i, B (e i) v • e' i) (∑ m, e.repr w m • e m) := by rw [e.sum_repr]
      rw [hw, map_sum]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [map_smul, h0, smul_zero]
    have h2 := hexp (v - ∑ i, B (e i) v • e' i)
    simp only [h1, zero_smul, Finset.sum_const_zero] at h2
    exact sub_eq_zero.1 h2
  refine ⟨?_, fun x => ?_⟩
  · have hT : ∑ i, e i ⊗ₜ[k] e' i = ∑ i, ∑ j, B (e j) (e i) • (e' j ⊗ₜ[k] e' i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [hexp' (e i)]
      simp [TensorProduct.sum_tmul, TensorProduct.smul_tmul']
    rw [hT]
    simp only [map_sum, map_smul, TensorProduct.comm_tmul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsymm]
  · have h1 : ∑ i, ⁅x, e i⁆ ⊗ₜ[k] e' i = ∑ i, ∑ j, B ⁅x, e i⁆ (e' j) • (e j ⊗ₜ[k] e' i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [hexp ⁅x, e i⁆]
      simp [TensorProduct.sum_tmul, TensorProduct.smul_tmul']
    have h2 : ∑ i, e i ⊗ₜ[k] ⁅x, e' i⁆ = ∑ i, ∑ j, B (e j) ⁅x, e' i⁆ • (e i ⊗ₜ[k] e' j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [hexp' ⁅x, e' i⁆]
      simp [TensorProduct.tmul_sum, TensorProduct.tmul_smul]
    simp only [lie_sum, TensorProduct.LieModule.lie_tmul_right, Finset.sum_add_distrib]
    rw [h1, h2, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hinv x (e i) (e' j), neg_smul, neg_add_cancel]

/-- The Casimir tensor of a Lie algebra with nondegenerate Killing form, for instance of a
finite-dimensional semisimple Lie algebra over a field of characteristic zero: for a finite
basis `e` and its dual basis under the Killing form, the tensor `∑ i, e i ⊗ e' i` is symmetric
and invariant. -/
theorem isSymmInvariantTensor_sum_basis_tmul_killing_dualBasis {K : Type*} [Field K]
    {L : Type*} [LieRing L] [LieAlgebra K L] [IsKilling K L] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : Module.Basis ι K L) :
    IsSymmInvariantTensor K
      (∑ i, e i ⊗ₜ[K]
        (killingForm K L).dualBasis (IsKilling.killingForm_nondegenerate K L) e i) :=
  isSymmInvariantTensor_sum_basis_tmul_dual (killingForm K L) ⟨LieModule.traceForm_comm K L L⟩
    (LieModule.traceForm_lieInvariant K L L) e _
    (LinearMap.BilinForm.apply_dualBasis_right (IsKilling.killingForm_nondegenerate K L)
      ⟨LieModule.traceForm_comm K L L⟩ e)

end DualBases

section Triple

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- Invariance of a tensor need only be tested on a spanning set of the Lie algebra. -/
theorem lie_tensor_eq_zero_of_span_eq_top {S : Set g} (hS : Submodule.span k S = ⊤)
    {t : g ⊗[k] g} (h : ∀ x ∈ S, ⁅x, t⁆ = 0) (x : g) : ⁅x, t⁆ = 0 := by
  have hx : x ∈ Submodule.span k S := hS ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => exact zero_lie t
  | add y z _ _ hy hz => rw [add_lie, hy, hz, add_zero]
  | smul c y _ hy => rw [smul_lie, hy, smul_zero]

/-- In a Lie algebra spanned by an `sl₂`-triple `h, e, f` the tensor
`e ⊗ f + f ⊗ e + c • (h ⊗ h)` with `2 c = 1` is symmetric and invariant. -/
theorem isSymmInvariantTensor_of_isSl2Triple {h e f : g} (ht : IsSl2Triple h e f)
    (hspan : Submodule.span k {h, e, f} = ⊤) {c : k} (hc : 2 * c = 1) :
    IsSymmInvariantTensor k (e ⊗ₜ[k] f + f ⊗ₜ[k] e + c • (h ⊗ₜ[k] h)) := by
  refine ⟨by simp [add_comm], lie_tensor_eq_zero_of_span_eq_top hspan ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  have key : ∀ X : g ⊗[k] g, c • X + c • X = X := fun X => by
    rw [← add_smul, ← two_mul, hc, one_smul]
  have hef := ht.lie_e_f
  have hfe : ⁅f, e⁆ = -h := by rw [← lie_skew, hef]
  have hhe : ⁅h, e⁆ = e + e := by rw [ht.lie_h_e_nsmul, two_nsmul]
  have hhf : ⁅h, f⁆ = -(f + f) := by rw [ht.lie_h_f_nsmul, two_nsmul]
  have heh : ⁅e, h⁆ = -(e + e) := by rw [← lie_skew, hhe]
  have hfh : ⁅f, h⁆ = f + f := by rw [← lie_skew, hhf, neg_neg]
  rcases hx with rfl | rfl | rfl
  · simp only [lie_add, lie_smul, TensorProduct.LieModule.lie_tmul_right, hhe, hhf, lie_self,
      TensorProduct.tmul_neg, TensorProduct.neg_tmul, TensorProduct.tmul_add,
      TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
    abel_nf
    simp
  · have h1 := key (x ⊗ₜ[k] h)
    have h2 := key (h ⊗ₜ[k] x)
    simp only [lie_add, lie_smul, TensorProduct.LieModule.lie_tmul_right, hef, heh, lie_self,
      TensorProduct.tmul_neg, TensorProduct.neg_tmul, TensorProduct.tmul_add,
      TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, smul_add,
      smul_neg]
    generalize c • (x ⊗ₜ[k] h) = A at *
    generalize c • (h ⊗ₜ[k] x) = B at *
    rw [← h1, ← h2]
    abel
  · have h1 := key (x ⊗ₜ[k] h)
    have h2 := key (h ⊗ₜ[k] x)
    simp only [lie_add, lie_smul, TensorProduct.LieModule.lie_tmul_right, hfe, hfh, lie_self,
      TensorProduct.tmul_neg, TensorProduct.neg_tmul, TensorProduct.tmul_add,
      TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, smul_add]
    generalize c • (x ⊗ₜ[k] h) = A at *
    generalize c • (h ⊗ₜ[k] x) = B at *
    rw [← h1, ← h2]
    abel

end Triple

section SlTwo

open SpecialLinear

variable (K : Type*) [CommRing K]

/-- The diagonal, raising and lowering matrices form an `sl₂`-triple in `sl₂`. -/
theorem isSl2Triple_sl_two [Nontrivial K] :
    IsSl2Triple (singleSubSingle (0 : Fin 2) 1 (1 : K)) (single (0 : Fin 2) 1 zero_ne_one (1 : K))
      (single (1 : Fin 2) 0 one_ne_zero (1 : K)) where
  h_ne_zero := by
    intro h
    have h2 := congrArg (fun A : sl (Fin 2) K => A.val 0 0) h
    simp [val_singleSubSingle] at h2
  lie_e_f := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Ring.lie_def, val_single, val_singleSubSingle]
  lie_h_e_nsmul := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Ring.lie_def, val_single, val_singleSubSingle, two_nsmul]
  lie_h_f_nsmul := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Ring.lie_def, val_single, val_singleSubSingle, two_nsmul, sub_eq_add_neg]

/-- The three matrices of the standard triple span `sl₂`. -/
theorem span_sl_two :
    Submodule.span K {singleSubSingle (0 : Fin 2) 1 (1 : K),
      single (0 : Fin 2) 1 zero_ne_one (1 : K), single (1 : Fin 2) 0 one_ne_zero (1 : K)} = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have h11 : z.val 1 1 = - z.val 0 0 := by
    have h : Matrix.trace z.val = 0 := by
      have := z.property
      simpa [sl] using this
    rw [Matrix.trace, Fin.sum_univ_two] at h
    simp only [Matrix.diag_apply] at h
    exact eq_neg_of_add_eq_zero_right h
  have hz : z = z.val 0 0 • singleSubSingle (0 : Fin 2) 1 (1 : K) +
      z.val 0 1 • single (0 : Fin 2) 1 zero_ne_one (1 : K) +
      z.val 1 0 • single (1 : Fin 2) 0 one_ne_zero (1 : K) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [val_single, val_singleSubSingle, h11]
  rw [hz]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- For `sl₂` over a commutative ring the tensor `e ⊗ f + f ⊗ e + c • (h ⊗ h)` is symmetric
and invariant exactly when `2 c = 1`: the value `c = 1/2` of the Casimir tensor is forced. -/
theorem isSymmInvariantTensor_sl_two_iff [Nontrivial K] (c : K) :
    IsSymmInvariantTensor K
      (single (0 : Fin 2) 1 zero_ne_one (1 : K) ⊗ₜ[K] single (1 : Fin 2) 0 one_ne_zero (1 : K) +
        single (1 : Fin 2) 0 one_ne_zero (1 : K) ⊗ₜ[K] single (0 : Fin 2) 1 zero_ne_one (1 : K) +
        c • (singleSubSingle (0 : Fin 2) 1 (1 : K) ⊗ₜ[K] singleSubSingle (0 : Fin 2) 1 (1 : K)))
      ↔ 2 * c = 1 := by
  refine ⟨fun h => ?_, fun hc =>
    isSymmInvariantTensor_of_isSl2Triple (isSl2Triple_sl_two K) (span_sl_two K) hc⟩
  have h2 := h.2 (single (0 : Fin 2) 1 zero_ne_one (1 : K))
  have t := isSl2Triple_sl_two K
  have heh : ⁅single (0 : Fin 2) 1 zero_ne_one (1 : K), singleSubSingle (0 : Fin 2) 1 (1 : K)⁆ =
      -((2 : ℕ) • single (0 : Fin 2) 1 zero_ne_one (1 : K)) := by
    rw [← lie_skew, t.lie_h_e_nsmul]
  let φ : sl (Fin 2) K →ₗ[K] sl (Fin 2) K →ₗ[K] K :=
    LinearMap.mk₂ K (fun A B => A.val 0 1 * B.val 0 0)
      (fun x y z => by simp [add_mul]) (fun a x y => by simp [mul_assoc])
      (fun x y z => by simp [mul_add]) (fun a x y => by simp [mul_left_comm])
  have h3 := congrArg (TensorProduct.lift φ) h2
  simp only [lie_add, lie_smul, TensorProduct.LieModule.lie_tmul_right, t.lie_e_f, heh, lie_self,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_add, map_smul, map_zero,
    TensorProduct.lift.tmul, φ, LinearMap.mk₂_apply] at h3
  simp [val_single, val_singleSubSingle] at h3
  linear_combination -h3

/-- The Casimir tensor `e ⊗ f + f ⊗ e + (1/2) • (h ⊗ h)` of `sl₂` over the rationals. -/
theorem isSymmInvariantTensor_sl_two_rat :
    IsSymmInvariantTensor ℚ
      (single (0 : Fin 2) 1 zero_ne_one (1 : ℚ) ⊗ₜ[ℚ] single (1 : Fin 2) 0 one_ne_zero (1 : ℚ) +
        single (1 : Fin 2) 0 one_ne_zero (1 : ℚ) ⊗ₜ[ℚ] single (0 : Fin 2) 1 zero_ne_one (1 : ℚ) +
        (1 / 2 : ℚ) •
          (singleSubSingle (0 : Fin 2) 1 (1 : ℚ) ⊗ₜ[ℚ] singleSubSingle (0 : Fin 2) 1 (1 : ℚ))) :=
  (isSymmInvariantTensor_sl_two_iff ℚ (1 / 2)).2 (by norm_num)

/-- Without the diagonal term the tensor `e ⊗ f + f ⊗ e` of `sl₂` over the rationals is
symmetric but not invariant. -/
theorem not_isSymmInvariantTensor_sl_two_rat :
    ¬ IsSymmInvariantTensor ℚ
      (single (0 : Fin 2) 1 zero_ne_one (1 : ℚ) ⊗ₜ[ℚ] single (1 : Fin 2) 0 one_ne_zero (1 : ℚ) +
        single (1 : Fin 2) 0 one_ne_zero (1 : ℚ) ⊗ₜ[ℚ] single (0 : Fin 2) 1 zero_ne_one (1 : ℚ)) := by
  intro h
  have h2 := (isSymmInvariantTensor_sl_two_iff ℚ 0).1 (by simpa using h)
  norm_num at h2

end SlTwo

section Matrices

variable (n K : Type*) [Fintype n] [DecidableEq n] [CommRing K]

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- Left multiplication of a matrix unit by a matrix, expanded in matrix units. -/
theorem matrix_mul_single_eq_sum (X : Matrix n n K) (i j : n) :
    X * Matrix.single i j (1 : K) = ∑ a, X a i • Matrix.single a j (1 : K) := by
  ext p q
  simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply, ite_and]

/-- Right multiplication of a matrix unit by a matrix, expanded in matrix units. -/
theorem matrix_single_mul_eq_sum (X : Matrix n n K) (i j : n) :
    Matrix.single i j (1 : K) * X = ∑ b, X j b • Matrix.single i b (1 : K) := by
  ext p q
  simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply, ite_and]

/-- The tensor `∑ i j, E i j ⊗ E j i` of the Lie algebra `gl_n` of all square matrices is
symmetric and invariant. -/
theorem isSymmInvariantTensor_sum_single_tmul_single :
    IsSymmInvariantTensor K
      (∑ i : n, ∑ j : n, Matrix.single i j (1 : K) ⊗ₜ[K] Matrix.single j i (1 : K)) := by
  refine ⟨?_, fun X => ?_⟩
  · simp only [map_sum, TensorProduct.comm_tmul]
    exact Finset.sum_comm
  · have hA : ∑ i : n, ∑ j : n, (X * Matrix.single i j (1 : K)) ⊗ₜ[K] Matrix.single j i (1 : K) =
        ∑ i : n, ∑ j : n, Matrix.single i j (1 : K) ⊗ₜ[K] (Matrix.single j i (1 : K) * X) := by
      simp only [matrix_mul_single_eq_sum, matrix_single_mul_eq_sum, TensorProduct.sum_tmul,
        TensorProduct.tmul_sum, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      calc ∑ i : n, ∑ j : n, ∑ a : n,
            X a i • (Matrix.single a j (1 : K) ⊗ₜ[K] Matrix.single j i (1 : K))
          = ∑ i : n, ∑ a : n, ∑ j : n,
            X a i • (Matrix.single a j (1 : K) ⊗ₜ[K] Matrix.single j i (1 : K)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ a : n, ∑ i : n, ∑ j : n,
            X a i • (Matrix.single a j (1 : K) ⊗ₜ[K] Matrix.single j i (1 : K)) := Finset.sum_comm
        _ = ∑ a : n, ∑ j : n, ∑ i : n,
            X a i • (Matrix.single a j (1 : K) ⊗ₜ[K] Matrix.single j i (1 : K)) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
    have hB : ∑ i : n, ∑ j : n, (Matrix.single i j (1 : K) * X) ⊗ₜ[K] Matrix.single j i (1 : K) =
        ∑ i : n, ∑ j : n, Matrix.single i j (1 : K) ⊗ₜ[K] (X * Matrix.single j i (1 : K)) := by
      simp only [matrix_mul_single_eq_sum, matrix_single_mul_eq_sum, TensorProduct.sum_tmul,
        TensorProduct.tmul_sum, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    simp only [lie_sum, TensorProduct.LieModule.lie_tmul_right, Ring.lie_def,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    rw [hA, hB]
    abel

end Matrices

section NonExamples

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- In `gl₂` over the rationals the tensor `E₁₂ ⊗ E₁₂` is symmetric but not invariant: the
bracket with `E₁₁` doubles it. -/
theorem not_isSymmInvariantTensor_single_tmul_single :
    TensorProduct.comm ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ)
        (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) ⊗ₜ[ℚ]
          Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) =
        Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) ⊗ₜ[ℚ]
          Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) ∧
      ¬ IsSymmInvariantTensor ℚ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) ⊗ₜ[ℚ]
          Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) := by
  refine ⟨TensorProduct.comm_tmul _ _ _ _ _, fun h => ?_⟩
  have h2 := h.2 (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ))
  have h3 := congrArg (TensorProduct.lift
    ((Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (1 : Fin 2)).smulRight
      (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (1 : Fin 2)))) h2
  simp [Ring.lie_def] at h3

/-- In the abelian Lie algebra `ℚ × ℚ`, the product of two copies of the line `ℚ` with its
zero bracket, the tensor `(1, 0) ⊗ (0, 1)` is invariant but not symmetric. -/
theorem not_isSymmInvariantTensor_tmul_prod :
    (∀ x : ℚ × ℚ, ⁅x, ((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ))⁆ = 0) ∧
      ¬ IsSymmInvariantTensor ℚ (((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ))) := by
  have hab : IsLieAbelian (ℚ × ℚ) := isMulCommutative_iff_isLieAbelian.1 inferInstance
  refine ⟨fun x => lie_tensor_eq_zero_of_isLieAbelian x _, fun h => ?_⟩
  have h1 := h.1
  have h3 := congrArg (TensorProduct.lift
    ((LinearMap.fst ℚ ℚ ℚ).smulRight (LinearMap.snd ℚ ℚ ℚ))) h1
  simp at h3

end NonExamples

section Enveloping

variable (k : Type*) [CommRing k] (g : Type*) [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The linear map from `g ⊗ g` to the enveloping algebra sending `a ⊗ b` to the product of
the images of `a` and `b`. -/
noncomputable def envelopingMul : g ⊗[k] g →ₗ[k] UniversalEnvelopingAlgebra k g :=
  TensorProduct.lift ((LinearMap.mul k (UniversalEnvelopingAlgebra k g)).compl₁₂
    (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
    (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap)

theorem envelopingMul_tmul (a b : g) :
    envelopingMul k g (a ⊗ₜ[k] b) =
      UniversalEnvelopingAlgebra.ι k a * UniversalEnvelopingAlgebra.ι k b := by
  simp [envelopingMul]

/-- The product map turns the action of `x` on a tensor into the commutator with `x`. -/
theorem envelopingMul_lie (x : g) (t : g ⊗[k] g) :
    envelopingMul k g ⁅x, t⁆ =
      UniversalEnvelopingAlgebra.ι k x * envelopingMul k g t -
        envelopingMul k g t * UniversalEnvelopingAlgebra.ι k x := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.LieModule.lie_tmul_right, map_add, envelopingMul_tmul,
      LieHom.map_lie, Ring.lie_def]
    noncomm_ring
  | add s t hs ht => rw [lie_add, map_add, hs, ht, map_add, mul_add, add_mul]; abel

/-- The image in the enveloping algebra of a symmetric invariant tensor is central: for the
Casimir tensor this is the Casimir element. -/
theorem IsSymmInvariantTensor.commute_envelopingMul {t : g ⊗[k] g}
    (ht : IsSymmInvariantTensor k t) (u : UniversalEnvelopingAlgebra k g) :
    Commute (envelopingMul k g t) u := by
  have hx : ∀ x : g, Commute (envelopingMul k g t) (UniversalEnvelopingAlgebra.ι k x) := by
    intro x
    have h := envelopingMul_lie k g x t
    rw [ht.2 x, map_zero] at h
    exact (sub_eq_zero.1 h.symm).symm
  let S : Subalgebra k (UniversalEnvelopingAlgebra k g) :=
    Subalgebra.centralizer k {envelopingMul k g t}
  have hι : ∀ x : g, UniversalEnvelopingAlgebra.ι k x ∈ S := fun x => by
    rw [Subalgebra.mem_centralizer_iff]
    intro c hc
    rw [Set.mem_singleton_iff] at hc
    subst hc
    exact (hx x).eq
  let f : g →ₗ⁅k⁆ S :=
    { toFun := fun x => ⟨UniversalEnvelopingAlgebra.ι k x, hι x⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun c x => Subtype.ext (by simp)
      map_lie' := fun {x y} => Subtype.ext (by simp [Ring.lie_def]) }
  have hcomp : S.val.comp (UniversalEnvelopingAlgebra.lift k f) =
      AlgHom.id k (UniversalEnvelopingAlgebra k g) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext x
    simp [f]
  have hu : u ∈ S := by
    have h := congrArg (fun φ : UniversalEnvelopingAlgebra k g →ₐ[k]
      UniversalEnvelopingAlgebra k g => φ u) hcomp
    simp only [AlgHom.comp_apply, Subalgebra.val_apply, AlgHom.id_apply] at h
    rw [← h]
    exact (UniversalEnvelopingAlgebra.lift k f u).2
  exact (Subalgebra.mem_centralizer_iff k).1 hu _ rfl

end Enveloping

end LieAlgebra
