import Canon.Lemmas.Subfactor.GradedInclusion
import Canon.Lemmas.Subfactor.UnitBimodule
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.Module

/-!
# A simple ring in the matrices over it

Let `M` be a complex algebra with matrix units `E i j`, indexed by a finite type `ι`, and let the
subalgebra `N` be the set of the elements of `M` that commute with all of them, so that `M` is
the algebra of `ι × ι` matrices over `N`. Suppose that `N` is a simple ring. This file describes
the irreducible `N`-`N` and `N`-`M` sub-bimodules of the tensor powers `M ⊗_N ⋯ ⊗_N M`:

* every irreducible `N`-`N` sub-bimodule is isomorphic to `N`;
* every irreducible `N`-`M` sub-bimodule is isomorphic to the right ideal `E i₀ i₀ M`, which is
  irreducible;
* when the centre of `N` consists of the scalars, the maps of `N`-`N` bimodules from
  `E i₀ i₀ M` to `N` form a space of dimension `card ι`.

The first two statements rest on a general fact: when `M` is spanned over `N` by a finite family
of units that normalise `N`, every tensor power is spanned, as a left module over `N`, by the
classes of the pure tensors of these units, and each such class generates a bimodule that is a
quotient of a sub-bimodule of `M`. For matrix units the family consists of the permutation
matrices of the transpositions and their products with the diagonal matrices `1 - 2 E j j`.

## Main results

* `Subfactor.TensorPowerSucc.induction_unitFamily`: induction on a tensor power along a finite
  family of units.
* `Subfactor.exists_linearEquiv_span_incl_unit_of_isSimpleModule`,
  `Subfactor.exists_linearEquiv_of_isSimpleModule_top`: the irreducible sub-bimodules of the
  tensor powers, for a finite family of units that normalise `N`.
* `Subfactor.nonempty_linearEquiv_span_mk_one_of_matrixUnits`,
  `Subfactor.nonempty_linearEquiv_span_top_incl_matrixUnit_of_isSimpleModule`,
  `Subfactor.finrank_linearMap_span_top_incl_matrixUnit`: the case of matrix units.
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite TensorPowerSucc

universe u

section Abstract

variable {R : Type*} [Ring R] {X : Type*} [AddCommGroup X] [Module R X]

/-- If a module `S` is the direct sum of `card ι` copies of a nonzero module `A`, through
injections `inj i` and projections `proj i`, and every endomorphism of `A` is a scalar, then the
maps from `S` to `A` form a space of dimension `card ι`. -/
theorem finrank_linearMap_eq_card_of_comp_eq {K : Type*} [Field K] [Algebra K R] [Module K X]
    [IsScalarTower K R X] {S A : Submodule R X} (hA : A ≠ ⊥)
    (hend : ∀ g : A →ₗ[R] A, ∃ c : K, g = c • LinearMap.id) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (inj : ι → A →ₗ[R] S) (proj : ι → S →ₗ[R] A)
    (h1 : ∀ i j, (proj i).comp (inj j) = if i = j then LinearMap.id else 0)
    (h2 : ∀ x : S, ∑ j, inj j (proj j x) = x) :
    Module.finrank K (S →ₗ[R] A) = Fintype.card ι := by
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff A).1 hA
  have hli : LinearIndependent K proj := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h3 := LinearMap.congr_fun hc (inj i ⟨a, ha⟩)
    rw [LinearMap.sum_apply] at h3
    have h4 : ∀ j ∈ Finset.univ, (c j • proj j) (inj i ⟨a, ha⟩) =
        if j = i then c i • (⟨a, ha⟩ : A) else 0 := by
      intro j _
      have h5 := LinearMap.congr_fun (h1 j i) ⟨a, ha⟩
      rw [LinearMap.comp_apply] at h5
      rw [LinearMap.smul_apply, h5]
      by_cases hji : j = i
      · subst hji
        rw [if_pos rfl, if_pos rfl, LinearMap.id_apply]
      · rw [if_neg hji, if_neg hji, LinearMap.zero_apply, smul_zero]
    rw [Finset.sum_congr rfl h4, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i),
      LinearMap.zero_apply] at h3
    have h6 : c i • a = 0 := congrArg Subtype.val h3
    exact (smul_eq_zero.1 h6).resolve_right ha0
  have hsp : ⊤ ≤ Submodule.span K (Set.range proj) := by
    intro f _
    choose c hc using fun j => hend (f.comp (inj j))
    have hf : f = ∑ j, c j • proj j := by
      refine LinearMap.ext fun x => ?_
      conv_lhs => rw [← h2 x]
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h3 := LinearMap.congr_fun (hc j) (proj j x)
      rw [LinearMap.comp_apply] at h3
      rw [h3]
      rfl
    rw [hf]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)

/-- A linear map that sends a simple submodule `A` into a simple submodule `B` and does not
vanish on `A` gives an isomorphism from `A` to `B`. -/
theorem nonempty_linearEquiv_of_map_ne_zero {Z : Type*} [AddCommGroup Z] [Module R Z]
    {A : Submodule R X} {B : Submodule R Z} (hA : IsSimpleModule R A) (hB : IsSimpleModule R B)
    (g : X →ₗ[R] Z) (hg : ∀ x ∈ A, g x ∈ B) (hne : ∃ x ∈ A, g x ≠ 0) :
    Nonempty (A ≃ₗ[R] B) := by
  obtain ⟨x, hx, hx0⟩ := hne
  have h : g.restrict hg ≠ 0 := fun h =>
    hx0 (congrArg Subtype.val (LinearMap.congr_fun h ⟨x, hx⟩))
  exact ⟨LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero h)⟩

end Abstract

section MatrixUnits

variable {M : Type u} [Ring M] {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → ι → M}

/-- In a nontrivial ring, matrix units are not zero. -/
theorem matrixUnit_ne_zero [Nontrivial M]
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (i j : ι) : E i j ≠ 0 := by
  intro h
  apply one_ne_zero (α := M)
  rw [← hsum]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h1 : E k k = E k i * E i j * E j k := by
    rw [hmul, if_pos rfl, hmul, if_pos rfl]
  rw [h1, h, mul_zero, zero_mul]

/-- The coefficient `∑ k, E k i * m * E j k` of an element `m` commutes with the matrix units. -/
theorem matrixUnit_mul_sum_mul_mul (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (m : M) (i j a b : ι) :
    E a b * ∑ k, E k i * m * E j k = (∑ k, E k i * m * E j k) * E a b := by
  rw [Finset.mul_sum, Finset.sum_mul]
  have h1 : ∀ k ∈ Finset.univ, E a b * (E k i * m * E j k) =
      if k = b then E a i * m * E j b else 0 := by
    intro k _
    rw [← mul_assoc, ← mul_assoc, hmul]
    by_cases hk : k = b
    · subst hk
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hk, if_neg (fun h => hk h.symm), zero_mul, zero_mul]
  have h2 : ∀ k ∈ Finset.univ, E k i * m * E j k * E a b =
      if k = a then E a i * m * E j b else 0 := by
    intro k _
    rw [mul_assoc, hmul]
    by_cases hk : k = a
    · subst hk
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hk, if_neg hk, mul_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_ite_eq' Finset.univ b,
    Finset.sum_ite_eq' Finset.univ a, if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]

/-- An element is recovered from its coefficients with respect to matrix units. -/
theorem sum_sum_mul_mul_mul_matrixUnit
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (m : M) : ∑ i, ∑ j, (∑ k, E k i * m * E j k) * E i j = m := by
  have h1 : ∀ i j, (∑ k, E k i * m * E j k) * E i j = E i i * m * E j j := by
    intro i j
    rw [Finset.sum_mul]
    have h2 : ∀ k ∈ Finset.univ, E k i * m * E j k * E i j =
        if k = i then E i i * m * E j j else 0 := by
      intro k _
      rw [mul_assoc, hmul]
      by_cases hk : k = i
      · subst hk
        rw [if_pos rfl, if_pos rfl]
      · rw [if_neg hk, if_neg hk, mul_zero]
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]
  simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul, mul_one]


/-- For matrix units `E`, the sum of the `E (σ k) k` over `k`, where `σ` exchanges two indices,
is its own inverse. -/
theorem sum_swap_mul_sum_swap (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (hsum : ∑ i, E i i = 1) (i j : ι) :
    (∑ k, E (Equiv.swap i j k) k) * ∑ k, E (Equiv.swap i j k) k = 1 := by
  rw [Finset.sum_mul_sum, ← hsum, ← Equiv.sum_comp (Equiv.swap i j) fun k => E k k]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ∀ l ∈ Finset.univ, E (Equiv.swap i j k) k * E (Equiv.swap i j l) l =
      if l = Equiv.swap i j k then E (Equiv.swap i j k) (Equiv.swap i j k) else 0 := by
    intro l _
    rw [hmul]
    by_cases hl : l = Equiv.swap i j k
    · subst hl
      rw [if_pos (Equiv.swap_apply_self i j k).symm, if_pos rfl]
    · rw [if_neg hl, if_neg]
      intro h
      apply hl
      rw [h, Equiv.swap_apply_self]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]

/-- For matrix units `E`, the sum of the `E (σ k) k` over `k`, where `σ` exchanges `i` and `j`,
times `E j j` is `E i j`. -/
theorem sum_swap_mul_eq (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (i j : ι) : (∑ k, E (Equiv.swap i j k) k) * E j j = E i j := by
  rw [Finset.sum_mul]
  have h : ∀ k ∈ Finset.univ, E (Equiv.swap i j k) k * E j j = if k = j then E i j else 0 := by
    intro k _
    rw [hmul]
    by_cases hk : k = j
    · subst hk
      rw [if_pos rfl, if_pos rfl, Equiv.swap_apply_right]
    · rw [if_neg hk, if_neg hk]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]

variable [Algebra ℂ M]

omit [Fintype ι] in
/-- For matrix units `E`, the element `1 - 2 E j j` is its own inverse. -/
theorem one_sub_two_smul_mul_self (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (j : ι) : (1 - (2 : ℂ) • E j j) * (1 - (2 : ℂ) • E j j) = 1 := by
  have h : E j j * E j j = E j j := by rw [hmul, if_pos rfl]
  rw [mul_sub, sub_mul, sub_mul, one_mul, one_mul, mul_one, smul_mul_smul_comm, h]
  module

/-- Let `E` be matrix units that commute with a subalgebra `N`, such that every element is a
combination of the `E i j` with coefficients in `N`. Then some finite family of units that
commute with `N` has the same property. -/
theorem exists_units_of_matrixUnits (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (hsum : ∑ i, E i i = 1) (N : Subalgebra ℂ M)
    (hcomm : ∀ i j, ∀ n ∈ N, E i j * n = n * E i j)
    (hdec : ∀ m : M, ∃ a : ι → ι → M, (∀ i j, a i j ∈ N) ∧ m = ∑ i, ∑ j, a i j * E i j) :
    ∃ w : ι × ι × Bool → Mˣ, (∀ q, ∀ n ∈ N, (↑(w q) : M) * n = n * ↑(w q)) ∧
      ∀ m : M, ∃ a : ι × ι × Bool → M, (∀ q, a q ∈ N) ∧ m = ∑ q, a q * ↑(w q) := by
  let p : ι → ι → Mˣ := fun i j =>
    ⟨∑ k, E (Equiv.swap i j k) k, ∑ k, E (Equiv.swap i j k) k,
      sum_swap_mul_sum_swap hmul hsum i j, sum_swap_mul_sum_swap hmul hsum i j⟩
  let d : ι → Mˣ := fun j =>
    ⟨1 - (2 : ℂ) • E j j, 1 - (2 : ℂ) • E j j, one_sub_two_smul_mul_self hmul j,
      one_sub_two_smul_mul_self hmul j⟩
  have hp : ∀ i j, ∀ n ∈ N, (↑(p i j) : M) * n = n * ↑(p i j) := by
    intro i j n hn
    show (∑ k, E (Equiv.swap i j k) k) * n = n * ∑ k, E (Equiv.swap i j k) k
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hcomm _ _ n hn
  have hd : ∀ j, ∀ n ∈ N, (↑(d j) : M) * n = n * ↑(d j) := by
    intro j n hn
    show (1 - (2 : ℂ) • E j j) * n = n * (1 - (2 : ℂ) • E j j)
    rw [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hcomm j j n hn]
  have hE : ∀ i j, E i j = (1 / 2 : ℂ) • (↑(p i j) : M) - (1 / 2 : ℂ) • (↑(p i j * d j) : M) := by
    intro i j
    show E i j = (1 / 2 : ℂ) • (∑ k, E (Equiv.swap i j k) k) -
      (1 / 2 : ℂ) • ((∑ k, E (Equiv.swap i j k) k) * (1 - (2 : ℂ) • E j j))
    rw [mul_sub, mul_one, mul_smul_comm, sum_swap_mul_eq hmul]
    module
  refine ⟨fun q => if q.2.2 = true then p q.1 q.2.1 * d q.2.1 else p q.1 q.2.1, fun q n hn => ?_,
    fun m => ?_⟩
  · obtain ⟨i, j, b⟩ := q
    cases b
    · exact hp i j n hn
    · show (↑(p i j * d j) : M) * n = n * ↑(p i j * d j)
      rw [Units.val_mul, mul_assoc, hd _ n hn, ← mul_assoc, hp _ _ n hn, mul_assoc]
  · obtain ⟨a, ha, hm⟩ := hdec m
    refine ⟨fun q => if q.2.2 = true then -((1 / 2 : ℂ) • a q.1 q.2.1)
      else (1 / 2 : ℂ) • a q.1 q.2.1, fun q => ?_, ?_⟩
    · obtain ⟨i, j, b⟩ := q
      cases b
      · exact N.smul_mem (ha _ _) _
      · exact N.neg_mem (N.smul_mem (ha _ _) _)
    · rw [hm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_bool]
      show a i j * E i j = -((1 / 2 : ℂ) • a i j) * (↑(p i j * d j) : M) +
        (1 / 2 : ℂ) • a i j * (↑(p i j) : M)
      conv_lhs => rw [hE i j]
      rw [mul_sub, mul_smul_comm, mul_smul_comm, neg_mul, smul_mul_assoc, smul_mul_assoc]
      abel

end MatrixUnits

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

/-- Let `w` be a finite family of units of `M` that normalise `N`, such that every element of
`M` is a combination of them with coefficients in `N`. A property of the elements of a tensor
power holds for all of them when it holds for zero, is kept by sums and holds for the multiples,
by elements of `N` on the left, of the classes of the pure tensors of units of the family. -/
theorem TensorPowerSucc.induction_unitFamily {κ : Type*} [Fintype κ] (w : κ → Mˣ)
    (hw : ∀ q, ∀ n ∈ N, (↑(w q) : M) * n * ↑(w q)⁻¹ ∈ N)
    (hdec : ∀ m : M, ∃ a : κ → M, (∀ q, a q ∈ N) ∧ m = ∑ q, a q * ↑(w q)) {k : ℕ}
    {C : TensorPowerSucc N k → Prop} (x : TensorPowerSucc N k)
    (unit : ∀ (s : Fin (k + 1) → κ), ∀ a ∈ N, C ((a ⊗ₜ[ℂ] op (1 : M)) •
      TensorPowerSucc.mk N k (FreePower.tprod k fun i => (↑(w (s i)) : M))))
    (zero : C 0) (add : ∀ x y, C x → C y → C (x + y)) : C x := by
  classical
  induction x using TensorPowerSucc.induction_on with
  | tprod m =>
    choose a ha hm using hdec
    have e : FreePower.tprod k m = ∑ s : Fin (k + 1) → κ,
        FreePower.tprod k (fun i => a (m i) (s i) * ↑(w (s i))) := by
      have h1 : m = fun i => ∑ q, a (m i) q * ↑(w q) := funext fun i => hm (m i)
      conv_lhs => rw [h1]
      exact (PiTensorProduct.tprod ℂ).map_sum fun i q => a (m i) q * (↑(w q) : M)
    rw [e, map_sum]
    refine Finset.sum_induction _ C add zero (fun s _ => ?_)
    obtain ⟨a', ha', h'⟩ := exists_smul_eq_mk_tprod_mul (N := N) k (fun i => w (s i))
      (fun i n hn => hw (s i) n hn) (fun i => a (m i) (s i)) (fun i => ha (m i) (s i))
    rw [h']
    exact unit s a' ha'
  | add x y hx hy => exact add x y hx hy

/-- Let `N` be a simple ring and `w` a finite family of units of `M` that normalise `N`, such
that every element of `M` is a combination of them with coefficients in `N`. Then every
irreducible `N`-`N` sub-bimodule of a tensor power `M ⊗_N ⋯ ⊗_N M` is isomorphic to `N w q` for
some unit `w q` of the family. -/
theorem exists_linearEquiv_span_incl_unit_of_isSimpleModule (hN : IsSimpleRing N) {κ : Type*}
    [Fintype κ] (w : κ → Mˣ) (hw : ∀ q, ∀ n ∈ N, (↑(w q) : M) * n * ↑(w q)⁻¹ ∈ N)
    (hw' : ∀ q, ∀ n ∈ N, (↑(w q)⁻¹ : M) * n * ↑(w q) ∈ N)
    (hdec : ∀ m : M, ∃ a : κ → M, (∀ q, a q ∈ N) ∧ m = ∑ q, a q * ↑(w q)) {k : ℕ}
    (S : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k))
    (hS : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) S) :
    ∃ q, Nonempty (S ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ]
      ↥(Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 (↑(w q) : M)})) := by
  classical
  have hex : ∀ s : Fin (k + 1) → κ,
      ∃ f : TensorPowerSucc N 0 →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] TensorPowerSucc N k,
        TensorPowerSucc.mk N k (FreePower.tprod k fun i => (↑(w (s i)) : M)) ∈
          LinearMap.range f := by
    intro s
    obtain ⟨p, hp, -, h⟩ := exists_unit_smul_mk_tprod_units (N := N) k (fun i => w (s i))
      (fun i => hw (s i)) (fun i => hw' (s i))
    exact exists_linearMap_mem_range_of_smul_eq _ p hp h
  choose f hf using hex
  have htop : (⊤ : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 0)) =
      ⨆ q, Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 (↑(w q) : M)} := by
    refine le_antisymm (fun x _ => ?_) le_top
    obtain ⟨m, rfl⟩ := incl_zero_surjective (N := N) x
    obtain ⟨a, ha, hm⟩ := hdec m
    rw [hm, map_sum]
    exact Submodule.sum_mem _ fun q _ => Submodule.mem_iSup_of_mem q
      ((mem_span_incl_unit_iff (w q) (hw q) _).2 ⟨a q, ha q, rfl⟩)
  have hg : ⨆ i : (Fin (k + 1) → κ) × κ, Submodule.map (f i.1)
      (Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 (↑(w i.2) : M)}) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine TensorPowerSucc.induction_unitFamily w hw hdec x (fun s a ha => ?_)
      (Submodule.zero_mem _) (fun x y hx hy => Submodule.add_mem _ hx hy)
    have h1 : LinearMap.range (f s) ≤ ⨆ i : (Fin (k + 1) → κ) × κ, Submodule.map (f i.1)
        (Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 (↑(w i.2) : M)}) := by
      rw [LinearMap.range_eq_map, htop, Submodule.map_iSup]
      exact iSup_le fun q => le_iSup_of_le (s, q) le_rfl
    exact tmul_smul_mem N N N _ ha N.one_mem (h1 (hf s))
  obtain ⟨i, hi⟩ := exists_linearEquiv_of_iSup_map_eq_top
    (fun i : (Fin (k + 1) → κ) × κ =>
      Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 (↑(w i.2) : M)})
    (fun i => isSimpleModule_span_incl_unit hN (w i.2) (hw i.2) (hw' i.2))
    (fun i => f i.1) hg S hS
  exact ⟨i.2, hi⟩

/-- Let `w` be a finite family of units of `M` that normalise `N`, such that every element of
`M` is a combination of them with coefficients in `N`, and suppose that the `N`-`M` bimodule `M`
is the sum of irreducible sub-bimodules `Y i`. Then every irreducible `N`-`M` sub-bimodule of a
tensor power `M ⊗_N ⋯ ⊗_N M` is isomorphic to some `Y i`. -/
theorem exists_linearEquiv_of_isSimpleModule_top {κ : Type*} [Fintype κ] (w : κ → Mˣ)
    (hw : ∀ q, ∀ n ∈ N, (↑(w q) : M) * n * ↑(w q)⁻¹ ∈ N)
    (hw' : ∀ q, ∀ n ∈ N, (↑(w q)⁻¹ : M) * n * ↑(w q) ∈ N)
    (hdec : ∀ m : M, ∃ a : κ → M, (∀ q, a q ∈ N) ∧ m = ∑ q, a q * ↑(w q)) {ι : Type*}
    (Y : ι → Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N 0))
    (hY : ∀ i, IsSimpleModule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (Y i))
    (hsup : ⨆ i, Y i = ⊤) {k : ℕ}
    (S : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N k))
    (hS : IsSimpleModule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S) :
    ∃ i, Nonempty (S ≃ₗ[↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] Y i) := by
  classical
  have hex : ∀ s : Fin (k + 1) → κ,
      ∃ f : TensorPowerSucc N 0 →ₗ[↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] TensorPowerSucc N k,
        TensorPowerSucc.mk N k (FreePower.tprod k fun i => (↑(w (s i)) : M)) ∈
          LinearMap.range f := by
    intro s
    obtain ⟨p, -, -, h⟩ := exists_unit_smul_mk_tprod_units (N := N) k (fun i => w (s i))
      (fun i => hw (s i)) (fun i => hw' (s i))
    exact exists_linearMap_top_mem_range_of_smul_eq _ p h
  choose f hf using hex
  have hg : ⨆ i : (Fin (k + 1) → κ) × ι, Submodule.map (f i.1) (Y i.2) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine TensorPowerSucc.induction_unitFamily w hw hdec x (fun s a ha => ?_)
      (Submodule.zero_mem _) (fun x y hx hy => Submodule.add_mem _ hx hy)
    have h1 : LinearMap.range (f s) ≤
        ⨆ i : (Fin (k + 1) → κ) × ι, Submodule.map (f i.1) (Y i.2) := by
      rw [LinearMap.range_eq_map, ← hsup, Submodule.map_iSup]
      exact iSup_le fun i => le_iSup_of_le (s, i) le_rfl
    exact tmul_smul_mem N N ⊤ _ ha Algebra.mem_top (h1 (hf s))
  obtain ⟨i, hi⟩ := exists_linearEquiv_of_iSup_map_eq_top
    (fun i : (Fin (k + 1) → κ) × ι => Y i.2) (fun i => hY i.2) (fun i => f i.1) hg S hS
  exact ⟨i.2, hi⟩

section Commuting

/-- The `N`-`M` sub-bimodule of `M` generated by an element `e` that commutes with `N` is the
right ideal `e M`. -/
theorem mem_span_top_incl_iff (e : M) (he : ∀ n ∈ N, e * n = n * e) (x : TensorPowerSucc N 0) :
    x ∈ Submodule.span (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) {incl N 0 e} ↔
      ∃ m : M, x = incl N 0 (e * m) := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      exact ⟨1, by rw [hx, mul_one]⟩
    | zero => exact ⟨0, by rw [mul_zero, map_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, by rw [mul_add, map_add]⟩
    | smul c x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      induction c using TensorProduct.induction_on with
      | zero =>
        refine ⟨0, ?_⟩
        rw [mul_zero, map_zero]
        exact zero_smul (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (incl N 0 (e * a))
      | tmul p q =>
        refine ⟨(p : M) * a * ((unop q : (⊤ : Subalgebra ℂ M)) : M), ?_⟩
        have e' : e * ((p : M) * a * ((unop q : (⊤ : Subalgebra ℂ M)) : M)) =
            (p : M) * (e * a) * ((unop q : (⊤ : Subalgebra ℂ M)) : M) := by
          rw [← mul_assoc, ← mul_assoc, he p p.2, mul_assoc (p : M) e a]
        rw [e', incl_zero_mul_mul]
        rfl
      | add c d hc hd =>
        obtain ⟨a₁, e₁⟩ := hc
        obtain ⟨a₂, e₂⟩ := hd
        exact ⟨a₁ + a₂, by rw [add_smul, e₁, e₂, mul_add, map_add]⟩
  · rintro ⟨m, rfl⟩
    have h := tmul_smul_mem N N ⊤
      (Submodule.span (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) {incl N 0 e}) N.one_mem
      (Algebra.mem_top (x := m)) (Submodule.subset_span rfl)
    rwa [← incl_zero_mul_mul, one_mul] at h


/-- The action of an element `t` of the enveloping algebra of `M` that commutes with the pure
tensors of `P ⊗ Qᵐᵒᵖ`, as a map of `P`-`Q` bimodules from a tensor power to itself. -/
noncomputable def smulOfComm (P Q : Subalgebra ℂ M) (k : ℕ) (t : M ⊗[ℂ] Mᵐᵒᵖ)
    (ht : ∀ p ∈ P, ∀ q ∈ Q, t * (p ⊗ₜ[ℂ] op q) = (p ⊗ₜ[ℂ] op q) * t) :
    TensorPowerSucc N k →ₗ[↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ] TensorPowerSucc N k :=
  linearMapOfTmul (AddMonoidHom.mk' (fun x => t • x) (fun x y => smul_add t x y)) (by
    intro a b x
    show t • (((a : M) ⊗ₜ[ℂ] op ((unop b : Q) : M)) • x) =
      ((a : M) ⊗ₜ[ℂ] op ((unop b : Q) : M)) • t • x
    rw [smul_smul, smul_smul, ht a a.2 _ (unop b).2])

/-- The value of `smulOfComm`. -/
theorem smulOfComm_apply (P Q : Subalgebra ℂ M) (k : ℕ) (t : M ⊗[ℂ] Mᵐᵒᵖ)
    (ht : ∀ p ∈ P, ∀ q ∈ Q, t * (p ⊗ₜ[ℂ] op q) = (p ⊗ₜ[ℂ] op q) * t) (x : TensorPowerSucc N k) :
    smulOfComm (N := N) P Q k t ht x = t • x :=
  rfl

end Commuting

section Amplified

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → ι → M}

/-- The product of `E i i` with a combination of matrix units with coefficients in `N`. -/
theorem matrixUnit_mul_sum_sum (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (hcomm : ∀ i j, ∀ n ∈ N, E i j * n = n * E i j) (a : ι → ι → M) (ha : ∀ i j, a i j ∈ N)
    (i : ι) : E i i * ∑ k, ∑ l, a k l * E k l = ∑ l, a i l * E i l := by
  rw [Finset.mul_sum]
  have h : ∀ k ∈ Finset.univ, E i i * ∑ l, a k l * E k l =
      if k = i then ∑ l, a i l * E i l else 0 := by
    intro k _
    rw [Finset.mul_sum]
    by_cases hk : k = i
    · subst hk
      rw [if_pos rfl]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← mul_assoc, hcomm k k _ (ha k l), mul_assoc, hmul, if_pos rfl]
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [← mul_assoc, hcomm i i _ (ha k l), mul_assoc, hmul, if_neg (fun h => hk h.symm),
        mul_zero]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]

/-- Let `N` be a simple ring and `E` matrix units of `M` that commute with `N`, such that every
element of `M` is a combination of the `E i j` with coefficients in `N`. Then the right ideal
`E i i M` is an irreducible `N`-`M` bimodule. -/
theorem isSimpleModule_span_top_incl_matrixUnit (hN : IsSimpleRing N)
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcomm : ∀ i j, ∀ n ∈ N, E i j * n = n * E i j)
    (hdec : ∀ m : M, ∃ a : ι → ι → M, (∀ i j, a i j ∈ N) ∧ m = ∑ i, ∑ j, a i j * E i j)
    (i : ι) :
    IsSimpleModule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      ↥(Submodule.span (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) {incl N 0 (E i i)}) := by
  have := hN
  have hnt : Nontrivial M :=
    Function.Injective.nontrivial (f := (Subtype.val : N → M)) Subtype.val_injective
  rw [isSimpleModule_iff_isAtom]
  constructor
  · intro h
    have h1 : incl N 0 (E i i) ∈
        (⊥ : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N 0)) := by
      rw [← h]
      exact Submodule.subset_span rfl
    rw [Submodule.mem_bot, ← map_zero (incl N 0)] at h1
    exact matrixUnit_ne_zero hmul hsum i i (incl_zero_injective h1)
  · intro S' hlt
    by_contra hne
    obtain ⟨x, hxS, hx0⟩ := (Submodule.ne_bot_iff S').1 hne
    obtain ⟨m, rfl⟩ := (mem_span_top_incl_iff (E i i) (hcomm i i) x).1 (hlt.le hxS)
    obtain ⟨a, ha, hm⟩ := hdec m
    have key : E i i * m = ∑ l, a i l * E i l := by
      rw [hm]
      exact matrixUnit_mul_sum_sum hmul hcomm a ha i
    have hex : ∃ l, a i l ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx0
      rw [key, Finset.sum_eq_zero (fun l _ => by rw [hall l, zero_mul]), map_zero]
    obtain ⟨l, hl⟩ := hex
    have h1 : incl N 0 (a i l * E i i) ∈ S' := by
      have h := tmul_smul_mem N N ⊤ S' N.one_mem (Algebra.mem_top (x := E l i)) hxS
      rw [← incl_zero_mul_mul, one_mul, key, Finset.sum_mul] at h
      have h2 : ∀ l' ∈ Finset.univ, a i l' * E i l' * E l i =
          if l' = l then a i l * E i i else 0 := by
        intro l' _
        rw [mul_assoc, hmul]
        by_cases hl' : l' = l
        · subst hl'
          rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hl', if_neg hl', mul_zero]
      rwa [Finset.sum_congr rfl h2, Finset.sum_ite_eq' Finset.univ l,
        if_pos (Finset.mem_univ _)] at h
    have h3 := incl_mem_of_incl_mul_mem hN le_rfl S' (E i i)
      (fun n hn => ⟨n, Algebra.mem_top, (hcomm i i n hn).symm⟩) (ha i l) hl h1
    exact hlt.not_ge (Submodule.span_le.2 (Set.singleton_subset_iff.2 h3))

omit [DecidableEq ι] in
/-- For matrix units `E` of `M` that commute with `N`, the `N`-`M` bimodule `M` is the sum of the
right ideals `E i i M`. -/
theorem iSup_span_top_incl_matrixUnit (hsum : ∑ i, E i i = 1)
    (hcomm : ∀ i j, ∀ n ∈ N, E i j * n = n * E i j) :
    ⨆ i, Submodule.span (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) {incl N 0 (E i i)} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨m, rfl⟩ := incl_zero_surjective (N := N) x
  have h : m = ∑ i, E i i * m := by rw [← Finset.sum_mul, hsum, one_mul]
  rw [h, map_sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i
    ((mem_span_top_incl_iff (E i i) (hcomm i i) _).2 ⟨m, rfl⟩)

/-- Let `N` be a simple ring and `E` matrix units of `M` that commute with `N`, such that every
element of `M` is a combination of the `E i j` with coefficients in `N`. Then the right ideals
`E i i M` and `E j j M` are isomorphic `N`-`M` bimodules, by left multiplication by `E j i`. -/
theorem nonempty_linearEquiv_span_top_incl_matrixUnit (hN : IsSimpleRing N)
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcomm : ∀ i j, ∀ n ∈ N, E i j * n = n * E i j)
    (hdec : ∀ m : M, ∃ a : ι → ι → M, (∀ i j, a i j ∈ N) ∧ m = ∑ i, ∑ j, a i j * E i j)
    (i j : ι) :
    Nonempty (↥(Submodule.span (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) {incl N 0 (E i i)})
      ≃ₗ[↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
      ↥(Submodule.span (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) {incl N 0 (E j j)})) := by
  have := hN
  have hnt : Nontrivial M :=
    Function.Injective.nontrivial (f := (Subtype.val : N → M)) Subtype.val_injective
  have hi := isSimpleModule_span_top_incl_matrixUnit hN hmul hsum hcomm hdec i
  have hj := isSimpleModule_span_top_incl_matrixUnit hN hmul hsum hcomm hdec j
  have ht : ∀ p ∈ N, ∀ q ∈ (⊤ : Subalgebra ℂ M), (E j i ⊗ₜ[ℂ] op (1 : M)) * (p ⊗ₜ[ℂ] op q) =
      (p ⊗ₜ[ℂ] op q) * (E j i ⊗ₜ[ℂ] op (1 : M)) := fun p hp q _ => by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      hcomm j i p hp, ← op_mul, ← op_mul, one_mul, mul_one]
  have hg : ∀ x ∈ Submodule.span (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) {incl N 0 (E i i)},
      smulOfComm (N := N) N ⊤ 0 (E j i ⊗ₜ[ℂ] op (1 : M)) ht x ∈
        Submodule.span (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) {incl N 0 (E j j)} := by
    intro x hx
    obtain ⟨m, rfl⟩ := (mem_span_top_incl_iff (E i i) (hcomm i i) x).1 hx
    refine (mem_span_top_incl_iff (E j j) (hcomm j j) _).2 ⟨E j i * m, ?_⟩
    rw [smulOfComm_apply, ← incl_zero_mul_mul, mul_one, ← mul_assoc, ← mul_assoc, hmul,
      if_pos rfl, hmul, if_pos rfl]
  refine nonempty_linearEquiv_of_map_ne_zero hi hj
    (smulOfComm (N := N) N ⊤ 0 (E j i ⊗ₜ[ℂ] op (1 : M)) ht) hg
    ⟨incl N 0 (E i i), Submodule.subset_span rfl, fun h => ?_⟩
  rw [smulOfComm_apply, ← incl_zero_mul_mul, mul_one, hmul, if_pos rfl,
    ← map_zero (incl N 0)] at h
  exact matrixUnit_ne_zero hmul hsum j i (incl_zero_injective h)

/-- Let `N` be a simple ring and `w` a unit of `M` that commutes with `N`. Then the `N`-`N`
bimodules `N` and `N w` are isomorphic, by right multiplication by `w`. -/
theorem nonempty_linearEquiv_span_mk_one_span_incl_unit (hN : IsSimpleRing N) (w : Mˣ)
    (hw : ∀ n ∈ N, (↑w : M) * n = n * ↑w) :
    Nonempty (↥(Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {TensorPowerSucc.mk N 0 1})
      ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 (↑w : M)})) := by
  have := hN
  have hnt : Nontrivial M :=
    Function.Injective.nontrivial (f := (Subtype.val : N → M)) Subtype.val_injective
  have hw₁ : ∀ n ∈ N, (↑w : M) * n * ↑w⁻¹ ∈ N := fun n hn => by
    rw [hw n hn, mul_assoc, Units.mul_inv, mul_one]
    exact hn
  have hw₂ : ∀ n ∈ N, (↑w⁻¹ : M) * n * ↑w ∈ N := fun n hn => by
    rw [mul_assoc, ← hw n hn, Units.inv_mul_cancel_left]
    exact hn
  have h1 := isSimpleModule_span_mk_one hN
  have h2 := isSimpleModule_span_incl_unit hN w hw₁ hw₂
  have ht : ∀ p ∈ N, ∀ q ∈ N, ((1 : M) ⊗ₜ[ℂ] op (↑w : M)) * (p ⊗ₜ[ℂ] op q) =
      (p ⊗ₜ[ℂ] op q) * ((1 : M) ⊗ₜ[ℂ] op (↑w : M)) := fun p _ q hq => by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      ← op_mul, ← op_mul, one_mul, mul_one, hw q hq]
  have hg : ∀ x ∈ Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {TensorPowerSucc.mk N 0 1},
      smulOfComm (N := N) N N 0 ((1 : M) ⊗ₜ[ℂ] op (↑w : M)) ht x ∈
        Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 (↑w : M)} := by
    intro x hx
    have hxN := (mem_span_mk_one_iff N N x).1 hx
    refine (mem_span_incl_unit_iff w hw₁ _).2 ⟨zeroEquiv N x, hxN, ?_⟩
    rw [smulOfComm_apply]
    conv_lhs => rw [← (zeroEquiv N).symm_apply_apply x, zeroEquiv_symm_apply]
    rw [← incl_zero_mul_mul, one_mul]
  refine nonempty_linearEquiv_of_map_ne_zero h1 h2
    (smulOfComm (N := N) N N 0 ((1 : M) ⊗ₜ[ℂ] op (↑w : M)) ht) hg
    ⟨TensorPowerSucc.mk N 0 1, Submodule.subset_span rfl, fun h => ?_⟩
  rw [smulOfComm_apply, ← incl_one, ← incl_zero_mul_mul, one_mul, one_mul,
    ← map_zero (incl N 0)] at h
  exact Units.ne_zero w (incl_zero_injective h)

/-- Let `N` be a simple ring and `E` matrix units of `M` that commute with `N`, such that every
element of `M` is a combination of the `E i j` with coefficients in `N`. Then every irreducible
`N`-`N` sub-bimodule of a tensor power `M ⊗_N ⋯ ⊗_N M` is isomorphic to `N`. -/
theorem nonempty_linearEquiv_span_mk_one_of_matrixUnits (hN : IsSimpleRing N)
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcomm : ∀ i j, ∀ n ∈ N, E i j * n = n * E i j)
    (hdec : ∀ m : M, ∃ a : ι → ι → M, (∀ i j, a i j ∈ N) ∧ m = ∑ i, ∑ j, a i j * E i j)
    {k : ℕ} (S : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k))
    (hS : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) S) :
    Nonempty (S ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ]
      ↥(Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {TensorPowerSucc.mk N 0 1})) := by
  obtain ⟨w, hwc, hwdec⟩ := exists_units_of_matrixUnits hmul hsum N hcomm hdec
  have hw₁ : ∀ q, ∀ n ∈ N, (↑(w q) : M) * n * ↑(w q)⁻¹ ∈ N := fun q n hn => by
    rw [hwc q n hn, mul_assoc, Units.mul_inv, mul_one]
    exact hn
  have hw₂ : ∀ q, ∀ n ∈ N, (↑(w q)⁻¹ : M) * n * ↑(w q) ∈ N := fun q n hn => by
    rw [mul_assoc, ← hwc q n hn, Units.inv_mul_cancel_left]
    exact hn
  obtain ⟨q, ⟨e⟩⟩ := exists_linearEquiv_span_incl_unit_of_isSimpleModule hN w hw₁ hw₂ hwdec S hS
  obtain ⟨e'⟩ := nonempty_linearEquiv_span_mk_one_span_incl_unit hN (w q) (hwc q)
  exact ⟨e.trans e'.symm⟩

/-- Let `N` be a simple ring and `E` matrix units of `M` that commute with `N`, such that every
element of `M` is a combination of the `E i j` with coefficients in `N`. Then every irreducible
`N`-`M` sub-bimodule of a tensor power `M ⊗_N ⋯ ⊗_N M` is isomorphic to the right ideal
`E i₀ i₀ M`, for any index `i₀`. -/
theorem nonempty_linearEquiv_span_top_incl_matrixUnit_of_isSimpleModule (hN : IsSimpleRing N)
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcomm : ∀ i j, ∀ n ∈ N, E i j * n = n * E i j)
    (hdec : ∀ m : M, ∃ a : ι → ι → M, (∀ i j, a i j ∈ N) ∧ m = ∑ i, ∑ j, a i j * E i j)
    (i₀ : ι) {k : ℕ}
    (S : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N k))
    (hS : IsSimpleModule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S) :
    Nonempty (S ≃ₗ[↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
      ↥(Submodule.span (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) {incl N 0 (E i₀ i₀)})) := by
  obtain ⟨w, hwc, hwdec⟩ := exists_units_of_matrixUnits hmul hsum N hcomm hdec
  have hw₁ : ∀ q, ∀ n ∈ N, (↑(w q) : M) * n * ↑(w q)⁻¹ ∈ N := fun q n hn => by
    rw [hwc q n hn, mul_assoc, Units.mul_inv, mul_one]
    exact hn
  have hw₂ : ∀ q, ∀ n ∈ N, (↑(w q)⁻¹ : M) * n * ↑(w q) ∈ N := fun q n hn => by
    rw [mul_assoc, ← hwc q n hn, Units.inv_mul_cancel_left]
    exact hn
  obtain ⟨i, ⟨e⟩⟩ := exists_linearEquiv_of_isSimpleModule_top w hw₁ hw₂ hwdec
    (fun i => Submodule.span (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) {incl N 0 (E i i)})
    (fun i => isSimpleModule_span_top_incl_matrixUnit hN hmul hsum hcomm hdec i)
    (iSup_span_top_incl_matrixUnit hsum hcomm) S hS
  obtain ⟨e'⟩ := nonempty_linearEquiv_span_top_incl_matrixUnit hN hmul hsum hcomm hdec i i₀
  exact ⟨e.trans e'⟩

/-- Let `N` be a simple ring whose centre consists of the scalars, and `E` matrix units of `M`
such that `N` is the set of the elements of `M` that commute with all of them. Then the maps of
`N`-`N` bimodules from the right ideal `E i₀ i₀ M` to `N` form a space whose dimension is the
number of indices. -/
theorem finrank_linearMap_span_top_incl_matrixUnit (hN : IsSimpleRing N)
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcomm : ∀ i j, ∀ n ∈ N, E i j * n = n * E i j)
    (hmem : ∀ m : M, (∀ i j, E i j * m = m * E i j) → m ∈ N)
    (hcentre : ∀ z ∈ N, (∀ n ∈ N, z * n = n * z) → ∃ c : ℂ, z = c • (1 : M)) (i₀ : ι)
    (X : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 0))
    (hX : ∀ x, x ∈ X ↔
      x ∈ Submodule.span (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) {incl N 0 (E i₀ i₀)}) :
    Module.finrank ℂ (X →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ]
      ↥(Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {TensorPowerSucc.mk N 0 1})) = Fintype.card ι := by
  have hs := isSimpleModule_span_mk_one hN
  have hend := exists_eq_smul_id_of_span_incl_unit (N := N) (1 : Mˣ)
    (fun n hn => by simpa using hn) (fun n hn => by simpa using hn) hcentre
  rw [Units.val_one, incl_one] at hend
  have ht1 : ∀ j, ∀ p ∈ N, ∀ q ∈ N, ((1 : M) ⊗ₜ[ℂ] op (E i₀ j)) * (p ⊗ₜ[ℂ] op q) =
      (p ⊗ₜ[ℂ] op q) * ((1 : M) ⊗ₜ[ℂ] op (E i₀ j)) := fun j p _ q hq => by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul,
      ← op_mul, one_mul, mul_one, hcomm i₀ j q hq]
  have ht2 : ∀ j, ∀ p ∈ N, ∀ q ∈ N, (∑ k, E k i₀ ⊗ₜ[ℂ] op (E j k)) * (p ⊗ₜ[ℂ] op q) =
      (p ⊗ₜ[ℂ] op q) * ∑ k, E k i₀ ⊗ₜ[ℂ] op (E j k) := fun j p hp q hq => by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul,
      ← op_mul, hcomm k i₀ p hp, hcomm j k q hq]
  have hz1 : ∀ j (y : TensorPowerSucc N 0), zeroEquiv N
      (smulOfComm (N := N) N N 0 ((1 : M) ⊗ₜ[ℂ] op (E i₀ j)) (ht1 j) y) =
      zeroEquiv N y * E i₀ j := fun j y => by
    rw [smulOfComm_apply, zeroEquiv_tmul_smul, one_mul]
  have hz2 : ∀ j (x : TensorPowerSucc N 0), zeroEquiv N
      (smulOfComm (N := N) N N 0 (∑ k, E k i₀ ⊗ₜ[ℂ] op (E j k)) (ht2 j) x) =
      ∑ k, E k i₀ * zeroEquiv N x * E j k := fun j x => by
    rw [smulOfComm_apply, Finset.sum_smul, map_sum]
    exact Finset.sum_congr rfl fun k _ => zeroEquiv_tmul_smul N _ _ x
  have hXiff : ∀ x, x ∈ X ↔ ∃ m : M, zeroEquiv N x = E i₀ i₀ * m := by
    intro x
    rw [hX, mem_span_top_incl_iff (E i₀ i₀) (hcomm i₀ i₀)]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨m, by rw [← zeroEquiv_symm_apply, LinearEquiv.apply_symm_apply]⟩
    · rintro ⟨m, hm⟩
      exact ⟨m, by rw [← hm, ← zeroEquiv_symm_apply, LinearEquiv.symm_apply_apply]⟩
  have hinj : ∀ j, ∀ y ∈ Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {TensorPowerSucc.mk N 0 1},
      smulOfComm (N := N) N N 0 ((1 : M) ⊗ₜ[ℂ] op (E i₀ j)) (ht1 j) y ∈ X := by
    intro j y hy
    have hyN := (mem_span_mk_one_iff N N y).1 hy
    rw [hXiff]
    refine ⟨zeroEquiv N y * E i₀ j, ?_⟩
    rw [hz1, ← mul_assoc, hcomm i₀ i₀ _ hyN, mul_assoc, hmul, if_pos rfl]
  have hproj : ∀ j, ∀ x ∈ X,
      smulOfComm (N := N) N N 0 (∑ k, E k i₀ ⊗ₜ[ℂ] op (E j k)) (ht2 j) x ∈
        Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {TensorPowerSucc.mk N 0 1} := by
    intro j x _
    rw [mem_span_mk_one_iff, hz2]
    exact hmem _ fun a b => matrixUnit_mul_sum_mul_mul hmul (zeroEquiv N x) i₀ j a b
  refine finrank_linearMap_eq_card_of_comp_eq (K := ℂ) (isSimpleModule_iff_isAtom.1 hs).1 hend
    (fun j => (smulOfComm (N := N) N N 0 _ (ht1 j)).restrict (hinj j))
    (fun j => (smulOfComm (N := N) N N 0 _ (ht2 j)).restrict (hproj j)) ?_ ?_
  · intro i j
    refine LinearMap.ext fun y => Subtype.ext ((zeroEquiv N).injective ?_)
    have hyN := (mem_span_mk_one_iff N N y.1).1 y.2
    have h1 : zeroEquiv N (smulOfComm (N := N) N N 0 (∑ k, E k i₀ ⊗ₜ[ℂ] op (E i k)) (ht2 i)
        (smulOfComm (N := N) N N 0 ((1 : M) ⊗ₜ[ℂ] op (E i₀ j)) (ht1 j) y.1)) =
        if i = j then zeroEquiv N y.1 else 0 := by
      rw [hz2, hz1]
      have h2 : ∀ k ∈ Finset.univ, E k i₀ * (zeroEquiv N y.1 * E i₀ j) * E i k =
          if i = j then zeroEquiv N y.1 * E k k else 0 := by
        intro k _
        rw [← mul_assoc, hcomm k i₀ _ hyN, mul_assoc, mul_assoc, ← mul_assoc (E k i₀), hmul,
          if_pos rfl, hmul]
        by_cases hij : i = j
        · rw [if_pos hij.symm, if_pos hij]
        · rw [if_neg (fun h => hij h.symm), if_neg hij, mul_zero]
      rw [Finset.sum_congr rfl h2]
      by_cases hij : i = j
      · simp only [if_pos hij]
        rw [← Finset.mul_sum, hsum, mul_one]
      · simp only [if_neg hij]
        exact Finset.sum_const_zero
    by_cases hij : i = j
    · rw [if_pos hij] at h1
      rw [if_pos hij]
      exact h1
    · rw [if_neg hij] at h1
      rw [if_neg hij]
      exact h1.trans (map_zero _).symm
  · intro x
    apply Subtype.ext
    apply (zeroEquiv N).injective
    obtain ⟨m, hm⟩ := (hXiff x.1).1 x.2
    have h1 : ∀ j ∈ Finset.univ, zeroEquiv N
        (smulOfComm (N := N) N N 0 ((1 : M) ⊗ₜ[ℂ] op (E i₀ j)) (ht1 j)
          (smulOfComm (N := N) N N 0 (∑ k, E k i₀ ⊗ₜ[ℂ] op (E j k)) (ht2 j) x.1)) =
        E i₀ i₀ * m * E j j := by
      intro j _
      rw [hz1, hz2, hm, Finset.sum_mul]
      have h2 : ∀ k ∈ Finset.univ, E k i₀ * (E i₀ i₀ * m) * E j k * E i₀ j =
          if k = i₀ then E i₀ i₀ * m * E j j else 0 := by
        intro k _
        rw [mul_assoc, hmul]
        by_cases hk : k = i₀
        · subst hk
          rw [if_pos rfl, if_pos rfl, ← mul_assoc, hmul, if_pos rfl]
        · rw [if_neg hk, if_neg hk, mul_zero]
      rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' Finset.univ i₀, if_pos (Finset.mem_univ _)]
    have h3 : zeroEquiv N ((∑ j, (smulOfComm (N := N) N N 0 ((1 : M) ⊗ₜ[ℂ] op (E i₀ j))
        (ht1 j)).restrict (hinj j) ((smulOfComm (N := N) N N 0 (∑ k, E k i₀ ⊗ₜ[ℂ] op (E j k))
          (ht2 j)).restrict (hproj j) x) : X) : TensorPowerSucc N 0) =
        ∑ j, zeroEquiv N (smulOfComm (N := N) N N 0 ((1 : M) ⊗ₜ[ℂ] op (E i₀ j)) (ht1 j)
          (smulOfComm (N := N) N N 0 (∑ k, E k i₀ ⊗ₜ[ℂ] op (E j k)) (ht2 j) x.1)) := by
      rw [Submodule.coe_sum, map_sum]
      rfl
    rw [h3, Finset.sum_congr rfl h1, ← Finset.mul_sum, hsum, mul_one, hm]

end Amplified

end Subfactor
