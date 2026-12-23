import Canon.Lemmas.ZPlusRing.Examples
import Canon.RingTheory.ZPlusRing
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Lemmas on `ℤ₊`-rings and based rings

Lemmas about the notions of `Canon.RingTheory.ZPlusRing`.

* `ZPlusRingB`: the map `τ`, the identity of a based ring as the sum of the basis elements
  occurring in it, the cyclic symmetry of the structure constants, uniqueness of the involution.
* `StructureConstants`: the notions for the ring defined by a table of structure constants.
* `IsBasedRingIso`: isomorphisms of rings with distinguished sets of elements.
-/

section General

/-!
## Basic theory of `ℤ₊`-rings and based rings

For a ring `A` with a `ℤ`-basis `b` and the notions of `Canon.RingTheory.ZPlusRing`, this file
proves the first results of Etingof–Gelaki–Nikshych–Ostrik, Section 3.1:

* `ZPlusRingB.tau_basis`: formula (3.1) for `τ` on the basis.
* `ZPlusRingB.tau_basis_mul`: `τ (b j * x)` is the coordinate of `x` at `j*`.
* `ZPlusRingB.tau_mul_comm`: `τ (x * y) = τ (y * x)` in a based ring.
* `ZPlusRingB.repr_one_eq`, `ZPlusRingB.one_eq_finsum`: Proposition 3.1.4, the identity of a
  based ring is the sum of the basis elements that occur in it.
* `ZPlusRingB.repr_mul_star_cyclic`: Proposition 3.1.6, the structure constants `c i j (k*)`
  are invariant under cyclic permutations.
* `ZPlusRingB.star_unique`: Exercise 3.1.5 (ii), a `ℤ₊`-ring has at most one involution
  making it a based ring.
* `ZPlusRingB.basis_mul_self_of_mem_unitIndices`,
  `ZPlusRingB.basis_mul_basis_eq_zero_of_mem_unitIndices`,
  `ZPlusRingB.star_eq_self_of_mem_unitIndices`: Exercise 3.1.5 (i), the basis elements
  occurring in the identity are orthogonal idempotents, fixed by the involution.
* `ZPlusRingB.sum_basis_mul_mul_star_comm`: Proposition 3.1.8, the elements
  `∑ i, b i * x * b (i*)` of a based ring of finite rank are central.

The involution is passed as a function `star` with the clauses of `IsBasedRing` as
hypotheses, so that the lemmas apply to any involution obtained from `IsBasedRing b`.
-/

open Module

namespace ZPlusRingB

variable {ι A : Type*} [Ring A] {b : Basis ι ℤ A}

/-- An index occurs in the identity when the coordinate of `1` at it is not zero. -/
theorem mem_unitIndices {i : ι} : i ∈ unitIndices b ↔ b.repr 1 i ≠ 0 :=
  Iff.rfl

/-- The map `τ` is the linear map determined by the indicator of the indices occurring in the
identity. -/
theorem tau_apply (b : Basis ι ℤ A) (x : A) :
    tau b x = b.constr ℤ ((unitIndices b).indicator fun _ => (1 : ℤ)) x :=
  rfl

/-- Formula (3.1): `τ (b i)` is `1` when `i` occurs in the identity and `0` otherwise. -/
theorem tau_basis (b : Basis ι ℤ A) (i : ι) [Decidable (i ∈ unitIndices b)] :
    tau b (b i) = if i ∈ unitIndices b then 1 else 0 := by
  rw [tau_apply, Basis.constr_basis, Set.indicator_apply]

/-- Two additive maps to `ℤ` that agree on the basis are equal. -/
theorem addMonoidHom_ext_int (b : Basis ι ℤ A) {f g : A →+ ℤ} (h : ∀ i, f (b i) = g (b i))
    (x : A) : f x = g x := by
  have : f.toIntLinearMap = g.toIntLinearMap := b.ext fun i => h i
  exact congrArg (fun F : A →ₗ[ℤ] ℤ => F x) this

/-- In a `ℤ₊`-ring, if `k` occurs in the identity then `b i * b k` has no coordinate outside
`i`. -/
theorem repr_basis_mul_of_mem_unitIndices (hb : IsZPlusRing b) {k : ι} (hk : k ∈ unitIndices b)
    {i m : ι} (hm : m ≠ i) : b.repr (b i * b k) m = 0 := by
  classical
  have e : b i = ∑ l ∈ (b.repr 1).support, b.repr 1 l • (b i * b l) := by
    conv_lhs => rw [← mul_one (b i), ← b.linearCombination_repr 1,
      Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_smul_comm _ _ _
  have h : ∑ l ∈ (b.repr 1).support, b.repr 1 l * b.repr (b i * b l) m = 0 := by
    have := congrArg (fun y => b.repr y m) e
    simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_zsmul, Finsupp.smul_apply,
      smul_eq_mul, Basis.repr_self, Finsupp.single_apply, if_neg (Ne.symm hm)] at this
    exact this.symm
  rw [Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_nonneg (hb.2 l) (hb.1 i l m)] at h
  have hk' : k ∈ (b.repr 1).support := Finsupp.mem_support_iff.2 hk
  rcases mul_eq_zero.1 (h k hk') with h0 | h0
  · exact absurd h0 hk
  · exact h0

/-- In a `ℤ₊`-ring, if `k` occurs in the identity then `b k * b j` has no coordinate outside
`j`. -/
theorem repr_mul_basis_of_mem_unitIndices (hb : IsZPlusRing b) {k : ι} (hk : k ∈ unitIndices b)
    {j m : ι} (hm : m ≠ j) : b.repr (b k * b j) m = 0 := by
  classical
  have e : b j = ∑ l ∈ (b.repr 1).support, b.repr 1 l • (b l * b j) := by
    conv_lhs => rw [← one_mul (b j), ← b.linearCombination_repr 1,
      Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => smul_mul_assoc _ _ _
  have h : ∑ l ∈ (b.repr 1).support, b.repr 1 l * b.repr (b l * b j) m = 0 := by
    have := congrArg (fun y => b.repr y m) e
    simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_zsmul, Finsupp.smul_apply,
      smul_eq_mul, Basis.repr_self, Finsupp.single_apply, if_neg (Ne.symm hm)] at this
    exact this.symm
  rw [Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_nonneg (hb.2 l) (hb.1 l j m)] at h
  have hk' : k ∈ (b.repr 1).support := Finsupp.mem_support_iff.2 hk
  rcases mul_eq_zero.1 (h k hk') with h0 | h0
  · exact absurd h0 hk
  · exact h0

/-- **Exercise 3.1.5 (i)**: in a `ℤ₊`-ring two different basis elements occurring in the
identity have product zero. -/
theorem basis_mul_basis_eq_zero_of_mem_unitIndices (hb : IsZPlusRing b) {i j : ι}
    (hi : i ∈ unitIndices b) (hj : j ∈ unitIndices b) (hij : i ≠ j) : b i * b j = 0 := by
  apply b.repr.injective
  ext m
  rw [map_zero, Finsupp.zero_apply]
  by_cases hm : m = i
  · exact repr_mul_basis_of_mem_unitIndices hb hi (hm ▸ hij)
  · exact repr_basis_mul_of_mem_unitIndices hb hj hm

/-- **Exercise 3.1.5 (i)**: in a `ℤ₊`-ring a basis element occurring in the identity is
idempotent. -/
theorem basis_mul_self_of_mem_unitIndices (hb : IsZPlusRing b) {i : ι}
    (hi : i ∈ unitIndices b) : b i * b i = b i := by
  classical
  have e : b i = b.repr 1 i • (b i * b i) := by
    conv_lhs => rw [← mul_one (b i), ← b.linearCombination_repr 1,
      Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
    rw [Finset.sum_eq_single i]
    · exact mul_smul_comm _ _ _
    · intro l hl hli
      rw [mul_smul_comm, basis_mul_basis_eq_zero_of_mem_unitIndices hb hi
        (Finsupp.mem_support_iff.1 hl) (Ne.symm hli), smul_zero]
    · intro h
      exact absurd (Finsupp.mem_support_iff.2 hi) h
  have h1 : b.repr 1 i * b.repr (b i * b i) i = 1 := by
    have := congrArg (fun y => b.repr y i) e
    simp only [map_zsmul, Finsupp.smul_apply, smul_eq_mul, Basis.repr_self,
      Finsupp.single_eq_same] at this
    exact this.symm
  have h2 : b.repr (b i * b i) i = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1 with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · have := hb.1 i i i
      omega
  apply b.repr.injective
  ext m
  by_cases hm : m = i
  · rw [hm, h2, Basis.repr_self, Finsupp.single_eq_same]
  · rw [repr_basis_mul_of_mem_unitIndices hb hi hm, Basis.repr_self,
      Finsupp.single_eq_of_ne hm]

section Based

variable {star : ι → ι}

/-- Formula (3.2) in one line: `τ (b i * b j)` is `1` when `i = j*` and `0` otherwise. -/
theorem tau_basis_mul_basis [DecidableEq ι]
    (h1 : ∀ j, tau b (b (star j) * b j) = 1)
    (h0 : ∀ i j, i ≠ star j → tau b (b i * b j) = 0) (i j : ι) :
    tau b (b i * b j) = if i = star j then 1 else 0 := by
  split_ifs with h
  · rw [h, h1]
  · exact h0 i j h

/-- In a based ring `τ (b j * x)` is the coordinate of `x` at `j*`. -/
theorem tau_basis_mul (hinv : Function.Involutive star)
    (h1 : ∀ j, tau b (b (star j) * b j) = 1)
    (h0 : ∀ i j, i ≠ star j → tau b (b i * b j) = 0) (j : ι) (x : A) :
    tau b (b j * x) = b.repr x (star j) := by
  classical
  have key : (tau b).toIntLinearMap.comp (LinearMap.mul ℤ A (b j)) =
      (Finsupp.lapply (star j)).comp b.repr.toLinearMap := by
    refine b.ext fun i => ?_
    simp only [LinearMap.comp_apply, LinearMap.mul_apply', AddMonoidHom.coe_toIntLinearMap,
      LinearEquiv.coe_coe, Basis.repr_self, Finsupp.lapply_apply, Finsupp.single_apply]
    rw [tau_basis_mul_basis h1 h0]
    by_cases h : j = star i
    · rw [if_pos h, if_pos (by rw [h, hinv i])]
    · rw [if_neg h, if_neg (fun e => h (by rw [e, hinv j]))]
  exact congrArg (fun F : A →ₗ[ℤ] ℤ => F x) key

/-- In a based ring `τ (x * y) = τ (y * x)`. -/
theorem tau_mul_comm (hinv : Function.Involutive star)
    (h1 : ∀ j, tau b (b (star j) * b j) = 1)
    (h0 : ∀ i j, i ≠ star j → tau b (b i * b j) = 0) (x y : A) :
    tau b (x * y) = tau b (y * x) := by
  classical
  have key : (LinearMap.mul ℤ A).compr₂ (tau b).toIntLinearMap =
      ((LinearMap.mul ℤ A).flip).compr₂ (tau b).toIntLinearMap := by
    refine b.ext fun i => b.ext fun j => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.flip_apply,
      AddMonoidHom.coe_toIntLinearMap]
    rw [tau_basis_mul_basis h1 h0, tau_basis_mul_basis h1 h0]
    by_cases h : i = star j
    · rw [if_pos h, if_pos (by rw [h, hinv j])]
    · rw [if_neg h, if_neg (fun e => h (by rw [e, hinv i]))]
  have := congrArg (fun F : A →ₗ[ℤ] A →ₗ[ℤ] ℤ => F x y) key
  simpa using this

/-- The additive map induced by an involution of the index set is an involution. -/
theorem constr_star_constr_star (hinv : Function.Involutive star) (x : A) :
    b.constr ℤ (fun i => b (star i)) (b.constr ℤ (fun i => b (star i)) x) = x := by
  have key : (b.constr ℤ (fun i => b (star i))).comp (b.constr ℤ (fun i => b (star i))) =
      LinearMap.id := by
    refine b.ext fun i => ?_
    simp [Basis.constr_basis, hinv i]
  exact congrArg (fun F : A →ₗ[ℤ] A => F x) key

/-- The additive map induced by the involution of a based ring fixes the identity. -/
theorem constr_star_one (hinv : Function.Involutive star)
    (hanti : ∀ x y : A, b.constr ℤ (fun i => b (star i)) (x * y) =
      b.constr ℤ (fun i => b (star i)) y * b.constr ℤ (fun i => b (star i)) x) :
    b.constr ℤ (fun i => b (star i)) 1 = 1 := by
  have h : ∀ x : A, b.constr ℤ (fun i => b (star i)) 1 * x = x := fun x => by
    conv_lhs => rw [← constr_star_constr_star hinv x, ← hanti, mul_one]
    exact constr_star_constr_star hinv x
  simpa using h 1

/-- The coordinate at `i*` of the image of `x` under the map induced by the involution is the
coordinate of `x` at `i`. -/
theorem repr_constr_star (hinv : Function.Involutive star) (x : A) (i : ι) :
    b.repr (b.constr ℤ (fun i => b (star i)) x) (star i) = b.repr x i := by
  classical
  have key : ((Finsupp.lapply (star i)).comp b.repr.toLinearMap).comp
      (b.constr ℤ (fun i => b (star i))) = (Finsupp.lapply i).comp b.repr.toLinearMap := by
    refine b.ext fun k => ?_
    simp only [LinearMap.comp_apply, Basis.constr_basis, LinearEquiv.coe_coe, Basis.repr_self,
      Finsupp.lapply_apply, Finsupp.single_apply]
    by_cases h : k = i
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg (fun e => h (hinv.injective e))]
  exact congrArg (fun F : A →ₗ[ℤ] ℤ => F x) key

/-- In a based ring the coordinates of the identity are invariant under the involution. -/
theorem repr_one_star (hinv : Function.Involutive star)
    (hanti : ∀ x y : A, b.constr ℤ (fun i => b (star i)) (x * y) =
      b.constr ℤ (fun i => b (star i)) y * b.constr ℤ (fun i => b (star i)) x) (i : ι) :
    b.repr 1 (star i) = b.repr 1 i := by
  have h := repr_constr_star (b := b) hinv 1 i
  rwa [constr_star_one hinv hanti] at h

/-- **Proposition 3.1.4**, on coordinates: in a based ring the coordinates of the identity are
`1` at the indices occurring in it (and `0` elsewhere). -/
theorem repr_one_eq (hinv : Function.Involutive star)
    (hanti : ∀ x y : A, b.constr ℤ (fun i => b (star i)) (x * y) =
      b.constr ℤ (fun i => b (star i)) y * b.constr ℤ (fun i => b (star i)) x)
    (h1 : ∀ j, tau b (b (star j) * b j) = 1)
    (h0 : ∀ i j, i ≠ star j → tau b (b i * b j) = 0) (i : ι)
    [Decidable (i ∈ unitIndices b)] :
    b.repr 1 i = if i ∈ unitIndices b then 1 else 0 := by
  have h := tau_basis_mul hinv h1 h0 i 1
  rw [mul_one, tau_basis, repr_one_star hinv hanti] at h
  exact h.symm

/-- **Proposition 3.1.4**: in a based ring the identity is the sum of the basis elements
that occur in it. -/
theorem one_eq_finsum (hinv : Function.Involutive star)
    (hanti : ∀ x y : A, b.constr ℤ (fun i => b (star i)) (x * y) =
      b.constr ℤ (fun i => b (star i)) y * b.constr ℤ (fun i => b (star i)) x)
    (h1 : ∀ j, tau b (b (star j) * b j) = 1)
    (h0 : ∀ i j, i ≠ star j → tau b (b i * b j) = 0) :
    (1 : A) = ∑ᶠ i ∈ unitIndices b, b i := by
  classical
  rw [finsum_mem_eq_sum_of_subset (s := unitIndices b) (t := (b.repr 1).support)]
  · conv_lhs => rw [← b.linearCombination_repr 1, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [repr_one_eq hinv hanti h1 h0 i, if_pos (by simpa [mem_unitIndices] using hi), one_smul]
  · intro i hi
    have hi' : i ∈ unitIndices b := hi.1
    simpa [mem_unitIndices] using hi'
  · intro i hi
    exact (Finsupp.mem_support_iff.1 hi)

/-- In a based ring the structure constant `c i j k` is `τ (b (k*) * (b i * b j))`. -/
theorem repr_mul_eq_tau (hinv : Function.Involutive star)
    (h1 : ∀ j, tau b (b (star j) * b j) = 1)
    (h0 : ∀ i j, i ≠ star j → tau b (b i * b j) = 0) (i j k : ι) :
    b.repr (b i * b j) k = tau b (b (star k) * (b i * b j)) := by
  rw [tau_basis_mul hinv h1 h0, hinv k]

/-- **Proposition 3.1.6**: in a based ring the structure constant `c i j (k*)` is invariant
under cyclic permutations of `i, j, k`. -/
theorem repr_mul_star_cyclic (hinv : Function.Involutive star)
    (h1 : ∀ j, tau b (b (star j) * b j) = 1)
    (h0 : ∀ i j, i ≠ star j → tau b (b i * b j) = 0) (i j k : ι) :
    b.repr (b i * b j) (star k) = b.repr (b j * b k) (star i) := by
  rw [repr_mul_eq_tau hinv h1 h0, repr_mul_eq_tau hinv h1 h0, hinv k, hinv i,
    tau_mul_comm hinv h1 h0 (b k) (b i * b j), mul_assoc]

/-- **Exercise 3.1.5 (ii)**: the involution of a based ring is determined by formula (3.2),
so a `ℤ₊`-ring has at most one. -/
theorem star_unique {star' : ι → ι}
    (h1 : ∀ j, tau b (b (star j) * b j) = 1)
    (h0' : ∀ i j, i ≠ star' j → tau b (b i * b j) = 0) : star = star' := by
  funext j
  by_contra h
  have := h0' (star j) j h
  rw [h1] at this
  exact one_ne_zero this

/-- **Exercise 3.1.5 (i)**: in a based ring the involution fixes the indices occurring in the
identity. -/
theorem star_eq_self_of_mem_unitIndices (hb : IsZPlusRing b)
    (h0 : ∀ i j, i ≠ star j → tau b (b i * b j) = 0) {i : ι} (hi : i ∈ unitIndices b) :
    star i = i := by
  classical
  by_contra h
  have := h0 i i (Ne.symm h)
  rw [basis_mul_self_of_mem_unitIndices hb hi, tau_basis, if_pos hi] at this
  exact one_ne_zero this

/-- **Proposition 3.1.8**: in a based ring of finite rank the element
`∑ i, b i * x * b (i*)` is central. -/
theorem sum_basis_mul_mul_star_comm [Fintype ι] (hinv : Function.Involutive star)
    (h1 : ∀ j, tau b (b (star j) * b j) = 1)
    (h0 : ∀ i j, i ≠ star j → tau b (b i * b j) = 0) (x y : A) :
    y * ∑ i, b i * x * b (star i) = (∑ i, b i * x * b (star i)) * y := by
  classical
  have key : LinearMap.mulRight ℤ (∑ i, b i * x * b (star i)) =
      LinearMap.mulLeft ℤ (∑ i, b i * x * b (star i)) := by
    refine b.ext fun j => ?_
    rw [LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
    have hL : b j * ∑ i, b i * x * b (star i) =
        ∑ i, ∑ k, b.repr (b j * b i) k • (b k * x * b (star i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ← mul_assoc]
      conv_lhs => rw [← b.sum_repr (b j * b i)]
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [smul_mul_assoc, smul_mul_assoc]
    have hR : (∑ i, b i * x * b (star i)) * b j =
        ∑ k, ∑ i, b.repr (b (star k) * b j) (star i) • (b k * x * b (star i)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc]
      conv_lhs => rw [← b.sum_repr (b (star k) * b j)]
      rw [Finset.mul_sum, ← Equiv.sum_comp hinv.toPerm]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Function.Involutive.coe_toPerm, mul_smul_comm]
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    have h := repr_mul_star_cyclic hinv h1 h0 (star k) j i
    rw [hinv k] at h
    rw [h]
  exact congrArg (fun F : A →ₗ[ℤ] A => F y) key

/-- In a based ring the structure constants satisfy `c (i*) j k = c i k j`: left multiplication
by `b (i*)` is the transpose of left multiplication by `b i`. -/
theorem repr_star_mul (hinv : Function.Involutive star)
    (hanti : ∀ x y : A, b.constr ℤ (fun i => b (star i)) (x * y) =
      b.constr ℤ (fun i => b (star i)) y * b.constr ℤ (fun i => b (star i)) x)
    (h1 : ∀ j, tau b (b (star j) * b j) = 1)
    (h0 : ∀ i j, i ≠ star j → tau b (b i * b j) = 0) (i j k : ι) :
    b.repr (b (star i) * b j) k = b.repr (b i * b k) j := by
  have hanti' : ∀ p q r : ι, b.repr (b (star q) * b (star p)) (star r) = b.repr (b p * b q) r :=
    fun p q r => by
      have h := repr_constr_star (b := b) hinv (b p * b q) r
      rwa [hanti, Basis.constr_basis, Basis.constr_basis] at h
  have e1 : b.repr (b (star i) * b j) k = b.repr (b j * b (star k)) i := by
    have h := repr_mul_star_cyclic hinv h1 h0 (star i) j (star k)
    rwa [hinv k, hinv i] at h
  have e2 : b.repr (b j * b (star k)) i = b.repr (b k * b (star j)) (star i) := by
    have h := hanti' j (star k) i
    rw [hinv k] at h
    exact h.symm
  have e3 : b.repr (b i * b k) j = b.repr (b k * b (star j)) (star i) := by
    have h := repr_mul_star_cyclic hinv h1 h0 i k (star j)
    rwa [hinv j] at h
  rw [e1, e2, e3]

/-- In a based ring with a finite basis the integer matrix of left multiplication by `b (i*)`
is the transpose of that of `b i`. -/
theorem leftMulMatrix_star [Fintype ι] [DecidableEq ι] (hinv : Function.Involutive star)
    (hanti : ∀ x y : A, b.constr ℤ (fun i => b (star i)) (x * y) =
      b.constr ℤ (fun i => b (star i)) y * b.constr ℤ (fun i => b (star i)) x)
    (h1 : ∀ j, tau b (b (star j) * b j) = 1)
    (h0 : ∀ i j, i ≠ star j → tau b (b i * b j) = 0) (i : ι) :
    Algebra.leftMulMatrix b (b (star i)) = (Algebra.leftMulMatrix b (b i)).transpose := by
  ext k j
  rw [Matrix.transpose_apply, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    repr_star_mul hinv hanti h1 h0]

end Based

end ZPlusRingB

/-- A basis with a product `b i * b j` whose value under `τ` is neither `0` nor `1` is not
the basis of a based ring. -/
theorem not_isBasedRing_of_tau {ι A : Type*} [Ring A] (b : Module.Basis ι ℤ A) (i j : ι)
    (h0 : ZPlusRingB.tau b (b i * b j) ≠ 0) (h1 : ZPlusRingB.tau b (b i * b j) ≠ 1) :
    ¬ IsBasedRing b := by
  rintro ⟨-, star, -, -, hs1, hs0⟩
  by_cases h : i = star j
  · exact h1 (h ▸ hs1 j)
  · exact h0 (hs0 i j h)

end General

section Table

/-!
## `ℤ₊`-rings given by structure constants

For the ring `D.Carrier` with basis `D.basis` built from a table `D : StructureConstants ι`,
the notions of `Canon.RingTheory.ZPlusRing` are read off from the table: the basis is a
`ℤ₊`-basis when the table has entries `≥ 0`, the map `τ` adds the coordinates at the indices
where the identity has a non-zero coordinate, and an involution of the index set makes the
ring a based ring when the table satisfies three finite conditions.
-/

open Module

namespace StructureConstants

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : StructureConstants ι)

/-- The basis of a ring given by structure constants is a `ℤ₊`-basis exactly when the
constants are `≥ 0`. -/
theorem isZPlusBasis_basis_iff : IsZPlusBasis D.basis ↔ ∀ i j k, 0 ≤ D.c i j k := by
  unfold IsZPlusBasis
  simp only [repr_basis_mul_basis]

/-- A ring given by structure constants is a `ℤ₊`-ring exactly when the constants and the
coordinates of the identity are `≥ 0`. -/
theorem isZPlusRing_basis_iff :
    IsZPlusRing D.basis ↔ (∀ i j k, 0 ≤ D.c i j k) ∧ ∀ i, 0 ≤ D.u i := by
  unfold IsZPlusRing
  rw [isZPlusBasis_basis_iff]
  simp only [repr_one]

/-- For a ring given by structure constants, `τ x` is the sum of the coordinates of `x` at
the indices where the identity has a non-zero coordinate. -/
theorem tau_basis_apply (x : D.Carrier) :
    ZPlusRingB.tau D.basis x = ∑ k, if D.u k = 0 then 0 else x k := by
  classical
  rw [ZPlusRingB.tau_apply, Basis.constr_apply_fintype]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Basis.equivFun_apply, basis_repr, Set.indicator_apply]
  by_cases h : D.u k = 0
  · rw [if_pos h, if_neg (fun hk : k ∈ ZPlusRingB.unitIndices D.basis => hk h), smul_zero]
  · rw [if_neg h, if_pos (show k ∈ ZPlusRingB.unitIndices D.basis from h), smul_eq_mul, mul_one]

/-- For a ring given by structure constants, `τ (b i * b j)` is the sum of the constants
`c i j k` over the indices `k` where the identity has a non-zero coordinate. -/
theorem tau_basis_mul_basis (i j : ι) :
    ZPlusRingB.tau D.basis (D.basis i * D.basis j) = ∑ k, if D.u k = 0 then 0 else D.c i j k := by
  rw [tau_basis_apply]
  simp only [basis_mul_basis]

/-- A ring given by structure constants `≥ 0` is a based ring as soon as an involution
`star` of the index set satisfies `c i j k = c (star j) (star i) (star k)` and
`τ (b i * b j) = 1` or `0` according to whether `i = star j` or not. -/
theorem isBasedRing_basis (star : ι → ι) (hc : ∀ i j k, 0 ≤ D.c i j k) (hu : ∀ i, 0 ≤ D.u i)
    (hinv : ∀ i, star (star i) = i)
    (hanti : ∀ i j k, D.c i j k = D.c (star j) (star i) (star k))
    (hτ : ∀ i j, (∑ k, if D.u k = 0 then 0 else D.c i j k) = if i = star j then 1 else 0) :
    IsBasedRing D.basis := by
  refine ⟨D.isZPlusRing_basis_iff.2 ⟨hc, hu⟩, star, hinv, ?_, fun j => ?_, fun i j h => ?_⟩
  · refine D.basis.map_mul_rev_of_basis _ fun i j => ?_
    rw [Basis.constr_basis, Basis.constr_basis]
    refine D.ext fun k => ?_
    have h := ZPlusRingB.repr_constr_star (b := D.basis) hinv (D.basis i * D.basis j) (star k)
    rw [hinv k, basis_repr, basis_repr] at h
    rw [h, basis_mul_basis, basis_mul_basis, hanti i j (star k), hinv k]
  · rw [tau_basis_mul_basis, hτ, if_pos rfl]
  · rw [tau_basis_mul_basis, hτ, if_neg h]

end StructureConstants

end Table

section Iso

/-!
## Isomorphisms of based rings

Basic facts on `IsBasedRingIso`: the identity, inverses and composites of isomorphisms of
based rings are isomorphisms of based rings, and for two bases given as families an
isomorphism of based rings is a ring isomorphism that matches the basis elements along a
bijection of the index sets, which then preserves the structure constants and the map `τ` and
carries `ℤ₊`-rings to `ℤ₊`-rings and based rings to based rings.
-/

open Module

variable {A A' A'' : Type*} [Ring A] [Ring A'] [Ring A'']

/-- The identity is an isomorphism of based rings. -/
theorem IsBasedRingIso.refl (S : Set A) : IsBasedRingIso S S (RingEquiv.refl A) :=
  Set.image_id S

/-- The inverse of an isomorphism of based rings is an isomorphism of based rings. -/
theorem IsBasedRingIso.symm {S : Set A} {S' : Set A'} {e : A ≃+* A'}
    (h : IsBasedRingIso S S' e) : IsBasedRingIso S' S e.symm := by
  unfold IsBasedRingIso at h ⊢
  rw [← h]
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨e x, ⟨x, hx, rfl⟩, by simp⟩

/-- The composite of two isomorphisms of based rings is an isomorphism of based rings. -/
theorem IsBasedRingIso.trans {S : Set A} {S' : Set A'} {S'' : Set A''} {e : A ≃+* A'}
    {e' : A' ≃+* A''} (h : IsBasedRingIso S S' e) (h' : IsBasedRingIso S' S'' e') :
    IsBasedRingIso S S'' (e.trans e') := by
  unfold IsBasedRingIso at h h' ⊢
  rw [← h', ← h, ← Set.image_comp]
  rfl

/-- For bases given as families, an isomorphism of based rings is a ring isomorphism that
matches the basis elements along a bijection of the index sets. -/
theorem isBasedRingIso_range_iff {ι ι' : Type*} (b : Basis ι ℤ A) (b' : Basis ι' ℤ A')
    (e : A ≃+* A') :
    IsBasedRingIso (Set.range b) (Set.range b') e ↔ ∃ σ : ι ≃ ι', ∀ i, e (b i) = b' (σ i) := by
  constructor
  · intro h
    have hmem : ∀ i, ∃ i', b' i' = e (b i) := fun i => by
      have : e (b i) ∈ Set.range b' := h ▸ Set.mem_image_of_mem e (Set.mem_range_self i)
      exact this
    choose f hf using hmem
    have hinj : Function.Injective f := fun i j hij => by
      have : e (b i) = e (b j) := by rw [← hf i, ← hf j, hij]
      exact b.injective (e.injective this)
    have hsurj : Function.Surjective f := fun i' => by
      have : b' i' ∈ e '' Set.range b := h ▸ Set.mem_range_self i'
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := this
      exact ⟨i, b'.injective ((hf i).trans hi)⟩
    exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun i => (hf i).symm⟩
  · rintro ⟨σ, hσ⟩
    unfold IsBasedRingIso
    ext y
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨σ i, (hσ i).symm⟩
    · rintro ⟨i', rfl⟩
      exact ⟨b (σ.symm i'), Set.mem_range_self _, by rw [hσ, Equiv.apply_symm_apply]⟩

/-- A ring isomorphism that matches two bases along a bijection of the index sets matches the
coordinates. -/
theorem repr_ringEquiv_apply {ι ι' : Type*} (b : Basis ι ℤ A) (b' : Basis ι' ℤ A')
    (e : A ≃+* A') (σ : ι ≃ ι') (hσ : ∀ i, e (b i) = b' (σ i)) (x : A) (k : ι) :
    b'.repr (e x) (σ k) = b.repr x k := by
  classical
  have key : ((Finsupp.lapply (σ k)).comp b'.repr.toLinearMap).comp
      e.toAddMonoidHom.toIntLinearMap = (Finsupp.lapply k).comp b.repr.toLinearMap := by
    refine b.ext fun i => ?_
    change b'.repr (e (b i)) (σ k) = b.repr (b i) k
    rw [hσ, Basis.repr_self, Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  exact congrArg (fun F : A →ₗ[ℤ] ℤ => F x) key

/-- A ring isomorphism that matches two bases along a bijection of the index sets preserves
the structure constants. -/
theorem repr_mul_ringEquiv {ι ι' : Type*} (b : Basis ι ℤ A) (b' : Basis ι' ℤ A')
    (e : A ≃+* A') (σ : ι ≃ ι') (hσ : ∀ i, e (b i) = b' (σ i)) (i j k : ι) :
    b'.repr (b' (σ i) * b' (σ j)) (σ k) = b.repr (b i * b j) k := by
  rw [← hσ, ← hσ, ← map_mul, repr_ringEquiv_apply b b' e σ hσ]

/-- A ring isomorphism that matches two bases along a bijection of the index sets matches the
maps `τ`. -/
theorem ZPlusRingB.tau_ringEquiv {ι ι' : Type*} (b : Basis ι ℤ A) (b' : Basis ι' ℤ A')
    (e : A ≃+* A') (σ : ι ≃ ι') (hσ : ∀ i, e (b i) = b' (σ i)) (x : A) :
    ZPlusRingB.tau b' (e x) = ZPlusRingB.tau b x := by
  classical
  refine ZPlusRingB.addMonoidHom_ext_int b
    (f := (ZPlusRingB.tau b').comp e.toAddMonoidHom) (g := ZPlusRingB.tau b) (fun i => ?_) x
  change ZPlusRingB.tau b' (e (b i)) = ZPlusRingB.tau b (b i)
  rw [hσ, ZPlusRingB.tau_basis, ZPlusRingB.tau_basis]
  have h : σ i ∈ ZPlusRingB.unitIndices b' ↔ i ∈ ZPlusRingB.unitIndices b := by
    rw [ZPlusRingB.mem_unitIndices, ZPlusRingB.mem_unitIndices, ← map_one e,
      repr_ringEquiv_apply b b' e σ hσ]
  simp only [h]

/-- A `ℤ₊`-ring structure passes along a ring isomorphism that matches the bases. -/
theorem IsZPlusRing.of_ringEquiv {ι ι' : Type*} {b : Basis ι ℤ A} (h : IsZPlusRing b)
    (b' : Basis ι' ℤ A') (e : A ≃+* A') (σ : ι ≃ ι') (hσ : ∀ i, e (b i) = b' (σ i)) :
    IsZPlusRing b' := by
  refine ⟨fun i' j' k' => ?_, fun k' => ?_⟩
  · obtain ⟨i, rfl⟩ := σ.surjective i'
    obtain ⟨j, rfl⟩ := σ.surjective j'
    obtain ⟨k, rfl⟩ := σ.surjective k'
    rw [repr_mul_ringEquiv b b' e σ hσ]
    exact h.1 i j k
  · obtain ⟨k, rfl⟩ := σ.surjective k'
    rw [← map_one e, repr_ringEquiv_apply b b' e σ hσ]
    exact h.2 k

/-- A based ring structure passes along a ring isomorphism that matches the bases. -/
theorem IsBasedRing.of_ringEquiv {ι ι' : Type*} {b : Basis ι ℤ A} (h : IsBasedRing b)
    (b' : Basis ι' ℤ A') (e : A ≃+* A') (σ : ι ≃ ι') (hσ : ∀ i, e (b i) = b' (σ i)) :
    IsBasedRing b' := by
  obtain ⟨hz, star, hinv, hanti, h1, h0⟩ := h
  have hσ' : ∀ i', b' i' = e (b (σ.symm i')) := fun i' => by rw [hσ, Equiv.apply_symm_apply]
  have hc : ∀ x : A, b'.constr ℤ (fun i' => b' (σ (star (σ.symm i')))) (e x) =
      e (b.constr ℤ (fun i => b (star i)) x) := by
    have key : (b'.constr ℤ (fun i' => b' (σ (star (σ.symm i'))))).comp
        e.toAddMonoidHom.toIntLinearMap =
        e.toAddMonoidHom.toIntLinearMap.comp (b.constr ℤ (fun i => b (star i))) := by
      refine b.ext fun i => ?_
      change b'.constr ℤ (fun i' => b' (σ (star (σ.symm i')))) (e (b i)) =
        e (b.constr ℤ (fun i => b (star i)) (b i))
      rw [hσ, Basis.constr_basis, Basis.constr_basis, Equiv.symm_apply_apply, hσ]
    exact fun x => congrArg (fun F : A →ₗ[ℤ] A' => F x) key
  refine ⟨hz.of_ringEquiv b' e σ hσ, fun i' => σ (star (σ.symm i')), fun i' => ?_,
    fun x' y' => ?_, fun j' => ?_, fun i' j' hij => ?_⟩
  · simp only [Equiv.symm_apply_apply, hinv (σ.symm i'), Equiv.apply_symm_apply]
  · obtain ⟨x, rfl⟩ := e.surjective x'
    obtain ⟨y, rfl⟩ := e.surjective y'
    rw [← map_mul, hc, hc, hc, hanti, map_mul]
  · rw [hσ' j', ← hσ, ← map_mul, ZPlusRingB.tau_ringEquiv b b' e σ hσ]
    exact h1 _
  · rw [hσ' i', hσ' j', ← map_mul, ZPlusRingB.tau_ringEquiv b b' e σ hσ]
    refine h0 _ _ fun hne => hij ?_
    change i' = σ (star (σ.symm j'))
    rw [← hne, Equiv.apply_symm_apply]

end Iso
