import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# A polynomial functional calculus for diagonalisable elements of an algebra

An element `a` of an algebra `A` over a field `K` is diagonalisable when the unit of `A` is a
finite sum of elements `E i` with `a * E i = ev i • E i` (`TensorCat.IsEigenPartition`). For such
an element and a function `φ : K → K` the element `TensorCat.fcalc φ a = ∑ i, φ (ev i) • E i`
does not depend on the family: it is the value at `a` of every polynomial that agrees with `φ` at
the `ev i`. The file proves the rules of this calculus that are used to take logarithms and
exponentials of positive natural automorphisms: it commutes with algebra homomorphisms,
composes, and turns a product of two commuting elements into a sum (and a sum into a product)
when `φ` does so on their eigenvalues.

## Main definitions

* `TensorCat.IsEigenPartition a E ev`: the `E i` add up to `1` and `a * E i = ev i • E i`.
* `TensorCat.HasEigenvalues a S`: `a` has such a family with all `ev i` in the set `S`.
* `TensorCat.fcalc φ a`: the functional calculus.
-/

namespace TensorCat

open Polynomial
open scoped Pointwise

variable {K : Type*} [Field K] [DecidableEq K] {A : Type*} [Ring A] [Algebra K A]

omit [DecidableEq K] in
/-- If `a * e = c • e` then `p(a) * e = p(c) • e` for every polynomial `p`. -/
theorem aeval_mul_eq_eval_smul {a e : A} {c : K} (h : a * e = c • e) (p : K[X]) :
    aeval a p * e = p.eval c • e := by
  have hpow : ∀ n : ℕ, a ^ n * e = c ^ n • e := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, h, mul_smul_comm, ih, smul_smul, pow_succ']
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, hp, hq, eval_add, add_smul]
  | monomial n r =>
    rw [aeval_monomial, eval_monomial, mul_assoc, hpow, ← Algebra.smul_def, smul_smul]

/-- An **eigen-partition** of an element `a` of an algebra: a finite family `E i` with sum `1`
and `a * E i = ev i • E i`. -/
structure IsEigenPartition {ι : Type*} [Fintype ι] (a : A) (E : ι → A) (ev : ι → K) : Prop where
  sum_eq_one : ∑ i, E i = 1
  mul_eq_smul : ∀ i, a * E i = ev i • E i

/-- The polynomial functional calculus: when `a` is annihilated by `∏ x ∈ s, (X - x)` for a
finite set `s` of scalars, `fcalc φ a` is the value at `a` of the polynomial that interpolates
`φ` on such a set; otherwise it is `0`. -/
noncomputable def fcalc (φ : K → K) (a : A) : A :=
  open Classical in
  if h : ∃ s : Finset K, aeval a (Lagrange.nodal s id) = 0 then
    aeval a (Lagrange.interpolate h.choose id φ)
  else 0

namespace IsEigenPartition

variable {ι : Type*} [Fintype ι] {a : A} {E : ι → A} {ev : ι → K}

omit [DecidableEq K] in
/-- The value of a polynomial at an element with an eigen-partition. -/
theorem aeval_eq (h : IsEigenPartition a E ev) (p : K[X]) :
    aeval a p = ∑ i, p.eval (ev i) • E i := by
  calc aeval a p = aeval a p * ∑ i, E i := by rw [h.sum_eq_one, mul_one]
    _ = ∑ i, p.eval (ev i) • E i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => aeval_mul_eq_eval_smul (h.mul_eq_smul i) p

omit [DecidableEq K] in
/-- An element with an eigen-partition is the sum of the `ev i • E i`. -/
theorem eq_sum (h : IsEigenPartition a E ev) : a = ∑ i, ev i • E i := by
  simpa using h.aeval_eq X

/-- An element with an eigen-partition is annihilated by the product of the `X - ev i`. -/
theorem aeval_nodal (h : IsEigenPartition a E ev) :
    aeval a (Lagrange.nodal (Finset.univ.image ev) id) = 0 := by
  rw [h.aeval_eq]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : (Lagrange.nodal (Finset.univ.image ev) id).eval (ev i) = 0 :=
    Lagrange.eval_nodal_at_node (v := id) (Finset.mem_image_of_mem ev (Finset.mem_univ i))
  rw [h0, zero_smul]

/-- The functional calculus of an element with an eigen-partition. -/
theorem fcalc_eq (h : IsEigenPartition a E ev) (φ : K → K) :
    fcalc φ a = ∑ i, φ (ev i) • E i := by
  have hex : ∃ s : Finset K, aeval a (Lagrange.nodal s id) = 0 := ⟨_, h.aeval_nodal⟩
  rw [fcalc, dif_pos hex, h.aeval_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hE : E i = 0
  · rw [hE, smul_zero, smul_zero]
  · have h1 := aeval_mul_eq_eval_smul (h.mul_eq_smul i) (Lagrange.nodal hex.choose id)
    rw [hex.choose_spec, zero_mul] at h1
    have h2 : (Lagrange.nodal hex.choose id).eval (ev i) = 0 :=
      (smul_eq_zero.mp h1.symm).resolve_right hE
    rw [Lagrange.eval_nodal, Finset.prod_eq_zero_iff] at h2
    obtain ⟨x, hx, hx0⟩ := h2
    have hxi : ev i = x := sub_eq_zero.mp hx0
    have h3 := Lagrange.eval_interpolate_at_node (v := id) φ (Set.injOn_id _) hx
    rw [hxi]
    exact congrArg (· • E i) h3

/-- The functional calculus is the value of every polynomial that agrees with the function at
the eigenvalues. -/
theorem fcalc_eq_aeval (h : IsEigenPartition a E ev) {φ : K → K} {p : K[X]}
    (hp : ∀ i, p.eval (ev i) = φ (ev i)) : fcalc φ a = aeval a p := by
  rw [h.fcalc_eq, h.aeval_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [hp i]

omit [DecidableEq K] in
/-- The image of an eigen-partition under a homomorphism of algebras. -/
theorem map {B : Type*} [Ring B] [Algebra K B] (h : IsEigenPartition a E ev) (g : A →ₐ[K] B) :
    IsEigenPartition (g a) (fun i => g (E i)) ev :=
  ⟨by rw [← map_sum, h.sum_eq_one, map_one], fun i => by
    rw [← map_mul, h.mul_eq_smul, map_smul]⟩

/-- The functional calculus commutes with homomorphisms of algebras. -/
theorem fcalc_map {B : Type*} [Ring B] [Algebra K B] (h : IsEigenPartition a E ev)
    (g : A →ₐ[K] B) (φ : K → K) : fcalc φ (g a) = g (fcalc φ a) := by
  rw [(h.map g).fcalc_eq, h.fcalc_eq, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul g _ _).symm

/-- Two elements with eigen-partitions have a polynomial that computes the functional calculus
of both. -/
theorem exists_fcalc_eq_aeval {B : Type*} [Ring B] [Algebra K B] {ι' : Type*} [Fintype ι']
    {b : B} {E' : ι' → B} {ev' : ι' → K} (h : IsEigenPartition a E ev)
    (h' : IsEigenPartition b E' ev') (φ : K → K) :
    ∃ p : K[X], fcalc φ a = aeval a p ∧ fcalc φ b = aeval b p := by
  refine ⟨Lagrange.interpolate (Finset.univ.image ev ∪ Finset.univ.image ev') id φ,
    h.fcalc_eq_aeval fun i => ?_, h'.fcalc_eq_aeval fun i => ?_⟩
  · exact Lagrange.eval_interpolate_at_node (v := id) φ (Set.injOn_id _)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem ev (Finset.mem_univ i)))
  · exact Lagrange.eval_interpolate_at_node (v := id) φ (Set.injOn_id _)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem ev' (Finset.mem_univ i)))

/-- The eigen-partition by spectral projections: indexed by the eigenvalues, its members are
polynomials in the element. -/
theorem spectral (h : IsEigenPartition a E ev) :
    IsEigenPartition a
      (fun x : ↥(Finset.univ.image ev) => aeval a (Lagrange.basis (Finset.univ.image ev) id x.1))
      (fun x => x.1) := by
  set s := Finset.univ.image ev with hs
  have hval : ∀ (x : K) (i : ι), x ∈ s →
      (Lagrange.basis s id x).eval (ev i) = if ev i = x then 1 else 0 := by
    intro x i hx
    by_cases hxi : ev i = x
    · rw [if_pos hxi, hxi]
      exact Lagrange.eval_basis_self (v := id) (Set.injOn_id _) hx
    · rw [if_neg hxi]
      exact Lagrange.eval_basis_of_ne (v := id) (fun hh => hxi hh.symm)
        (Finset.mem_image_of_mem ev (Finset.mem_univ i))
  refine ⟨?_, fun x => ?_⟩
  · rw [Finset.sum_coe_sort s (fun x => aeval a (Lagrange.basis s id x)), ← map_sum]
    rcases s.eq_empty_or_nonempty with h0 | h0
    · -- no eigenvalue: the algebra is trivial
      have hι : IsEmpty ι := by
        refine ⟨fun i => ?_⟩
        have := Finset.mem_image_of_mem ev (Finset.mem_univ i)
        rw [← hs, h0] at this
        exact absurd this (Finset.notMem_empty _)
      have h1 : (1 : A) = 0 := by rw [← h.sum_eq_one, Finset.univ_eq_empty, Finset.sum_empty]
      rw [h0, Finset.sum_empty, map_zero, h1]
    · rw [Lagrange.sum_basis (Set.injOn_id _) h0, map_one]
  · have h1 : a * aeval a (Lagrange.basis s id x.1) = aeval a (X * Lagrange.basis s id x.1) := by
      rw [map_mul, aeval_X]
    rw [h1, h.aeval_eq, h.aeval_eq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_X, hval x.1 i x.2, smul_smul]
    by_cases hxi : ev i = x.1
    · rw [if_pos hxi, hxi]
    · rw [if_neg hxi, mul_zero, mul_zero]

omit [DecidableEq K] in
/-- The product of two elements with eigen-partitions, the second of which commutes with the
members of the partition of the first. -/
theorem mul_of_commute {ι' : Type*} [Fintype ι'] {b : A} {E' : ι' → A} {ev' : ι' → K}
    (h : IsEigenPartition a E ev) (h' : IsEigenPartition b E' ev')
    (hc : ∀ i, Commute b (E i)) :
    IsEigenPartition (a * b) (fun p : ι × ι' => E p.1 * E' p.2) (fun p => ev p.1 * ev' p.2) := by
  refine ⟨?_, fun p => ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, h'.sum_eq_one, mul_one, h.sum_eq_one]
  · calc a * b * (E p.1 * E' p.2) = a * (b * E p.1) * E' p.2 := by simp only [mul_assoc]
      _ = a * (E p.1 * b) * E' p.2 := by rw [(hc p.1).eq]
      _ = (a * E p.1) * (b * E' p.2) := by simp only [mul_assoc]
      _ = (ev p.1 * ev' p.2) • (E p.1 * E' p.2) := by
        rw [h.mul_eq_smul, h'.mul_eq_smul, smul_mul_smul_comm]

omit [DecidableEq K] in
/-- The sum of two elements with eigen-partitions, the second of which commutes with the
members of the partition of the first. -/
theorem add_of_commute {ι' : Type*} [Fintype ι'] {b : A} {E' : ι' → A} {ev' : ι' → K}
    (h : IsEigenPartition a E ev) (h' : IsEigenPartition b E' ev')
    (hc : ∀ i, Commute b (E i)) :
    IsEigenPartition (a + b) (fun p : ι × ι' => E p.1 * E' p.2) (fun p => ev p.1 + ev' p.2) := by
  refine ⟨?_, fun p => ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, h'.sum_eq_one, mul_one, h.sum_eq_one]
  · calc (a + b) * (E p.1 * E' p.2) = (a * E p.1) * E' p.2 + (b * E p.1) * E' p.2 := by
          simp only [add_mul, mul_assoc]
      _ = (a * E p.1) * E' p.2 + E p.1 * (b * E' p.2) := by
        rw [(hc p.1).eq, mul_assoc (E p.1) b]
      _ = (ev p.1 + ev' p.2) • (E p.1 * E' p.2) := by
        rw [h.mul_eq_smul, h'.mul_eq_smul, smul_mul_assoc, mul_smul_comm, add_smul]

end IsEigenPartition

omit [DecidableEq K] in
/-- An element that commutes with `a` commutes with the polynomials in `a`. -/
theorem commute_aeval_of_commute {a b : A} (h : Commute b a) (q : K[X]) :
    Commute b (aeval a q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial n r =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_right r b).mul_right (h.pow_right n)

/-- The element `a` is diagonalisable with eigenvalues in the set `S`: it has an eigen-partition
all of whose eigenvalues lie in `S`. -/
def HasEigenvalues (a : A) (S : Set K) : Prop :=
  ∃ (n : ℕ) (E : Fin n → A) (ev : Fin n → K), IsEigenPartition a E ev ∧ ∀ i, ev i ∈ S

omit [DecidableEq K] in
/-- An eigen-partition with eigenvalues in `S` shows that the element has eigenvalues in `S`. -/
theorem IsEigenPartition.hasEigenvalues {ι : Type*} [Fintype ι] {a : A} {E : ι → A}
    {ev : ι → K} (h : IsEigenPartition a E ev) {S : Set K} (hS : ∀ i, ev i ∈ S) :
    HasEigenvalues a S := by
  refine ⟨Fintype.card ι, fun j => E ((Fintype.equivFin ι).symm j),
    fun j => ev ((Fintype.equivFin ι).symm j), ⟨?_, fun j => h.mul_eq_smul _⟩, fun j => hS _⟩
  rw [Equiv.sum_comp (Fintype.equivFin ι).symm E, h.sum_eq_one]

namespace HasEigenvalues

variable {a b : A} {S T : Set K}

omit [DecidableEq K] in
/-- A larger set of eigenvalues. -/
theorem mono (h : HasEigenvalues a S) (hST : S ⊆ T) : HasEigenvalues a T := by
  obtain ⟨n, E, ev, hE, hev⟩ := h
  exact ⟨n, E, ev, hE, fun i => hST (hev i)⟩

omit [DecidableEq K] in
/-- The image of a diagonalisable element under a homomorphism of algebras. -/
theorem map {B : Type*} [Ring B] [Algebra K B] (h : HasEigenvalues a S) (g : A →ₐ[K] B) :
    HasEigenvalues (g a) S := by
  obtain ⟨n, E, ev, hE, hev⟩ := h
  exact ⟨n, _, ev, hE.map g, hev⟩

/-- The functional calculus commutes with homomorphisms of algebras. -/
theorem fcalc_map {B : Type*} [Ring B] [Algebra K B] (h : HasEigenvalues a S) (g : A →ₐ[K] B)
    (φ : K → K) : fcalc φ (g a) = g (fcalc φ a) := by
  obtain ⟨n, E, ev, hE, -⟩ := h
  exact hE.fcalc_map g φ

/-- Two diagonalisable elements have a polynomial that computes the functional calculus of
both. -/
theorem exists_fcalc_eq_aeval {B : Type*} [Ring B] [Algebra K B] {b : B}
    (h : HasEigenvalues a S) (h' : HasEigenvalues b T) (φ : K → K) :
    ∃ p : K[X], fcalc φ a = aeval a p ∧ fcalc φ b = aeval b p := by
  obtain ⟨n, E, ev, hE, -⟩ := h
  obtain ⟨n', E', ev', hE', -⟩ := h'
  exact hE.exists_fcalc_eq_aeval hE' φ

/-- The functional calculus depends only on the values of the function at the eigenvalues. -/
theorem fcalc_congr (h : HasEigenvalues a S) {φ ψ : K → K} (hφ : ∀ x ∈ S, φ x = ψ x) :
    fcalc φ a = fcalc ψ a := by
  obtain ⟨n, E, ev, hE, hev⟩ := h
  rw [hE.fcalc_eq, hE.fcalc_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [hφ _ (hev i)]

/-- The functional calculus of the identity function. -/
theorem fcalc_id (h : HasEigenvalues a S) : fcalc (fun x : K => x) a = a := by
  obtain ⟨n, E, ev, hE, -⟩ := h
  rw [hE.fcalc_eq]
  exact hE.eq_sum.symm

/-- The functional calculus composes. -/
theorem fcalc_fcalc (h : HasEigenvalues a S) (ψ φ : K → K) :
    fcalc ψ (fcalc φ a) = fcalc (fun x => ψ (φ x)) a := by
  obtain ⟨n, E, ev, hE, hev⟩ := h
  obtain ⟨p, hp⟩ : ∃ p : K[X], ∀ i, p.eval (ev i) = φ (ev i) :=
    ⟨Lagrange.interpolate (Finset.univ.image ev) id φ, fun i =>
      Lagrange.eval_interpolate_at_node (v := id) φ (Set.injOn_id _)
        (Finset.mem_image_of_mem ev (Finset.mem_univ i))⟩
  have hE' : IsEigenPartition (fcalc φ a) E (fun i => φ (ev i)) :=
    ⟨hE.sum_eq_one, fun i => by
      rw [hE.fcalc_eq_aeval hp, aeval_mul_eq_eval_smul (hE.mul_eq_smul i), hp]⟩
  rw [hE'.fcalc_eq, hE.fcalc_eq]

/-- The sum of two commuting diagonalisable elements is diagonalisable. -/
theorem add (h : HasEigenvalues a S) (h' : HasEigenvalues b T) (hab : Commute a b) :
    HasEigenvalues (a + b) (S + T) := by
  obtain ⟨n, E, ev, hE, hev⟩ := h
  obtain ⟨n', E', ev', hE', hev'⟩ := h'
  refine (hE.spectral.add_of_commute hE' fun x =>
    commute_aeval_of_commute hab.symm _).hasEigenvalues fun p => ?_
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp p.1.2
  exact Set.add_mem_add (hi ▸ hev i) (hev' p.2)

/-- The functional calculus of a function that turns sums into products, at a sum of two
commuting diagonalisable elements. -/
theorem fcalc_add (h : HasEigenvalues a S) (h' : HasEigenvalues b T) (hab : Commute a b)
    {φ : K → K} (hφ : ∀ x ∈ S, ∀ y ∈ T, φ (x + y) = φ x * φ y) :
    fcalc φ (a + b) = fcalc φ a * fcalc φ b := by
  obtain ⟨n, E, ev, hE, hev⟩ := h
  obtain ⟨n', E', ev', hE', hev'⟩ := h'
  have hmem : ∀ x : ↥(Finset.univ.image ev), x.1 ∈ S := fun x => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp x.2
    exact hi ▸ hev i
  rw [(hE.spectral.add_of_commute hE' fun x =>
    commute_aeval_of_commute hab.symm _).fcalc_eq, hE.spectral.fcalc_eq, hE'.fcalc_eq,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hφ _ (hmem x) _ (hev' j), smul_mul_smul_comm]

/-- The functional calculus of a function that turns products into sums, at a product of two
commuting diagonalisable elements. -/
theorem fcalc_mul (h : HasEigenvalues a S) (h' : HasEigenvalues b T) (hab : Commute a b)
    {φ : K → K} (hφ : ∀ x ∈ S, ∀ y ∈ T, φ (x * y) = φ x + φ y) :
    fcalc φ (a * b) = fcalc φ a + fcalc φ b := by
  obtain ⟨n, E, ev, hE, hev⟩ := h
  obtain ⟨n', E', ev', hE', hev'⟩ := h'
  have hmem : ∀ x : ↥(Finset.univ.image ev), x.1 ∈ S := fun x => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp x.2
    exact hi ▸ hev i
  have hsp := hE.spectral
  rw [(hsp.mul_of_commute hE' fun x =>
    commute_aeval_of_commute hab.symm _).fcalc_eq, hsp.fcalc_eq, hE'.fcalc_eq,
    Fintype.sum_prod_type]
  have h1 : ∀ x : ↥(Finset.univ.image ev),
      ∑ j, φ (x.1 * ev' j) • (aeval a (Lagrange.basis (Finset.univ.image ev) id x.1) * E' j) =
        φ x.1 • aeval a (Lagrange.basis (Finset.univ.image ev) id x.1) +
          aeval a (Lagrange.basis (Finset.univ.image ev) id x.1) * ∑ j, φ (ev' j) • E' j := by
    intro x
    rw [Finset.mul_sum]
    calc _ = ∑ j, (φ x.1 • (aeval a (Lagrange.basis (Finset.univ.image ev) id x.1) * E' j) +
          aeval a (Lagrange.basis (Finset.univ.image ev) id x.1) * φ (ev' j) • E' j) :=
          Finset.sum_congr rfl fun j _ => by
            rw [hφ _ (hmem x) _ (hev' j), add_smul, mul_smul_comm]
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.mul_sum, hE'.sum_eq_one,
            mul_one]
  simp only [h1]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsp.sum_eq_one, one_mul]

end HasEigenvalues

omit [DecidableEq K] in
/-- The opposite of a diagonalisable element is diagonalisable. -/
theorem HasEigenvalues.neg {a : A} {S : Set K} (h : HasEigenvalues a S) :
    HasEigenvalues (-a) (-S) := by
  obtain ⟨n, E, ev, hE, hev⟩ := h
  exact ⟨n, E, fun i => -ev i, ⟨hE.sum_eq_one, fun i => by
    rw [neg_mul, hE.mul_eq_smul, neg_smul]⟩, fun i => Set.neg_mem_neg.mpr (hev i)⟩

/-- The functional calculus at a scalar multiple of `1`. -/
theorem fcalc_smul_one (φ : K → K) (c : K) : fcalc φ (c • (1 : A)) = φ c • (1 : A) := by
  have h : IsEigenPartition (ι := Unit) (c • (1 : A)) (fun _ => 1) (fun _ => c) :=
    ⟨by simp, fun _ => by rw [mul_one]⟩
  rw [h.fcalc_eq]
  simp

/-- The functional calculus at zero. -/
theorem fcalc_zero (φ : K → K) : fcalc φ (0 : A) = φ 0 • (1 : A) := by
  simpa using fcalc_smul_one (A := A) φ 0

end TensorCat
