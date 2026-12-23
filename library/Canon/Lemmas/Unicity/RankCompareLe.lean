/-
The rank over the centre does not drop along an embedding of a prime algebra that is finite over
its centre into a domain.
-/
import Canon.Lemmas.Unicity.Generic
import Canon.RingTheory.PrimeRing

/-!
# Comparing ranks over the centre along an embedding

Let `K` be a prime algebra over a field, finite as a module over its centre, and let `τ` be an
injective additive map from `K` to a ring `T` without zero divisors which carries every product
to the product of the images, in the same order or in the opposite order.  Then `K` has a finite
family, as long as its rank over its centre, whose image under `τ` is linearly independent over
the centre of `T`.  So the rank of `K` over its centre is at most the rank of `T` over its
centre.

An additive map which carries every product `x * y` to `τ x * τ y` or to `τ y * τ x`, the choice
depending on the pair, is multiplicative or reverses all products
(`Unicity.forall_map_mul_or_forall_map_mul_swap`): a group is not the union of two proper
subgroups.

The proof uses the generic structure of `K` (`Unicity.exists_generic_data_center`): there are
elements `b j` of `K`, as many as the rank, a nonzero central `c` and finitely many pairs
`u l`, `v l` with `∑ l, u l * b i * v l = c * b j` for `i = j` and `= 0` otherwise.  Applying
`τ` to a relation `∑ i, w i * τ (b i) = 0` with central coefficients, sandwiched between the
`τ (u l)` and the `τ (v l)`, leaves `w j * τ (c * b j) = 0`.

In the unicity theorem for skein algebras `K` is the skein algebra of a punctured surface at a
root of unity, `T` is the balanced Chekhov–Fock algebra of an ideal triangulation and `τ` is the
quantum trace, which reverses products.

## Main results

* `Unicity.forall_map_mul_or_forall_map_mul_swap`: an additive map that respects or reverses
  every single product respects all products or reverses all products.
* `Unicity.exists_linearIndependent_center_comp`: the independent family.
* `Unicity.exists_rankOverCenter_eq_and_le`: the rank of `K` over its centre is a natural
  number, at most the rank of `T` over its centre.
-/

namespace Unicity

/-- An additive map between rings which carries every product `x * y` to `τ x * τ y` or to
`τ y * τ x` carries all products to the products of the images in the same order, or all
products to the products of the images in the opposite order. -/
theorem forall_map_mul_or_forall_map_mul_swap {K T : Type*} [NonUnitalNonAssocRing K]
    [NonUnitalNonAssocRing T] (τ : K →+ T)
    (hmul : ∀ x y, τ (x * y) = τ x * τ y ∨ τ (x * y) = τ y * τ x) :
    (∀ x y, τ (x * y) = τ x * τ y) ∨ (∀ x y, τ (x * y) = τ y * τ x) := by
  -- for a fixed left factor
  have h1 : ∀ x, (∀ y, τ (x * y) = τ x * τ y) ∨ (∀ y, τ (x * y) = τ y * τ x) := by
    intro x
    by_contra hcon
    rw [not_or, not_forall, not_forall] at hcon
    obtain ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ := hcon
    have e₁ : τ (x * y₁) = τ y₁ * τ x := (hmul x y₁).resolve_left hy₁
    have e₂ : τ (x * y₂) = τ x * τ y₂ := (hmul x y₂).resolve_right hy₂
    have e : τ (x * (y₁ + y₂)) = τ y₁ * τ x + τ x * τ y₂ := by
      rw [mul_add, map_add, e₁, e₂]
    rcases hmul x (y₁ + y₂) with h | h
    · rw [e, map_add, mul_add] at h
      exact hy₁ (e₁.trans (add_right_cancel h))
    · rw [e, map_add, add_mul] at h
      exact hy₂ (e₂.trans (add_left_cancel h))
  by_contra hcon
  rw [not_or, not_forall, not_forall] at hcon
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := hcon
  have e₁ : ∀ y, τ (x₁ * y) = τ y * τ x₁ := (h1 x₁).resolve_left hx₁
  have e₂ : ∀ y, τ (x₂ * y) = τ x₂ * τ y := (h1 x₂).resolve_right hx₂
  have e : ∀ y, τ ((x₁ + x₂) * y) = τ y * τ x₁ + τ x₂ * τ y := fun y => by
    rw [add_mul, map_add, e₁, e₂]
  rcases h1 (x₁ + x₂) with h | h
  · refine hx₁ fun y => ?_
    have h' := h y
    rw [e, map_add, add_mul] at h'
    exact (e₁ y).trans (add_right_cancel h')
  · refine hx₂ fun y => ?_
    have h' := h y
    rw [e, map_add, mul_add] at h'
    exact (e₂ y).trans (add_left_cancel h')

variable {k : Type*} {K : Type*} {T : Type*} [Field k] [Ring K] [Algebra k K] [Ring T]

/-- Let `K` be a prime algebra over a field, finite as a module over its centre, and `τ` an
injective additive map from `K` to a ring without zero divisors which carries every product to
the product of the images, in the same order or in the opposite order.  Then there is a family
of elements of `K`, indexed by `Fin n` with `n` the rank of `K` over its centre, whose image
under `τ` is linearly independent over the centre of the target. -/
theorem exists_linearIndependent_center_comp [NoZeroDivisors T] (hK : IsPrimeRingB K)
    [Module.Finite (Subalgebra.center k K) K] (τ : K →+ T) (hτ : Function.Injective τ)
    (hmul : ∀ x y, τ (x * y) = τ x * τ y ∨ τ (x * y) = τ y * τ x) :
    ∃ (n : ℕ) (b : Fin n → K), Ring.rankOverCenterB K = n ∧
      LinearIndependent (Subring.center T) fun i => τ (b i) := by
  classical
  obtain ⟨hnt, hp⟩ := hK
  have : IsDomain (Subalgebra.center k K) := center_isDomain_of_prime hp
  obtain ⟨b, c, ℓ, hc, hli, h1, h2⟩ := exists_generic_data_center (k := k) hp
  refine ⟨_, b, rankOverCenter_eq_finrank_fractionRing k, ?_⟩
  -- the coordinates of the `b i`
  have hℓ : ∀ i j, ℓ (b i) j = if j = i then c else 0 := by
    intro i j
    have h3 : ∑ j, (ℓ (b i) j - if j = i then c else 0) • b j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Subalgebra.smul_def, smul_eq_mul]
      rw [← h1 (b i), sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h3 j)
  have hb0 : ∀ j, (c : K) * b j ≠ 0 := by
    intro j h0
    have h3 : ∑ i, (if i = j then c else 0) • b i = 0 := by
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        Subalgebra.smul_def, smul_eq_mul]
      exact h0
    have h4 := Fintype.linearIndependent_iff.mp hli _ h3 j
    rw [if_pos rfl] at h4
    exact hc h4
  rw [Fintype.linearIndependent_iff]
  intro w hw j
  obtain ⟨m, u, v, huv⟩ := h2 j j
  have hsand : ∀ i, ∑ l, u l * b i * v l = if i = j then (c : K) * b j else 0 := by
    intro i
    rw [huv (b i), hℓ i j]
    by_cases hij : i = j
    · rw [if_pos hij.symm, if_pos hij]
    · rw [if_neg fun h => hij h.symm, if_neg hij]
      exact zero_mul _
  have hcomm : ∀ (z : Subring.center T) (t : T), t * (z : T) = (z : T) * t := fun z t =>
    Subring.mem_center_iff.mp z.2 t
  have hw' : ∑ i, (w i : T) * τ (b i) = 0 := by
    simpa only [Subring.smul_def, smul_eq_mul] using hw
  -- the sandwiched relation
  have key : (w j : T) * τ ((c : K) * b j) = 0 := by
    have hsum : ∑ i, (w i : T) * τ (∑ l, u l * b i * v l) = 0 := by
      rcases forall_map_mul_or_forall_map_mul_swap τ hmul with hm | hm
      · have h3 : ∀ i, (w i : T) * τ (∑ l, u l * b i * v l) =
            ∑ l, τ (u l) * ((w i : T) * τ (b i)) * τ (v l) := by
          intro i
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hm, hm]
          simp only [mul_assoc]
          rw [← mul_assoc (τ (u l)) (w i : T), hcomm (w i) (τ (u l)), mul_assoc]
        rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_comm]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, hw', mul_zero, zero_mul]
      · have h3 : ∀ i, (w i : T) * τ (∑ l, u l * b i * v l) =
            ∑ l, τ (v l) * ((w i : T) * τ (b i)) * τ (u l) := by
          intro i
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hm, hm]
          simp only [mul_assoc]
          rw [← mul_assoc (τ (v l)) (w i : T), hcomm (w i) (τ (v l)), mul_assoc]
        rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_comm]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, hw', mul_zero, zero_mul]
    simp only [hsand, apply_ite τ, map_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at hsum
    exact hsum
  rcases mul_eq_zero.mp key with h0 | h0
  · exact Subtype.ext h0
  · exact absurd (hτ (h0.trans (map_zero τ).symm)) (hb0 j)

/-- Let `K` be a prime algebra over a field, finite as a module over its centre, and `τ` an
injective additive map from `K` to a ring without zero divisors which carries every product to
the product of the images, in the same order or in the opposite order.  Then the rank of `K`
over its centre is a natural number, and it is at most the rank of the target over its
centre. -/
theorem exists_rankOverCenter_eq_and_le [NoZeroDivisors T] (hK : IsPrimeRingB K)
    [Module.Finite (Subalgebra.center k K) K] (τ : K →+ T) (hτ : Function.Injective τ)
    (hmul : ∀ x y, τ (x * y) = τ x * τ y ∨ τ (x * y) = τ y * τ x) :
    ∃ n : ℕ, Ring.rankOverCenterB K = n ∧ (n : Cardinal) ≤ Ring.rankOverCenterB T := by
  obtain ⟨n, b, hn, hli⟩ := exists_linearIndependent_center_comp (k := k) hK τ hτ hmul
  refine ⟨n, hn, ?_⟩
  have hT : Nontrivial T := by
    have := hK.1
    exact hτ.nontrivial
  have : Nontrivial (Subring.center T) := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  rw [Ring.rankOverCenter_eq_rank_center]
  exact natCast_le_rank_iff.mpr ⟨_, hli⟩

end Unicity
