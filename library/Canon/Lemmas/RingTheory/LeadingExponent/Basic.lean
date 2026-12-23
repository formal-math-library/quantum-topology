/-
Leading exponents for algebras with a basis whose products have a leading term.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel

/-!
# Leading exponents

Let `A` be an algebra with a basis `b` indexed by a monoid `P`, and `ord` an injective map of
monoids from `P` to a linearly ordered group such that `b p * b q` is `c p q • b (p + q)` modulo
smaller basis vectors, with `c p q ≠ 0`.  Every nonzero element then has a leading exponent, and
the leading exponent of a product is the sum of the leading exponents.

## Main definitions

* `LeadingExponent.below`, `LeadingExponent.atMost`: spans of basis vectors of bounded order.
* `LeadingExponent.IsLeadingBasis`: the condition on products of basis vectors.
* `LeadingExponent.HasLead`: `x` has leading exponent `p`.

## Main results

* `LeadingExponent.HasLead.mul`: leading exponents add.
* `LeadingExponent.IsLeadingBasis.noZeroDivisors`: the algebra has no zero divisors.
-/

namespace LeadingExponent

variable {k A P Γ : Type*} [Field k] [Ring A] [Algebra k A] [AddCommMonoid P] [AddCommGroup Γ]
  [LinearOrder Γ]

section Defs

variable (b : Module.Basis P k A) (ord : P →+ Γ)

/-- The span of the basis vectors of order less than `γ`. -/
def below (γ : Γ) : Submodule k A :=
  Submodule.span k (b '' {r | ord r < γ})

/-- The span of the basis vectors of order at most `γ`. -/
def atMost (γ : Γ) : Submodule k A :=
  Submodule.span k (b '' {r | ord r ≤ γ})

/-- The element `x` has leading exponent `p`: its coordinate at `p` is nonzero and the others
occur only at smaller order. -/
structure HasLead (x : A) (p : P) : Prop where
  /-- The leading coordinate is nonzero. -/
  repr_ne_zero : b.repr x p ≠ 0
  /-- The rest of the element has smaller order. -/
  sub_mem : x - b.repr x p • b p ∈ below b ord (ord p)

/-- Products of basis vectors have a leading term at the sum of the indices. -/
structure IsLeadingBasis (c : P → P → k) : Prop where
  /-- The order separates indices. -/
  ord_injective : Function.Injective ord
  /-- The leading coefficients are nonzero. -/
  coeff_ne_zero : ∀ p q, c p q ≠ 0
  /-- The product is the leading term modulo smaller basis vectors. -/
  mul_sub_mem : ∀ p q, b p * b q - c p q • b (p + q) ∈ below b ord (ord p + ord q)

end Defs

variable {b : Module.Basis P k A} {ord : P →+ Γ}

/-- Membership in `below` is a condition on the coordinates. -/
theorem mem_below_iff {γ : Γ} {x : A} :
    x ∈ below b ord γ ↔ ∀ r, b.repr x r ≠ 0 → ord r < γ := by
  rw [below, b.mem_span_image, Set.subset_def]
  simp

/-- Membership in `atMost` is a condition on the coordinates. -/
theorem mem_atMost_iff {γ : Γ} {x : A} :
    x ∈ atMost b ord γ ↔ ∀ r, b.repr x r ≠ 0 → ord r ≤ γ := by
  rw [atMost, b.mem_span_image, Set.subset_def]
  simp

/-- The coordinates of an element of `below γ` vanish from order `γ` on. -/
theorem repr_eq_zero_of_mem_below {γ : Γ} {x : A} (hx : x ∈ below b ord γ) {r : P}
    (hr : γ ≤ ord r) : b.repr x r = 0 :=
  not_not.mp fun h => not_lt.mpr hr (mem_below_iff.mp hx r h)

/-- `below` is contained in `atMost`. -/
theorem below_le_atMost (γ : Γ) : below b ord γ ≤ atMost b ord γ :=
  Submodule.span_mono (Set.image_mono fun r (hr : ord r < γ) => hr.le)

/-- A basis vector of order at most `γ`. -/
theorem basis_mem_atMost {γ : Γ} {p : P} (h : ord p ≤ γ) : b p ∈ atMost b ord γ :=
  Submodule.subset_span ⟨p, h, rfl⟩

/-- A basis vector of order less than `γ`. -/
theorem basis_mem_below {γ : Γ} {p : P} (h : ord p < γ) : b p ∈ below b ord γ :=
  Submodule.subset_span ⟨p, h, rfl⟩

/-- The coordinate at `p` splits an element of order at most that of `p`. -/
theorem sub_smul_mem_below (hinj : Function.Injective ord) {p : P} {x : A}
    (hx : x ∈ atMost b ord (ord p)) : x - b.repr x p • b p ∈ below b ord (ord p) := by
  classical
  rw [mem_below_iff]
  intro r hr
  rcases eq_or_ne p r with rfl | hne
  · simp at hr
  · rw [map_sub, map_smul, b.repr_self, Finsupp.sub_apply, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne hne.symm, smul_zero, sub_zero] at hr
    exact lt_of_le_of_ne (mem_atMost_iff.mp hx r hr) fun h => hne (hinj h).symm

/-- An element of order at most that of `p` with nonzero coordinate at `p` has lead `p`. -/
theorem hasLead_of_mem_atMost (hinj : Function.Injective ord) {p : P} {x : A}
    (hx : x ∈ atMost b ord (ord p)) (hp : b.repr x p ≠ 0) : HasLead b ord x p :=
  ⟨hp, sub_smul_mem_below hinj hx⟩

/-- An element with lead `p` has order at most that of `p`. -/
theorem HasLead.mem_atMost {x : A} {p : P} (h : HasLead b ord x p) :
    x ∈ atMost b ord (ord p) := by
  rw [← sub_add_cancel x (b.repr x p • b p)]
  exact add_mem (below_le_atMost _ h.sub_mem) (Submodule.smul_mem _ _ (basis_mem_atMost le_rfl))

/-- An element with a lead is not zero. -/
theorem HasLead.ne_zero {x : A} {p : P} (h : HasLead b ord x p) : x ≠ 0 := fun e =>
  h.repr_ne_zero (by simp [e])

/-- The lead of an element is unique. -/
theorem HasLead.eq {x : A} {p q : P} (hinj : Function.Injective ord) (h : HasLead b ord x p)
    (h' : HasLead b ord x q) : p = q :=
  hinj (le_antisymm (mem_atMost_iff.mp h'.mem_atMost p h.repr_ne_zero)
    (mem_atMost_iff.mp h.mem_atMost q h'.repr_ne_zero))

/-- A nonzero element has a lead. -/
theorem exists_hasLead (hinj : Function.Injective ord) {x : A} (hx : x ≠ 0) :
    ∃ p, HasLead b ord x p := by
  have hne : (b.repr x).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h => hx (b.repr.map_eq_zero_iff.mp h)
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image _ ord hne
  exact ⟨p, hasLead_of_mem_atMost hinj
    (mem_atMost_iff.mpr fun r hr => hmax r (Finsupp.mem_support_iff.mpr hr))
    (Finsupp.mem_support_iff.mp hp)⟩

/-- A finite sum of elements with distinct leads is not zero. -/
theorem sum_ne_zero_of_hasLead {ι : Type*} (hinj : Function.Injective ord) {s : Finset ι}
    (hs : s.Nonempty) {f : ι → A} {p : ι → P} (hf : ∀ i ∈ s, HasLead b ord (f i) (p i))
    (hp : ∀ i ∈ s, ∀ j ∈ s, p i = p j → i = j) : ∑ i ∈ s, f i ≠ 0 := by
  classical
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s (fun i => ord (p i)) hs
  intro h
  apply (hf i hi).repr_ne_zero
  have h1 := congrArg (fun z => b.repr z (p i)) h
  simp only [map_sum, Finsupp.finsetSum_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
  rwa [Finset.sum_eq_single i (fun j hj hji => ?_) (fun hni => absurd hi hni)] at h1
  by_contra hne
  exact hji (hp j hj i hi (hinj (le_antisymm (hmax j hj)
    (mem_atMost_iff.mp (hf j hj).mem_atMost (p i) hne))))

namespace IsLeadingBasis

variable [IsOrderedAddMonoid Γ] {c : P → P → k} (h : IsLeadingBasis b ord c)
include h

omit [IsOrderedAddMonoid Γ] in
/-- A product of basis vectors has order at most the sum of their orders. -/
theorem basis_mul_mem_atMost (p q : P) : b p * b q ∈ atMost b ord (ord p + ord q) := by
  rw [← sub_add_cancel (b p * b q) (c p q • b (p + q))]
  exact add_mem (below_le_atMost _ (h.mul_sub_mem p q))
    (Submodule.smul_mem _ _ (basis_mem_atMost (map_add ord p q).le))

/-- A product of elements of order at most `γ` and `δ` has order at most `γ + δ`. -/
theorem mul_mem_atMost {γ δ : Γ} {x y : A} (hx : x ∈ atMost b ord γ)
    (hy : y ∈ atMost b ord δ) : x * y ∈ atMost b ord (γ + δ) := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨p, hp, rfl⟩ := hu
    induction hy using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨q, hq, rfl⟩ := hv
      exact Submodule.span_mono (Set.image_mono fun r (hr : ord r ≤ _) =>
        le_trans hr (add_le_add hp hq)) (h.basis_mul_mem_atMost p q)
    | zero => simp
    | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
    | smul a u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hu
  | zero => simp
  | add u v _ _ hu hv => rw [add_mul]; exact add_mem hu hv
  | smul a u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hu

/-- A product with a smaller left factor has smaller order. -/
theorem mul_mem_below {γ δ : Γ} {x y : A} (hx : x ∈ below b ord γ)
    (hy : y ∈ atMost b ord δ) : x * y ∈ below b ord (γ + δ) := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨p, hp, rfl⟩ := hu
    have h1 := h.mul_mem_atMost (basis_mem_atMost (le_refl (ord p))) hy
    exact mem_below_iff.mpr fun r hr =>
      lt_of_le_of_lt (mem_atMost_iff.mp h1 r hr) (add_lt_add_left hp δ)
  | zero => simp
  | add u v _ _ hu hv => rw [add_mul]; exact add_mem hu hv
  | smul a u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hu

/-- A product with a smaller right factor has smaller order. -/
theorem mul_mem_below' {γ δ : Γ} {x y : A} (hx : x ∈ atMost b ord γ)
    (hy : y ∈ below b ord δ) : x * y ∈ below b ord (γ + δ) := by
  induction hy using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨p, hp, rfl⟩ := hu
    have h1 := h.mul_mem_atMost hx (basis_mem_atMost (le_refl (ord p)))
    exact mem_below_iff.mpr fun r hr =>
      lt_of_le_of_lt (mem_atMost_iff.mp h1 r hr) (add_lt_add_right hp γ)
  | zero => simp
  | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
  | smul a u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hu

/-- The leading term of a product of elements of bounded order. -/
theorem mul_sub_mem_below {p q : P} {x y : A} (hx : x ∈ atMost b ord (ord p))
    (hy : y ∈ atMost b ord (ord q)) :
    x * y - (b.repr x p * b.repr y q * c p q) • b (p + q) ∈ below b ord (ord p + ord q) := by
  set α := b.repr x p
  set β := b.repr y q
  have e : x * y - (α * β * c p q) • b (p + q) =
      (x - α • b p) * y + (α • b p) * (y - β • b q) +
        (α * β) • (b p * b q - c p q • b (p + q)) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul,
      mul_comm β α]
    abel
  rw [e]
  refine add_mem (add_mem (h.mul_mem_below (sub_smul_mem_below h.ord_injective hx) hy)
    (h.mul_mem_below' (Submodule.smul_mem _ _ (basis_mem_atMost le_rfl))
      (sub_smul_mem_below h.ord_injective hy))) (Submodule.smul_mem _ _ (h.mul_sub_mem p q))

/-- The coordinate of a product at the sum of two indices. -/
theorem repr_mul {p q : P} {x y : A} (hx : x ∈ atMost b ord (ord p))
    (hy : y ∈ atMost b ord (ord q)) :
    b.repr (x * y) (p + q) = b.repr x p * b.repr y q * c p q := by
  have h1 := repr_eq_zero_of_mem_below (h.mul_sub_mem_below hx hy) (map_add ord p q).ge
  rw [map_sub, map_smul, b.repr_self, Finsupp.sub_apply, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one, sub_eq_zero] at h1
  exact h1

end IsLeadingBasis

variable [IsOrderedAddMonoid Γ] {c : P → P → k}

/-- **Leading exponents add.** -/
theorem HasLead.mul (h : IsLeadingBasis b ord c) {x y : A} {p q : P} (hx : HasLead b ord x p)
    (hy : HasLead b ord y q) : HasLead b ord (x * y) (p + q) := by
  refine hasLead_of_mem_atMost h.ord_injective ?_ ?_
  · rw [map_add]
    exact h.mul_mem_atMost hx.mem_atMost hy.mem_atMost
  · rw [h.repr_mul hx.mem_atMost hy.mem_atMost]
    exact mul_ne_zero (mul_ne_zero hx.repr_ne_zero hy.repr_ne_zero) (h.coeff_ne_zero p q)

/-- A nonzero element commuting with a basis vector has a lead that commutes with its index. -/
theorem HasLead.coeff_comm (h : IsLeadingBasis b ord c) {x : A} {p q : P}
    (hx : HasLead b ord x p) (hxq : Commute x (b q)) : c p q = c q p := by
  have hq : b q ∈ atMost b ord (ord q) := basis_mem_atMost le_rfl
  have h1 := h.repr_mul hx.mem_atMost hq
  have h2 := h.repr_mul hq hx.mem_atMost
  rw [hxq.eq, add_comm p q, h2, b.repr_self, Finsupp.single_eq_same, one_mul, mul_one] at h1
  exact (mul_left_cancel₀ hx.repr_ne_zero h1).symm

/-- **An algebra with a leading basis has no zero divisors.** -/
theorem IsLeadingBasis.noZeroDivisors (h : IsLeadingBasis b ord c) : NoZeroDivisors A :=
  ⟨fun {x y} hxy => by
    by_contra hne
    rw [not_or] at hne
    obtain ⟨p, hp⟩ := exists_hasLead (b := b) h.ord_injective hne.1
    obtain ⟨q, hq⟩ := exists_hasLead (b := b) h.ord_injective hne.2
    exact (hp.mul h hq).ne_zero hxy⟩

/-- An algebra with a leading basis is a domain. -/
theorem IsLeadingBasis.isDomain (h : IsLeadingBasis b ord c) : IsDomain A :=
  have := h.noZeroDivisors
  have : Nontrivial A := ⟨⟨b 0, 0, b.ne_zero 0⟩⟩
  NoZeroDivisors.to_isDomain A

end LeadingExponent
