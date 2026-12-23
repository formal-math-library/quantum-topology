/-
A basis with leading exponents and the images of its free vectors in a quotient.
-/
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Leading exponents in a quotient of an algebra with a basis

Let `b` be a basis of an algebra `K` over a field, with pairwise different exponents
`κ q` in an ordered group, such that the product of two basis vectors is a nonzero multiple of
the vector whose exponent is the sum, plus vectors of smaller exponents.  Some vectors are free,
and a linear map `r` fixes these and sends every other vector to a combination of free vectors of
smaller exponents.  Let `Φ` be a map of algebras with `Φ ∘ r = Φ` such that the kernel of `Φ`
consists of elements with a positive power killed by `r`.  Then the images of the free vectors
are linearly independent, and the product of two of them is a combination of those of at most
the sum of the exponents, with a nonzero coefficient at this sum when it is the exponent of a
free vector.

## Main results

* `Skein.RogerYang.linearIndependent_and_exists_mul_eq`: the independence and the products.
-/

open Module Submodule

namespace Skein.RogerYang

variable {𝕜 K Q Λ : Type*} [Field 𝕜] [Ring K] [Algebra 𝕜 K] [AddCommMonoid Λ] [LinearOrder Λ]
  [IsOrderedCancelAddMonoid Λ] (b : Basis Q 𝕜 K) (κ : Q → Λ)

/-- The element `x` is a nonzero multiple of a vector of exponent `a` plus vectors of smaller
exponents. -/
def IsLeading (x : K) (a : Λ) : Prop :=
  ∃ (e : Q) (u : 𝕜), u ≠ 0 ∧ κ e = a ∧ x - u • b e ∈ span 𝕜 (b '' {q | κ q < a})

variable {b κ}

omit [AddCommMonoid Λ] [IsOrderedCancelAddMonoid Λ] in
/-- An element with a leading exponent is a combination of vectors of at most this exponent. -/
theorem IsLeading.mem_span {x : K} {a : Λ} (h : IsLeading b κ x a) :
    x ∈ span 𝕜 (b '' {q | κ q ≤ a}) := by
  obtain ⟨e, u, -, he, hx⟩ := h
  rw [← sub_add_cancel x (u • b e)]
  exact add_mem (span_mono (Set.image_mono fun q (hq : κ q < a) => hq.le) hx)
    (smul_mem _ _ (subset_span ⟨e, he.le, rfl⟩))

variable (hmul : ∀ c d, IsLeading b κ (b c * b d) (κ c + κ d))
include hmul

/-- Products of combinations: the exponents add up. -/
theorem mul_mem_span {x y : K} {a a' : Λ} (hx : x ∈ span 𝕜 (b '' {q | κ q < a}))
    (hy : y ∈ span 𝕜 (b '' {q | κ q ≤ a'})) :
    x * y ∈ span 𝕜 (b '' {q | κ q < a + a'}) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at h
  refine (span_le.2 ?_) h
  rintro _ ⟨_, ⟨c, hc, rfl⟩, _, ⟨d, hd, rfl⟩, rfl⟩
  have hlt : κ c + κ d < a + a' := add_lt_add_of_lt_of_le hc hd
  exact span_mono (Set.image_mono fun q (hq : κ q ≤ _) => lt_of_le_of_lt hq hlt)
    (hmul c d).mem_span

/-- Products of combinations, the bound on the right. -/
theorem mul_mem_span' {x y : K} {a a' : Λ} (hx : x ∈ span 𝕜 (b '' {q | κ q ≤ a}))
    (hy : y ∈ span 𝕜 (b '' {q | κ q < a'})) :
    x * y ∈ span 𝕜 (b '' {q | κ q < a + a'}) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at h
  refine (span_le.2 ?_) h
  rintro _ ⟨_, ⟨c, hc, rfl⟩, _, ⟨d, hd, rfl⟩, rfl⟩
  have hlt : κ c + κ d < a + a' := add_lt_add_of_le_of_lt hc hd
  exact span_mono (Set.image_mono fun q (hq : κ q ≤ _) => lt_of_le_of_lt hq hlt)
    (hmul c d).mem_span

/-- Leading exponents add under products. -/
theorem IsLeading.mul {x y : K} {a a' : Λ} (hx : IsLeading b κ x a) (hy : IsLeading b κ y a') :
    IsLeading b κ (x * y) (a + a') := by
  have hy' := hy.mem_span
  obtain ⟨e, u, hu, rfl, hx⟩ := hx
  obtain ⟨e', u', hu', rfl, hy⟩ := hy
  obtain ⟨f, v, hv, hf, hef⟩ := hmul e e'
  refine ⟨f, u * u' * v, mul_ne_zero (mul_ne_zero hu hu') hv, hf, ?_⟩
  have h : x * y - (u * u' * v) • b f = (x - u • b e) * y + u • (b e * (y - u' • b e'))
      + (u * u') • (b e * b e' - v • b f) := by
    simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
    abel
  rw [h]
  exact add_mem (add_mem (mul_mem_span hmul hx hy')
    (smul_mem _ _ (mul_mem_span' hmul (subset_span ⟨e, le_refl (κ e), rfl⟩) hy)))
    (smul_mem _ _ hef)

/-- Positive powers of an element with a leading exponent. -/
theorem IsLeading.pow {x : K} {a : Λ} (hx : IsLeading b κ x a) {n : ℕ} (hn : 0 < n) :
    IsLeading b κ (x ^ n) (n • a) := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · rwa [pow_one, one_nsmul]
    · rw [pow_succ, succ_nsmul]
      exact (ih hn').mul hmul hx

omit hmul [AddCommMonoid Λ] [IsOrderedCancelAddMonoid Λ] in
/-- A nonzero element has a leading exponent, that of one of the vectors occurring in it. -/
theorem exists_isLeading (hκ : Function.Injective κ) {x : K} (hx : x ≠ 0) :
    ∃ e ∈ (b.repr x).support, IsLeading b κ x (κ e) := by
  have hne : (b.repr x).support.Nonempty := Finsupp.support_nonempty_iff.2 fun h =>
    hx (b.repr.map_eq_zero_iff.1 h)
  obtain ⟨e, he, hmax⟩ := (b.repr x).support.exists_max_image κ hne
  refine ⟨e, he, e, b.repr x e, Finsupp.mem_support_iff.1 he, rfl, ?_⟩
  rw [Basis.mem_span_image]
  intro q hq
  rw [Finset.mem_coe, Finsupp.mem_support_iff, map_sub, map_smul, Basis.repr_self,
    Finsupp.sub_apply] at hq
  rcases eq_or_ne q e with rfl | hqe
  · simp at hq
  · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hqe, smul_zero, sub_zero] at hq
    exact lt_of_le_of_ne (hmax q (Finsupp.mem_support_iff.2 hq)) fun h => hqe (hκ h)

variable (hκ : Function.Injective κ) {Free : Set Q} {r : K →ₗ[𝕜] K}
  (hr : ∀ q ∈ Free, r (b q) = b q)
  (hr' : ∀ q ∉ Free, r (b q) ∈ span 𝕜 (b '' {p | p ∈ Free ∧ κ p < κ q}))
include hr hr'

omit hmul [AddCommMonoid Λ] [IsOrderedCancelAddMonoid Λ] in
/-- The map `r` takes combinations of bounded exponents to free ones with the same bound. -/
theorem map_mem_span {x : K} {a : Λ} (hx : x ∈ span 𝕜 (b '' {q | κ q < a})) :
    r x ∈ span 𝕜 (b '' {q | q ∈ Free ∧ κ q < a}) := by
  refine (span_le (p := (span 𝕜 (b '' {q | q ∈ Free ∧ κ q < a})).comap r)).2 ?_ hx
  rintro _ ⟨q, hq, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  by_cases hF : q ∈ Free
  · rw [hr q hF]
    exact subset_span ⟨q, ⟨hF, hq⟩, rfl⟩
  · refine span_mono (Set.image_mono ?_) (hr' q hF)
    exact fun p hp => ⟨hp.1, hp.2.trans hq⟩

include hκ

/-- **Free vectors in the quotient.**  Their images under `Φ` are linearly independent, and the
product of two images is a combination of images of at most the sum of the exponents, with a
nonzero coefficient at this sum if it is the exponent of a free vector. -/
theorem linearIndependent_and_exists_mul_eq
    (hpow : ∀ q ∈ Free, ∀ e (n : ℕ), 0 < n → κ e = n • κ q → e ∈ Free) {A : Type*} [CommRing A]
    [Algebra 𝕜 A] (Φ : K →ₐ[𝕜] A) (hΦr : ∀ x, Φ (r x) = Φ x)
    (hker : ∀ x, Φ x = 0 → ∃ m : ℕ, 0 < m ∧ r (x ^ m) = 0) :
    LinearIndependent 𝕜 (fun q : Free => Φ (b q)) ∧
      ∀ c d : Free, ∃ g : Q →₀ 𝕜, (∀ e ∈ g.support, e ∈ Free ∧ κ e ≤ κ c + κ d) ∧
        (∀ e ∈ Free, κ e = κ c + κ d → g e ≠ 0) ∧
        Φ (b c) * Φ (b d) = g.sum fun e z => z • Φ (b e) := by
  refine ⟨?_, fun c d => ?_⟩
  · have hb : LinearIndependent 𝕜 (fun q : Free => b q) :=
      b.linearIndependent.comp _ Subtype.val_injective
    refine hb.map (f := Φ.toLinearMap) (Submodule.disjoint_def.2 fun x hx hx0 => ?_)
    by_contra hne
    obtain ⟨e, he, hlead⟩ := exists_isLeading (b := b) hκ hne
    have heF : e ∈ Free := by
      rw [← Function.comp_def, Set.range_comp, Subtype.range_coe,
        Basis.mem_span_image] at hx
      exact hx he
    obtain ⟨m, hm, hm0⟩ := hker x hx0
    obtain ⟨f, u, hu, hf, hfx⟩ := hlead.pow hmul hm
    have h := map_mem_span hr hr' hfx
    rw [map_sub, hm0, map_smul, hr f (hpow e heF f m hm hf), zero_sub,
      neg_mem_iff, Submodule.smul_mem_iff _ hu] at h
    refine absurd ((b.mem_span_image.1 h) ?_).2 hf.ge.not_gt
    simp
  · obtain ⟨f, u, hu, hf, hfx⟩ := hmul c d
    have h := map_mem_span hr hr' hfx
    have hy : r (b c * b d) ∈ span 𝕜 (b '' {q | q ∈ Free ∧ κ q ≤ κ c + κ d}) := by
      rw [← sub_add_cancel (b (c : Q) * b (d : Q)) (u • b f), map_add, map_smul]
      refine add_mem (span_mono (Set.image_mono ?_) h) (smul_mem _ _ ?_)
      · exact fun q hq => ⟨hq.1, hq.2.le⟩
      by_cases hF : f ∈ Free
      · rw [hr f hF]
        exact subset_span ⟨f, ⟨hF, hf.le⟩, rfl⟩
      · refine span_mono (Set.image_mono ?_) (hr' f hF)
        exact fun q hq => ⟨hq.1, hq.2.le.trans hf.le⟩
    refine ⟨b.repr (r (b c * b d)), fun e he => b.mem_span_image.1 hy he,
      fun e he hκe => ?_, ?_⟩
    · obtain rfl : e = f := hκ (hκe.trans hf.symm)
      have h0 : b.repr (r (b c * b d - u • b e)) e = 0 :=
        Finsupp.notMem_support_iff.1 fun h' => absurd (b.mem_span_image.1 h h').2
          hκe.ge.not_gt
      rw [map_sub, map_smul, hr e he, map_sub, map_smul, Basis.repr_self, Finsupp.sub_apply,
        Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, sub_eq_zero] at h0
      rwa [h0]
    · rw [← map_mul, ← hΦr]
      conv_lhs => rw [← b.linearCombination_repr (r (b c * b d)),
        Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun e _ => map_smul Φ _ _

end Skein.RogerYang
