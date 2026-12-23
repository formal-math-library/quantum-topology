import Canon.Other.Proofs.Lemmas.Algebra.OreGrowth
import Mathlib.Algebra.Field.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.FiniteType

/-!
# Generation and Ore property from top terms

Let a ring have a basis over a field whose products are multiples of the member of the summed
exponent, and let a family in an algebra map to elements with pairwise distinct top exponents.
If the family spans, the map is injective; if it is also filtered by a size with polynomially many
members of bounded size, the algebra and each of its retracts are Ore domains. If the top exponents
are additive and its top coefficients units over the ground ring up to a square root, finitely many
summands generate the quotients that keep them.

## Main definitions

* `Module.Basis.HasTop`: the top term of an element.

## Main results

* `Algebra.injective_of_hasTop`: a map with distinct top exponents on a spanning family.
* `Algebra.isDomain_and_ore_of_hasTop`: domain and both Ore conditions.
* `Algebra.mem_span_image_of_le`: a bound on an expansion bounds the members involved.
* `Algebra.finiteType_of_hasTop_add`: generation of an image when the top exponents are additive.
-/

open scoped nonZeroDivisors

namespace Module.Basis

variable {Λ K P : Type*} [Field K] [Ring P] [Algebra K P] [PartialOrder Λ] (e : Basis Λ K P)

/-- The element `a` has top exponent `x` with coefficient `l`: every exponent of its expansion is
at most `x`. -/
def HasTop (a : P) (x : Λ) (l : K) : Prop :=
  e.repr a x = l ∧ ∀ y, e.repr a y ≠ 0 → y ≤ x

variable {e}

/-- Top terms multiply. -/
theorem HasTop.mul [AddCommMonoid Λ] [IsOrderedCancelAddMonoid Λ] {tw : Λ → Λ → K}
    (hmul : ∀ x y, e x * e y = tw x y • e (x + y)) {a a' : P} {x x' : Λ} {l l' : K}
    (h : e.HasTop a x l) (h' : e.HasTop a' x' l') :
    e.HasTop (a * a') (x + x') (l * l' * tw x x') := by
  classical
  have hexp : a * a' = ∑ i ∈ (e.repr a).support, ∑ j ∈ (e.repr a').support,
      (e.repr a i * e.repr a' j * tw i j) • e (i + j) := by
    conv_lhs => rw [← e.linearCombination_repr a, ← e.linearCombination_repr a',
      Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, hmul, smul_smul, smul_smul]
  have hcoef : ∀ z, e.repr (a * a') z = ∑ i ∈ (e.repr a).support, ∑ j ∈ (e.repr a').support,
      if i + j = z then e.repr a i * e.repr a' j * tw i j else 0 := fun z => by
    simp [hexp, Finsupp.single_apply]
  refine ⟨?_, fun z hz => ?_⟩
  · rw [hcoef, Finset.sum_eq_single x ?_ ?_, Finset.sum_eq_single x' ?_ ?_, if_pos rfl, h.1, h'.1]
    · exact fun j _ hne => if_neg fun he => hne (add_left_cancel he)
    · intro hx
      simp [Finsupp.notMem_support_iff.1 hx]
    · intro i hi hne
      refine Finset.sum_eq_zero fun j hj => if_neg fun he => ?_
      exact (add_lt_add_of_lt_of_le (lt_of_le_of_ne (h.2 i (Finsupp.mem_support_iff.1 hi)) hne)
        (h'.2 j (Finsupp.mem_support_iff.1 hj))).ne he
    · intro hx
      simp [Finsupp.notMem_support_iff.1 hx]
  · rw [hcoef] at hz
    obtain ⟨i, hi, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨j, hj, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨rfl, -⟩ := ite_ne_right_iff.1 hz
    exact add_le_add (h.2 i (Finsupp.mem_support_iff.1 hi))
      (h'.2 j (Finsupp.mem_support_iff.1 hj))

end Module.Basis

namespace Algebra

variable {R K A P Λ ι : Type*} [CommRing R] [Field K] [Ring A] [Algebra R A] [Ring P] [Algebra K P]
  {B : Type*} [Ring B] [Algebra R B] [PartialOrder Λ] {e : Module.Basis Λ K P} {φ : R →+* K}
  {Ψ : A →+* P} {b : ι → A} {x : ι → Λ}
  {l : ι → K}

/-- Among members with coefficients the largest top exponents occur in the image. -/
private theorem repr_map_linearCombination (hΨ : ∀ (r : R) a, Ψ (r • a) = φ r • Ψ a)
    (htop : ∀ i, e.HasTop (Ψ (b i)) (x i) (l i)) (f : ι →₀ R) {i : ι}
    (hmax : ∀ j ∈ f.support, x i ≤ x j → j = i) :
    e.repr (Ψ (Finsupp.linearCombination R b f)) (x i) = φ (f i) * l i := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single i]
  · simp [hΨ, (htop i).1]
  · intro j hj hne
    by_contra h0
    have : e.repr (Ψ (b j)) (x i) ≠ 0 := fun h => h0 (by simp [hΨ, h])
    exact hne (hmax j hj ((htop j).2 _ this))
  · intro hi
    simp [Finsupp.notMem_support_iff.1 hi]

/-- If a combination has a member with coefficient, one of its members is maximal. -/
private theorem exists_maximal_top (hx : Function.Injective x) (f : ι →₀ R) {i : ι}
    (hi : i ∈ f.support) :
    ∃ j ∈ f.support, x i ≤ x j ∧ ∀ k ∈ f.support, x j ≤ x k → k = j := by
  classical
  obtain ⟨m, hm, hmax⟩ := (f.support.filter fun j => x i ≤ x j).exists_maximalFor x
    ⟨i, Finset.mem_filter.2 ⟨hi, le_rfl⟩⟩
  obtain ⟨hmf, him⟩ := Finset.mem_filter.1 hm
  exact ⟨m, hmf, him, fun k hk hmk => hx
    (le_antisymm (hmax (Finset.mem_filter.2 ⟨hk, him.trans hmk⟩) hmk) hmk)⟩

/-- A map under which a spanning family gets distinct top exponents is injective. -/
theorem injective_of_hasTop (hφ : Function.Injective φ)
    (hΨ : ∀ (r : R) a, Ψ (r • a) = φ r • Ψ a) (hspan : Submodule.span R (Set.range b) = ⊤)
    (htop : ∀ i, e.HasTop (Ψ (b i)) (x i) (l i)) (hl : ∀ i, l i ≠ 0) (hx : Function.Injective x) :
    Function.Injective Ψ := by
  refine (injective_iff_map_eq_zero Ψ).2 fun a ha => ?_
  obtain ⟨f, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (hspan ▸ Submodule.mem_top : a ∈ Submodule.span R (Set.range b))
  rw [← Finsupp.linearCombination_apply] at ha ⊢
  by_contra hne
  obtain ⟨i, hi⟩ : f.support.Nonempty :=
    Finsupp.support_nonempty_iff.2 fun h => hne (by simp [h])
  obtain ⟨j, hj, -, hmax⟩ := exists_maximal_top hx f hi
  have h := repr_map_linearCombination hΨ htop f hmax
  rw [ha, map_zero, Finsupp.zero_apply] at h
  exact Finsupp.mem_support_iff.1 hj
    (hφ ((mul_eq_zero.1 h.symm).resolve_right (hl j) |>.trans (map_zero φ).symm))

/-- **Ore domains from top terms**, for a retract `B` of the algebra. -/
theorem isDomain_and_ore_of_hasTop [NoZeroDivisors P] [Nontrivial P] (hφ : Function.Injective φ)
    (hΨ : ∀ (r : R) a, Ψ (r • a) = φ r • Ψ a) (hspan : Submodule.span R (Set.range b) = ⊤)
    (htop : ∀ i, e.HasTop (Ψ (b i)) (x i) (l i)) (hl : ∀ i, l i ≠ 0) (hx : Function.Injective x)
    (size : ι → ℕ)
    (hfilt : ∀ i j, b i * b j ∈ Submodule.span R (b '' {k | size k ≤ size i + size j}))
    (C d : ℕ) (hfin : ∀ n, ∃ s : Finset ι, s.card ≤ C * (n + 1) ^ d ∧ ∀ i, size i ≤ n → i ∈ s)
    (incl : B →ₐ[R] A) (proj : A →ₐ[R] B) (hproj : proj.comp incl = AlgHom.id R B) :
    IsDomain B ∧ Nonempty (OreLocalization.OreSet B⁰) ∧
      Nonempty (OreLocalization.OreSet Bᵐᵒᵖ⁰) := by
  have : Nontrivial R := φ.domain_nontrivial
  have hinj := injective_of_hasTop hφ hΨ hspan htop hl hx
  have : NoZeroDivisors A := hinj.noZeroDivisors Ψ (map_zero Ψ) (map_mul Ψ)
  have : Nontrivial A := Ψ.domain_nontrivial
  have halg : Function.Injective (algebraMap R A) := by
    refine (injective_iff_map_eq_zero _).2 fun r hr => ?_
    have h := congrArg Ψ hr
    rw [Algebra.algebraMap_eq_smul_one, hΨ, map_one, map_zero, smul_eq_zero] at h
    exact hφ ((h.resolve_right one_ne_zero).trans (map_zero φ).symm)
  have hincl : Function.Injective incl :=
    Function.LeftInverse.injective fun x => DFunLike.congr_fun hproj x
  have hsurj : Function.Surjective proj := fun x => ⟨incl x, DFunLike.congr_fun hproj x⟩
  have : NoZeroDivisors B := hincl.noZeroDivisors incl (map_zero incl) (map_mul incl)
  have : Nontrivial B := incl.toRingHom.domain_nontrivial
  have hdomB : IsDomain B := NoZeroDivisors.to_isDomain B
  refine ⟨hdomB, Algebra.nonempty_oreSet_of_polynomial_growth
    (fun r r' h => halg (by rw [← incl.commutes r, ← incl.commutes r', h]))
    (proj ∘ b) size ?_ (fun i j => ?_) C d hfin⟩
  · rw [Set.range_comp]
    refine (Submodule.map_span proj.toLinearMap _).symm.trans ?_
    rw [hspan, Submodule.map_top, LinearMap.range_eq_top]
    exact hsurj
  · rw [Set.image_comp, Function.comp_apply, Function.comp_apply, ← map_mul]
    exact Submodule.map_span proj.toLinearMap _ ▸ Submodule.mem_map_of_mem (hfilt i j)

/-- A member of the span whose expansion stays below an exponent only involves members with
exponents below it. -/
theorem mem_span_image_of_le (hφ : Function.Injective φ)
    (hΨ : ∀ (r : R) a, Ψ (r • a) = φ r • Ψ a) (htop : ∀ i, e.HasTop (Ψ (b i)) (x i) (l i))
    (hl : ∀ i, l i ≠ 0) (hx : Function.Injective x) {a : A}
    (ha : a ∈ Submodule.span R (Set.range b)) {z : Λ} (hz : ∀ y, e.repr (Ψ a) y ≠ 0 → y ≤ z) :
    a ∈ Submodule.span R (b '' {i | x i ≤ z}) := by
  obtain ⟨f, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ha
  rw [← Finsupp.linearCombination_apply] at hz ⊢
  refine (Finsupp.mem_span_image_iff_linearCombination R).2 ⟨f, ?_, rfl⟩
  refine (Finsupp.mem_supported R f).2 fun i hi => ?_
  obtain ⟨j, hj, hij, hmax⟩ := exists_maximal_top hx f hi
  refine hij.trans (hz _ ?_)
  rw [repr_map_linearCombination hΨ htop f hmax]
  exact mul_ne_zero (fun h => Finsupp.mem_support_iff.1 hj (hφ (h.trans (map_zero φ).symm))) (hl j)

/-- **Generation from additive tops.** Let a spanning family have additive exponents, with a
smaller size below each, and let a surjective algebra map kill the members that are not `good`; it
is enough that they span up to elements that both maps kill. If the good ones are sums of finitely
many, the target is finitely generated. -/
theorem finiteType_of_hasTop_add [Add ι] [AddCommMonoid Λ] [IsOrderedCancelAddMonoid Λ]
    (q : A →ₐ[R] B) (hφ : Function.Injective φ)
    (hΨ : ∀ (r : R) a, Ψ (r • a) = φ r • Ψ a)
    (htop : ∀ i, e.HasTop (Ψ (b i)) (x i) (l i)) (hl : ∀ i, ∃ u : Rˣ, l i ^ 2 = φ u)
    {tw : Λ → Λ → K} (htw : ∀ y z, ∃ u : Rˣ, tw y z ^ 2 = φ u)
    (hmul : ∀ y z, e y * e z = tw y z • e (y + z)) (size : ι → ℕ)
    (hxadd : ∀ i j, x (i + j) = x i + x j)
    (hstrict : ∀ i j, x i ≤ x j → i ≠ j → size i < size j)
    (hspan : ∀ a, ∃ a' ∈ Submodule.span R (Set.range b), Ψ a' = Ψ a ∧ q a' = q a)
    (hq : Function.Surjective q) (good : Set ι) (hzero : ∀ i ∉ good, q (b i) = 0) (gens : Finset ι)
    (hgens : ∀ i ∈ good, i ∈ gens ∨ ∃ g ∈ gens, ∃ j, g + j = i ∧ size j < size i) :
    Algebra.FiniteType R B := by
  classical
  have : Nontrivial R := φ.domain_nontrivial
  have hl0 : ∀ i, l i ≠ 0 := fun i h => by
    obtain ⟨u, hu⟩ := hl i
    rw [h, zero_pow two_ne_zero] at hu
    exact u.ne_zero (hφ (hu.symm.trans (map_zero φ).symm))
  have hx : Function.Injective x := fun i j h => by
    by_contra hne
    exact lt_asymm (hstrict i j h.le hne) (hstrict j i h.ge (Ne.symm hne))
  let S : Subalgebra R B := Algebra.adjoin R ((fun i => q (b i)) '' (gens : Set ι))
  suffices ∀ n i, size i = n → q (b i) ∈ S by
    refine ⟨⟨gens.image fun i => q (b i), top_le_iff.1 fun a _ => ?_⟩⟩
    rw [Finset.coe_image]
    obtain ⟨a, rfl⟩ := hq a
    obtain ⟨a', ha', -, hqa⟩ := hspan a
    rw [← hqa]
    exact (Submodule.span_le (p := (Subalgebra.toSubmodule S).comap q.toLinearMap)).2
      (Set.range_subset_iff.2 fun i => this (size i) i rfl) ha'
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i hi
  by_cases hgood : i ∈ good
  swap
  · rw [hzero i hgood]
    exact zero_mem S
  obtain hg | ⟨g, hg, j, hij, hj⟩ := hgens i hgood
  · exact Algebra.subset_adjoin ⟨i, hg, rfl⟩
  obtain ⟨p, hp, hΨp, hqp⟩ := hspan (b g * b j)
  obtain ⟨f, hfp⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hp
  rw [← Finsupp.linearCombination_apply] at hfp
  have hc := (htop g).mul hmul (htop j)
  rw [← hxadd, hij, ← map_mul, ← hΨp, ← hfp] at hc
  obtain ⟨v, hv⟩ := hl g
  obtain ⟨v', hv'⟩ := hl j
  obtain ⟨w, hw⟩ := htw (x g) (x j)
  have hle : ∀ k ∈ f.support, x k ≤ x i := fun k hk => by
    obtain ⟨m, hm, hkm, hmax⟩ := exists_maximal_top hx f hk
    refine hkm.trans (hc.2 _ ?_)
    rw [repr_map_linearCombination hΨ htop f hmax]
    exact mul_ne_zero (fun h => Finsupp.mem_support_iff.1 hm (hφ (h.trans (map_zero φ).symm)))
      (hl0 m)
  have hcoef : φ (f i) * l i = l g * l j * tw (x g) (x j) := by
    rw [← hc.1, repr_map_linearCombination hΨ htop f fun k hk h =>
      hx (le_antisymm (hle k hk) h)]
  have hunit : IsUnit (f i) := by
    obtain ⟨u, hu⟩ := hl i
    have h2 : f i ^ 2 * u = (v * v' * w : Rˣ) := hφ (by
      rw [map_mul, map_pow, ← hu, ← mul_pow, hcoef, mul_pow, mul_pow, hv, hv', hw,
        Units.val_mul, Units.val_mul, map_mul, map_mul])
    rw [← isUnit_pow_iff two_ne_zero]
    exact isUnit_of_mul_isUnit_left (h2 ▸ (v * v' * w : Rˣ).isUnit)
  have hmem : q (b g * b j) ∈ S := by
    rw [map_mul]
    exact S.mul_mem (Algebra.subset_adjoin ⟨g, hg, rfl⟩) (ih _ (hi ▸ hj) j rfl)
  rw [← hqp, ← hfp, Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.add_sum_erase _ _
    (Finsupp.mem_support_iff.2 hunit.ne_zero), map_add, map_smul, map_sum] at hmem
  have hrest : ∑ k ∈ f.support.erase i, q (f k • b k) ∈ S := by
    refine S.sum_mem fun k hk => ?_
    rw [map_smul]
    obtain ⟨hne, hk⟩ := Finset.mem_erase.1 hk
    exact S.smul_mem (ih _ (hi ▸ hstrict k i (hle k hk) hne) k rfl) _
  obtain ⟨r, hr⟩ := hunit
  have := S.sub_mem hmem hrest
  rw [add_sub_cancel_right, ← hr] at this
  simpa [smul_smul] using S.smul_mem this (↑r⁻¹ : R)

end Algebra
