/-
Norm and difference of a free cyclic permutation module.
-/
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Free cyclic permutation modules

An element of prime order of a group moves the points of a set on which it fixes none in free
orbits. In the module of finite combinations of the points a combination killed by the norm is then
a difference, and one kept by the element is a norm. This is the vanishing of Tate cohomology of a
free module, said without cohomology.

## Main definitions

* `permute k g`: the linear action of `g` on the combinations of the points.
* `orbitNorm k g`: the sum of the actions of the powers of `g` below its order.

## Main results

* `exists_orbitNorm_eq`, `exists_permute_sub_eq`: fixed combinations are norms, and those without
  norm are differences.
-/

open Finset

namespace NormalSurfaces.SeifertClass

variable (k : Type*) [CommRing k] {Q X : Type*} [Group Q] [MulAction Q X]

/-- The action of a group element on the combinations of the points. -/
noncomputable def permute (g : Q) : (X →₀ k) →ₗ[k] (X →₀ k) :=
  Finsupp.lmapDomain k k (g • ·)

/-- The sum over the powers below the order. -/
noncomputable def orbitNorm (g : Q) : (X →₀ k) →ₗ[k] (X →₀ k) :=
  ∑ i ∈ range (orderOf g), permute k (g ^ i)

variable {k}

/-- The value at a point. -/
theorem permute_apply (g : Q) (f : X →₀ k) (x : X) : permute k g f x = f (g⁻¹ • x) := by
  rw [permute, Finsupp.lmapDomain_apply]
  conv_lhs => rw [← smul_inv_smul g x]
  exact Finsupp.mapDomain_apply (MulAction.injective g) f _

/-- On one point. -/
theorem permute_single (g : Q) (x : X) (a : k) :
    permute k g (Finsupp.single x a) = Finsupp.single (g • x) a :=
  Finsupp.mapDomain_single

/-- The action is multiplicative. -/
theorem permute_mul (g h : Q) (f : X →₀ k) : permute k (g * h) f = permute k g (permute k h f) := by
  ext x
  rw [permute_apply, permute_apply, permute_apply, mul_inv_rev, mul_smul]

/-- The identity acts trivially. -/
theorem permute_one (f : X →₀ k) : permute k (1 : Q) f = f := by
  ext x
  rw [permute_apply, inv_one, one_smul]

/-- The norm, summed. -/
theorem orbitNorm_apply (g : Q) (f : X →₀ k) :
    orbitNorm k g f = ∑ i ∈ range (orderOf g), permute k (g ^ i) f := by
  rw [orbitNorm, LinearMap.sum_apply]

/-- The norm kills differences. -/
theorem orbitNorm_permute_sub (g : Q) (f : X →₀ k) :
    orbitNorm k g (permute k g f - f) = 0 := by
  rw [map_sub, orbitNorm_apply, orbitNorm_apply, ← sum_sub_distrib,
    show (∑ i ∈ range (orderOf g), (permute k (g ^ i) (permute k g f) - permute k (g ^ i) f)) =
      ∑ i ∈ range (orderOf g), (permute k (g ^ (i + 1)) f - permute k (g ^ i) f) from
      sum_congr rfl fun i _ => by rw [← permute_mul, ← pow_succ],
    sum_range_sub (fun i => permute k (g ^ i) f), pow_orderOf_eq_one, pow_zero, sub_self]

/-- A norm is kept. -/
theorem permute_orbitNorm (g : Q) (f : X →₀ k) :
    permute k g (orbitNorm k g f) = orbitNorm k g f := by
  rw [orbitNorm_apply, map_sum, ← sub_eq_zero, ← sum_sub_distrib,
    show (∑ i ∈ range (orderOf g), (permute k g (permute k (g ^ i) f) - permute k (g ^ i) f)) =
      ∑ i ∈ range (orderOf g), (permute k (g ^ (i + 1)) f - permute k (g ^ i) f) from
      sum_congr rfl fun i _ => by rw [← permute_mul, ← pow_succ'],
    sum_range_sub (fun i => permute k (g ^ i) f), pow_orderOf_eq_one, pow_zero, sub_self]

/-- The norm at a fixed point is the value times the order. -/
theorem orbitNorm_apply_fixed {g : Q} {x : X} (hx : g • x = x) (f : X →₀ k) :
    orbitNorm k g f x = orderOf g * f x := by
  have hpow : ∀ i : ℕ, (g ^ i) • x = x := fun i => by
    induction i with
    | zero => rw [pow_zero, one_smul]
    | succ i ih => rw [pow_succ, mul_smul, hx, ih]
  rw [orbitNorm_apply, Finsupp.finsetSum_apply,
    sum_congr rfl fun i _ => show permute k (g ^ i) f x = f x by
      rw [permute_apply, inv_smul_eq_iff.2 (hpow i).symm],
    sum_const, card_range, nsmul_eq_mul]

variable {g : Q} (hg : (orderOf g).Prime) (hfree : ∀ x : X, g • x ≠ x)
include hg hfree

/-- In a free orbit exactly one power below the order carries a chosen point to a given one. -/
theorem exists_unique_power :
    ∃ R : Set X, ∀ x : X, ∃! i, i ∈ range (orderOf g) ∧ (g ^ i)⁻¹ • x ∈ R := by
  classical
  let s := MulAction.orbitRel (Subgroup.zpowers g) X
  refine ⟨Set.range fun c : Quotient s => c.out, fun x => ?_⟩
  have hfix : ∀ (y : X), ∀ i < orderOf g, (g ^ i) • y = y → i = 0 := fun y i hi e => by
    by_contra h0
    have hcop : Nat.Coprime i (orderOf g) :=
      Nat.coprime_comm.1 ((hg.coprime_iff_not_dvd).2 fun h =>
        absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h) (not_le.2 hi))
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
    refine hfree y ?_
    have : g ∈ MulAction.stabilizer Q y :=
      hm ▸ Subgroup.pow_mem _ (MulAction.mem_stabilizer_iff.2 e) m
    exact MulAction.mem_stabilizer_iff.1 this
  obtain ⟨⟨a, ha⟩, hx⟩ : ∃ a : Subgroup.zpowers g, a • (⟦x⟧ : Quotient s).out = x :=
    MulAction.orbitRel_apply.1 (Setoid.symm' _ (Quotient.mk_out (s := s) x))
  rw [← IsOfFinOrder.mem_powers_iff_mem_zpowers (orderOf_pos_iff.1 hg.pos),
    IsOfFinOrder.mem_powers_iff_mem_range_orderOf (orderOf_pos_iff.1 hg.pos)] at ha
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
  refine ⟨i, ⟨hi, ⟨⟦x⟧, ?_⟩⟩, ?_⟩
  · exact eq_inv_smul_iff.2 hx
  rintro j ⟨hj, c, hc⟩
  have hjx : (g ^ j) • c.out = x := eq_inv_smul_iff.1 hc
  have hcx : c = ⟦x⟧ := by
    rw [← c.out_eq]
    refine Quotient.sound (Setoid.symm' _ ?_)
    exact MulAction.orbitRel_apply.2 ⟨⟨g ^ j, Subgroup.npow_mem_zpowers g j⟩, hjx⟩
  subst hcx
  have e : (g ^ i) • (⟦x⟧ : Quotient s).out = (g ^ j) • (⟦x⟧ : Quotient s).out := hx.trans hjx.symm
  set y := (⟦x⟧ : Quotient s).out
  have key : ∀ a b, a ≤ b → b < orderOf g → (g ^ a) • y = (g ^ b) • y → a = b := by
    intro a b hab hb e
    have : (g ^ (b - a)) • y = y := by
      refine MulAction.injective (g ^ a) ?_
      change g ^ a • g ^ (b - a) • y = g ^ a • y
      rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' hab, e]
    have h0 := hfix y (b - a) (by omega) this
    omega
  rcases le_total i j with h | h
  · exact (key i j h (mem_range.1 hj) e).symm
  · exact key j i h (mem_range.1 hi) e.symm

/-- A combination is put together from its parts on chosen points. -/
theorem exists_parts (f : X →₀ k) :
    ∃ part : ℕ → X →₀ k, f = ∑ i ∈ range (orderOf g), permute k (g ^ i) (part i) ∧
      (permute k g f = f → ∀ i, part i = part 0) ∧
      (orbitNorm k g f = 0 → ∑ i ∈ range (orderOf g), part i = 0) := by
  classical
  obtain ⟨R, hR⟩ := exists_unique_power hg hfree
  set part := fun i => (permute k (g ^ i)⁻¹ f).filter (· ∈ R) with hpart
  have hsum : f = ∑ i ∈ range (orderOf g), permute k (g ^ i) (part i) := by
    ext x
    obtain ⟨i, ⟨hi, hiR⟩, huniq⟩ := hR x
    rw [Finsupp.finsetSum_apply, sum_eq_single_of_mem i hi fun j hj hne => ?_]
    · simp only [hpart]
      rw [permute_apply, Finsupp.filter_apply_pos _ _ hiR, permute_apply, inv_inv, smul_inv_smul]
    · simp only [hpart]
      rw [permute_apply, Finsupp.filter_apply_neg _ _ fun h => hne (huniq j ⟨hj, h⟩)]
  refine ⟨part, hsum, fun hf i => ?_, fun hf => ?_⟩
  · have hpow : ∀ n : ℕ, permute k (g ^ n) f = f := fun n => by
      induction n with
      | zero => rw [pow_zero, permute_one]
      | succ n ih => rw [pow_succ, permute_mul, hf, ih]
    have hinv : ∀ n : ℕ, permute k (g ^ n)⁻¹ f = f := fun n => by
      conv_lhs => rw [← hpow n, ← permute_mul, inv_mul_cancel, permute_one]
    simp only [hpart, hinv]
  · have hnorm : ∀ (i : ℕ) (u : X →₀ k),
        orbitNorm k g (permute k (g ^ i) u) = orbitNorm k g u := fun i u => by
      induction i with
      | zero => rw [pow_zero, permute_one]
      | succ i ih =>
        rw [pow_succ', permute_mul, ← ih, ← sub_eq_zero, ← map_sub, orbitNorm_permute_sub]
    rw [hsum, map_sum, sum_congr rfl fun i _ => hnorm i (part i), ← map_sum] at hf
    set S := ∑ i ∈ range (orderOf g), part i with hS
    have hsupp : ∀ x, x ∉ R → S x = 0 := fun x hx => by
      rw [hS, Finsupp.finsetSum_apply]
      exact sum_eq_zero fun i _ => Finsupp.filter_apply_neg _ _ hx
    ext x
    by_cases hx : x ∈ R
    swap
    · exact hsupp x hx
    obtain ⟨i, -, huniq⟩ := hR x
    have h0 : i = 0 := (huniq 0 ⟨mem_range.2 hg.pos, by rwa [pow_zero, inv_one, one_smul]⟩).symm
    have := DFunLike.congr_fun hf x
    rwa [orbitNorm_apply, Finsupp.finsetSum_apply, sum_eq_single_of_mem 0 (mem_range.2 hg.pos)
      fun j hj hne => ?_, permute_apply, pow_zero, inv_one, one_smul] at this
    rw [permute_apply]
    exact hsupp _ fun h => hne ((huniq j ⟨hj, h⟩).trans h0)

/-- **A kept combination of freely moved points is a norm.** -/
theorem exists_orbitNorm_eq {f : X →₀ k} (hf : permute k g f = f) :
    ∃ u, orbitNorm k g u = f := by
  obtain ⟨part, hsum, hconst, -⟩ := exists_parts hg hfree f
  refine ⟨part 0, ?_⟩
  rw [orbitNorm_apply]
  conv_rhs => rw [hsum]
  exact sum_congr rfl fun i _ => by rw [hconst hf i]

/-- **A combination of freely moved points without norm is a difference.** -/
theorem exists_permute_sub_eq {f : X →₀ k} (hf : orbitNorm k g f = 0) :
    ∃ u, permute k g u - u = f := by
  obtain ⟨part, hsum, -, hzero⟩ := exists_parts hg hfree f
  replace hzero := hzero hf
  refine ⟨∑ i ∈ range (orderOf g), ∑ l ∈ range i, permute k (g ^ l) (part i), ?_⟩
  rw [map_sum, ← sum_sub_distrib]
  conv_rhs => rw [hsum, ← sub_zero (∑ i ∈ range _, _), ← hzero, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum, ← sum_sub_distrib,
    sum_congr rfl fun l _ => show permute k g (permute k (g ^ l) (part i)) -
      permute k (g ^ l) (part i) = permute k (g ^ (l + 1)) (part i) - permute k (g ^ l) (part i) by
        rw [← permute_mul, ← pow_succ'],
    sum_range_sub (fun l => permute k (g ^ l) (part i)), pow_zero, permute_one]

end NormalSurfaces.SeifertClass
