import Canon.Lemmas.VonNeumann.Basic
import Canon.Lemmas.VonNeumann.MinimalProjection
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Orthogonal families of projections in a von Neumann algebra

A von Neumann algebra in which the number of pairwise orthogonal nonzero projections is bounded
has a finite partition of the identity into minimal projections and is finite-dimensional.
Conversely a finite-dimensional algebra bounds the size of such families by its dimension.

## Main results

* `VonNeumannAlgebra.exists_minimal_projections_sum_eq_one`: the partition into minimal
  projections.
* `VonNeumannAlgebra.finiteDimensional_of_card_orthogonal_le`: the algebra is finite-dimensional.
* `VonNeumannAlgebra.card_orthogonal_le_finrank`: the converse bound.
-/

universe u

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An element between two projections `p` and `q` whose corners are scalars is determined, up to
a scalar, by any nonzero one. -/
theorem exists_smul_eq_of_scalar_corners (A : VonNeumannAlgebra H) {p q x y : H →L[ℂ] H}
    (hp : ∀ a ∈ A, ∃ c : ℂ, p * a * p = c • p) (hq : ∀ a ∈ A, ∃ c : ℂ, q * a * q = c • q)
    (hxA : x ∈ A) (hyA : y ∈ A) (hpx : p * x = x) (hxp : star x * p = star x) (hxq : x * q = x)
    (hqx : q * star x = star x) (hpy : p * y = y) (hyq : y * q = y) (hx : x ≠ 0) :
    ∃ c : ℂ, y = c • x := by
  obtain ⟨d, hd⟩ := hp _ (mul_mem hxA (star_mem hxA))
  obtain ⟨e, he⟩ := hq _ (mul_mem (star_mem hxA) hyA)
  rw [← mul_assoc p x, hpx, mul_assoc x, hxp] at hd
  rw [← mul_assoc q (star x), hqx, mul_assoc (star x), hyq] at he
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hd
    exact hx ((CStarRing.mul_star_self_eq_zero_iff x).mp hd)
  refine ⟨d⁻¹ * e, ?_⟩
  have h : d • y = e • x := by
    calc d • y = d • (p * y) := by rw [hpy]
      _ = x * (star x * y) := by rw [← smul_mul_assoc, ← hd, mul_assoc]
      _ = e • x := by rw [he, mul_smul_comm, hxq]
  rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ hd0, one_smul]

/-- Pairwise orthogonal nonzero projections of a von Neumann algebra are linearly independent. -/
theorem linearIndependent_orthogonal (A : VonNeumannAlgebra H) (s : Finset (H →L[ℂ] H))
    (hs : ∀ p ∈ s, p ∈ A ∧ IsStarProjection p ∧ p ≠ 0)
    (ho : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p * q = 0) :
    LinearIndependent ℂ (fun p : s => (⟨p, (hs p p.2).1⟩ : A.toStarSubalgebra)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h0 : ∑ p : s, c p • (p : H →L[ℂ] H) = 0 := by
    simpa using congrArg Subtype.val hc
  have h1 := congrArg (fun T => (j : H →L[ℂ] H) * T) h0
  simp only [Finset.mul_sum, mul_zero, mul_smul_comm] at h1
  rw [Finset.sum_eq_single j (fun p _ hp => by
    rw [ho j j.2 p p.2 (fun e => hp (Subtype.ext e.symm)), smul_zero])
    (fun h => absurd (Finset.mem_univ j) h), (hs j j.2).2.1.isIdempotentElem.eq] at h1
  exact (smul_eq_zero.mp h1).resolve_right (hs j j.2).2.2

/-- In a finite-dimensional von Neumann algebra there are at most as many pairwise orthogonal
nonzero projections as the dimension. -/
theorem card_orthogonal_le_finrank (A : VonNeumannAlgebra H)
    [FiniteDimensional ℂ A.toStarSubalgebra] (s : Finset (H →L[ℂ] H))
    (hs : ∀ p ∈ s, p ∈ A ∧ IsStarProjection p ∧ p ≠ 0)
    (ho : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p * q = 0) :
    s.card ≤ Module.finrank ℂ A.toStarSubalgebra := by
  simpa using (linearIndependent_orthogonal A s hs ho).fintype_card_le_finrank

/-- If the number of pairwise orthogonal nonzero projections of `A` is bounded, the identity is a
finite sum of pairwise orthogonal minimal projections of `A`. -/
theorem exists_minimal_projections_sum_eq_one (A : VonNeumannAlgebra H) (n : ℕ)
    (hn : ∀ s : Finset (H →L[ℂ] H), (∀ p ∈ s, p ∈ A ∧ IsStarProjection p ∧ p ≠ 0) →
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → p * q = 0) → s.card ≤ n) :
    ∃ s : Finset (H →L[ℂ] H), (∀ p ∈ s, p ∈ A ∧ IsStarProjection p ∧ p ≠ 0 ∧
        ∀ g ∈ A, IsStarProjection g → p * g = g → g = 0 ∨ g = p) ∧
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → p * q = 0) ∧ ∑ p ∈ s, p = 1 ∧ s.card ≤ n := by
  classical
  let good : Finset (H →L[ℂ] H) → Prop := fun s =>
    (∀ p ∈ s, p ∈ A ∧ IsStarProjection p ∧ p ≠ 0) ∧ ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p * q = 0
  let k := Nat.findGreatest (fun m => ∃ s, good s ∧ s.card = m) n
  have hk : ∃ s, good s ∧ s.card = k :=
    Nat.findGreatest_spec (P := fun m => ∃ s, good s ∧ s.card = m) (Nat.zero_le n)
      ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨s, ⟨hs, ho⟩, hsk⟩ := hk
  have hmax : ∀ t, good t → t.card ≤ k := fun t ht =>
    Nat.le_findGreatest (hn t ht.1 ht.2) ⟨t, ht, rfl⟩
  have hsum : IsStarProjection (∑ p ∈ s, p) := by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_eq_single p (fun q hq hqp => ho p hp q hq hqp.symm) (fun h => absurd hp h),
        (hs p hp).2.1.isIdempotentElem.eq]
    · rw [isSelfAdjoint_iff, star_sum]
      exact Finset.sum_congr rfl fun p hp => (hs p hp).2.1.isSelfAdjoint.star_eq
  have hleft : ∀ p ∈ s, p * ∑ q ∈ s, q = p := fun p hp => by
    rw [Finset.mul_sum, Finset.sum_eq_single p (fun q hq hqp => ho p hp q hq hqp.symm)
      (fun h => absurd hp h), (hs p hp).2.1.isIdempotentElem.eq]
  have hright : ∀ p ∈ s, (∑ q ∈ s, q) * p = p := fun p hp => by
    rw [Finset.sum_mul, Finset.sum_eq_single p (fun q hq hqp => ho q hq p hp hqp)
      (fun h => absurd hp h), (hs p hp).2.1.isIdempotentElem.eq]
  -- the sum is the identity
  have hone : ∑ p ∈ s, p = 1 := by
    by_contra hne
    set f := (1 : H →L[ℂ] H) - ∑ p ∈ s, p with hf
    have hf0 : f ≠ 0 := fun h => hne (sub_eq_zero.mp h).symm
    have hpf : ∀ p ∈ s, p * f = 0 := fun p hp => by
      rw [hf, mul_sub, mul_one, hleft p hp, sub_self]
    have hfp : ∀ p ∈ s, f * p = 0 := fun p hp => by
      rw [hf, sub_mul, one_mul, hright p hp, sub_self]
    have hfs : f ∉ s := fun h => hf0 (by
      rw [← (hs f h).2.1.isIdempotentElem.eq]; exact hpf f h)
    have := hmax (insert f s) ⟨fun p hp => by
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact ⟨sub_mem (one_mem A) (sum_mem fun p hp => (hs p hp).1), hsum.one_sub, hf0⟩
        · exact hs p hp,
      fun p hp q hq hpq => by
        rcases Finset.mem_insert.mp hp with rfl | hp' <;>
          rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact absurd rfl hpq
        · exact hfp q hq'
        · exact hpf p hp'
        · exact ho p hp' q hq' hpq⟩
    rw [Finset.card_insert_of_notMem hfs] at this
    omega
  refine ⟨s, fun p hp => ⟨(hs p hp).1, (hs p hp).2.1, (hs p hp).2.2, fun g hg hgp hpg => ?_⟩,
    ho, hone, hn s hs ho⟩
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨hg0, hgp'⟩ := hne
  have hgpr : g * p = g := by
    have := congrArg star hpg
    rwa [star_mul, hgp.isSelfAdjoint.star_eq, (hs p hp).2.1.isSelfAdjoint.star_eq] at this
  set f := p - g with hf
  have hf0 : f ≠ 0 := fun h => hgp' (sub_eq_zero.mp h).symm
  have hfproj : IsStarProjection f :=
    hgp.sub_of_mul_eq_left (hs p hp).2.1 hgpr
  have hgf : g * f = 0 := by rw [hf, mul_sub, hgpr, hgp.isIdempotentElem.eq, sub_self]
  have hfg : f * g = 0 := by rw [hf, sub_mul, hpg, hgp.isIdempotentElem.eq, sub_self]
  have hgq : ∀ q ∈ s, q ≠ p → g * q = 0 ∧ q * g = 0 := fun q hq hqp => by
    constructor
    · rw [← hgpr, mul_assoc, ho p hp q hq hqp.symm, mul_zero]
    · rw [← hpg, ← mul_assoc, ho q hq p hp hqp, zero_mul]
  have hfq : ∀ q ∈ s, q ≠ p → f * q = 0 ∧ q * f = 0 := fun q hq hqp => by
    constructor
    · rw [hf, sub_mul, ho p hp q hq hqp.symm, (hgq q hq hqp).1, sub_self]
    · rw [hf, mul_sub, ho q hq p hp hqp, (hgq q hq hqp).2, sub_self]
  have hgne : g ≠ f := fun h => hg0 (by
    rw [← hgp.isIdempotentElem.eq]; nth_rw 2 [h]; exact hgf)
  have hgs : g ∉ s.erase p := fun h => hg0 (by
    obtain ⟨hne', hmem⟩ := Finset.mem_erase.mp h
    rw [← hgp.isIdempotentElem.eq]; exact (hgq g hmem hne').1)
  have hfs : f ∉ insert g (s.erase p) := fun h => by
    rcases Finset.mem_insert.mp h with h | h
    · exact hgne h.symm
    · obtain ⟨hne', hmem⟩ := Finset.mem_erase.mp h
      exact hf0 (by rw [← hfproj.isIdempotentElem.eq]; exact (hfq f hmem hne').1)
  have := hmax (insert f (insert g (s.erase p))) ⟨fun q hq => by
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ⟨sub_mem (hs p hp).1 hg, hfproj, hf0⟩
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ⟨hg, hgp, hg0⟩
      · exact hs q (Finset.mem_of_mem_erase hq),
    fun a ha b hb hab => by
      simp only [Finset.mem_insert, Finset.mem_erase] at ha hb
      rcases ha with rfl | rfl | ⟨ha, ha'⟩ <;> rcases hb with rfl | rfl | ⟨hb, hb'⟩
      · exact absurd rfl hab
      · exact hfg
      · exact (hfq b hb' hb).1
      · exact hgf
      · exact absurd rfl hab
      · exact (hgq b hb' hb).1
      · exact (hfq a ha' ha).2
      · exact (hgq a ha' ha).2
      · exact ho a ha' b hb' hab⟩
  rw [Finset.card_insert_of_notMem hfs, Finset.card_insert_of_notMem hgs,
    Finset.card_erase_of_mem hp] at this
  have : 0 < s.card := Finset.card_pos.mpr ⟨p, hp⟩
  omega

/-- A von Neumann algebra with a bound on the number of pairwise orthogonal nonzero projections
is finite-dimensional. -/
theorem finiteDimensional_of_card_orthogonal_le (A : VonNeumannAlgebra H) (n : ℕ)
    (hn : ∀ s : Finset (H →L[ℂ] H), (∀ p ∈ s, p ∈ A ∧ IsStarProjection p ∧ p ≠ 0) →
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → p * q = 0) → s.card ≤ n) :
    FiniteDimensional ℂ A.toStarSubalgebra := by
  classical
  obtain ⟨s, hs, ho, hone, -⟩ := exists_minimal_projections_sum_eq_one A n hn
  have hcorner : ∀ p ∈ s, ∀ a ∈ A, ∃ c : ℂ, p * a * p = c • p := fun p hp a ha =>
    exists_smul_eq_of_minimalProjection A (hs p hp).2.1 (hs p hp).1 (hs p hp).2.2.2 ha
  -- each block is spanned by one operator
  have hblock : ∀ i : s × s, ∃ v : H →L[ℂ] H, ∀ a ∈ A,
      ∃ c : ℂ, (i.1 : H →L[ℂ] H) * a * i.2 = c • v := by
    rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    by_cases h : ∀ a ∈ A, p * a * q = 0
    · exact ⟨0, fun a ha => ⟨0, by simp [h a ha]⟩⟩
    simp only [not_forall] at h
    obtain ⟨a, ha, hne⟩ := h
    refine ⟨p * a * q, fun b hb => ?_⟩
    have hpp := (hs p hp).2.1.isIdempotentElem.eq
    have hqq := (hs q hq).2.1.isIdempotentElem.eq
    refine exists_smul_eq_of_scalar_corners A (hcorner p hp) (hcorner q hq)
      (mul_mem (mul_mem (hs p hp).1 ha) (hs q hq).1)
      (mul_mem (mul_mem (hs p hp).1 hb) (hs q hq).1) ?_ ?_ ?_ ?_ ?_ ?_ hne
    · rw [← mul_assoc, ← mul_assoc, hpp]
    · rw [star_mul, star_mul, (hs p hp).2.1.isSelfAdjoint.star_eq,
        (hs q hq).2.1.isSelfAdjoint.star_eq, mul_assoc, mul_assoc, hpp]
    · rw [mul_assoc, hqq]
    · rw [star_mul, star_mul, (hs p hp).2.1.isSelfAdjoint.star_eq,
        (hs q hq).2.1.isSelfAdjoint.star_eq, ← mul_assoc, hqq]
    · rw [← mul_assoc, ← mul_assoc, hpp]
    · rw [mul_assoc, hqq]
  choose v hv using hblock
  have hle : Subalgebra.toSubmodule A.toStarSubalgebra.toSubalgebra ≤
      Submodule.span ℂ (Set.range v) := by
    intro a ha
    have : a = ∑ i : s × s, (i.1 : H →L[ℂ] H) * a * i.2 := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_coe_sort s fun p => p, hone, one_mul,
        mul_one]
    rw [this]
    refine sum_mem fun i _ => ?_
    obtain ⟨c, hc⟩ := hv i a ha
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  exact (Submodule.finiteDimensional_of_le hle :
    FiniteDimensional ℂ (Subalgebra.toSubmodule A.toStarSubalgebra.toSubalgebra))

end VonNeumannAlgebra
