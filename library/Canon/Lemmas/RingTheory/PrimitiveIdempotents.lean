/-
Idempotents of a finite-dimensional algebra: units, nilpotents and primitive idempotents.
-/
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Idempotents of a finite-dimensional algebra

Let `E` be an algebra of finite dimension over a field `k`, not necessarily commutative.

## Main declarations

* `FiniteDimensional.isUnit_or_isNilpotent_of_forall_idempotent`: if `0` and `1` are the only
  idempotents of `E`, every element of `E` is a unit or nilpotent (Fitting's lemma for the left
  multiplication).
* `FiniteDimensional.isLocalRing_of_forall_idempotent`: such an algebra, if not zero, is a local
  ring.
* `FiniteDimensional.exists_completeOrthogonalIdempotents_primitive`: the unit of `E` is a sum
  of finitely many pairwise orthogonal primitive idempotents.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

namespace FiniteDimensional

section Ring

variable {E : Type*} [Ring E]

/-- An idempotent `g` below a member `e i` of a complete family of orthogonal idempotents
splits that member in two: the family with `g` added and `e i` replaced by `e i - g` is again a
complete family of orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_option_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → E} (he : CompleteOrthogonalIdempotents e) (i : ι) {g : E}
    (hg : IsIdempotentElem g) (hl : e i * g = g) (hr : g * e i = g) :
    CompleteOrthogonalIdempotents
      (fun o : Option ι => o.elim g (Function.update e i (e i - g))) := by
  have hgj : ∀ j, j ≠ i → g * e j = 0 := fun j hj => by
    rw [← hr, mul_assoc, he.ortho (Ne.symm hj), mul_zero]
  have hjg : ∀ j, j ≠ i → e j * g = 0 := fun j hj => by
    rw [← hl, ← mul_assoc, he.ortho hj, zero_mul]
  have hsub : IsIdempotentElem (e i - g) := by
    change (e i - g) * (e i - g) = e i - g
    rw [mul_sub, sub_mul, sub_mul, (he.idem i).eq, hl, hr, hg.eq, sub_self, sub_zero]
  have hg1 : g * (e i - g) = 0 := by rw [mul_sub, hr, hg.eq, sub_self]
  have hg2 : (e i - g) * g = 0 := by rw [sub_mul, hl, hg.eq, sub_self]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro (_ | j)
    · exact hg
    · change IsIdempotentElem (Function.update e i (e i - g) j)
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact hsub
      · rw [Function.update_of_ne hj]
        exact he.idem j
  · rintro (_ | j) (_ | l) hne
    · exact absurd rfl hne
    · change g * Function.update e i (e i - g) l = 0
      by_cases hl' : l = i
      · subst hl'
        rw [Function.update_self]
        exact hg1
      · rw [Function.update_of_ne hl']
        exact hgj l hl'
    · change Function.update e i (e i - g) j * g = 0
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact hg2
      · rw [Function.update_of_ne hj]
        exact hjg j hj
    · change Function.update e i (e i - g) j * Function.update e i (e i - g) l = 0
      have hjl : j ≠ l := fun h => hne (congrArg some h)
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Function.update_of_ne (Ne.symm hjl), sub_mul,
          he.ortho hjl, hgj l (Ne.symm hjl), sub_zero]
      · rw [Function.update_of_ne hj]
        by_cases hl' : l = i
        · subst hl'
          rw [Function.update_self, mul_sub, he.ortho hjl, hjg j hj, sub_zero]
        · rw [Function.update_of_ne hl']
          exact he.ortho hjl
  · rw [Fintype.sum_option]
    change g + ∑ j, Function.update e i (e i - g) j = 1
    rw [Finset.sum_update_of_mem (Finset.mem_univ i), ← he.complete,
      ← Finset.add_sum_erase Finset.univ e (Finset.mem_univ i)]
    have : Finset.univ \ {i} = Finset.univ.erase i := by
      ext j
      simp
    rw [this]
    abel

end Ring

variable (k : Type*) [Field k] {E : Type*} [Ring E] [Algebra k E]

/-- Nonzero pairwise orthogonal idempotents are linearly independent. -/
theorem linearIndependent_of_orthogonalIdempotents {ι : Type*} [Fintype ι] {e : ι → E}
    (he : OrthogonalIdempotents e) (h0 : ∀ i, e i ≠ 0) : LinearIndependent k e := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h1 : e i * ∑ j, c j • e j = c i • e i := by
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [mul_smul_comm, (he.idem i).eq]
    · intro j _ hji
      rw [mul_smul_comm, he.ortho (Ne.symm hji), smul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hc, mul_zero] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_right (h0 i)

/-- The powers of the left multiplication by `a` are the left multiplications by the powers of
`a`. -/
theorem mulLeft_pow_apply (a : E) (n : ℕ) (x : E) :
    ((LinearMap.mulLeft k a) ^ n) x = a ^ n * x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, LinearMap.mulLeft_apply, ih, pow_succ, mul_assoc]

variable [FiniteDimensional k E]

include k

/-- In a finite-dimensional algebra whose only idempotents are `0` and `1`, every element is a
unit or nilpotent. -/
theorem isUnit_or_isNilpotent_of_forall_idempotent
    (h : ∀ e : E, IsIdempotentElem e → e = 0 ∨ e = 1) (a : E) : IsUnit a ∨ IsNilpotent a := by
  obtain ⟨n, hn, hn1⟩ := ((LinearMap.mulLeft k a).eventually_isCompl_ker_pow_range_pow.and
    (Filter.eventually_ge_atTop 1)).exists
  have htop : (1 : E) ∈ LinearMap.ker ((LinearMap.mulLeft k a) ^ n) ⊔
      LinearMap.range ((LinearMap.mulLeft k a) ^ n) := by
    rw [hn.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 htop
  rw [LinearMap.mem_ker, mulLeft_pow_apply k] at hu
  obtain ⟨w, hw⟩ := hv
  rw [mulLeft_pow_apply k] at hw
  have hvu : v * u ∈ LinearMap.ker ((LinearMap.mulLeft k a) ^ n) ⊓
      LinearMap.range ((LinearMap.mulLeft k a) ^ n) := by
    refine Submodule.mem_inf.2 ⟨?_, w * u, ?_⟩
    · have h1 : v * u = u - u * u := by
        have h2 : (u + v) * u = u := by rw [huv, one_mul]
        rw [add_mul] at h2
        rw [eq_sub_iff_add_eq, add_comm]
        exact h2
      rw [LinearMap.mem_ker, mulLeft_pow_apply k, h1, mul_sub, ← mul_assoc, hu, zero_mul, sub_zero]
    · rw [mulLeft_pow_apply k, ← mul_assoc, hw]
  rw [hn.inf_eq_bot, Submodule.mem_bot] at hvu
  have hidem : IsIdempotentElem u := by
    have h2 : (u + v) * u = u := by rw [huv, one_mul]
    rw [add_mul, hvu, add_zero] at h2
    exact h2
  rcases h u hidem with h0 | h1
  · -- `1` is in the range: `a` has a right inverse
    rw [h0, zero_add] at huv
    rw [huv] at hw
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hab : a * (a ^ m * w) = 1 := by rw [← mul_assoc, ← pow_succ', hw]
    have hba : IsIdempotentElem (a ^ m * w * a) := by
      change a ^ m * w * a * (a ^ m * w * a) = a ^ m * w * a
      rw [mul_assoc (a ^ m * w) a, ← mul_assoc a, hab, one_mul]
    rcases h _ hba with hz | ho
    · right
      have : a = 0 := by
        have h3 : a * (a ^ m * w * a) = a := by rw [← mul_assoc, hab, one_mul]
        rw [hz, mul_zero] at h3
        exact h3.symm
      rw [this]
      exact IsNilpotent.zero
    · left
      exact ⟨⟨a, a ^ m * w, hab, ho⟩, rfl⟩
  · right
    rw [h1, mul_one] at hu
    exact ⟨n, hu⟩

/-- A nonzero finite-dimensional algebra whose only idempotents are `0` and `1` is a local
ring. -/
theorem isLocalRing_of_forall_idempotent [Nontrivial E]
    (h : ∀ e : E, IsIdempotentElem e → e = 0 ∨ e = 1) : IsLocalRing E :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a =>
    (isUnit_or_isNilpotent_of_forall_idempotent k h a).imp id IsNilpotent.isUnit_one_sub

/-- An auxiliary form of the decomposition into primitive idempotents: a complete family of
nonzero orthogonal idempotents can be refined to one whose members are primitive; the induction
is on the number of members that the dimension still allows. -/
theorem exists_primitive_refinement (j : ℕ) :
    ∀ (ι : Type) [Fintype ι] (e : ι → E), CompleteOrthogonalIdempotents e → (∀ i, e i ≠ 0) →
      Module.finrank k E - Fintype.card ι ≤ j →
      ∃ (κ : Type) (_ : Fintype κ) (f : κ → E), CompleteOrthogonalIdempotents f ∧
        ∀ i, f i ≠ 0 ∧ ∀ g : E, IsIdempotentElem g → f i * g = g → g * f i = g →
          g = 0 ∨ g = f i := by
  classical
  induction j with
  | zero =>
    intro ι _ e he h0 hcard
    refine ⟨ι, inferInstance, e, he, fun i => ⟨h0 i, fun g hg hl hr => ?_⟩⟩
    by_contra hcon
    rw [not_or] at hcon
    have hnew := completeOrthogonalIdempotents_option_update he i hg hl hr
    have hne : ∀ o : Option ι, o.elim g (Function.update e i (e i - g)) ≠ 0 := by
      rintro (_ | l)
      · exact hcon.1
      · change Function.update e i (e i - g) l ≠ 0
        by_cases hl' : l = i
        · subst hl'
          rw [Function.update_self]
          exact sub_ne_zero.2 (Ne.symm hcon.2)
        · rw [Function.update_of_ne hl']
          exact h0 l
    have hli := (linearIndependent_of_orthogonalIdempotents k
      hnew.toOrthogonalIdempotents hne).fintype_card_le_finrank
    rw [Fintype.card_option] at hli
    omega
  | succ j ih =>
    intro ι _ e he h0 hcard
    by_cases hprim : ∀ i, ∀ g : E, IsIdempotentElem g → e i * g = g → g * e i = g →
        g = 0 ∨ g = e i
    · exact ⟨ι, inferInstance, e, he, fun i => ⟨h0 i, hprim i⟩⟩
    · push Not at hprim
      obtain ⟨i, g, hg, hl, hr, hg0, hgi⟩ := hprim
      have hnew := completeOrthogonalIdempotents_option_update he i hg hl hr
      have hne : ∀ o : Option ι, o.elim g (Function.update e i (e i - g)) ≠ 0 := by
        rintro (_ | l)
        · exact hg0
        · change Function.update e i (e i - g) l ≠ 0
          by_cases hl' : l = i
          · subst hl'
            rw [Function.update_self]
            exact sub_ne_zero.2 (Ne.symm hgi)
          · rw [Function.update_of_ne hl']
            exact h0 l
      refine ih (Option ι) _ hnew hne ?_
      rw [Fintype.card_option]
      omega

/-- In a finite-dimensional algebra the unit is a sum of finitely many pairwise orthogonal
primitive idempotents: nonzero idempotents `e i` such that the only idempotents `g` with
`e i * g = g = g * e i` are `0` and `e i`. -/
theorem exists_completeOrthogonalIdempotents_primitive :
    ∃ (n : ℕ) (e : Fin n → E), CompleteOrthogonalIdempotents e ∧ ∀ i, e i ≠ 0 ∧
      ∀ g : E, IsIdempotentElem g → e i * g = g → g * e i = g → g = 0 ∨ g = e i := by
  classical
  obtain ⟨κ, _, f, hf, hprim⟩ : ∃ (κ : Type) (_ : Fintype κ) (f : κ → E),
      CompleteOrthogonalIdempotents f ∧ ∀ i, f i ≠ 0 ∧ ∀ g : E, IsIdempotentElem g →
        f i * g = g → g * f i = g → g = 0 ∨ g = f i := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact ⟨Empty, inferInstance, fun i => i.elim, CompleteOrthogonalIdempotents.of_subsingleton,
        fun i => i.elim⟩
    · refine exists_primitive_refinement k (Module.finrank k E) Unit (fun _ => (1 : E))
        ⟨⟨fun _ => IsIdempotentElem.one, fun a b hab => absurd (Subsingleton.elim a b) hab⟩, ?_⟩
        (fun _ => one_ne_zero) (Nat.sub_le _ _)
      simp
  refine ⟨Fintype.card κ, f ∘ (Fintype.equivFin κ).symm,
    (CompleteOrthogonalIdempotents.equiv (Fintype.equivFin κ).symm).2 hf, fun i => ?_⟩
  exact hprim _

end FiniteDimensional
