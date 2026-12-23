import Canon.RepresentationTheory.Modular.GAlgebra
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic.LinearCombination

/-!
# Primitive idempotents of a finite-dimensional commutative algebra

In a finite-dimensional algebra `A` over a field in which all elements commute, two different
primitive idempotents are orthogonal, every idempotent other than zero lies over a primitive
idempotent, and the primitive idempotents are finitely many and add up to `1`.
-/

namespace IsPrimitiveIdempotentElem

variable {A : Type*} [Ring A]

/-- Two different commuting primitive idempotents are orthogonal. -/
theorem mul_eq_zero_of_ne {p q : A} (hp : IsPrimitiveIdempotentElem p)
    (hq : IsPrimitiveIdempotentElem q) (hc : p * q = q * p) (h : p ≠ q) : p * q = 0 := by
  have hpp : p * p = p := hp.isIdempotentElem.eq
  have hqq : q * q = q := hq.isIdempotentElem.eq
  have hqpq : q * (p * q) = p * q := by rw [← mul_assoc, ← hc, mul_assoc, hqq]
  have hpqq : p * q * q = p * q := by rw [mul_assoc, hqq]
  have hppq : p * (p * q) = p * q := by rw [← mul_assoc, hpp]
  have hpqp : p * q * p = p * q := by rw [mul_assoc, ← hc, ← mul_assoc, hpp]
  have hf : IsIdempotentElem (p * q) := by
    unfold IsIdempotentElem
    rw [← mul_assoc, hpqp, hpqq]
  by_contra h0
  have h1 : p * q = p := by
    have hg : IsIdempotentElem (p - p * q) := by
      unfold IsIdempotentElem
      rw [sub_mul, mul_sub, mul_sub, hpp, hppq, hpqp, hf.eq, sub_self, sub_zero]
    rcases hp.eq_zero_or_eq_zero (p * q) (p - p * q) hf hg
      (by rw [mul_sub, hpqp, hf.eq, sub_self]) (by rw [sub_mul, hppq, hf.eq, sub_self])
      (add_sub_cancel _ _) with h2 | h2
    · exact absurd h2 h0
    · exact (sub_eq_zero.1 h2).symm
  have h2 : p * q = q := by
    have hg : IsIdempotentElem (q - p * q) := by
      unfold IsIdempotentElem
      rw [sub_mul, mul_sub, mul_sub, hqq, hqpq, hpqq, hf.eq, sub_self, sub_zero]
    rcases hq.eq_zero_or_eq_zero (p * q) (q - p * q) hf hg
      (by rw [mul_sub, hpqq, hf.eq, sub_self]) (by rw [sub_mul, hqpq, hf.eq, sub_self])
      (add_sub_cancel _ _) with h3 | h3
    · exact absurd h3 h0
    · exact (sub_eq_zero.1 h3).symm
  exact h (h1.symm.trans h2)

/-- In a finite-dimensional algebra, every idempotent other than zero lies over a primitive
idempotent `p`, in the sense that `p * e = p`. -/
theorem exists_mul_eq_self (k : Type*) [Field k] [Algebra k A] [Module.Finite k A] {e : A}
    (he : IsIdempotentElem e) (h0 : e ≠ 0) :
    ∃ p : A, IsPrimitiveIdempotentElem p ∧ p * e = p := by
  induction hn : Module.finrank k (LinearMap.range (LinearMap.mulLeft k e)) using
    Nat.strong_induction_on generalizing e with
  | _ n ih =>
    by_cases hprim : IsPrimitiveIdempotentElem e
    · exact ⟨e, hprim, he.eq⟩
    · have : ∃ f g : A, IsIdempotentElem f ∧ IsIdempotentElem g ∧ f * g = 0 ∧ g * f = 0 ∧
          f + g = e ∧ f ≠ 0 ∧ g ≠ 0 := by
        by_contra hno
        refine hprim ⟨he, h0, fun f g hf hg hfg hgf hsum => ?_⟩
        by_contra hne
        rw [not_or] at hne
        exact hno ⟨f, g, hf, hg, hfg, hgf, hsum, hne.1, hne.2⟩
      obtain ⟨f, g, hf, hg, hfg, hgf, rfl, hf0, hg0⟩ := this
      have hfe : f * (f + g) = f := by rw [mul_add, hf.eq, hfg, add_zero]
      have hef : (f + g) * f = f := by rw [add_mul, hf.eq, hgf, add_zero]
      have heg : (f + g) * g = g := by rw [add_mul, hg.eq, hfg, zero_add]
      have hlt : LinearMap.range (LinearMap.mulLeft k f) <
          LinearMap.range (LinearMap.mulLeft k (f + g)) := by
        refine lt_of_le_of_ne ?_ fun heq => ?_
        · rintro _ ⟨a, rfl⟩
          exact ⟨f * a, by simp only [LinearMap.mulLeft_apply]; rw [← mul_assoc, hef]⟩
        · have hgm : g ∈ LinearMap.range (LinearMap.mulLeft k f) := by
            rw [heq]
            exact ⟨g, by simp only [LinearMap.mulLeft_apply]; exact heg⟩
          obtain ⟨a, ha⟩ := hgm
          simp only [LinearMap.mulLeft_apply] at ha
          exact hg0 (calc g = g * g := hg.eq.symm
            _ = g * (f * a) := by rw [ha]
            _ = 0 := by rw [← mul_assoc, hgf, zero_mul])
      obtain ⟨p, hp, hpf⟩ := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) hf hf0 rfl
      exact ⟨p, hp, by rw [← hpf, mul_assoc, hfe]⟩

/-- In a finite-dimensional algebra in which all elements commute, the primitive idempotents
are finitely many and add up to `1`. -/
theorem exists_fintype_sum_eq_one (k : Type*) [Field k] [Algebra k A] [Module.Finite k A]
    (hc : ∀ a b : A, a * b = b * a) :
    ∃ _ : Fintype {p : A // IsPrimitiveIdempotentElem p},
      ∑ p : {p : A // IsPrimitiveIdempotentElem p}, (p : A) = 1 := by
  classical
  have horth : ∀ p q : {p : A // IsPrimitiveIdempotentElem p}, p ≠ q → (p : A) * q = 0 :=
    fun p q hpq => mul_eq_zero_of_ne p.2 q.2 (hc _ _) fun h => hpq (Subtype.ext h)
  have hli : LinearIndependent k fun p : {p : A | IsPrimitiveIdempotentElem p} => (p : A) := by
    rw [linearIndependent_iff']
    intro s c hs q hq
    have h1 := congrArg (fun x => x * (q : A)) hs
    simp only [Finset.sum_mul, zero_mul, smul_mul_assoc] at h1
    rw [Finset.sum_eq_single q (fun p _ hpq => by rw [horth p q hpq, smul_zero])
      (fun hq' => absurd hq hq'), q.2.isIdempotentElem.eq] at h1
    exact (smul_eq_zero.1 h1).resolve_right q.2.ne_zero
  have hfin : Finite {p : A // IsPrimitiveIdempotentElem p} := hli.setFinite
  let _ : Fintype {p : A // IsPrimitiveIdempotentElem p} := Fintype.ofFinite _
  refine ⟨inferInstance, ?_⟩
  set s : A := ∑ p : {p : A // IsPrimitiveIdempotentElem p}, (p : A) with hs
  have hqs : ∀ q : {p : A // IsPrimitiveIdempotentElem p}, (q : A) * s = q := fun q => by
    rw [hs, Finset.mul_sum, Finset.sum_eq_single q (fun p _ hpq => horth q p (Ne.symm hpq))
      (fun hq' => absurd (Finset.mem_univ q) hq'), q.2.isIdempotentElem.eq]
  have hss : s * s = s := by
    conv_lhs => rw [hs, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => hqs q
  by_contra hne
  have he : IsIdempotentElem (1 - s) := by
    unfold IsIdempotentElem
    rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, one_mul, hss, sub_self, sub_zero]
  obtain ⟨q, hq, hq1⟩ := exists_mul_eq_self k he (sub_ne_zero.2 (Ne.symm hne))
  rw [mul_sub, mul_one, hqs ⟨q, hq⟩, sub_self] at hq1
  exact hq.ne_zero hq1.symm

end IsPrimitiveIdempotentElem
