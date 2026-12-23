/-
Decomposition of idempotents into primitive ones.
-/
import Mathlib.RingTheory.Idempotents
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators

/-!
# Primitive idempotents in finite-dimensional algebras

Every idempotent of a finite-dimensional algebra is a sum of orthogonal primitive idempotents.

## Main results

* `QuantumGroup.PositivityRoute.exists_primitive_decomposition`
-/

open Finset Module

namespace QuantumGroup.PositivityRoute

/-- An idempotent different from `0` with no other idempotent beneath it. -/
def IsPrimitiveIdempotent {A : Type*} [Ring A] (e : A) : Prop :=
  IsIdempotentElem e ∧ e ≠ 0 ∧ ∀ g, IsIdempotentElem g → e * g * e = g → g = 0 ∨ g = e

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]

theorem corner_mul {A : Type*} [Ring A] {e g : A} (he : IsIdempotentElem e) (h : e * g * e = g) :
    e * g = g ∧ g * e = g :=
  ⟨by rw [← h, ← mul_assoc, ← mul_assoc, he.eq], by rw [← h, mul_assoc, he.eq]⟩

private theorem exists_primitive_aux : ∀ (n : ℕ) (e : A), IsIdempotentElem e →
    finrank K (LinearMap.range (LinearMap.mulLeftRight K (e, e))) ≤ n →
      ∃ (κ : Type) (_ : Fintype κ) (g : κ → A), OrthogonalIdempotents g ∧ ∑ i, g i = e ∧
        ∀ i, IsPrimitiveIdempotent (g i) ∧ e * g i * e = g i := by
  intro n
  induction n with
  | zero =>
    intro e he hn
    have hmem : e ∈ LinearMap.range (LinearMap.mulLeftRight K (e, e)) :=
      ⟨e, by simp [LinearMap.mulLeftRight_apply, he.eq]⟩
    rw [Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hn), Submodule.mem_bot] at hmem
    exact ⟨Empty, inferInstance, Empty.elim, ⟨fun i => i.elim, fun i => i.elim⟩, by simp [hmem],
      fun i => i.elim⟩
  | succ n ih =>
    intro e he hn
    by_cases h0 : e = 0
    · exact ⟨Empty, inferInstance, Empty.elim, ⟨fun i => i.elim, fun i => i.elim⟩, by simp [h0],
        fun i => i.elim⟩
    by_cases hp : IsPrimitiveIdempotent e
    · exact ⟨Unit, inferInstance, fun _ => e,
        ⟨fun _ => he, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩, by simp,
        fun _ => ⟨hp, by rw [he.eq, he.eq]⟩⟩
    simp only [IsPrimitiveIdempotent, he, ne_eq, h0, not_false_eq_true, true_and, not_forall,
      not_or] at hp
    obtain ⟨g, hg, heg, hg0, hge⟩ := hp
    obtain ⟨hl, hr⟩ := corner_mul he heg
    have hgg : IsIdempotentElem (e - g) := by
      rw [IsIdempotentElem, sub_mul, mul_sub, mul_sub, he.eq, hg.eq, hl, hr]
      abel
    have hsmall : ∀ a b : A, IsIdempotentElem a → a ≠ 0 → e * a = a → a * e = a → a * b = 0 →
        e * b = b → b * e = b → IsIdempotentElem b →
        finrank K (LinearMap.range (LinearMap.mulLeftRight K (b, b))) ≤ n := by
      intro a b ha ha0 hea hae hab heb hbe hb
      have hle : LinearMap.range (LinearMap.mulLeftRight K (b, b)) ≤
          LinearMap.range (LinearMap.mulLeftRight K (e, e)) := by
        rintro _ ⟨x, rfl⟩
        refine ⟨b * x * b, ?_⟩
        simp only [LinearMap.mulLeftRight_apply, ← mul_assoc, heb]
        rw [mul_assoc _ b e, hbe]
      have hlt : LinearMap.range (LinearMap.mulLeftRight K (b, b)) <
          LinearMap.range (LinearMap.mulLeftRight K (e, e)) := by
        refine lt_of_le_not_ge hle fun hge' => ha0 ?_
        obtain ⟨x, hx⟩ := hge' ⟨a, by rw [LinearMap.mulLeftRight_apply, hea, hae]⟩
        rw [LinearMap.mulLeftRight_apply] at hx
        rw [← ha.eq]
        conv_lhs => arg 2; rw [← hx]
        simp only [← mul_assoc, hab, zero_mul]
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    obtain ⟨κ, _, g₁, ho₁, hs₁, hp₁⟩ := ih g hg (hsmall (e - g) g hgg
      (sub_ne_zero.2 (Ne.symm hge)) (by rw [mul_sub, he.eq, hl]) (by rw [sub_mul, he.eq, hr])
      (by rw [sub_mul, hl, hg.eq, sub_self]) hl hr hg)
    obtain ⟨μ, _, g₂, ho₂, hs₂, hp₂⟩ := ih (e - g) hgg (hsmall g (e - g) hg hg0 hl hr
      (by rw [mul_sub, hr, hg.eq, sub_self]) (by rw [mul_sub, he.eq, hl])
      (by rw [sub_mul, he.eq, hr]) hgg)
    have h12 : g * (e - g) = 0 := by rw [mul_sub, hr, hg.eq, sub_self]
    have h21 : (e - g) * g = 0 := by rw [sub_mul, hl, hg.eq, sub_self]
    refine ⟨κ ⊕ μ, inferInstance, Sum.elim g₁ g₂, ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro (i | i)
      exacts [ho₁.idem i, ho₂.idem i]
    · rintro (i | i) (j | j) hij
      · exact ho₁.ortho fun h => hij (by rw [h])
      · change g₁ i * g₂ j = 0
        rw [← (corner_mul hg (hp₁ i).2).2, ← (corner_mul hgg (hp₂ j).2).1,
          mul_assoc, ← mul_assoc g, h12, zero_mul, mul_zero]
      · change g₂ i * g₁ j = 0
        rw [← (corner_mul hgg (hp₂ i).2).2, ← (corner_mul hg (hp₁ j).2).1,
          mul_assoc, ← mul_assoc (e - g), h21, zero_mul, mul_zero]
      · exact ho₂.ortho fun h => hij (by rw [h])
    · simp [Fintype.sum_sum_type, hs₁, hs₂]
    · have hcorner : ∀ (a x : A), e * a = a → a * e = a → IsIdempotentElem a → a * x * a = x →
          e * x * e = x := by
        intro a x hea hae ha hx
        rw [← hx]
        simp only [← mul_assoc, hea]
        rw [mul_assoc _ a e, hae]
      rintro (i | i)
      · exact ⟨(hp₁ i).1, hcorner g _ hl hr hg (hp₁ i).2⟩
      · exact ⟨(hp₂ i).1, hcorner (e - g) _ (by rw [mul_sub, he.eq, hl])
          (by rw [sub_mul, he.eq, hr]) hgg (hp₂ i).2⟩

/-- Every idempotent of a finite-dimensional algebra is the sum of a family of orthogonal
primitive idempotents beneath it. -/
theorem exists_primitive_decomposition (K : Type*) {A : Type*} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {e : A} (he : IsIdempotentElem e) :
    ∃ (κ : Type) (_ : Fintype κ) (g : κ → A), OrthogonalIdempotents g ∧ ∑ i, g i = e ∧
      ∀ i, IsPrimitiveIdempotent (g i) ∧ e * g i * e = g i :=
  exists_primitive_aux (K := K) _ e he le_rfl

end QuantumGroup.PositivityRoute
