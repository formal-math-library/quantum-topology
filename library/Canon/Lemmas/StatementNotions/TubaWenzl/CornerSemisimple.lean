/-
The levels of a tower with a corner rule are semisimple.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.CornerRule
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Jacobson.Semiprimary

/-!
# The levels of a tower with a corner rule

* `StatementNotions.isSemisimpleRing_of_cornerRule`: if the levels are finite-dimensional, they are
  semisimple.
-/

namespace StatementNotions

open TubaWenzl

universe u v

variable {k : Type u} [Field k] {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)]
  [∀ n, Algebra k (A n)] {T : Tower P A} {Γ : WalkRule P} (K : T.CornerRule Γ)
include K

/-- The corner of an element of the radical at the idempotents of two vertices vanishes. -/
theorem corner_eq_zero_of_mem_jacobson {n : ℕ} {a b : Γ.V} (ha : Γ.AtLevel n a)
    (hb : Γ.AtLevel n b) {x : A n} (hx : x ∈ Ring.jacobson (A n)) :
    K.unit n a * x * K.unit n b = 0 := by
  by_cases hab : a = b
  swap
  · exact K.corner_ne ha hb hab x
  subst hab
  obtain ⟨l, hl⟩ := K.corner ha x
  rw [hl]
  by_contra hne
  have hl0 : l ≠ 0 := fun h => hne (by rw [h, zero_smul])
  have he : K.unit n a ∈ Ring.jacobson (A n) := by
    have h : l • K.unit n a ∈ Ring.jacobson (A n) := by
      rw [← hl]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hx)
    have h' := Ideal.mul_mem_left (Ring.jacobson (A n)) (algebraMap k (A n) l⁻¹) h
    rwa [← Algebra.smul_def, inv_smul_smul₀ hl0] at h'
  rw [← Ideal.jacobson_bot] at he
  obtain ⟨z, hz⟩ := Ideal.mem_jacobson_iff.1 he (-1)
  rw [Submodule.mem_bot, sub_eq_zero] at hz
  refine K.ne_zero ha ?_
  calc K.unit n a = (z * -1 * K.unit n a + z) * K.unit n a := by rw [hz, one_mul]
    _ = 0 := by rw [add_mul, mul_assoc _ (K.unit n a), K.mul_self ha, mul_neg_one, neg_mul,
      neg_add_cancel]

/-- **The levels are semisimple.** A finite-dimensional level of a tower with a corner rule is a
semisimple ring. -/
theorem isSemisimpleRing_of_cornerRule (n : ℕ) [Module.Finite k (A n)] : IsSemisimpleRing (A n) := by
  have : IsArtinianRing (A n) := IsArtinianRing.of_finite k _
  refine IsArtinianRing.isSemisimpleRing_iff_jacobson.2
    ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
  have key : ∀ y ∈ Submodule.span k {x | ∃ a, Γ.AtLevel n a ∧ ∃ y z, x = y * K.unit n a * z},
      ∀ z ∈ Submodule.span k {x | ∃ a, Γ.AtLevel n a ∧ ∃ y z, x = y * K.unit n a * z},
        y * x * z = 0 := fun y hy z hz => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, s, t, rfl⟩ := hy
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨b, hb, s', t', rfl⟩ := hz
        have h := corner_eq_zero_of_mem_jacobson K ha hb (x := t * x * s')
          (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hx))
        calc s * K.unit n a * t * x * (s' * K.unit n b * t')
            = s * (K.unit n a * (t * x * s') * K.unit n b) * t' := by simp only [mul_assoc]
          _ = 0 := by rw [h, mul_zero, zero_mul]
      | zero => rw [mul_zero]
      | add z z' _ _ h h' => rw [mul_add, h, h', add_zero]
      | smul c z _ h => rw [mul_smul_comm, h, smul_zero]
    | zero => rw [zero_mul, zero_mul]
    | add y y' _ _ h h' => rw [add_mul, add_mul, h, h', add_zero]
    | smul c y _ h => rw [smul_mul_assoc, smul_mul_assoc, h, smul_zero]
  simpa using key 1 (K.one_mem_span n) 1 (K.one_mem_span n)

end StatementNotions
