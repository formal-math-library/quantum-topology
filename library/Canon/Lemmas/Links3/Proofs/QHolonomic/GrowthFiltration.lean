import Canon.Lemmas.Links3.Proofs.QHolonomic.Growth
import Mathlib.Algebra.Algebra.Operations

/-!
# The growth filtration of a discrete function

The functions on `ℤ ^ r` are a module over their linear endomorphisms. The filtration by which the
proofs measure the growth of a function `f` is the growth filtration of Krause and Lenagan: its step
`m` is `V ^ m f`, for the space `V` spanned by the monomials of the quantum Weyl algebra with all
exponents `-1`, `0` or `1`.

## Main result

* `Published3.Links.QHolonomic.growthSpace_eq_pow_smul`
-/

open Submodule Canon.QHolonomicity

namespace Published3.Links.QHolonomic

variable {K : Type*} [Field K] (t : Kˣ) {ι : Type*} [Fintype ι]

variable (ι) in
/-- The span of the monomials of the quantum Weyl algebra with all exponents `-1`, `0` or `1`. -/
def smallMonomials : Submodule K (Module.End K ((ι → ℤ) → K)) :=
  span K {x | ∃ a ∈ box ι 1, ∃ b ∈ box ι 1, x = qWeylMonomial t a b}

variable {t}

/-- An integer vector with entries at most `m + 1` in absolute value is the sum of one with entries
at most `1` and one with entries at most `m`. -/
theorem exists_add_of_mem_box {m : ℕ} {a : ι → ℤ} (ha : a ∈ box ι (m + 1)) :
    ∃ a₁ ∈ box ι 1, ∃ a₂ ∈ box ι m, a = a₁ + a₂ := by
  refine ⟨fun i => (a i).sign, mem_box.2 fun i => ?_, fun i => a i - (a i).sign,
    mem_box.2 fun i => ?_, funext fun i => by simp⟩
  · rcases lt_trichotomy (a i) 0 with h | h | h <;> simp [Int.sign_eq_neg_one_of_neg,
      Int.sign_eq_one_of_pos, h]
  · have := mem_box.1 ha i
    rcases lt_trichotomy (a i) 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h]; grind
    · simp [h]
    · rw [Int.sign_eq_one_of_pos h]; grind

/-- **The growth filtration.** The step `m` of the filtration of the proofs is `V ^ m f`, for the
space `V` spanned by the monomials with all exponents `-1`, `0` or `1`. -/
theorem growthSpace_eq_pow_smul (f : (ι → ℤ) → K) (m : ℕ) :
    growthSpace t f m = smallMonomials t ι ^ m • span K {f} := by
  have key : ∀ {m : ℕ} {a b : ι → ℤ}, a ∈ box ι 1 → b ∈ box ι 1 → ∀ {g : (ι → ℤ) → K},
      g ∈ growthSpace t f m → qWeylMonomial t a b g ∈ smallMonomials t ι • growthSpace t f m :=
    fun ha hb _ hg => smul_mem_smul (subset_span ⟨_, ha, _, hb, rfl⟩) hg
  induction m with
  | zero =>
    have h0 : ∀ a ∈ box ι 0, a = 0 := fun a ha => funext fun i => by simpa using mem_box.1 ha i
    have h1 : qShift t 0 0 f = f := funext fun n => by simp
    rw [pow_zero, Submodule.one_smul]
    refine le_antisymm (growthSpace_le fun a ha b hb => ?_) ((span_singleton_le_iff_mem _ _).2 ?_)
    · rw [h0 a ha, h0 b hb, h1]
      exact mem_span_singleton_self f
    · have h := qShift_mem (t := t) (f := f) (zero_mem_box 0) (zero_mem_box 0)
      rwa [h1] at h
  | succ m ih =>
    rw [pow_succ', ← smul_eq_mul, Submodule.smul_assoc, ← ih]
    refine le_antisymm (growthSpace_le fun a ha b hb => ?_) (smul_le.2 fun x hx g hg => ?_)
    · obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := exists_add_of_mem_box ha
      obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := exists_add_of_mem_box hb
      have h := key ha₁ hb₁ (qShift_mem (t := t) (f := f) ha₂ hb₂)
      rw [qShift_eq_qWeylMonomial, qWeylMonomial_qWeylMonomial] at h
      exact (smul_mem_iff _ (Units.ne_zero _)).1 h
    · refine (span_le (p := (growthSpace t f (m + 1)).comap (LinearMap.applyₗ g))).2 ?_ hx
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact qShift_mem_add ha hb hg

end Published3.Links.QHolonomic
