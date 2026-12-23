import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Counting generators of ideals of power series rings

An ideal `I` of a ring `R` with `ι`-many generators has at most `card ι` linearly independent
"leading terms": if `Φ : R → V` is additive on `I` and takes `r * g` to `c r • Φ g` for `g ∈ I`,
then the values of `Φ` on `I` span a space of dimension at most `card ι`.

For power series, `Φ` reads off the linear coefficients. Over a field `k` the variables
`X_0, …, X_n` of `k[[X_0, …, X_n]]` do not lie in a proper ideal with `n` generators, so a nonzero
quotient `k[[X_0, …, X_n]]/(f_1, …, f_n)` is never `k`. Over `ℤ/4` neither do `2, X_1, …, X_n` in
`(ℤ/4)[[X_1, …, X_n]]`, so a nonzero quotient `(ℤ/4)[[X_1, …, X_n]]/(f_1, …, f_n)` is never `𝔽₂`.
-/

open Module

/-- If `Φ : R → V` is additive on the ideal `I = (f_i)_{i ∈ ι}`, satisfies `Φ (r * g) = c r • Φ g`
for `g ∈ I`, and the values of `Φ` on `I` span `V` over the field `K`, then `dim_K V ≤ card ι`. -/
theorem Ideal.finrank_le_card_of_span_image {R K V ι : Type*} [CommRing R] [Field K]
    [AddCommGroup V] [Module K V] [Fintype ι] (f : ι → R) (c : R → K) (Φ : R → V)
    (hzero : Φ 0 = 0)
    (hadd : ∀ g₁ ∈ Ideal.span (Set.range f), ∀ g₂ ∈ Ideal.span (Set.range f),
      Φ (g₁ + g₂) = Φ g₁ + Φ g₂)
    (hmul : ∀ r, ∀ g ∈ Ideal.span (Set.range f), Φ (r * g) = c r • Φ g)
    (hspan : ⊤ ≤ Submodule.span K (Φ '' (Ideal.span (Set.range f) : Set R))) :
    finrank K V ≤ Fintype.card ι := by
  have hmem : ∀ g ∈ Ideal.span (Set.range f), Φ g ∈ Submodule.span K (Set.range (Φ ∘ f)) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [hzero]; exact zero_mem _
    | add x y hx hy ihx ihy => rw [hadd x hx y hy]; exact add_mem ihx ihy
    | smul r x hx ihx => rw [smul_eq_mul, hmul r x hx]; exact Submodule.smul_mem _ _ ihx
  have htop : Submodule.span K (Set.range (Φ ∘ f)) = ⊤ := by
    refine top_le_iff.1 (hspan.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨g, hg, rfl⟩
    exact hmem g hg
  have h := finrank_range_le_card (R := K) (Φ ∘ f)
  rwa [Set.finrank, htop, finrank_top] at h

namespace MvPowerSeries

variable {σ A : Type*} [CommRing A]

/-- The linear coefficients of a product of power series. -/
theorem coeff_single_one_mul (r g : MvPowerSeries σ A) (i : σ) :
    coeff (Finsupp.single i 1) (r * g) =
      constantCoeff r * coeff (Finsupp.single i 1) g +
        coeff (Finsupp.single i 1) r * constantCoeff g := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ]

/-- Over a field `k`, an ideal of `k[[X_0, …, X_n]]` with `n` generators that contains all the
variables is the unit ideal. -/
theorem one_mem_span_of_X_mem {k : Type*} [Field k] {n : ℕ}
    (f : Fin n → MvPowerSeries (Fin (n + 1)) k)
    (hX : ∀ i, (X i : MvPowerSeries (Fin (n + 1)) k) ∈ Ideal.span (Set.range f)) :
    (1 : MvPowerSeries (Fin (n + 1)) k) ∈ Ideal.span (Set.range f) := by
  classical
  by_contra h1
  have hconst : ∀ g ∈ Ideal.span (Set.range f), constantCoeff g = 0 := by
    intro g hg
    by_contra hne
    exact h1 ((Ideal.eq_top_of_isUnit_mem _ hg
      (isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hne))) ▸ Submodule.mem_top)
  have h := Ideal.finrank_le_card_of_span_image (K := k) (V := Fin (n + 1) → k) f
    (fun r ↦ constantCoeff r) (fun g i ↦ coeff (Finsupp.single i 1) g)
    (by ext i; simp) (fun g₁ _ g₂ _ ↦ by ext i; simp)
    (fun r g hg ↦ by ext i; simp [coeff_single_one_mul, hconst g hg]) ?_
  · simp at h
  · rw [← (Pi.basisFun k (Fin (n + 1))).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨X i, hX i, ?_⟩
    ext j
    simp [coeff_index_single_X, Pi.single_apply, eq_comm]

/-- Over a field `k`, if `k → k[[X_0, …, X_n]]/(f_1, …, f_n)` is surjective then the quotient is
the zero ring: `n` relations do not cut `n + 1` variables down to a point. -/
theorem one_mem_span_of_surjective_algebraMap {k : Type*} [Field k] {n : ℕ}
    (f : Fin n → MvPowerSeries (Fin (n + 1)) k)
    (hs : Function.Surjective
      (algebraMap k (MvPowerSeries (Fin (n + 1)) k ⧸ Ideal.span (Set.range f)))) :
    (1 : MvPowerSeries (Fin (n + 1)) k) ∈ Ideal.span (Set.range f) := by
  by_contra h1
  refine h1 (one_mem_span_of_X_mem f fun i ↦ ?_)
  obtain ⟨a, ha⟩ := hs (Ideal.Quotient.mk _ (X i))
  have hmem : X i - C a ∈ Ideal.span (Set.range f) := (Ideal.Quotient.eq.1 ha.symm :)
  rcases eq_or_ne a 0 with rfl | hne
  · simpa using hmem
  · refine absurd ?_ h1
    rw [← Ideal.eq_top_iff_one]
    refine Ideal.eq_top_of_isUnit_mem _ hmem (isUnit_iff_constantCoeff.2 ?_)
    simpa using hne

/-- An ideal of `(ℤ/4)[[X_1, …, X_n]]` with `n` generators that contains `2` and all the
variables is the unit ideal. -/
theorem one_mem_span_of_two_mem_of_X_mem {n : ℕ} (f : Fin n → MvPowerSeries (Fin n) (ZMod 4))
    (h2 : (C (2 : ZMod 4) : MvPowerSeries (Fin n) (ZMod 4)) ∈ Ideal.span (Set.range f))
    (hX : ∀ i, (X i : MvPowerSeries (Fin n) (ZMod 4)) ∈ Ideal.span (Set.range f)) :
    (1 : MvPowerSeries (Fin n) (ZMod 4)) ∈ Ideal.span (Set.range f) := by
  classical
  by_contra h1
  -- reduction mod `2`, and the "half" `2 ↦ 1`, `0 ↦ 0` of an even residue
  let ρ : ZMod 4 → ZMod 2 := fun a ↦ (a.val : ZMod 2)
  let η : ZMod 4 → ZMod 2 := fun a ↦ ((a.val / 2 : ℕ) : ZMod 2)
  have hunit : ∀ a : ZMod 4, ρ a ≠ 0 → IsUnit a := by decide
  have hηadd : ∀ a b : ZMod 4, ρ a = 0 → ρ b = 0 → η (a + b) = η a + η b := by decide
  have hηmul : ∀ a b : ZMod 4, ρ b = 0 → η (a * b) = ρ a * η b := by decide
  have hρadd : ∀ a b : ZMod 4, ρ (a + b) = ρ a + ρ b := by decide
  have hρmul : ∀ a b c d : ZMod 4, ρ d = 0 → ρ (a * b + c * d) = ρ a * ρ b := by decide
  have hconst : ∀ g ∈ Ideal.span (Set.range f), ρ (constantCoeff g) = 0 := by
    intro g hg
    by_contra hne
    exact h1 ((Ideal.eq_top_of_isUnit_mem _ hg
      (isUnit_iff_constantCoeff.2 (hunit _ hne))) ▸ Submodule.mem_top)
  have h := Ideal.finrank_le_card_of_span_image (K := ZMod 2) (V := Option (Fin n) → ZMod 2) f
    (fun r ↦ ρ (constantCoeff r))
    (fun g ↦ Option.rec (η (constantCoeff g)) fun i ↦ ρ (coeff (Finsupp.single i 1) g))
    (by ext (_ | i) <;> simp [ρ, η])
    (fun g₁ h₁ g₂ h₂ ↦ by
      ext (_ | i)
      · simpa using hηadd _ _ (hconst g₁ h₁) (hconst g₂ h₂)
      · simpa using hρadd _ _)
    (fun r g hg ↦ by
      ext (_ | i)
      · simpa using hηmul (constantCoeff r) _ (hconst g hg)
      · simpa [coeff_single_one_mul] using
          hρmul (constantCoeff r) (coeff (Finsupp.single i 1) g) (coeff (Finsupp.single i 1) r) _
            (hconst g hg)) ?_
  · simp at h
  · rw [← (Pi.basisFun (ZMod 2) (Option (Fin n))).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨(_ | i), rfl⟩
    · refine ⟨C 2, h2, ?_⟩
      ext (_ | j)
      · simp [η]; decide
      · simp [ρ, coeff_C]
    · refine ⟨X i, hX i, ?_⟩
      ext (_ | j)
      · simp [η]
      · by_cases hij : j = i <;> simp [ρ, coeff_index_single_X, hij]

/-- If `ℤ/4 → (ℤ/4)[[X_1, …, X_n]]/(f_1, …, f_n)` is surjective and `2` is one of the relations
then the quotient is the zero ring: `𝔽₂` needs one relation more than variables over `ℤ/4`. -/
theorem one_mem_span_of_two_mem_of_surjective_algebraMap {n : ℕ}
    (f : Fin n → MvPowerSeries (Fin n) (ZMod 4))
    (h2 : (C (2 : ZMod 4) : MvPowerSeries (Fin n) (ZMod 4)) ∈ Ideal.span (Set.range f))
    (hs : Function.Surjective
      (algebraMap (ZMod 4) (MvPowerSeries (Fin n) (ZMod 4) ⧸ Ideal.span (Set.range f)))) :
    (1 : MvPowerSeries (Fin n) (ZMod 4)) ∈ Ideal.span (Set.range f) := by
  by_contra h1
  have key : ∀ a : ZMod 4, a = 0 ∨ a = 2 ∨ a * a = 1 := by decide
  refine h1 (one_mem_span_of_two_mem_of_X_mem f h2 fun i ↦ ?_)
  obtain ⟨a, ha⟩ := hs (Ideal.Quotient.mk _ (X i))
  have hmem : X i - C a ∈ Ideal.span (Set.range f) := (Ideal.Quotient.eq.1 ha.symm :)
  rcases key a with rfl | rfl | hu
  · simpa using hmem
  · simpa using add_mem hmem h2
  · refine absurd ?_ h1
    rw [← Ideal.eq_top_iff_one]
    refine Ideal.eq_top_of_isUnit_mem _ hmem (isUnit_iff_constantCoeff.2 ?_)
    simpa using (IsUnit.of_mul_eq_one a hu).neg

end MvPowerSeries
