import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Power series twisted by a character of the exponents, and sums of their coefficients

A ring homomorphism `φ : A →+* B` and a monoid homomorphism from the exponents to `B` that commutes
with the image of `φ` give a ring homomorphism of power series, which sends the coefficient `a` of
`X ^ n` to `φ a * χ n`. A ring homomorphism with finitely many non-zero values on the coefficients
of two series sends the sum of the coefficients of their product to the product of the sums.

## Main definitions

* `Canon.characterTwist`: the homomorphism `∑ aₙ X ^ n ↦ ∑ φ aₙ χ(n) X ^ n`.
-/

noncomputable section

namespace Canon

variable {σ A B : Type*} [Semiring A] [Semiring B]

/-- The series with coefficients `φ aₙ χ(n)`. -/
private def twistFun (φ : A →+* B) (χ : Multiplicative (σ →₀ ℕ) →* B) (f : MvPowerSeries σ A) :
    MvPowerSeries σ B :=
  fun n => φ (MvPowerSeries.coeff n f) * χ (Multiplicative.ofAdd n)

/-- The coefficients of the twisted series. -/
private lemma coeff_twistFun (φ : A →+* B) (χ : Multiplicative (σ →₀ ℕ) →* B)
    (f : MvPowerSeries σ A) (n : σ →₀ ℕ) : MvPowerSeries.coeff n (twistFun φ χ f) =
      φ (MvPowerSeries.coeff n f) * χ (Multiplicative.ofAdd n) :=
  rfl

/-- The homomorphism of power series that sends the coefficient `a` of `X ^ n` to `φ a * χ n`, for
a monoid homomorphism `χ` commuting with the image of `φ`. -/
def characterTwist (φ : A →+* B) (χ : Multiplicative (σ →₀ ℕ) →* B)
    (h : ∀ a n, Commute (φ a) (χ n)) : MvPowerSeries σ A →+* MvPowerSeries σ B where
  toFun := twistFun φ χ
  map_one' := by
    classical
    refine MvPowerSeries.ext fun n => ?_
    rw [coeff_twistFun, MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
    split_ifs with hn
    · subst hn
      simp
    · simp
  map_mul' f g := by
    classical
    refine MvPowerSeries.ext fun n => ?_
    rw [coeff_twistFun, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [coeff_twistFun, coeff_twistFun, map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hp,
      ofAdd_add, map_mul, (h _ _).mul_mul_mul_comm]
  map_zero' := MvPowerSeries.ext fun n => by simp [coeff_twistFun]
  map_add' f g := MvPowerSeries.ext fun n => by simp [coeff_twistFun, add_mul]

variable {φ : A →+* B} {χ : Multiplicative (σ →₀ ℕ) →* B} {h : ∀ a n, Commute (φ a) (χ n)}

/-- The coefficients of the twist. -/
@[simp] lemma coeff_characterTwist (f : MvPowerSeries σ A) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (characterTwist φ χ h f) =
      φ (MvPowerSeries.coeff n f) * χ (Multiplicative.ofAdd n) :=
  rfl

/-- The twist of a monomial. -/
lemma characterTwist_monomial (n : σ →₀ ℕ) (a : A) :
    characterTwist φ χ h (MvPowerSeries.monomial n a) =
      MvPowerSeries.monomial n (φ a * χ (Multiplicative.ofAdd n)) := by
  classical
  refine MvPowerSeries.ext fun m => ?_
  rw [coeff_characterTwist, MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial]
  split_ifs with hm
  · rw [hm]
  · simp

/-- The twist of a constant. -/
lemma characterTwist_C (a : A) :
    characterTwist φ χ h (MvPowerSeries.C a) = MvPowerSeries.C (φ a) := by
  rw [← MvPowerSeries.monomial_zero_eq_C_apply, characterTwist_monomial,
    MvPowerSeries.monomial_zero_eq_C_apply]
  simp

/-- Twisting commutes with a homomorphism that intertwines the two characters. -/
lemma map_characterTwist {A' B' : Type*} [Semiring A'] [Semiring B'] (ι : A →+* A') (ψ : B →+* B')
    {φ' : A' →+* B'} {χ' : Multiplicative (σ →₀ ℕ) →* B'} {h' : ∀ a n, Commute (φ' a) (χ' n)}
    (hφ : ∀ a, ψ (φ a) = φ' (ι a)) (hχ : ∀ n, ψ (χ n) = χ' n) (f : MvPowerSeries σ A) :
    MvPowerSeries.map ψ (characterTwist φ χ h f) =
      characterTwist φ' χ' h' (MvPowerSeries.map ι f) := by
  refine MvPowerSeries.ext fun n => ?_
  simp [hφ, hχ]

/-- The sum of the values on the coefficients of a product is the product of the sums. -/
lemma finsum_map_coeff_mul (T : A →+* B) {f g : MvPowerSeries σ A}
    (hf : (Function.support fun n => T (MvPowerSeries.coeff n f)).Finite)
    (hg : (Function.support fun n => T (MvPowerSeries.coeff n g)).Finite) :
    ∑ᶠ n, T (MvPowerSeries.coeff n (f * g)) =
      (∑ᶠ n, T (MvPowerSeries.coeff n f)) * ∑ᶠ n, T (MvPowerSeries.coeff n g) := by
  classical
  set F := fun p : (σ →₀ ℕ) × (σ →₀ ℕ) =>
    T (MvPowerSeries.coeff p.1 f) * T (MvPowerSeries.coeff p.2 g)
  set S := hf.toFinset ×ˢ hg.toFinset
  have hS : ∀ p, F p ≠ 0 → p ∈ S := fun p hp => by
    simp only [S, Finset.mem_product, Set.Finite.mem_toFinset, Function.mem_support]
    exact ⟨left_ne_zero_of_mul hp, right_ne_zero_of_mul hp⟩
  have hcoeff : ∀ n, T (MvPowerSeries.coeff n (f * g)) = ∑ p ∈ S with p.1 + p.2 = n, F p :=
    fun n => by
    rw [MvPowerSeries.coeff_mul, map_sum]
    simp only [map_mul]
    refine Finset.sum_congr_of_eq_on_inter (fun p hp hp' => ?_) (fun p hp hp' => ?_)
      fun _ _ _ => rfl
    · by_contra hne
      exact hp' (Finset.mem_filter.2 ⟨hS p hne, Finset.HasAntidiagonal.mem_antidiagonal.1 hp⟩)
    · exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (Finset.mem_filter.1 hp).2) hp'
  rw [finsum_eq_sum _ hf, finsum_eq_sum _ hg, Finset.sum_mul_sum, ← Finset.sum_product',
    finsum_eq_sum_of_support_subset _ (s := S.image fun p => p.1 + p.2) fun n hn => ?_,
    Finset.sum_congr rfl fun n _ => hcoeff n]
  · exact Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp) _
  · rw [Function.mem_support, hcoeff] at hn
    obtain ⟨p, hp, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact Finset.mem_coe.2 (Finset.mem_image.2
      ⟨p, (Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2⟩)

end Canon

end
