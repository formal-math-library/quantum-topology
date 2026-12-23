import Canon.NumberTheory.Iwasawa.ZpExtension
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open IntermediateField

namespace ZpExtensionSanity

/-- `ℤ_p`, written multiplicatively, is infinite. -/
theorem infinite_multiplicative_padicInt (p : ℕ) [Fact p.Prime] :
    Infinite (Multiplicative ℤ_[p]) :=
  inferInstance

/-- `ℤ_p^d`, written multiplicatively, is infinite for `d ≠ 0`. -/
theorem infinite_multiplicative_pi_padicInt (p : ℕ) [Fact p.Prime] (d : ℕ) (hd : d ≠ 0) :
    Infinite (Multiplicative (Fin d → ℤ_[p])) :=
  haveI : Infinite (Fin d → ℤ_[p]) :=
    Pi.infinite_of_exists_right (⟨0, Nat.pos_of_ne_zero hd⟩ : Fin d)
  inferInstance

/-- `ℤ_p ≅ ℤ_p^1` as topological groups. -/
noncomputable def zpEquivFinOne (p : ℕ) [Fact p.Prime] :
    Multiplicative ℤ_[p] ≃ₜ* Multiplicative (Fin 1 → ℤ_[p]) :=
  ContinuousMulEquiv.mk' (Homeomorph.funUnique (Fin 1) ℤ_[p]).symm fun _ _ => rfl

/-- The Galois group of the trivial extension is trivial. -/
theorem subsingleton_gal_self (K : Type*) [Field K] : Subsingleton Gal(K/K) :=
  ⟨fun σ τ => AlgEquiv.ext fun x => (σ.commutes x).trans (τ.commutes x).symm⟩

/-- `ℂ/ℝ` is Galois. -/
theorem isGalois_real_complex : IsGalois ℝ ℂ :=
  haveI : Algebra.IsQuadraticExtension ℝ ℂ := { finrank_eq_two' := Complex.finrank_real_complex }
  inferInstance

/-- `Gal(ℂ/ℝ)` has order `2`. -/
theorem card_gal_real_complex : Nat.card Gal(ℂ/ℝ) = 2 := by
  have := isGalois_real_complex
  rw [IsGalois.card_aut_eq_finrank, Complex.finrank_real_complex]

/-- No finite extension is a `ℤ_p`-extension: its Galois group is finite and `ℤ_p` is not. -/
theorem not_isZpExtension_of_finiteDimensional (p : ℕ) [Fact p.Prime] (K L : Type*) [Field K]
    [Field L] [Algebra K L] [FiniteDimensional K L] : ¬ IsZpExtension p K L := by
  rintro ⟨-, ⟨e⟩⟩
  have := infinite_multiplicative_padicInt p
  have := Finite.of_equiv _ e.toMulEquiv.toEquiv
  exact not_finite (Multiplicative ℤ_[p])

/-- The Galois extension `ℂ/ℝ` is not a `ℤ_p`-extension. -/
theorem not_isZpExtension_real_complex (p : ℕ) [Fact p.Prime] : ¬ IsZpExtension p ℝ ℂ :=
  not_isZpExtension_of_finiteDimensional p ℝ ℂ

/-- A `ℤ_p`-extension is exactly a `ℤ_p^1`-extension. -/
theorem isZpExtension_iff_isZpPowExtension_one (p : ℕ) [Fact p.Prime] (K L : Type*) [Field K]
    [Field L] [Algebra K L] : IsZpExtension p K L ↔ IsZpPowExtension p 1 K L :=
  ⟨fun ⟨hg, ⟨e⟩⟩ => ⟨hg, ⟨e.trans (zpEquivFinOne p)⟩⟩,
    fun ⟨hg, ⟨e⟩⟩ => ⟨hg, ⟨e.trans (zpEquivFinOne p).symm⟩⟩⟩

/-- The layer `K_0` is the fixed field of the whole Galois group. -/
theorem zpLayer_zero_eq_fixedField_top (p : ℕ) (K L : Type*) [Field K] [Field L]
    [Algebra K L] : zpLayer p K L 0 = IntermediateField.fixedField ⊤ := by
  simp only [zpLayer, pow_zero, pow_one, Set.range_id', Subgroup.closure_univ]

/-- For a Galois extension the layer `K_0` is `K` itself. -/
theorem zpLayer_zero (p : ℕ) (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L] :
    zpLayer p K L 0 = ⊥ := by
  rw [zpLayer_zero_eq_fixedField_top, InfiniteGalois.fixedField_bot]

/-- In `ℂ/ℝ` with `p = 2`, every square of a Galois element is trivial, so `K_1 = ℂ`. -/
theorem zpLayer_two_real_complex_one : zpLayer 2 ℝ ℂ 1 = ⊤ := by
  have h : Subgroup.closure (Set.range fun σ : Gal(ℂ/ℝ) => σ ^ 2 ^ 1) = ⊥ := by
    rw [Subgroup.closure_eq_bot_iff]
    rintro _ ⟨σ, rfl⟩
    simp only [pow_one, Set.mem_singleton_iff]
    rw [← card_gal_real_complex]
    exact pow_card_eq_one'
  rw [zpLayer, h, IntermediateField.fixedField_bot]

/-- The trivial extension `ℚ/ℚ` is a `ℤ_p^0`-extension. -/
theorem isZpPowExtension_zero_rat (p : ℕ) [Fact p.Prime] : IsZpPowExtension p 0 ℚ ℚ := by
  have := subsingleton_gal_self ℚ
  have : Subsingleton (Multiplicative (Fin 0 → ℤ_[p])) :=
    inferInstanceAs (Subsingleton (Fin 0 → ℤ_[p]))
  refine ⟨IsGalois.self ℚ, ⟨?_⟩⟩
  exact
    { toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => (mul_one 1).symm
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }

/-- For `d ≠ 0` no finite extension is a `ℤ_p^d`-extension. -/
theorem not_isZpPowExtension_of_finiteDimensional (p : ℕ) [Fact p.Prime] (d : ℕ) (hd : d ≠ 0)
    (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] :
    ¬ IsZpPowExtension p d K L := by
  rintro ⟨-, ⟨e⟩⟩
  have := infinite_multiplicative_pi_padicInt p d hd
  have := Finite.of_equiv _ e.toMulEquiv.toEquiv
  exact not_finite (Multiplicative (Fin d → ℤ_[p]))

/-- The Galois extension `ℂ/ℝ` is not a `ℤ_p^1`-extension. -/
theorem not_isZpPowExtension_one_real_complex (p : ℕ) [Fact p.Prime] :
    ¬ IsZpPowExtension p 1 ℝ ℂ :=
  not_isZpPowExtension_of_finiteDimensional p 1 one_ne_zero ℝ ℂ

/-- Every `ℤ_p`-extension of `K` inside `Ω` lies in the compositum `K̃`. -/
theorem le_zpCompositum (p : ℕ) [Fact p.Prime] {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (E : IntermediateField K Ω) (hE : IsZpExtension p K E) : E ≤ zpCompositum p K Ω :=
  le_iSup₂ (f := fun (E : IntermediateField K Ω) (_ : IsZpExtension p K E) => E) E hE

/-- If `Ω/K` is finite it contains no `ℤ_p`-extension of `K`, so `K̃ = K`. -/
theorem zpCompositum_eq_bot_of_finiteDimensional (p : ℕ) [Fact p.Prime] (K Ω : Type*) [Field K]
    [Field Ω] [Algebra K Ω] [FiniteDimensional K Ω] : zpCompositum p K Ω = ⊥ :=
  le_bot_iff.mp <| iSup₂_le fun E hE =>
    (not_isZpExtension_of_finiteDimensional p K E hE).elim

/-- Inside `ℂ`, the field `ℝ` has no `ℤ_p`-extension, so `K̃ = ℝ`. -/
theorem zpCompositum_real_complex (p : ℕ) [Fact p.Prime] : zpCompositum p ℝ ℂ = ⊥ :=
  zpCompositum_eq_bot_of_finiteDimensional p ℝ ℂ

/-- `F` lies in `F · K̃`. -/
theorem le_zpCompositumSup (p : ℕ) [Fact p.Prime] {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] (F : IntermediateField K Ω) : F ≤ F.zpCompositumSup p :=
  le_sup_left

/-- For `F = K` the compositum `F · K̃` is `K̃`. -/
theorem zpCompositumSup_bot (p : ℕ) [Fact p.Prime] (K Ω : Type*) [Field K] [Field Ω]
    [Algebra K Ω] : (⊥ : IntermediateField K Ω).zpCompositumSup p = zpCompositum p K Ω :=
  bot_sup_eq _

/-- In `ℂ/ℝ` with `F = ℂ`, the compositum `F · K̃` is `ℂ` (while `K̃ = ℝ`). -/
theorem zpCompositumSup_top_real_complex (p : ℕ) [Fact p.Prime] :
    (⊤ : IntermediateField ℝ ℂ).zpCompositumSup p = ⊤ :=
  top_sup_eq _

end ZpExtensionSanity
