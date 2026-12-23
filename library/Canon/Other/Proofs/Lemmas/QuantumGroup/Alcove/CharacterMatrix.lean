import Canon.Other.Proofs.Lemmas.QuantumGroup.AffineWeylFundamentalDomain
import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Bounds
import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Representatives
import Canon.Other.Proofs.Lemmas.QuantumGroup.CharacterEvaluation

/-!
# Characters on the fundamental alcove

Let `ℓ` be a multiple of the lacing number, `s` a root of unity of order `2 ℓ L` and `x_n = n + ρ`
for `n` in the fundamental alcove at `ℓ`. The `x_n` represent the regular orbits of the affine
Weyl group, so the matrix of alternating sums `φ(x_a, x_b)` is invertible. When zero is in the
alcove `φ(ρ, ρ)` is therefore not zero, and the values of Weyl characters `χ_b(x_a) χ_a(ρ)`, the
Hopf link invariants of the alcove, form an invertible matrix as well.

## Main results

* `Canon.CartanDatum.IsNormalisedSimple.isUnit_alternatingCharacter_alcove`
* `Canon.CartanDatum.IsNormalisedSimple.alternatingCharacter_weylVector_ne_zero`
* `Canon.CartanDatum.IsNormalisedSimple.isUnit_weightedCharacterSum_alcove`
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

open LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type} [Field k] {s : kˣ} {ℓ : ℕ}

/-- The weights `n + ρ` of the fundamental alcove are inequivalent under the Weyl group and the
trivial weights, and none of them is fixed by a non-trivial element. -/
theorem IsNormalisedSimple.eq_and_eq_one_of_sub_mem_trivialWeights (hD : D.IsNormalisedSimple)
    {i₀ : I} (hi₀ : D.d i₀ = 1) (hℓ : D.lacingNumber ∣ ℓ)
    (hs : IsPrimitiveRoot s (2 * (ℓ * D.weightDenominator))) {μ ν : I → ℤ}
    (hμ : μ ∈ D.fundamentalAlcove ℓ) (hν : ν ∈ D.fundamentalAlcove ℓ)
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ D.weightLattice.weylGroup)
    (h : w (μ + D.weylVector) - (ν + D.weylVector) ∈ D.trivialWeights s) : μ = ν ∧ w = 1 := by
  have hl : reducedOrder (2 * ℓ) = ℓ := by
    rw [reducedOrder, Nat.gcd_eq_right (Dvd.intro _ rfl), Nat.mul_div_cancel_left _ two_pos]
  rw [hD.1.1.trivialWeights_eq_affineTranslations hi₀
    (fun j => (hD.1.d_dvd_lacingNumber hi₀ j).trans hℓ) hs] at h
  set t := w (μ + D.weylVector) - (ν + D.weylVector) with ht
  set a : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ) :=
    w.toAffineEquiv.trans (AffineEquiv.constVAdd ℤ (I → ℤ) (-t))
  have happ : ∀ z, a z = -t + w z := fun z => rfl
  have ha : a ∈ D.affineWeylGroup (2 * ℓ) := D.mem_affineWeylGroup_iff.2
    ⟨(show a.linear = w from LinearEquiv.ext fun _ => rfl) ▸ hw, by
      rw [happ, map_zero, add_zero]; exact neg_mem h⟩
  have he : a (μ + D.weylVector) = ν + D.weylVector := by rw [happ, ht]; abel
  have key := hD.1.1.eq_one_of_mem_affineWeylGroup_of_abs_lt hμ.1 hν.1
    (fun v hv i => hD.1.abs_apply_lt_translationMultiple (by rwa [hl]) hv i)
    (fun v hv i => hD.1.abs_apply_lt_translationMultiple (by rwa [hl]) hv i) ha he
  rw [key] at he
  refine ⟨add_right_cancel he, LinearEquiv.ext fun z => ?_⟩
  have h0 := happ 0
  have hz := happ z
  simp only [key, AffineEquiv.one_def, AffineEquiv.refl_apply, map_zero, add_zero] at h0 hz
  rw [← h0, zero_add] at hz
  exact hz.symm

variable [CharZero k]

/-- The alternating sums at the weights `n + ρ` of the fundamental alcove form an invertible
matrix. -/
theorem IsNormalisedSimple.isUnit_alternatingCharacter_alcove (hD : D.IsNormalisedSimple)
    {i₀ : I} (hi₀ : D.d i₀ = 1) (hℓ : D.lacingNumber ∣ ℓ) (hℓ0 : 0 < ℓ)
    (hs : IsPrimitiveRoot s (2 * (ℓ * D.weightDenominator)))
    {A : Set (I → ℕ)} (hA : ∀ n, n ∈ A ↔ (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ)
    [Fintype A] [DecidableEq A] :
    IsUnit (Matrix.of fun a b : A => D.alternatingCharacter s
      ((fun i => (a.1 i : ℤ)) + D.weylVector) ((fun i => (b.1 i : ℤ)) + D.weylVector)) := by
  refine hD.1.1.isUnit_alternatingCharacter_matrix ?_ _ ?_ ?_
  · refine isOfFinOrder_iff_pow_eq_one.2 ⟨_, ?_, hs.pow_eq_one⟩
    have := D.weightDenominator_pos
    positivity
  · intro a b w hw h
    obtain ⟨e, rfl⟩ := hD.eq_and_eq_one_of_sub_mem_trivialWeights hi₀ hℓ hs ((hA _).1 a.2)
      ((hA _).1 b.2) hw h
    exact ⟨Subtype.ext (funext fun i => by exact_mod_cast congrFun e i), rfl⟩
  · intro y
    rcases hD.alternatingCharacter_eq_zero_or_exists hi₀ hℓ hℓ0 hs y with h | ⟨n, hn, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨n, (hA n).2 hn⟩, h⟩

/-- The alternating sum at `ρ` and `ρ` is not zero when zero lies in the alcove. -/
theorem IsNormalisedSimple.alternatingCharacter_weylVector_ne_zero (hD : D.IsNormalisedSimple)
    {i₀ : I} (hi₀ : D.d i₀ = 1) (hℓ : D.lacingNumber ∣ ℓ) (hℓ0 : 0 < ℓ)
    (hs : IsPrimitiveRoot s (2 * (ℓ * D.weightDenominator)))
    {A : Set (I → ℕ)} (hA : ∀ n, n ∈ A ↔ (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ)
    [Fintype A] (h0 : (0 : I → ℤ) ∈ D.fundamentalAlcove ℓ) :
    D.alternatingCharacter s D.weylVector D.weylVector ≠ 0 := fun e => by
  classical
  have hM := hD.isUnit_alternatingCharacter_alcove hi₀ hℓ hℓ0 hs hA
  have hz : (fun i => ((0 : I → ℕ) i : ℤ)) = (0 : I → ℤ) := funext fun _ => Nat.cast_zero
  refine ((Matrix.isUnit_iff_isUnit_det _).1 hM).ne_zero
    (Matrix.det_eq_zero_of_column_eq_zero ⟨0, (hA 0).2 (by rw [hz]; exact h0)⟩ fun a => ?_)
  rw [Matrix.of_apply, hz, zero_add, hD.1.1.alternatingCharacter_comm,
    ← weightedCharacterSum_mul_alternatingCharacter (ζ := (1 : kˣ)) hD.1.1 a.1 s D.weylVector,
    e, mul_zero]

/-- The matrix of the values of Weyl characters that gives the Hopf link invariants of the
fundamental alcove is invertible. -/
theorem IsNormalisedSimple.isUnit_weightedCharacterSum_alcove {ζ : kˣ}
    (hD : D.IsNormalisedSimple) {i₀ : I} (hi₀ : D.d i₀ = 1) (hℓ : D.lacingNumber ∣ ℓ) (hℓ0 : 0 < ℓ)
    (hs : IsPrimitiveRoot s (2 * (ℓ * D.weightDenominator)))
    {A : Set (I → ℕ)} (hA : ∀ n, n ∈ A ↔ (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ)
    [Fintype A] [DecidableEq A] (h0 : (0 : I → ℤ) ∈ D.fundamentalAlcove ℓ) :
    IsUnit (Matrix.of fun a b : A =>
      weightedCharacterSum D ζ (WeylModule D ζ b.1) s
          ((fun i => (a.1 i : ℤ)) + D.weylVector) *
        weightedCharacterSum D ζ (WeylModule D ζ a.1) s D.weylVector) := by
  have hM := hD.isUnit_alternatingCharacter_alcove hi₀ hℓ hℓ0 hs hA
  have hfin : D.IsFiniteType := hD.1.1
  set ρ := D.weylVector with hρ
  have hcol : ∀ a : A, D.alternatingCharacter s ((fun i => (a.1 i : ℤ)) + ρ) ρ =
      weightedCharacterSum D ζ (WeylModule D ζ a.1) s ρ * D.alternatingCharacter s ρ ρ :=
    fun a => by
      rw [hfin.alternatingCharacter_comm, hρ,
        weightedCharacterSum_mul_alternatingCharacter hfin a.1 s D.weylVector]
  have hρρ : D.alternatingCharacter s ρ ρ ≠ 0 :=
    hD.alternatingCharacter_weylVector_ne_zero hi₀ hℓ hℓ0 hs hA h0
  convert hM.smul (Units.mk0 _ hρρ)⁻¹ using 1
  ext a b
  rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, Units.smul_def, smul_eq_mul,
    Units.val_inv_eq_inv_val, Units.val_mk0, eq_inv_mul_iff_mul_eq₀ hρρ,
    ← weightedCharacterSum_mul_alternatingCharacter (ζ := ζ) hfin b.1 s _, hcol a]
  ring

end Canon.CartanDatum

end
