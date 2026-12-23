import Canon.NumberTheory.PAdicHodge.Acrys
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.DividedPowers.RatAlgebra
import Mathlib.Data.ZMod.QuotientRing

open Ideal CategoryTheory AlgebraicGeometry
open scoped TensorProduct

noncomputable section

namespace NT.Witnesses.NumberTheory.PAdicHodge.Acrys

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The mod-`3` fibre `Y = Spec(𝔽_3 ⊗_{ℤ_3} ℤ_3)` of `X = Spf ℤ_3`. -/
abbrev fibreY : Scheme := modPFibre ℤ_[3] 3 ℤ_[3]

/-- `𝔽_3 ≃ Γ(Y, Y)` for the mod-`3` fibre of `Spf ℤ_3`. -/
def residueEquiv : ZMod 3 ≃+* Γ(fibreY, ⊤) :=
  let Q := ℤ_[3] ⧸ span {((3 : ℕ) : ℤ_[3])}
  let e₀ : Q ≃+* ZMod 3 := (Ideal.quotEquivOfEq (by
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p])).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective PadicInt.toZMod))
  let e₁ : Q ≃+* Q ⊗[ℤ_[3]] ℤ_[3] :=
    (Algebra.TensorProduct.rid ℤ_[3] ℤ_[3] Q).symm.toRingEquiv
  let e₂ : Q ⊗[ℤ_[3]] ℤ_[3] ≃+* Γ(fibreY, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (Q ⊗[ℤ_[3]] ℤ_[3]))).symm.commRingCatIsoToRingEquiv
  (e₀.symm.trans e₁).trans e₂

/-- The thickening map `θ : ℤ/9 ↠ 𝔽_3 = Γ(Y, Y)`. -/
def theta : ZMod 9 →+* Γ(fibreY, ⊤) :=
  (residueEquiv : ZMod 3 →+* Γ(fibreY, ⊤)).comp (ZMod.castHom (by norm_num) (ZMod 3))

theorem theta_surjective : Function.Surjective theta :=
  residueEquiv.surjective.comp (ZMod.ringHom_surjective _)

theorem ker_theta : RingHom.ker theta = RingHom.ker (ZMod.castHom (by norm_num) (ZMod 3) :
    ZMod 9 →+* ZMod 3) :=
  RingHom.ker_comp_of_injective _ residueEquiv.injective

/-- `(ker θ)² = (3)² = 0` in `ℤ/9`. -/
theorem ker_theta_sq : RingHom.ker theta ^ 2 = 0 := by
  rw [Ideal.zero_eq_bot, eq_bot_iff, pow_two, Ideal.mul_le, ker_theta]
  intro r hr s hs
  rw [RingHom.mem_ker] at hr hs
  rw [Ideal.mem_bot]
  revert r s
  decide

/-- Membership in `ker θ`, decided classically. -/
instance : DecidablePred (· ∈ RingHom.ker theta) := Classical.decPred _

/-- The canonical divided powers on `(3) ⊆ ℤ/9`: `γ_n = 0` for `n ≥ 2`. -/
def dpowTheta : DividedPowers (RingHom.ker theta) :=
  DividedPowers.OfSquareZero.dividedPowers ker_theta_sq

theorem dpowTheta_of_two_le {n : ℕ} (hn : 2 ≤ n) (a : ZMod 9) : dpowTheta n a = 0 := by
  unfold dpowTheta
  exact DividedPowers.OfSquareZero.dpow_of_two_le ker_theta_sq hn a

/-- The PD thickening `Spec 𝔽_3 ↪ Spec ℤ/9`, with the canonical divided powers of `(3)`, as an
object of the crystalline site `(Y/ℤ_3)_crys` of the mod-`3` fibre `Y` of `Spf ℤ_3`. -/
def crysObj : fibreY.CrystallineSite 3 where
  U := ⊤
  isAffineOpen := isAffineOpen_top _
  carrier := ZMod 9
  θ := theta
  surjective := theta_surjective
  dpow := dpowTheta
  isNilpotent := ⟨2, by decide⟩
  dpow_natCast_mul n a ha := by
    rcases n with _ | _ | n
    · rw [DividedPowers.dpow_zero _ ha]
      simp
    · rw [DividedPowers.dpow_one _ ha]
      simp
    · rw [dpowTheta_of_two_le (by omega), mul_zero]
      have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero 3 (n := n + 2) (by omega)
      obtain ⟨k, hk⟩ : ∃ k, n + 2 - padicValNat 3 (n + 2).factorial = k + 2 :=
        ⟨n + 2 - padicValNat 3 (n + 2).factorial - 2, by omega⟩
      have h9 : ((3 : ℕ) : ZMod 9) ^ (k + 2) = 0 := by
        rw [pow_add, show ((3 : ℕ) : ZMod 9) ^ 2 = 0 by decide, mul_zero]
      rw [hk, h9, mul_zero]

end NT.Witnesses.NumberTheory.PAdicHodge.Acrys
