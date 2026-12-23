import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.Hopf
import Canon.RepresentationTheory.QuantumGroup.QuasiRMatrix


noncomputable section

namespace SlTwoQuasiRModel

open QuantumGroup QuantumGroup.DrinfeldJimbo Finsupp TensorProduct
open scoped Matrix

def unitForm (c : ℤ) : LinearMap.BilinForm ℤ (Unit →₀ ℤ) :=
  linearCombination ℤ fun _ => linearCombination ℤ fun _ => c

theorem unitForm_single (c a b : ℤ) :
    unitForm c (single () a) (single () b) = a * b * c := by
  simp only [unitForm, linearCombination_single, LinearMap.smul_apply, smul_eq_mul]
  ring

def sl2 : CartanDatum Unit where
  finite := inferInstance
  form := unitForm 2
  isSymm := by
    refine LinearMap.BilinForm.isSymm_def.2 fun x y => ?_
    have h : LinearMap.flip (unitForm 2) = unitForm 2 := by
      refine lhom_ext fun i a => lhom_ext fun j b => ?_
      rw [LinearMap.flip_apply, Subsingleton.elim i (), Subsingleton.elim j (), unitForm_single,
        unitForm_single]
      ring
    simpa only [LinearMap.flip_apply] using LinearMap.congr_fun₂ h y x
  exists_form_single_self i := ⟨1, one_pos, by rw [Subsingleton.elim i (), unitForm_single]; ring⟩
  exists_d i j h := (h (Subsingleton.elim i j)).elim

theorem gram_sl2 : sl2.pairing () () = 2 := by
  simp [CartanDatum.pairing, sl2, unitForm_single]

section Theta

variable {k : Type*} [Field k]

abbrev Uk (k : Type*) [Field k] := UqRoot k (Matrix.of sl2.pairing)

theorem vecMul_one : ((1 : Matrix Unit Unit ℤ) () ᵥ* (Matrix.of sl2.pairing)) () = 2 := by
  simpa [Matrix.vecMul, dotProduct] using gram_sl2

theorem kp_mul_E : (K ((1 : Matrix Unit Unit ℤ) ()) * E () : Uk k) =
    ((RatFunc.X : RatFunc k) ^ 2) • (E () * K ((1 : Matrix Unit Unit ℤ) ())) := by
  rw [HopfWitness.K_mul_E, vecMul_one, Units.val_zpow_eq_zpow_val]
  simp [ratParam]

def gs (n : ℕ) : RatFunc k := ∑ j ∈ Finset.range n, ((RatFunc.X : RatFunc k) ^ 2) ^ j

def cc : ℕ → RatFunc k
  | 0 => 1
  | n + 1 => -cc n / (((RatFunc.X : RatFunc k) - (RatFunc.X : RatFunc k)⁻¹)⁻¹ * gs (n + 1))

def theta : ℤ → Uk k ⊗[RatFunc k] Uk k
  | Int.ofNat n => cc (k := k) n • ((F () ^ n) ⊗ₜ (E () ^ n))
  | Int.negSucc _ => 0

theorem theta_ofNat (n : ℕ) :
    theta (k := k) (n : ℤ) = cc (k := k) n • ((F () ^ n : Uk k) ⊗ₜ[RatFunc k] (E () ^ n : Uk k)) :=
  rfl

def sl2QuasiR (ν : Unit → ℤ) : Uk k ⊗[RatFunc k] Uk k := theta (ν ())

end Theta

end SlTwoQuasiRModel
