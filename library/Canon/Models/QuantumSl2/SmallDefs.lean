import Canon.Models.QuantumSl2.Basis
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

noncomputable section

open TensorProduct

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ}

variable (q ℓ) in
/-- The root-of-unity condition for `u_q(sl₂)`: `ℓ > 0` and `q²` is a primitive `ℓ`-th root of
unity. It holds when `q` has odd order `ℓ` (`IsSmallRoot.of_orderOf`). -/
class IsSmallRoot : Prop where
  pos : 0 < ℓ
  isPrimitiveRoot : IsPrimitiveRoot ((q : k) ^ 2) ℓ

variable (q ℓ) in
/-- The relations `E^ℓ = 0`, `F^ℓ = 0`, `K^ℓ = 1` of the small quantum group. -/
inductive SmallRel : U q → U q → Prop
  | E_pow : SmallRel (gen .E ^ ℓ) 0
  | F_pow : SmallRel (gen .F ^ ℓ) 0
  | K_pow : SmallRel (gen .K ^ ℓ) 1

/-- The small quantum group `u_q(sl₂) = U_q(sl₂) / (E^ℓ, F^ℓ, K^ℓ - 1)`. -/
abbrev SmallU (q : kˣ) (ℓ : ℕ) : Type u := RingQuot (SmallRel q ℓ)

variable (q ℓ) in
/-- The quotient map `U_q(sl₂) → u_q(sl₂)`. -/
abbrev toSmall : U q →ₐ[k] SmallU q ℓ := RingQuot.mkAlgHom k (SmallRel q ℓ)

namespace Small

/-- The quotient map `U q → u_q(sl₂)` is onto. -/
theorem toSmall_surjective : Function.Surjective (toSmall (k := k) q ℓ) :=
  RingQuot.mkAlgHom_surjective k _

/-- `E^ℓ = 0` in `u_q(sl₂)`. -/
theorem toSmall_E_pow : toSmall q ℓ (gen .E ^ ℓ : U q) = 0 := by
  simpa only [map_zero] using RingQuot.mkAlgHom_rel k (SmallRel.E_pow (q := q) (ℓ := ℓ))

/-- `F^ℓ = 0` in `u_q(sl₂)`. -/
theorem toSmall_F_pow : toSmall q ℓ (gen .F ^ ℓ : U q) = 0 := by
  simpa only [map_zero] using RingQuot.mkAlgHom_rel k (SmallRel.F_pow (q := q) (ℓ := ℓ))

/-- `K^ℓ = 1` in `u_q(sl₂)`. -/
theorem toSmall_K_pow : toSmall q ℓ (gen .K ^ ℓ : U q) = 1 := by
  simpa only [map_one] using RingQuot.mkAlgHom_rel k (SmallRel.K_pow (q := q) (ℓ := ℓ))

/-- `K^{-ℓ} = 1` in `u_q(sl₂)`. -/
theorem toSmall_Kinv_pow : toSmall q ℓ (gen .Kinv ^ ℓ : U q) = 1 := by
  have h : (gen .K ^ ℓ * gen .Kinv ^ ℓ : U q) = 1 := by
    have hc : Commute (gen .K : U q) (gen .Kinv) := by
      show _ = _; rw [K_mul_Kinv, Kinv_mul_K]
    rw [← hc.mul_pow, K_mul_Kinv, one_pow]
  have := congrArg (toSmall q ℓ) h
  rwa [map_mul, toSmall_K_pow, one_mul, map_one] at this

/-- Two algebra maps out of `u_q(sl₂)` agreeing on the generators are equal. -/
theorem smallAlgHom_ext {A : Type*} [Semiring A] [Algebra k A] {f g : SmallU q ℓ →ₐ[k] A}
    (h : ∀ g', f (toSmall q ℓ (gen g')) = g (toSmall q ℓ (gen g'))) : f = g :=
  RingQuot.ringQuot_ext' k f g (UqSl2.algHom_ext h)

end Small

end UqSl2
