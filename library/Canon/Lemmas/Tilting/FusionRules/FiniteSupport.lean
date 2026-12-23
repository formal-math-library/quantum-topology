/-
The alternating sum of the quantum Racah formula has finitely many nonzero terms.
-/
import Canon.Lemmas.RootSystem.AffineWeylFree
import Canon.Lemmas.Tilting.FusionRules.AlcoveMultiplicity

/-!
# Finite support of the quantum Racah formula

The quantum Racah formula is a sum over the affine Weyl group `W_ℓ`, an infinite group, of the
terms `sgn(w) m_{xy}^{w · z}`, where `m_{xy}^κ` is the multiplicity of the classical Racah
formula.  For a datum of finite type only finitely many weights `κ` have `m_{xy}^κ ≠ 0`; so
where `w ↦ w · z` is injective on `W_ℓ`, as it is for a weight `z` of the Weyl alcove, only
finitely many terms of the sum are not zero.

* `QuantumGroup.CartanDatum.IsFiniteType.finite_support_tensorMultiplicity`: the multiplicity
  `m_{xy}^κ` is nonzero for finitely many weights `κ` only.
* `Tilting.finite_support_tensorMultiplicity_dotAction_of_injective`: where `w ↦ w · z` is
  injective on `W_ℓ`, only finitely many terms of the alternating sum are not zero.
* `Tilting.finite_support_tensorMultiplicity_dotAction`: so it is for a weight `z` of the Weyl
  alcove of the Cartan datum of a simple Lie algebra.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- For a Cartan datum of finite type and weights `x`, `y`, the multiplicity `m_{xy}^κ` of the
classical Racah formula is nonzero for finitely many weights `κ` only: for dominant `x`, `y` it
is the multiplicity of the Weyl character of `κ` in the product of those of `x` and `y`. -/
theorem IsFiniteType.finite_support_tensorMultiplicity (hC : C.IsFiniteType) (x y : I → ℤ) :
    (Function.support (C.tensorMultiplicity x y)).Finite := by
  by_cases hxy : C.IsDominant x ∧ C.IsDominant y
  · refine (C.finite_support_weylMultiplicity (C.weylCharacter x * C.weylCharacter y)).subset
      fun κ hκ => ?_
    rw [Function.mem_support] at hκ ⊢
    rwa [C.weylMultiplicity_weylCharacter_mul hC hxy.1 hxy.2 κ]
  · refine Set.finite_empty.subset fun κ hκ => hκ ?_
    unfold tensorMultiplicity
    exact if_neg fun h => hxy ⟨h.1, h.2.1⟩

end QuantumGroup.CartanDatum

namespace Tilting

open QuantumGroup

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- For a Cartan datum of finite type and a weight `z` such that `w ↦ w · z` is injective on
the affine Weyl group `W_ℓ`, only finitely many terms `sgn(w) m_{xy}^{w · z}` of the alternating
sum of the quantum Racah formula are not zero. -/
theorem finite_support_tensorMultiplicity_dotAction_of_injective (hC : C.IsFiniteType) {ℓ : ℕ}
    (x y : I → ℤ) {z : I → ℤ}
    (hinj : Function.Injective fun w : C.affineWeylGroup ℓ =>
      C.dotAction (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z) :
    (Function.support fun w : C.affineWeylGroup ℓ =>
      ((LinearEquiv.det (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)).linear : ℤˣ) : ℤ) *
        C.tensorMultiplicity x y (C.dotAction (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z)).Finite := by
  refine ((hC.finite_support_tensorMultiplicity C x y).preimage hinj.injOn).subset fun w hw => ?_
  rw [Function.mem_support] at hw
  exact fun h0 => hw (by rw [h0, mul_zero])

/-- For the Cartan datum of a simple Lie algebra and a weight `z` of the Weyl alcove at `ℓ`,
only finitely many terms `sgn(w) m_{xy}^{w · z}` of the alternating sum of the quantum Racah
formula over the affine Weyl group `W_ℓ` are not zero: the group acts freely on the weights of
the alcove. -/
theorem finite_support_tensorMultiplicity_dotAction (hC : C.IsSimple) {ℓ : ℕ}
    (x y : I → ℤ) {z : I → ℤ} (hz : z ∈ C.alcove ℓ) :
    (Function.support fun w : C.affineWeylGroup ℓ =>
      ((LinearEquiv.det (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)).linear : ℤˣ) : ℤ) *
        C.tensorMultiplicity x y (C.dotAction (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z)).Finite := by
  classical
  exact finite_support_tensorMultiplicity_dotAction_of_injective C hC.1 x y fun w w' h =>
    Subtype.ext (hC.eq_of_dotAction_eq C hz w.2 w'.2 h)

end Tilting
