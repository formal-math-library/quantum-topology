/-
The fusion coefficients of the quotient of the tilting modules at a root of unity as
alternating sums over the affine Weyl group (the quantum Racah formula).
-/
import Canon.Lemmas.Tilting.Character.Alcove
import Canon.Lemmas.Tilting.Character.Tensor
import Canon.Lemmas.Tilting.FusionRules.Count
import Canon.Lemmas.Tilting.FusionRules.FiniteSupport
import Canon.TensorCat.Simples

/-!
# The quantum Racah formula

Let `C` be the Cartan datum of a simple Lie algebra and `ζ` a complex unit.  For weights `x`, `y`,
`z` of the Weyl alcove, the multiplicity of the class of the indecomposable tilting module `T(z)` in
the tensor product of the classes of `T(x)` and `T(y)`, in the quotient of the tilting modules by
the negligible morphisms, is the alternating sum `∑ w, sgn(w) m_{xy}^{w · z}` over the affine Weyl
group at the order of `ζ` of the multiplicities of the classical Racah formula.

* `Tilting.fusionCoeff_quotient_eq_affineAlternatingSum`: the formula for every complex unit.
* `Tilting.fusionCoeff_quotient_eq_finsum`: if the order `ℓ` of `ζ` is odd, and not divisible by `3`
  in type `G₂`, the group is the affine Weyl group `W_ℓ` whose walls are the hyperplanes
  `⟨x, β^∨⟩ = n ℓ` for all roots `β`.

The count of the summands of a tilting module
(`Tilting.finrank_hom_quotient_eq_alcoveMultiplicity`) is applied to the tensor product of
`T(x)` and `T(y)`, whose formal character is the product of the Weyl characters of `x` and `y`.
-/

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory Published3

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (ζ : ℂˣ)
  [Fact C.IsFiniteType] [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)]
  [(isTilting C ζ).IsMonoidal]

/-- **The quantum Racah formula.**  Let `ζ` be a complex unit and `x`, `y`, `z` weights of the Weyl
alcove.  In the quotient of the tilting modules by the negligible morphisms, the multiplicity of the
class of `T(z)` in the tensor product of the classes of `T(x)` and `T(y)` is the alternating sum
`∑ w, sgn(w) m_{xy}^{w · z}` over the affine Weyl group at the order of `ζ` of the multiplicities of
the classical Racah formula.  The hypotheses on the quotient: it is a fusion category (`hfus`), the
classes of the indecomposable tilting modules of the alcove are simple (`hsimple`) and pairwise not
isomorphic (`hinj`), and an indecomposable tilting module of a dominant highest weight outside the
alcove has dimension zero and a negligible identity (`hdim`). -/
theorem fusionCoeff_quotient_eq_affineAlternatingSum (hC : C.IsSimple)
    (hfus : TensorCat.IsFusion ℂ
      (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient)
    (hsimple : ∀ x ∈ C.alcove (orderOf (ζ ^ 2)), ∀ T : (isTilting C ζ).FullSubcategory,
      IsIndecomposableTilting C ζ x T.obj →
        Simple ((TensorIdeal.negligible ℂ
          (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T))
    (hinj : ∀ x ∈ C.alcove (orderOf (ζ ^ 2)), ∀ y ∈ C.alcove (orderOf (ζ ^ 2)),
      ∀ T T' : (isTilting C ζ).FullSubcategory,
      IsIndecomposableTilting C ζ x T.obj → IsIndecomposableTilting C ζ y T'.obj →
      Nonempty ((TensorIdeal.negligible ℂ
          (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T ≅
        (TensorIdeal.negligible ℂ
          (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T') → x = y)
    (hdim : ∀ x : I → ℤ, C.IsDominant x → ∀ T : (isTilting C ζ).FullSubcategory,
      IsIndecomposableTilting C ζ x T.obj →
        (PivotalCategoryB.dim T ≠ 0 ↔ x ∈ C.alcove (orderOf (ζ ^ 2))) ∧
        (x ∉ C.alcove (orderOf (ζ ^ 2)) →
          𝟙 T ∈ (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).hom T T))
    {x y z : I → ℤ} (hx : x ∈ C.alcove (orderOf (ζ ^ 2)))
    (hy : y ∈ C.alcove (orderOf (ζ ^ 2))) (hz : z ∈ C.alcove (orderOf (ζ ^ 2)))
    (Tx Ty Tz : (isTilting C ζ).FullSubcategory)
    (hTx : IsIndecomposableTilting C ζ x Tx.obj) (hTy : IsIndecomposableTilting C ζ y Ty.obj)
    (hTz : IsIndecomposableTilting C ζ z Tz.obj) :
    (TensorCat.fusionCoeff ℂ
        ((TensorIdeal.negligible ℂ
          (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj Tx)
        ((TensorIdeal.negligible ℂ
          (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj Ty)
        ((TensorIdeal.negligible ℂ
          (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj Tz) : ℤ) =
      ∑ᶠ w : RootOfUnity.affineWeylGroup C (orderOf ζ),
        ((LinearEquiv.det (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)).linear : ℤˣ) : ℤ) *
          C.tensorMultiplicity x y (C.dotAction (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z) := by
  have h := finrank_hom_quotient_eq_alcoveMultiplicity C ζ hC hfus hsimple hinj hdim hz Tz
    (Tx ⊗ Ty) hTz
  refine (show _ = _ from h).trans (congrArg (alternatingOrbitSum C (orderOf ζ) · z) ?_)
  have hch : RestrictedUq.character (Tx ⊗ Ty).obj.ρ = C.weylCharacter x * C.weylCharacter y := by
    rw [← character_of_isIndecomposableTilting_of_mem_alcove C hC ζ hx hTx,
      ← character_of_isIndecomposableTilting_of_mem_alcove C hC ζ hy hTy]
    exact character_tensorObj C ζ Tx.obj Ty.obj Tx.property.1 Ty.property.1
  rw [hch]
  exact funext fun κ => C.weylMultiplicity_weylCharacter_mul hC.1 (C.isDominant_of_mem_alcove hx)
    (C.isDominant_of_mem_alcove hy) κ

/-- **The quantum Racah formula at an odd root of unity.**  Let `ζ` be a complex unit of odd order
`ℓ`, not divisible by `3` in type `G₂`, and `x`, `y`, `z` weights of the Weyl alcove at `ℓ`.  In the
quotient of the tilting modules by the negligible morphisms, the multiplicity of the class of `T(z)`
in the tensor product of the classes of `T(x)` and `T(y)` is the alternating sum
`∑ w, sgn(w) m_{xy}^{w · z}` over the affine Weyl group `W_ℓ` of the multiplicities of the classical
Racah formula, a sum with finitely many nonzero terms.  The hypotheses on the quotient are those of
`Tilting.fusionCoeff_quotient_eq_affineAlternatingSum`. -/
theorem fusionCoeff_quotient_eq_finsum (hC : C.IsSimple)
    (hodd : Odd (orderOf ζ)) (hG : C.HasFactorG2 → ¬ 3 ∣ orderOf ζ)
    (hfus : TensorCat.IsFusion ℂ
      (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient)
    (hsimple : ∀ x ∈ C.alcove (orderOf ζ), ∀ T : (isTilting C ζ).FullSubcategory,
      IsIndecomposableTilting C ζ x T.obj →
        Simple ((TensorIdeal.negligible ℂ
          (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T))
    (hinj : ∀ x ∈ C.alcove (orderOf ζ), ∀ y ∈ C.alcove (orderOf ζ),
      ∀ T T' : (isTilting C ζ).FullSubcategory,
      IsIndecomposableTilting C ζ x T.obj → IsIndecomposableTilting C ζ y T'.obj →
      Nonempty ((TensorIdeal.negligible ℂ
          (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T ≅
        (TensorIdeal.negligible ℂ
          (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T') → x = y)
    (hdim : ∀ x : I → ℤ, C.IsDominant x → ∀ T : (isTilting C ζ).FullSubcategory,
      IsIndecomposableTilting C ζ x T.obj →
        (PivotalCategoryB.dim T ≠ 0 ↔ x ∈ C.alcove (orderOf ζ)) ∧
        (x ∉ C.alcove (orderOf ζ) →
          𝟙 T ∈ (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).hom T T))
    {x y z : I → ℤ} (hx : x ∈ C.alcove (orderOf ζ))
    (hy : y ∈ C.alcove (orderOf ζ)) (hz : z ∈ C.alcove (orderOf ζ))
    (Tx Ty Tz : (isTilting C ζ).FullSubcategory)
    (hTx : IsIndecomposableTilting C ζ x Tx.obj) (hTy : IsIndecomposableTilting C ζ y Ty.obj)
    (hTz : IsIndecomposableTilting C ζ z Tz.obj) :
    (Function.support fun w : C.affineWeylGroup (orderOf ζ) =>
      ((LinearEquiv.det (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)).linear : ℤˣ) : ℤ) *
        C.tensorMultiplicity x y (C.dotAction (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z)).Finite ∧
    (TensorCat.fusionCoeff ℂ
        ((TensorIdeal.negligible ℂ
          (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj Tx)
        ((TensorIdeal.negligible ℂ
          (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj Ty)
        ((TensorIdeal.negligible ℂ
          (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj Tz) : ℤ) =
      ∑ᶠ w : C.affineWeylGroup (orderOf ζ),
        ((LinearEquiv.det (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)).linear : ℤˣ) : ℤ) *
          C.tensorMultiplicity x y (C.dotAction (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z) := by
  have hsq : orderOf ζ = orderOf (ζ ^ 2) :=
    (Nat.Coprime.orderOf_pow (Nat.coprime_two_right.2 hodd)).symm
  refine ⟨finite_support_tensorMultiplicity_dotAction C hC x y hz, ?_⟩
  rw [← RootOfUnity.affineWeylGroup_eq_of_odd C hC hodd hG]
  exact fusionCoeff_quotient_eq_affineAlternatingSum C ζ hC hfus (hsq ▸ hsimple) (hsq ▸ hinj)
    (hsq ▸ hdim) (hsq ▸ hx) (hsq ▸ hy) (hsq ▸ hz) Tx Ty Tz hTx hTy hTz

end Tilting
