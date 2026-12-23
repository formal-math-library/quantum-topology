/-
The ribbon completion of the R-matrix of the group of order three.
-/
import Canon.Lemmas.Hopf.CyclicThree
import Canon.Lemmas.QuantumGroup.QuantumDModule.OfRibbonElement

/-!
# The group of order three with the R-matrix of a bicharacter

`Hopf.RibbonCompletion.CyclicThree.completion`: the group algebra of `ℤ/3` with
`R = ⅓ ∑ ζ^(-a b) g^a ⊗ g^b`.  It has L-operators, and at the module of the character `g ↦ ζ` the
monodromy is `g²` (`lid_rTensor_monodromy`).
-/

noncomputable section

open TensorProduct

namespace Hopf.RibbonCompletion.CyclicThree

open Hopf.CyclicThree

variable {k : Type*} [Field k] [Invertible (3 : k)] {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0)

include hζ in
/-- The Drinfeld element of the R-matrix is a ribbon element. -/
theorem isRibbonElement : IsRibbonElement k (Hopf.CyclicThree.rMatrix k ζ (gen k))
    (drinfeldElement k (Hopf.CyclicThree.rMatrix k ζ (gen k))) :=
  (isUniversalRMatrix_rMatrix hζ (isGroupLikeElem_gen k)
    (gen_pow_three k)).isRibbonElement_drinfeldElement (fun _ => mul_comm _ _)
    (antipode_drinfeldElement_rMatrix ζ (isGroupLikeElem_gen k) (gen_pow_three k))

/-- The completion of the R-matrix of the non-degenerate bicharacter on `ℤ/3`, on all
modules. -/
def completion : RibbonCompletion k (MonoidAlgebra k (Multiplicative (ZMod 3))) :=
  ofRibbonElement (isRibbonElement hζ)

/-- Its L-operators. -/
instance lOperators : (completion hζ).LOperators :=
  ofRibbonElement.lOperators (isRibbonElement hζ)
    (ofRibbonElement.hasEnoughModules (isRibbonElement hζ))

/-- The character `g ↦ ζ`. -/
def character : Multiplicative (ZMod 3) →* k where
  toFun a := ζ ^ (Multiplicative.toAdd a).val
  map_one' := by simp
  map_mul' a b := by
    have h3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
    rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ h3, pow_add]

/-- The module of the character `g ↦ ζ`. -/
def characterModule : FDRep k (MonoidAlgebra k (Multiplicative (ZMod 3))) :=
  ⟨k, (Algebra.lmul k k).comp
    (MonoidAlgebra.lift k k (Multiplicative (ZMod 3)) (character hζ))⟩

/-- The scalar of an endomorphism of the character module. -/
def scalar : Module.Dual k (Module.End k (characterModule hζ).V) :=
  LinearMap.applyₗ (1 : k)

omit [Invertible (3 : k)] in
/-- The contraction of `(χ ⊗ id) r` at the scalar is `(χ ⊗ id) r`. -/
theorem lid_rTensor_map (r : MonoidAlgebra k (Multiplicative (ZMod 3)) ⊗[k]
    MonoidAlgebra k (Multiplicative (ZMod 3))) :
    TensorProduct.lid k _ ((scalar hζ).rTensor _ (OfRibbonElement.leg (characterModule hζ) r)) =
      TensorProduct.lid k _
        ((MonoidAlgebra.lift k k _ (character hζ)).toLinearMap.rTensor _ r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    change (MonoidAlgebra.lift k k _ (character hζ) a * 1) • b = _
    simp

omit [Invertible (3 : k)] in
/-- The values of the character at the powers of the generator. -/
theorem lift_character_gen :
    MonoidAlgebra.lift k k _ (character hζ) (gen k) = ζ ∧
      MonoidAlgebra.lift k k _ (character hζ) (gen k ^ 2) = ζ ^ 2 := by
  have h : MonoidAlgebra.lift k k _ (character hζ) (gen k) = ζ :=
    (MonoidAlgebra.lift_of _ _).trans (pow_one ζ)
  exact ⟨h, by rw [map_pow, h]⟩

/-- The monodromy at the character is `g²`. -/
theorem lid_rTensor_monodromy :
    TensorProduct.lid k _ ((scalar hζ).rTensor _
      ((completion hζ).monodromy (characterModule hζ) trivial)) = gen k ^ 2 := by
  have h3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  rw [show (completion hζ).monodromy (characterModule hζ) trivial =
    OfRibbonElement.leg (characterModule hζ)
      (TensorProduct.comm k _ _ (Hopf.CyclicThree.rMatrix k ζ (gen k)) *
        Hopf.CyclicThree.rMatrix k ζ (gen k)) from
        (map_mul (OfRibbonElement.leg _) _ _).symm,
    comm_rMatrix_mul_rMatrix hζ (gen_pow_three k), lid_rTensor_map, Hopf.CyclicThree.rMatrix,
    tensor, poly]
  simp only [map_smul, map_add, Algebra.TensorProduct.one_def,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_pow, one_pow, one_mul,
    mul_one, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, AlgHom.toLinearMap_apply, map_one,
    (lift_character_gen hζ).1, (lift_character_gen hζ).2, one_smul, smul_smul]
  match_scalars
  · linear_combination (⅟3 : k) * hζ
  · linear_combination (⅟3 : k) * hζ + ⅟3 * (ζ ^ 2 + ζ) * h3
  · linear_combination (⅟3 : k) * (ζ ^ 3 + 2) * h3 + invOf_mul_self (3 : k)

end Hopf.RibbonCompletion.CyclicThree

end
