/-
A braided module category with non-involutive monodromy on the representations of `ℚˣ`.
-/
import Canon.Lemmas.CoendAlgebra.CrossedCharacter
import Canon.Lemmas.PrTensor.TwistedRep
import Canon.PrTensor.ModuleCells

/-!
# A non-involutive monodromy in the presentable setting

The rational representations of the group `ℚˣ` act on themselves by the tensor product, which is
cocontinuous in each variable.  The operator of `2 : ℚˣ` is a monoidal automorphism of the
identity functor, and the regular braided module category twisted by it has the monodromy `2` on
the one-dimensional representation in which every `q` acts as `q`.
-/

open CategoryTheory MonoidalCategory PrTensorLemmas

namespace PrTensor.MonodromyModels

noncomputable section

/-- The rational representations of `ℚˣ`. -/
abbrev reps : Pr.{0, 0, 1} ℚ where
  carrier := Action (ModuleCat.{0} ℚ) ℚˣ
  isLocallyPresentable := isLocallyPresentable_action ℚ ℚˣ

/-- The tensor product of representations is cocontinuous in each variable. -/
theorem act_reps : IsCocontinuousMultilinear ℚ
    (PrOp.Fam.uncurry₂
      (MonoidalRightAction.curriedAction reps.carrier reps.carrier).flip) :=
  PrOp.Fam.isCocontinuousMultilinear_uncurry₂ _
    (fun b => ⟨(inferInstance : (tensorRight b).Additive),
      (inferInstance : (tensorRight b).Linear ℚ),
      (isPrTensor_action ℚ ℚˣ).preservesColimits_tensorRight b⟩)
    (fun a => ⟨(inferInstance : (tensorLeft a).Additive),
      (inferInstance : (tensorLeft a).Linear ℚ),
      (isPrTensor_action ℚ ℚˣ).preservesColimits_tensorLeft a⟩)

/-- The operator of a group element, an automorphism of every representation of a commutative
group. -/
def scaling (q : ℚˣ) : 𝟭 reps.carrier ≅ 𝟭 reps.carrier :=
  NatIso.ofComponents
    (fun X => Action.mkIso
      ⟨X.ρ q, X.ρ q⁻¹,
        by rw [← End.mul_def, ← map_mul, inv_mul_cancel, map_one]; rfl,
        by rw [← End.mul_def, ← map_mul, mul_inv_cancel, map_one]; rfl⟩
      (fun g => by
        change X.ρ g ≫ X.ρ q = X.ρ q ≫ X.ρ g
        rw [← End.mul_def, ← End.mul_def, ← map_mul, ← map_mul, mul_comm]))
    fun f => Action.hom_ext _ _ (f.comm q).symm

theorem scaling_tensor (q : ℚˣ) (x y : reps.carrier) :
    (scaling q).hom.app (x ⊗ y) = (scaling q).hom.app x ⊗ₘ (scaling q).hom.app y := by
  refine Action.hom_ext _ _ ?_
  rfl

/-- The regular braided module category of the representations, twisted by the operator of
`2`. -/
def twisted : TensorCat.BraidedModuleCategory reps.carrier reps.carrier :=
  MomentMapModels.twist (scaling (Units.mk0 2 two_ne_zero)) (scaling_tensor _)
    (MomentMapModels.regular reps.carrier)

/-- The representation in which `q` acts as `q`. -/
abbrev tautological : reps.carrier :=
  charRep (Units.coeHom ℚ)

/-- The monodromy of the unit with the tautological representation is not an involution. -/
theorem twisted_aut_hom_ne_inv :
    (twisted.aut (𝟙_ reps.carrier) tautological).hom ≠
      (twisted.aut (𝟙_ reps.carrier) tautological).inv := by
  intro h
  have h₁ := (twisted.aut (𝟙_ reps.carrier) tautological).hom_inv_id
  rw [h] at h₁
  let t : tautological ⟶ tautological :=
    (scaling (Units.mk0 (2 : ℚ) two_ne_zero)).inv.app tautological
  have hu : (twisted.aut (𝟙_ reps.carrier) tautological).inv = 𝟙_ reps.carrier ◁ t :=
    MomentMapModels.twist_regular_aut_unit_inv _ _ _
  rw [hu] at h₁
  have h₂ : 𝟙_ reps.carrier ◁ (t ≫ t) = 𝟙 _ := (whiskerLeft_comp _ _ _).trans h₁
  have h₃ : t ≫ t = 𝟙 _ := by
    have := congrArg (fun f => (λ_ tautological).inv ≫ f ≫ (λ_ tautological).hom) h₂
    simpa [leftUnitor_naturality] using this
  have h₄ := congrArg (fun f : tautological ⟶ tautological => f.hom.hom (1 : ℚ)) h₃
  change ((2 : ℚ))⁻¹ * (((2 : ℚ))⁻¹ * 1) = 1 at h₄
  norm_num at h₄

end

end PrTensor.MonodromyModels
