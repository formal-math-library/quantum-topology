/-
The braiding and the twist of a ribbon Hopf algebra on representations of any dimension.
-/
import Canon.Lemmas.Hopf.RepBraiding
import Canon.RingTheory.Bialgebra.RepresentationCategory
import Canon.TensorCat.Ribbon

/-!
# The braiding and the twist on all representations

A universal R-matrix `R` of a Hopf algebra braids the category of all its representations: the
braiding of `X` and `Y` is the action of `R` on `X ⊗ Y` followed by the exchange of the factors.
For a ribbon element `v` the action of `v⁻¹` is a twist.

* `StatementNotions.SmallHopf.repBraided hR`: the braiding.
* `StatementNotions.SmallHopf.repTwist hv`: the twist, with
  `StatementNotions.SmallHopf.isTwist_repTwist`.
-/

open CategoryTheory MonoidalCategory TensorProduct Hopf

noncomputable section

namespace StatementNotions.SmallHopf

universe u v

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- The braiding of two representations: the action of `R` followed by the exchange of the
factors. -/
def repBraiding (hR : IsUniversalRMatrix k R) (X Y : BialgebraRep k A) : X ⊗ Y ≅ Y ⊗ X :=
  BialgebraRep.isoMk (X := X.tensor Y) (Y := Y.tensor X)
    (.ofLinearMap (braidMap R X.ρ Y.ρ) (extTensorRep X.ρ Y.ρ (Ring.inverse R) ∘ₗ
        (TensorProduct.comm k X Y).symm.toLinearMap)
      (braidMap_comp_extTensorRep_inverse hR.isUnit X.ρ Y.ρ)
      (extTensorRep_inverse_comp_braidMap hR.isUnit X.ρ Y.ρ))
    (isRepHom_braidMap hR X.ρ Y.ρ)

/-- **The braiding of a universal R-matrix** on all representations. -/
@[instance_reducible]
def repBraided (hR : IsUniversalRMatrix k R) : BraidedCategory (BialgebraRep k A) where
  braiding := repBraiding hR
  braiding_naturality_right X {Y Z} f :=
    BialgebraRep.Hom.ext (braidMap_natural R (IsRepHom.id X.ρ) f.comm)
  braiding_naturality_left {X Y} f Z :=
    BialgebraRep.Hom.ext (braidMap_natural R f.comm (IsRepHom.id Z.ρ))
  hexagon_forward X Y Z := by
    apply BialgebraRep.Hom.ext
    change ((TensorProduct.assoc k Y Z X).toLinearMap ∘ₗ braidMap R X.ρ (tensorRep Y.ρ Z.ρ)) ∘ₗ
        (TensorProduct.assoc k X Y Z).toLinearMap =
      ((braidMap R X.ρ Z.ρ).lTensor Y ∘ₗ (TensorProduct.assoc k Y X Z).toLinearMap) ∘ₗ
        (braidMap R X.ρ Y.ρ).rTensor Z
    rw [braidMap_tensorRep_right hR]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply]
  hexagon_reverse X Y Z := by
    apply BialgebraRep.Hom.ext
    change ((TensorProduct.assoc k Z X Y).symm.toLinearMap ∘ₗ
        braidMap R (tensorRep X.ρ Y.ρ) Z.ρ) ∘ₗ (TensorProduct.assoc k X Y Z).symm.toLinearMap =
      ((braidMap R X.ρ Z.ρ).rTensor Y ∘ₗ (TensorProduct.assoc k X Z Y).symm.toLinearMap) ∘ₗ
        (braidMap R Y.ρ Z.ρ).lTensor X
    rw [braidMap_tensorRep_left hR]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply]

/-- **The twist of a ribbon element** on all representations: the action of its inverse. -/
def repTwist (hv : IsRibbonElement k R v) : 𝟭 (BialgebraRep k A) ≅ 𝟭 (BialgebraRep k A) :=
  NatIso.ofComponents
    (fun X => BialgebraRep.isoMk
      (.ofLinearMap (X.ρ (Ring.inverse v)) (X.ρ v)
        (by
          rw [← Module.End.mul_eq_comp, ← map_mul, Ring.inverse_mul_cancel v hv.isUnit_ribbon,
            map_one]
          rfl)
        (by
          rw [← Module.End.mul_eq_comp, ← map_mul, Ring.mul_inverse_cancel v hv.isUnit_ribbon,
            map_one]
          rfl))
      (isRepHom_of_central X.ρ hv.inverse_central))
    fun f => BialgebraRep.Hom.ext (f.comm (Ring.inverse v)).symm

/-- The twist is one for the braiding of the R-matrix. -/
theorem isTwist_repTwist (hv : IsRibbonElement k R v) :
    letI := repBraided hv.toIsUniversalRMatrix
    TensorCat.IsTwist (repTwist hv) :=
  fun X Y => BialgebraRep.Hom.ext (hv.tensorRep_inverse X.ρ Y.ρ)

end StatementNotions.SmallHopf

end
