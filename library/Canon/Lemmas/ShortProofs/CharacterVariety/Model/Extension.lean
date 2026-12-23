/-
Adjoining a loop to operators on natural families.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.Slots

/-!
# Adjoining a loop

A loop family in an algebra `B` is a family of matrices with entries in `B`, one on every object,
that is natural, is `1` on the unit object and has the fusion `R X_(V ⊗ W) = X_V R X_W`.  On the
natural families with values in `B` a new loop family acts by `z ↦ R z_(U ⊗ W)`, and an old one by
moving past the slot of the family with a crossing.

## Main definitions and results

* `ShortProofs.CharacterVariety.Model.IsLoopFamily`, `Exchange`: the laws.
* `ShortProofs.CharacterVariety.Model.newLoop`, `oldLoop`: the operators.
* `natural_newLoop`, `natural_oldLoop`: both are natural.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization

universe u

noncomputable section

namespace ShortProofs.CharacterVariety.Model

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  {B : Type*} [Ring B] [Algebra k B]

/-- The matrix of a family on a product, on the product of the spaces. -/
abbrev tensorValue (X : ∀ V : FreeLusztigRep G k q, Module.End k V.obj.V ⊗[k] B)
    (V W : FreeLusztigRep G k q) : Module.End k (V.obj.V ⊗[k] W.obj.V) ⊗[k] B :=
  X (V ⊗ W)

/-- **The laws of the matrices of a loop.** -/
structure IsLoopFamily (R : RFamily G k q)
    (X : ∀ V : FreeLusztigRep G k q, Module.End k V.obj.V ⊗[k] B) : Prop where
  natural : ∀ {V W : FreeLusztigRep G k q} (f : V ⟶ W), EndIntertwines f.hom.1 (X V) (X W)
  unit : X (𝟙_ _) = 1
  fusion : ∀ V W, Slot.sc B (R V W).1 * tensorValue X V W =
    leftFactor W.obj.V (X V) * Slot.sc B (R V W).1 * rightFactor V.obj.V (X W)

/-- **The exchange** of an earlier loop `L` and a later loop `M`, with the crossing `b`. -/
def Exchange (R : RFamily G k q) (b : Bool)
    (L M : ∀ V : FreeLusztigRep G k q, Module.End k V.obj.V ⊗[k] B) : Prop :=
  ∀ V W, leftFactor W.obj.V (M V) * Slot.sc B (R V W).1 * rightFactor V.obj.V (L W) =
    Slot.sc B (R V W).1 * rightFactor V.obj.V (L W) * Slot.sc B (crossing R b V W)⁻¹.1 *
      leftFactor W.obj.V (M V) * Slot.sc B (R V W).1

variable {R : RFamily G k q} (hR : IsRMatrixFamily R)

/-- The value of a natural family on a product. -/
abbrev productValue (z : NaturalFamily G k q B) (V W : FreeLusztigRep G k q) :
    Module.End k (V.obj.V ⊗[k] W.obj.V) ⊗[k] B :=
  familyValue (V ⊗ W) z

theorem intertwines_productValue {U U' W W' : FreeLusztigRep G k q} (f : U ⟶ U') (g : W ⟶ W')
    (z : NaturalFamily G k q B) :
    EndIntertwines (TensorProduct.map f.hom.1 g.hom.1) (productValue z U W)
      (productValue z U' W') :=
  intertwines_familyValue (f ⊗ₘ g) z

include hR

/-- The values of the new loop. -/
def newPrescription (W : FreeLusztigRep G k q) : Prescription W B where
  val U := LinearMap.mulLeft k (Slot.sc B (R U W).1) ∘ₗ
    (familyValue (U ⊗ W) : NaturalFamily G k q B →ₗ[k] Module.End k (U.obj.V ⊗[k] W.obj.V) ⊗[k] B)
  intertwines _ _ f z :=
    (intertwines_sc (hR.natural f (𝟙 W))).mul (intertwines_productValue f (𝟙 W) z)

/-- **The new loop.** -/
def newLoop (W : FreeLusztigRep G k q) :
    Module.End k W.obj.V ⊗[k] FamilyOperators G k q B :=
  solveOp hR (newPrescription hR W)

theorem bracket_newLoop (U W : FreeLusztigRep G k q) (z : NaturalFamily G k q B) :
    bracket (slotLeft U W) (scOp (R U W).1 * rightFactor U.obj.V (newLoop hR W)) z =
      Slot.sc B (R U W).1 * productValue z U W :=
  bracket_solveOp hR U (newPrescription hR W) z

/-- The values of an old loop. -/
def oldPrescription (b : Bool) (L : ∀ V : FreeLusztigRep G k q, Module.End k V.obj.V ⊗[k] B)
    (W : FreeLusztigRep G k q) : Prescription W B where
  val U := LinearMap.mulRight k (Slot.sc B (R U W).1) ∘ₗ
    LinearMap.mulLeft k
      (Slot.sc B (R U W).1 * rightFactor U.obj.V (L W) * Slot.sc B (crossing R b U W)⁻¹.1) ∘ₗ
    (leftFactor W.obj.V).toLinearMap ∘ₗ familyValue U
  intertwines _ _ f z :=
    ((((intertwines_sc (hR.natural f (𝟙 W))).mul
      (intertwines_rightFactor W.obj.V f.hom.1 (L W))).mul
      (intertwines_sc ((hR.isRMatrixFamily_crossing b).natural_inv f (𝟙 W)))).mul
      ((intertwines_familyValue f z).leftFactor W.obj.V)).mul
      (intertwines_sc (hR.natural f (𝟙 W)))

/-- **An old loop.** -/
def oldLoop (b : Bool) (L : ∀ V : FreeLusztigRep G k q, Module.End k V.obj.V ⊗[k] B)
    (W : FreeLusztigRep G k q) : Module.End k W.obj.V ⊗[k] FamilyOperators G k q B :=
  solveOp hR (oldPrescription hR b L W)

theorem bracket_oldLoop (b : Bool) (L : ∀ V : FreeLusztigRep G k q, Module.End k V.obj.V ⊗[k] B)
    (U W : FreeLusztigRep G k q) (z : NaturalFamily G k q B) :
    bracket (slotLeft U W) (scOp (R U W).1 * rightFactor U.obj.V (oldLoop hR b L W)) z =
      Slot.sc B (R U W).1 * rightFactor U.obj.V (L W) * Slot.sc B (crossing R b U W)⁻¹.1 *
        leftFactor W.obj.V (familyValue U z) * Slot.sc B (R U W).1 :=
  bracket_solveOp hR U (oldPrescription hR b L W) z

/-- The new loop is natural. -/
theorem natural_newLoop {W W' : FreeLusztigRep G k q} (f : W ⟶ W') :
    EndIntertwines f.hom.1 (newLoop (B := B) hR W) (newLoop hR W') :=
  intertwines_of_bracket hR f fun U z => by
    rw [bracket_newLoop, bracket_newLoop]
    exact (intertwines_sc (hR.natural (𝟙 U) f)).mul (intertwines_productValue (𝟙 U) f z)

/-- An old loop is natural. -/
theorem natural_oldLoop (b : Bool) {L : ∀ V : FreeLusztigRep G k q, Module.End k V.obj.V ⊗[k] B}
    (hL : ∀ {V W : FreeLusztigRep G k q} (f : V ⟶ W), EndIntertwines f.hom.1 (L V) (L W))
    {W W' : FreeLusztigRep G k q} (f : W ⟶ W') :
    EndIntertwines f.hom.1 (oldLoop hR b L W) (oldLoop hR b L W') :=
  intertwines_of_bracket hR f fun U z => by
    rw [bracket_oldLoop, bracket_oldLoop]
    refine (((((intertwines_sc (hR.natural (𝟙 U) f)).mul ?_).mul
      (intertwines_sc ((hR.isRMatrixFamily_crossing b).natural_inv (𝟙 U) f))).mul ?_).mul
      (intertwines_sc (hR.natural (𝟙 U) f)))
    · exact intertwines_rightFactor_map U.obj.V (hL f)
    · exact intertwines_leftFactor_lTensor f.hom.1 _

end ShortProofs.CharacterVariety.Model

end
