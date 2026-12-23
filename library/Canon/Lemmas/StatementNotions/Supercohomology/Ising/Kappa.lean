import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Conjugation
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.ObjectWords
import Canon.Lemmas.StatementNotions.Supercohomology.Ising.Central

/-!
# The sign `-1` among charged words

In the linear Gray category of charged words the sign `-1` is an endomorphism `κ` of every object.
It squares to the unit, it commutes strictly with all morphisms, and super vector spaces pass it by
the parity.

## Main definitions and results

* `StatementNotions.kappa`: the endomorphism.
* `StatementNotions.conjugates_kappa`: it commutes with all morphisms.
* `StatementNotions.half_kappa`: the half-braidings past it.
-/

open CategoryTheory MonoidalCategory DouglasReutter HigherFusion TensorCat FurtherProofs
open EmergentFermions StepDelooping MultifusionClassification

namespace StatementNotions

variable {k : Type} [Field k] {C : Type} [Category.{0} C] [MonoidalCategory C]
  [RightRigidCategory C] [BraidedCategory C] [Preadditive C] [Linear k C] [IsFusion k C]
  (j : (SuperVec k).1 ⥤ SignedWord C) [j.Braided] [j.Additive] [j.Linear k] {ι : Type}

/-- The sign `-1` as an endomorphism. -/
noncomputable def kappa (i : ι) : (chargeCat j ι).toGrayCat.hom i i :=
  (⟨Multiplicative.ofAdd 1⟩ : StepDelooping (chargeSteps j))

theorem kappa_tensor_kappa (i : ι) :
    (chargeCat j ι).toGrayCat.tensor (kappa j i) (kappa j i) = (chargeCat j ι).toGrayCat.unit i :=
  StepDelooping.ext (sign_mul_self _)

theorem conjugates_kappa :
    GrayCategories.Conjugates (chargeCat j ι).toGrayCat (kappa j) (𝟙 _) := by
  intro i l x y f g α
  have h {x y x' y' : StepDelooping (chargeSteps j)} {f g : x ⟶ y} {f' g' : x' ⟶ y'} (η : f ⟶ g)
      (η' : f' ⟶ g') (hx : x = x') (hy : y = y') (hf : word f = word f') (hg : word g = word g')
      (h : HEq (show word f ⟶ word g from η) (show word f' ⟶ word g' from η')) :
      GrayCategories.cell η = GrayCategories.cell η' := by
    subst hx hy
    obtain rfl : f = f' := Hom.ext hf
    obtain rfl : g = g' := Hom.ext hg
    obtain rfl := eq_of_heq h
    rfl
  exact h _ _ (ext (mul_comm _ _)) (ext (mul_comm _ _)) rfl rfl HEq.rfl

theorem half_kappa (e : (SuperVec k).1) (i : ι) :
    RelativeProduct.half (chargeCat j ι) e (kappa j i) =
      RelativeProduct.actMap (chargeCat j ι) (kappa j i) ((parity k).natIso.hom.app e) := by
  have h {x y : StepDelooping (chargeSteps j)} {f g f' g' : x ⟶ y} {η : f ⟶ g} {η' : f' ⟶ g'}
      {V W : SignedWord C} {φ : V ⟶ W} (h : Reads η φ) (h' : Reads η' φ) :
      Cells.cell η = Cells.cell η' := by
    obtain rfl : f = f' := Hom.ext (h.left.trans h'.left.symm)
    obtain rfl : g = g' := Hom.ext (h.right.trans h'.right.symm)
    rw [h.eq h']
  have h₁ := reads_chargeBraiding j e (kappa j i)
  have h₂ := reads_actRight (kappa j i)
    (((chargeCat j ι).central.fn i).map ((parity k).natIso.hom.app e))
  have h₃ : signHom k (kappa j i).elt e = (parity k).natIso.hom.app e := signHom_neg k e
  exact h (h₃ ▸ h₁) h₂

end StatementNotions
