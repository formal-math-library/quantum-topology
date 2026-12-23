import Canon.Other.Proofs.HigherCategory.BraidedMorita.Fusion
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Transfer
import Canon.Other.Proofs.Lemmas.Category.Rigidity.MopExactPairing
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CentralAlgebraOpposite

/-!
# Opposites of multifusion central algebras

Reversing the tensor product keeps a tensor category multifusion, so both opposites of a
multifusion central algebra are multifusion.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite

namespace Canon

universe w v u

attribute [local instance] monoidalOppositePreadditive monoidalOppositeLinear
  monoidalOppositeMonoidalPreadditive monoidalOppositeMonoidalLinear

variable {k : Type w} [Field k]

/-- The multiplication opposite of a cocomplete multifusion category is one. -/
theorem TensorCat.isIndMultifusionCategory_mop (C : TensorCat.{w, v, u} k)
    (h : IsAbelianCategory C.carrier)
    (hC : letI := h.abelian; IsIndMultifusionCategory k C.carrier) :
    ∃ h' : IsAbelianCategory C.mop.carrier,
      letI := h'.abelian
      IsIndMultifusionCategory k C.mop.carrier := by
  let _ := h.abelian
  have := hC.toIsIndFiniteSemisimple
  let e : C.carrier ≌ C.carrierᴹᵒᵖ := mopEquiv C.carrier
  have : e.functor.Additive := ⟨rfl⟩
  have : e.functor.Linear k := { map_smul := fun _ _ ↦ rfl }
  have h' : IsAbelianCategory C.carrierᴹᵒᵖ := .of_equivalence e
  refine ⟨h', ?_⟩
  let _ := h'.abelian
  change IsIndMultifusionCategory k C.carrierᴹᵒᵖ
  have hss : IsIndFiniteSemisimple k C.carrierᴹᵒᵖ := .of_equivalence e
  refine { hss with
    preservesColimits_tensorLeft := C.mop.preservesColimits_tensorLeft
    preservesColimits_tensorRight := C.mop.preservesColimits_tensorRight
    hasDuals_of_compact := fun (X : C.carrierᴹᵒᵖ) hX ↦ ?_ }
  have : Fact (Cardinal.aleph0.{v}).IsRegular := Cardinal.fact_isRegular_aleph0
  have := hX
  have : IsFinitelyPresentable.{v} X.unmop :=
    isCardinalPresentable_of_equivalence X Cardinal.aleph0.{v} e.symm
  obtain ⟨⟨l⟩, ⟨r⟩⟩ := hC.hasDuals_of_compact X.unmop this
  exact ⟨⟨{ leftDual := MonoidalOpposite.mop (HasRightDual.rightDual X.unmop)
            exact := mopExactPairing X.unmop (HasRightDual.rightDual X.unmop) }⟩,
    ⟨{ rightDual := MonoidalOpposite.mop (HasLeftDual.leftDual X.unmop)
       exact := mopExactPairing (HasLeftDual.leftDual X.unmop) X.unmop }⟩⟩

variable {A B : BraidedTensorCat.{w, v, u} k} {C : CentralAlgebra A B}

/-- The opposite of a multifusion central algebra is multifusion. -/
theorem CentralAlgebra.IsMultifusion.mop (hC : C.IsMultifusion) : C.mop.IsMultifusion :=
  C.toTensorCat.isIndMultifusionCategory_mop hC.1 hC.2

/-- The other opposite of a multifusion central algebra is multifusion. -/
theorem CentralAlgebra.IsMultifusion.mopInv (hC : C.IsMultifusion) : C.mopInv.IsMultifusion :=
  C.toTensorCat.isIndMultifusionCategory_mop hC.1 hC.2

end Canon
