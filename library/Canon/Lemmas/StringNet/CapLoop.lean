import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.StringNet.EdgeAddErase
import Canon.Lemmas.StringNet.Project
import Canon.Lemmas.TensorCat.RibbonOfSpherical

/-!
# A cap followed by the contraction of its strand

When an edge is added across a face of a cell decomposition and erased again, the new strand
of the dual graph turns back into the legs from which it was cut: the vertex made by a cap
(`StringNet.capVertex`) is contracted with the morphism that joins the legs to the new strand
(`StringNet.capMap`). This file shows that the sum of the resulting endomorphisms of the legs
over the colours of the strand, weighted by the dimensions, is the identity: the completeness
relation of a pivotal fusion category.

## Main definitions and results

* `StringNet.capLoop`: the endomorphism of the legs made by a strand of a given colour.
* `StringNet.sum_scalarDim_smul_capLoop`: the weighted sum over the simple objects is the
  identity.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous Function TensorCat TensorNetwork StateSum

section CapLoop

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]

/-- The endomorphism of the legs `W` of a vertex made by a strand of colour `x` that leaves the
legs and turns back into them: the sum, over the chosen pair of dual families of morphisms
between `capSource b W` and `x`, of the morphism from the legs to the strand followed by the
mate of the cap under the pairing of the strand. -/
noncomputable def capLoop (b : Bool) (W x : C) : W ⟶ W :=
  ∑ α : Fin (Module.finrank k (capSource b W ⟶ x)),
    capMap b (traceBasis k (capSource b W) x α) (traceDualBasis k (capSource b W) x α) ≫
      contractLeg (signedPairing b x)
        (capVertex b (traceBasis k (capSource b W) x α) (traceDualBasis k (capSource b W) x α))

/-- **Completeness for a strand that turns back.** The sum over the classes of simple objects
`i` of the endomorphisms of the legs `W` made by a strand of colour `i` that leaves the legs
and turns back into them, weighted by the dimensions of the simple objects, is the identity. -/
theorem sum_scalarDim_smul_capLoop [Fintype (SimpleClass C)] (b : Bool) (W : C) :
    ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out • capLoop k b W i.out = 𝟙 W := by
  cases b
  · have key := sum_scalarDim_smul_sum_comp k ‹IsFusion k C› W
      (fun a => traceDualBasis k W a.out) (fun a => traceBasis k W a.out)
      (fun a => isDualPair_tracePairing_symm k (isDualPair_traceBasis k W a.out))
    refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_) key
    exact Finset.sum_congr rfl fun α _ => capMap_comp_contractLeg_capVertex_false _ _
  · have key := sum_scalarDim_smul_sum_comp k ‹IsFusion k C› (Wᘁ : C)
      (fun a => traceDualBasis k (Wᘁ : C) a.out) (fun a => traceBasis k (Wᘁ : C) a.out)
      (fun a => isDualPair_tracePairing_symm k (isDualPair_traceBasis k (Wᘁ : C) a.out))
    have h1 : ∀ i : SimpleClass C, capLoop k true W i.out =
        (PivotalCategoryB.pivotalIso W).hom ≫
          (∑ α, traceBasis k (Wᘁ : C) i.out α ≫ traceDualBasis k (Wᘁ : C) i.out α)ᘁ ≫
          (PivotalCategoryB.pivotalIso W).inv := by
      intro i
      rw [rightAdjointMate_sum, Preadditive.sum_comp, Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun α _ => capMap_comp_contractLeg_capVertex_true _ _
    calc ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out • capLoop k true W i.out
        = (PivotalCategoryB.pivotalIso W).hom ≫
            (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out •
              ∑ α, traceBasis k (Wᘁ : C) i.out α ≫ traceDualBasis k (Wᘁ : C) i.out α)ᘁ ≫
            (PivotalCategoryB.pivotalIso W).inv := by
          rw [rightAdjointMate_sum, Preadditive.sum_comp, Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [h1 i, rightAdjointMate_smul, Linear.smul_comp, Linear.comp_smul]
      _ = 𝟙 W := by
          rw [key, rightAdjointMate_id, Category.id_comp, Iso.hom_inv_id]

/-- Completeness for a strand that turns back, for legs given with equalities to one
object: the weighted sum of the endomorphisms, transported along the equalities, is the
identity. -/
theorem sum_scalarDim_smul_eqToHom_comp_capLoop [Fintype (SimpleClass C)] (b : Bool) {W : C}
    (Wx : SimpleClass C → C) (hW : ∀ i, W = Wx i) :
    ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out •
        (eqToHom (hW i) ≫ capLoop k b (Wx i) i.out ≫ eqToHom (hW i).symm) = 𝟙 W := by
  obtain rfl : Wx = fun _ => W := funext fun i => (hW i).symm
  simpa using sum_scalarDim_smul_capLoop k b W

end CapLoop

end StringNet
