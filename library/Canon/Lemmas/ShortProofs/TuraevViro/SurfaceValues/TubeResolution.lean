/-
The sum over the colours of the new edge of the loops around the tube.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeBraiding

/-!
# The loops around the tube, summed over the colours of the new edge

The loops threaded through the word of the tube, with the morphisms of a dual pair on the new
edge, weighted by the dimensions and summed over the colours of the new edge, are the vertex of
the tube of the two discs with the loops around them.

## Main results

* `sum_scalarDim_smul_mergedClose`: the sum over the colours of the new edge.
-/

universe w v u

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet TensorCat TensorNetwork StateSum

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]

/-- The loops threaded through the word of the tube, as a linear map of its vertex. -/
def mergedCloseLinear {P Q S P₂ A A' B B' K K' J J' : C} [ExactPairing Q P] [ExactPairing S P₂]
    (cl₁ : 𝟙_ C ⟶ P ⊗ Q) (tA : P ⊗ A ⟶ A' ⊗ P) (tB : P₂ ⊗ B ⟶ B' ⊗ P₂)
    (θ : (P ⊗ K) ⊗ S ⟶ J) (θ' : (P₂ ⊗ K') ⊗ Q ⟶ J') :
    (𝟙_ C ⟶ A ⊗ (K ⊗ (B ⊗ K'))) →ₗ[k] (𝟙_ C ⟶ A' ⊗ (J ⊗ (B' ⊗ J'))) where
  toFun := mergedClose cl₁ tA tB θ θ'
  map_add' F G := by simp [mergedClose, close]
  map_smul' r F := by simp [mergedClose, close]

variable [IsAlgClosed k] [IsSpherical C]

/-- **The loops around the tube, summed over the colours of the new edge.** -/
theorem sum_scalarDim_smul_mergedClose (hC : IsFusion k C) [Fintype (SimpleClass C)] (a b j : C)
    (z : Center C) {A A' B B' : C} (tA : (aᘁ : C) ⊗ A ⟶ A' ⊗ (aᘁ : C))
    (tB : (bᘁ : C) ⊗ B ⟶ B' ⊗ (bᘁ : C)) {ι : SimpleClass C → Type*} [∀ κ, Fintype (ι κ)]
    (θ : ∀ κ, ι κ → (((aᘁ : C) ⊗ κ.out) ⊗ b ⟶ j))
    (γ : ∀ κ, ι κ → (j ⟶ ((aᘁ : C) ⊗ κ.out) ⊗ b))
    (h : ∀ κ, IsDualPair (tracePairing (scalarTraceForm k) (((aᘁ : C) ⊗ κ.out) ⊗ b) j)
      (θ κ) (γ κ)) (R : z.1 ⟶ A) (v : 𝟙_ C ⟶ z.1 ⊗ B) :
    ∑ κ : SimpleClass C, PivotalCategoryB.scalarDim k κ.out • ∑ t,
        mergedClose (pivotalCoevaluation a) tA tB (θ κ t)
          (negConv b κ.out a ≫ ((γ κ t)ᘁ : ((((aᘁ : C) ⊗ κ.out) ⊗ b)ᘁ : C) ⟶ (jᘁ : C)))
          (circleVertex z R v κ.out) =
      circleVertex z (crossClose (z.2.β (aᘁ : C)).hom (pivotalCoevaluation a) (ε_ a (aᘁ : C)) tA R)
        (close (pivotalCoevaluation b) (ε_ b (bᘁ : C)) ((ρ_ (bᘁ : C)).inv ≫ (bᘁ : C) ◁ v ≫
          (α_ (bᘁ : C) z.1 B).inv ≫ (z.2.β (bᘁ : C)).inv ▷ B ≫ (α_ z.1 (bᘁ : C) B).hom ≫
          z.1 ◁ tB ≫ (α_ z.1 B' (bᘁ : C)).inv)) j := by
  dsimp only [circleVertex]
  rw [← mergedClose_crossCup_nestCup (pivotalCoevaluation a) (pivotalCoevaluation b) tA tB
    (z.2.β a).inv (z.2.β j).inv (z.2.β (bᘁ : C)).inv (z.2.β (aᘁ : C)).hom
    (cup_comp_inv_halfBraiding z.2 (pivotalCoevaluation a)) R (η_ j (jᘁ : C)) v,
    ← sum_scalarDim_smul_coevaluation_comp_bendVertex k hC a b j θ γ h, crossCup_sum_cup,
    ← show mergedCloseLinear k _ tA tB _ _ _ = mergedClose _ _ _ _ _ _ from rfl, map_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [crossCup_smul_cup, map_smul, crossCup_sum_cup, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
  rw [tubeCrossing_halfBraiding]
  exact mergedClose_crossCup _ tA tB (θ κ t) _ _ _
    (by rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, ← HalfBraiding.naturality]) R _ v

end ShortProofs.TuraevViroExtended
