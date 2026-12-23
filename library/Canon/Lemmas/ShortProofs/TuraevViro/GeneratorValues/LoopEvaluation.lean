/-
The evaluation of a plane tree on vertices with loops around its spikes.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Braid
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeWord

/-!
# A loop evaluated along a spike

A leg of the Drinfeld centre inside the loop of an edge, carried back across by the inverse
half-braiding and with the loop paired, is the leg times the trace of the colour of the edge.
So the evaluation of a plane tree of a vertex of the centre with loops around the spikes is that
vertex, times the traces.

## Main results

* `loopLeg_comp_crossPair`: the loop along a spike.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat StringNet

namespace ShortProofs.TuraevViroExtended

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]

/-- **A loop along a spike**: the leg inside the loop, carried back across and with the loop
paired, is the morphism of the centre on the leg times the closed strand. -/
theorem loopLeg_comp_crossPair {z b : Center C} (f : z ⟶ b) {A : C} (R : z.1 ⟶ A)
    (v : A ⟶ b.1) (hv : R ≫ v = f.f) (K : C) (e : K ⊗ (Kᘁ : C) ⟶ 𝟙_ C) (c : k)
    (he : η_ K (Kᘁ : C) ≫ e = c • 𝟙 (𝟙_ C)) (W : C) :
    loopLeg z R K ▷ W ≫ (α_ K (A ⊗ (Kᘁ : C)) W).hom ≫
        K ◁ ((α_ A (Kᘁ : C) W).hom ≫ v ▷ ((Kᘁ : C) ⊗ W)) ≫ crossPair b e W =
      c • f.f ▷ W := by
  calc
    _ = 𝟙 _ ⊗≫ z.1 ◁ η_ K (Kᘁ : C) ▷ W ⊗≫
          (((z.2.β K).hom ≫ K ◁ (R ≫ v)) ≫ (b.2.β K).inv) ▷ ((Kᘁ : C) ⊗ W) ⊗≫
          b.1 ◁ e ▷ W ⊗≫ 𝟙 _ := by
      dsimp only [loopLeg, crossPair]
      monoidal
    _ = 𝟙 _ ⊗≫ z.1 ◁ η_ K (Kᘁ : C) ▷ W ⊗≫
          ((f.f ▷ (K ⊗ (Kᘁ : C))) ≫ b.1 ◁ e) ▷ W ⊗≫ 𝟙 _ := by
      rw [hv, ← f.comm K, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      monoidal
    _ = 𝟙 _ ⊗≫ z.1 ◁ (η_ K (Kᘁ : C) ≫ e) ▷ W ⊗≫ f.f ▷ W ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [he]
      simp [monoidalComp, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight]

end ShortProofs.TuraevViroExtended
