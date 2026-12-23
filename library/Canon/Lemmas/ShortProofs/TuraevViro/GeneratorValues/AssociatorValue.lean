/-
The values of two plane trees that differ by a slide of a branch.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorCross
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeValue

/-!
# The slide of a branch on the values of plane trees

The value of a word is natural in what follows it, so the values of the words of two trees that
differ by the slide of a branch only differ where the slide is: by the associator of the products
of the colours of the two branches.

## Main results

* `crossPair_naturality`: naturality of a pair in what follows.
* `value_slide`: the slide on values of branches.
* `TreeShape.value_spike_slide`: the slide in the word of a tree.
-/

universe v u t

open CategoryTheory MonoidalCategory Autonomous StringNet

namespace ShortProofs.TuraevViroExtended

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Morphisms on the legs after a pair pass through it. -/
theorem crossPair_naturality (b : Center C) {A A' : C} (e : A ⊗ A' ⟶ 𝟙_ C) {W W' : C}
    (h : W ⟶ W') :
    A ◁ b.1 ◁ A' ◁ h ≫ crossPair b e W' = crossPair b e W ≫ b.1 ◁ h := by
  dsimp only [crossPair]
  calc
    _ = 𝟙 _ ⊗≫ ((A ⊗ b.1) ◁ (A' ◁ h) ≫ (b.2.β A).inv ▷ (A' ⊗ W')) ⊗≫
          b.1 ◁ (e ▷ W') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (b.2.β A).inv ▷ (A' ⊗ W) ⊗≫ b.1 ◁ ((A ⊗ A') ◁ h ≫ e ▷ W') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- **The slide on values of branches.** The values `va`, `vr` of the two branches, with the
triangle merged along `L` inside and along `B` side by side, differ by the associator. -/
theorem value_slide (a r : Center C) {A A' B B' L L' Xa X W : C} (eA : A ⊗ A' ⟶ 𝟙_ C)
    (eB : B ⊗ B' ⟶ 𝟙_ C) (eL : L ⊗ L' ⟶ 𝟙_ C) (ψ : 𝟙_ C ⟶ B ⊗ (L' ⊗ A))
    (va : Xa ⟶ a.1 ⊗ (B' ⊗ X)) (vr : X ⟶ r.1 ⊗ (A' ⊗ W)) :
    (contractLeg eL (turnEquiv B (L' ⊗ A) ψ ≫ (α_ L' A B).hom) ▷ Xa ≫ (α_ A B Xa).hom) ≫
        A ◁ (B ◁ (va ≫ a.1 ◁ B' ◁ vr) ≫ crossPair a eB _ ≫ (α_ a.1 r.1 (A' ⊗ W)).inv) ≫
        crossPair (a ⊗ r) eA W ≫ (α_ a.1 r.1 W).hom =
      L ◁ (va ≫ a.1 ◁ (contractLeg (bentPairing eB) ψ ▷ X ≫ (α_ L' A X).hom)) ≫
        crossPair a eL (A ⊗ X) ≫ a.1 ◁ (A ◁ vr ≫ crossPair r eA W) := by
  have key := crossPair_nested_eq_adjacent a r eA eB eL _ _ (contractLeg_triangle eB eL ψ) W
  set φ := contractLeg eL (turnEquiv B (L' ⊗ A) ψ ≫ (α_ L' A B).hom)
  set θ := contractLeg (bentPairing eB) ψ
  let cp : A ⊗ ((a.1 ⊗ r.1) ⊗ (A' ⊗ W)) ⟶ a.1 ⊗ (r.1 ⊗ W) :=
    crossPair (a ⊗ r) eA W ≫ (α_ a.1 r.1 W).hom
  change _ ≫ _ ≫ _ ≫ cp = _ at key
  change (_ ≫ _) ≫ _ ≫ cp = _
  clear_value cp
  calc
    _ = 𝟙 _ ⊗≫ (φ ▷ Xa ≫ (A ⊗ B) ◁ (va ≫ a.1 ◁ B' ◁ vr)) ⊗≫
          A ◁ (crossPair a eB (r.1 ⊗ (A' ⊗ W)) ≫ (α_ a.1 r.1 (A' ⊗ W)).inv) ⊗≫ cp := by
      monoidal
    _ = L ◁ (va ≫ a.1 ◁ B' ◁ vr) ≫ (φ ▷ (a.1 ⊗ (B' ⊗ (r.1 ⊗ (A' ⊗ W)))) ≫ (α_ A B _).hom ≫
          A ◁ (crossPair a eB (r.1 ⊗ (A' ⊗ W)) ≫ (α_ a.1 r.1 (A' ⊗ W)).inv) ≫
          cp) := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ L ◁ va ⊗≫
          L ◁ a.1 ◁ ((B' ◁ vr ≫ θ ▷ (r.1 ⊗ (A' ⊗ W))) ≫ (α_ L' A _).hom) ⊗≫
          (crossPair a eL (A ⊗ (r.1 ⊗ (A' ⊗ W))) ≫ a.1 ◁ crossPair r eA W) := by
      rw [key]
      monoidal
    _ = 𝟙 _ ⊗≫ L ◁ va ⊗≫ L ◁ a.1 ◁ (θ ▷ X ≫ (α_ L' A X).hom) ⊗≫
          ((L ◁ a.1 ◁ L' ◁ (A ◁ vr) ≫ crossPair a eL (A ⊗ (r.1 ⊗ (A' ⊗ W)))) ≫
            a.1 ◁ crossPair r eA W) := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [crossPair_naturality]
      monoidal

/-- **The slide in the word of a tree.** The word after `L` has the branch `a`, one dart, and
further legs whose value is `vr`.  With the triangle merged along `L` the branches are nested,
with it merged along `Q` they are side by side, and the values differ by the associator of the
products of their colours. -/
theorem TreeShape.value_spike_slide {ι : Type t} (s : ι → ι) (z : ι → Center C) {B : ι → C}
    (v : ∀ i, B i ⟶ (z i).1) (e : ∀ i j, B i ⊗ B j ⟶ 𝟙_ C) (a : TreeShape) (n : ℕ) (i : ι)
    (r : Center C) {P P' Q L L' W : C} (eP : P ⊗ P' ⟶ 𝟙_ C)
    (eQ : Q ⊗ B (a.last s i) ⟶ 𝟙_ C) (eL : L ⊗ L' ⟶ 𝟙_ C) (ψ : 𝟙_ C ⟶ Q ⊗ (L' ⊗ P))
    (vr : listObj B (List.iterate s (s (a.last s i)) n) ⟶ r.1 ⊗ (P' ⊗ W)) :
    (contractLeg eL (turnEquiv Q (L' ⊗ P) ψ ≫ (α_ L' P Q).hom) ▷ _ ≫ (α_ P Q _).hom) ≫
        P ◁ (Q ◁ a.value s z v e (n + 1) i (B (a.last s i) ◁ vr) ≫
            crossPair (a.block s z i) eQ _ ≫ (α_ (a.block s z i).1 r.1 (P' ⊗ W)).inv) ≫
        crossPair (a.block s z i ⊗ r) eP W ≫ (α_ (a.block s z i).1 r.1 W).hom =
      L ◁ a.value s z v e (n + 1) i
          (contractLeg (bentPairing eQ) ψ ▷ listObj B (List.iterate s (s (a.last s i)) n) ≫
            (α_ L' P _).hom ≫ L' ◁ (P ◁ vr ≫ crossPair r eP W)) ≫
        crossPair (a.block s z i) eL _ := by
  have h : ∀ {G : C} (f : listObj B (List.iterate s (a.last s i) (n + 1)) ⟶ G),
      a.value s z v e (n + 1) i f = a.value s z v e (n + 1) i (𝟙 _) ≫ (a.block s z i).1 ◁ f := by
    intro G f
    rw [← value_comp_rest, Category.id_comp]
  rw [h, h (B (a.last s i) ◁ vr)]
  refine (value_slide (a.block s z i) r eP eQ eL ψ (a.value s z v e (n + 1) i (𝟙 _)) vr).trans ?_
  have key : ∀ (b : Center C) {X Y T U V Z : C} (p : X ⟶ L ⊗ (b.1 ⊗ T)) (f : T ⟶ U)
      (g : U ⟶ L' ⊗ Y) (h₁ : Y ⟶ V) (h₂ : V ⟶ Z),
      p ≫ L ◁ b.1 ◁ f ≫ L ◁ b.1 ◁ g ≫ crossPair b eL Y ≫ b.1 ◁ h₁ ≫ b.1 ◁ h₂ =
        p ≫ L ◁ b.1 ◁ (f ≫ g ≫ L' ◁ h₁ ≫ L' ◁ h₂) ≫ crossPair b eL Z := by
    intro b X Y T U V Z p f g h₁ h₂
    have e := crossPair_naturality b eL (h₁ ≫ h₂)
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at e ⊢
    rw [e]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  exact key (a.block s z i) (L ◁ a.value s z v e (n + 1) i (𝟙 _)) _ _ (P ◁ vr) (crossPair r eP W)

end ShortProofs.TuraevViroExtended
