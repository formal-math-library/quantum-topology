/-
A strand threaded through the word of a plane tree crosses the value of the word.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeWord
import Canon.Lemmas.StringNet.ContractDress
import Canon.Lemmas.StringNet.ThreadAppend
import Canon.Lemmas.DrinfeldCenter.Dual
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Strands carried through the word of a plane tree

A strand threaded through the dressed legs of a branch leaves it as the same strand carried
across the value of the branch by the inverse half-braiding.  At the two darts of an edge the
loop around the far end closes to its dimension and the loop around the near end straightens.

## Main definitions

* `crossThen`: a morphism on the legs after a block, with the strand carried across the block.

## Main results

* `threadStep_leaf`, `threadStep_spike`: one leaf and one edge of the tree.
-/

universe w v u

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The inverse half-braiding is natural. -/
@[reassoc]
theorem whiskerRight_halfBraiding_inv (b : Center C) {U W : C} (f : U ⟶ W) :
    f ▷ b.1 ≫ (b.2.β W).inv = (b.2.β U).inv ≫ b.1 ◁ f := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, b.2.naturality]

/-- The inverse half-braiding at a tensor product. -/
theorem halfBraiding_tensor_inv' (b : Center C) (U W : C) :
    (b.2.β (U ⊗ W)).inv = (α_ U W b.1).hom ≫ U ◁ (b.2.β W).inv ≫ (α_ U b.1 W).inv ≫
      (b.2.β U).inv ▷ W ≫ (α_ b.1 U W).hom := by
  apply Iso.inv_ext
  rw [b.2.monoidal]
  simp

/-- A morphism `c` on the legs after the block `b`, with the strand carried across the block by
the inverse half-braiding. -/
def crossThen (b : Center C) {P G G' R : C} (c : P ⊗ G ⟶ G' ⊗ R) :
    P ⊗ (b.1 ⊗ G) ⟶ (b.1 ⊗ G') ⊗ R :=
  (α_ P b.1 G).inv ≫ (b.2.β P).inv ▷ G ≫ (α_ b.1 P G).hom ≫ b.1 ◁ c ≫ (α_ b.1 G' R).inv

/-- A morphism of the strand passes through a block. -/
theorem whiskerRight_crossThen (b : Center C) {P P' G G' R : C} (φ : P ⟶ P')
    (c : P' ⊗ G ⟶ G' ⊗ R) :
    φ ▷ (b.1 ⊗ G) ≫ crossThen b c = crossThen b (φ ▷ G ≫ c) := by
  dsimp only [crossThen]
  calc _ = 𝟙 _ ⊗≫ (φ ▷ b.1 ≫ (b.2.β P').inv) ▷ G ⊗≫ b.1 ◁ c ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
        rw [whiskerRight_halfBraiding_inv]
        monoidal

/-- A strand carried across a product of two blocks is carried across one after the other. -/
theorem crossThen_tensor (b b' : Center C) {P G G' R : C} (c : P ⊗ G ⟶ G' ⊗ R) :
    P ◁ (α_ b.1 b'.1 G).inv ≫ crossThen (b ⊗ b') c =
      crossThen b (crossThen b' c) ≫ (α_ b.1 b'.1 G').inv ▷ R := by
  have h : ((b ⊗ b').2.β P).inv = (α_ P b.1 b'.1).inv ≫ (b.2.β P).inv ▷ b'.1 ≫
      (α_ b.1 P b'.1).hom ≫ b.1 ◁ (b'.2.β P).inv ≫ (α_ b.1 b'.1 P).inv := by
    apply Iso.inv_ext
    simp [Center.tensor_β]
  have e₁ : (b ⊗ b').1 = b.1 ⊗ b'.1 := rfl
  dsimp only [crossThen, Center.tensor_fst] at *
  rw [h]
  monoidal

/-- A strand carried across the empty block. -/
theorem crossThen_unit {P G G' R : C} (c : P ⊗ G ⟶ G' ⊗ R) :
    P ◁ (λ_ G).inv ≫ crossThen (𝟙_ (Center C)) c = c ≫ (λ_ G').inv ▷ R := by
  have h : ((𝟙_ (Center C)).2.β P).inv = (ρ_ P).hom ≫ (λ_ P).inv := rfl
  dsimp only [crossThen, Center.tensorUnit_fst] at *
  rw [h]
  monoidal

/-- A morphism into a product of blocks, followed by the strand carried across it. -/
theorem whiskerLeft_crossThen_tensor (b b' : Center C) {X P G G' R : C}
    (f : X ⟶ b.1 ⊗ (b'.1 ⊗ G)) (c : P ⊗ G ⟶ G' ⊗ R) :
    P ◁ (f ≫ (α_ b.1 b'.1 G).inv) ≫ crossThen (b ⊗ b') c =
      P ◁ f ≫ crossThen b (crossThen b' c) ≫ (α_ b.1 b'.1 G').inv ▷ R :=
  (congrArg (· ≫ crossThen (b ⊗ b') c) (MonoidalCategory.whiskerLeft_comp _ _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg (P ◁ f ≫ ·) (crossThen_tensor b b' c)))

/-- A morphism into the empty block, followed by the strand carried across it. -/
theorem whiskerLeft_crossThen_unit {X P G G' R : C} (f : X ⟶ G) (c : P ⊗ G ⟶ G' ⊗ R) :
    P ◁ (f ≫ (λ_ G).inv) ≫ crossThen (𝟙_ (Center C)) c = P ◁ f ≫ c ≫ (λ_ G').inv ▷ R :=
  (congrArg (· ≫ crossThen (𝟙_ (Center C)) c) (MonoidalCategory.whiskerLeft_comp _ _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg (P ◁ f ≫ ·) (crossThen_unit c)))

/-- **A leaf.** If the vertex `v'` of a leaf lets the strand through as its crossing of the
vertex `v`, a step of threading at the leaf carries the strand across the colour of the leaf. -/
theorem threadStep_leaf (z : Center C) {P A S P' W W' P'' G G' R : C} (κ : 𝟙_ C ⟶ S ⊗ P')
    (v : A ⟶ z.1) (v' : (P ⊗ A) ⊗ S ⟶ z.1) (φ : P ⟶ P')
    (hv : (P ⊗ A) ◁ κ ≫ (α_ (P ⊗ A) S P').inv ≫ v' ▷ P' =
      (ρ_ (P ⊗ A)).hom ≫ P ◁ v ≫ (z.2.β P).inv ≫ z.1 ◁ φ)
    (t : P' ⊗ W ⟶ W' ⊗ P'') (g : W ⟶ G) (g' : W' ⟶ G') (h : P'' ⟶ R)
    (c : P' ⊗ G ⟶ G' ⊗ R) (ht : t ≫ (g' ⊗ₘ h) = P' ◁ g ≫ c) :
    threadStep (P := P) (A := A) κ t ≫ ((v' ⊗ₘ g') ⊗ₘ h) =
      P ◁ (v ⊗ₘ g) ≫ crossThen z (φ ▷ G ≫ c) := by
  have e : ((v' ⊗ₘ g') ⊗ₘ h) =
      (α_ ((P ⊗ A) ⊗ S) W' P'').hom ≫ ((P ⊗ A) ⊗ S) ◁ (g' ⊗ₘ h) ≫ v' ▷ (G' ⊗ R) ≫
        (α_ z.1 G' R).inv := by
    rw [tensorHom_def' v' g']
    simp only [tensorHom_def', MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
    monoidal
  calc _ = 𝟙 _ ⊗≫ (P ⊗ A) ◁ κ ▷ W ⊗≫
          (((P ⊗ A) ⊗ S) ◁ (t ≫ (g' ⊗ₘ h)) ≫ v' ▷ (G' ⊗ R)) ⊗≫ 𝟙 _ := by
        rw [e]
        dsimp only [threadStep, insertCorner]
        monoidal
    _ = 𝟙 _ ⊗≫ ((P ⊗ A) ◁ κ ≫ (α_ (P ⊗ A) S P').inv ≫ v' ▷ P') ▷ W ⊗≫
        z.1 ◁ (t ≫ (g' ⊗ₘ h)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (P ◁ v) ▷ W ⊗≫ (z.2.β P).inv ▷ W ⊗≫ z.1 ◁ (φ ▷ W ≫ P' ◁ g) ⊗≫
        z.1 ◁ c ⊗≫ 𝟙 _ := by
      rw [hv, ht]
      monoidal
    _ = 𝟙 _ ⊗≫ (P ◁ v) ▷ W ⊗≫ ((z.2.β P).inv ▷ W ≫ (z.1 ⊗ P) ◁ g) ⊗≫ z.1 ◁ (φ ▷ G) ⊗≫
        z.1 ◁ c ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [← whisker_exchange, tensorHom_def]
      dsimp only [crossThen]
      monoidal

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The two darts of an edge without a branch between them. -/
theorem threadStep_pair {P A S P₁ P' A' S' P'' G G' R : C} (κ : 𝟙_ C ⟶ S ⊗ P₁)
    (κ' : 𝟙_ C ⟶ S' ⊗ P'') (φ₁ : P₁ ⟶ P') (ei : S ⊗ P' ⟶ 𝟙_ C) (eA : A ⊗ A' ⟶ 𝟙_ C)
    (eo : P ⊗ S' ⟶ 𝟙_ C) (φ : P ⟶ P'') (d : k)
    (hin : κ ≫ S ◁ φ₁ ≫ ei = d • 𝟙 (𝟙_ C))
    (hout : P ◁ κ' ≫ (α_ P S' P'').inv ≫ eo ▷ P'' = (ρ_ P).hom ≫ φ ≫ (λ_ P'').inv)
    (c : P'' ⊗ G ⟶ G' ⊗ R) :
    threadStep (P := P) (A := A) κ (φ₁ ▷ (A' ⊗ G) ≫ threadStep (P := P') (A := A') κ' c) ≫
        ((α_ _ _ G').inv ≫ nestPairing ei eA eo ▷ G' ≫ (λ_ G').hom) ▷ R =
      d • (P ◁ ((α_ A A' G).inv ≫ eA ▷ G ≫ (λ_ G).hom) ≫ φ ▷ G ≫ c) := by
  calc _ = 𝟙 _ ⊗≫ (P ⊗ A) ◁ κ ▷ (A' ⊗ G) ⊗≫ ((P ⊗ A) ⊗ S) ◁ φ₁ ▷ (A' ⊗ G) ⊗≫
        (((P ⊗ A) ⊗ S) ⊗ (P' ⊗ A')) ◁ κ' ▷ G ⊗≫
        ((((P ⊗ A) ⊗ S) ⊗ ((P' ⊗ A') ⊗ S')) ◁ c ≫
          nestPairing ei eA eo ▷ (G' ⊗ R)) ⊗≫ 𝟙 _ := by
        dsimp only [threadStep, insertCorner]
        monoidal
    _ = 𝟙 _ ⊗≫ (P ⊗ A) ◁ (κ ≫ S ◁ φ₁) ▷ (A' ⊗ G) ⊗≫
        (((P ⊗ A) ◁ ((S ⊗ P') ◁ (A' ◁ κ')) ≫
          (P ⊗ A) ◁ (ei ▷ (A' ⊗ (S' ⊗ P'')))) ▷ G) ⊗≫
        (P ◁ (eA ▷ (S' ⊗ P''))) ▷ G ⊗≫ eo ▷ (P'' ⊗ G) ⊗≫ c ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      dsimp only [nestPairing]
      monoidal
    _ = 𝟙 _ ⊗≫ (P ⊗ A) ◁ (κ ≫ S ◁ φ₁ ≫ ei) ▷ (A' ⊗ G) ⊗≫
        (P ◁ ((A ⊗ A') ◁ κ' ≫ eA ▷ (S' ⊗ P''))) ▷ G ⊗≫ eo ▷ (P'' ⊗ G) ⊗≫ c ⊗≫ 𝟙 _ := by
      rw [← MonoidalCategory.whiskerLeft_comp, whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (P ⊗ A) ◁ (κ ≫ S ◁ φ₁ ≫ ei) ▷ (A' ⊗ G) ⊗≫
        (P ◁ eA) ▷ G ⊗≫ (P ◁ κ' ≫ (α_ P S' P'').inv ≫ eo ▷ P'') ▷ G ⊗≫ c ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [hin, hout]
      simp only [monoidalComp, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
        Linear.smul_comp, Linear.comp_smul]
      congr 1
      monoidal

/-- **An edge of the tree.** A strand threaded through an edge and the branch beyond it is
carried across the branch, with the loop around the far end closed to its dimension. -/
theorem threadStep_spike (b : Center C) {P A S P₁ P' A' S' P'' G G' R : C} (κ : 𝟙_ C ⟶ S ⊗ P₁)
    (κ' : 𝟙_ C ⟶ S' ⊗ P'') (φ₁ : P₁ ⟶ P') (ei : S ⊗ P' ⟶ 𝟙_ C) (eA : A ⊗ A' ⟶ 𝟙_ C)
    (eo : P ⊗ S' ⟶ 𝟙_ C) (φ : P ⟶ P'') (d : k)
    (hin : κ ≫ S ◁ φ₁ ≫ ei = d • 𝟙 (𝟙_ C))
    (hout : P ◁ κ' ≫ (α_ P S' P'').inv ≫ eo ▷ P'' = (ρ_ P).hom ≫ φ ≫ (λ_ P'').inv)
    (c : P'' ⊗ G ⟶ G' ⊗ R) :
    threadStep (P := P) (A := A) κ
        (crossThen b (φ₁ ▷ (A' ⊗ G) ≫ threadStep (P := P') (A := A') κ' c)) ≫
        crossPair b (nestPairing ei eA eo) G' ▷ R =
      d • (P ◁ crossPair b eA G ≫ crossThen b (φ ▷ G ≫ c)) := by
  have key := congrArg (fun m => (α_ P A (b.1 ⊗ (A' ⊗ G))).inv ≫
    (α_ (P ⊗ A) b.1 (A' ⊗ G)).inv ≫ (b.2.β (P ⊗ A)).inv ▷ (A' ⊗ G) ≫
    (α_ b.1 (P ⊗ A) (A' ⊗ G)).hom ≫ b.1 ◁ (α_ P A (A' ⊗ G)).hom ≫ b.1 ◁ m ≫
    (α_ b.1 G' R).inv) (threadStep_pair κ κ' φ₁ ei eA eo φ d hin hout c)
  simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul] at key
  refine Eq.trans ?_ (key.trans (congrArg (d • ·) ?_))
  · set X := φ₁ ▷ (A' ⊗ G) ≫ threadStep (P := P') (A := A') κ' c with hX
    have hκ : κ ▷ b.1 ≫ (b.2.β (S ⊗ P₁)).inv = (λ_ b.1).hom ≫ (ρ_ b.1).inv ≫ b.1 ◁ κ := by
      rw [whiskerRight_halfBraiding_inv]
      have h1 : (b.2.β (𝟙_ C)).inv = (λ_ b.1).hom ≫ (ρ_ b.1).inv := by
        apply Iso.inv_ext
        rw [b.2.β_tensorUnit_hom_eq]
        simp
      rw [h1, Category.assoc]
    rw [halfBraiding_tensor_inv' b S P₁] at hκ
    calc _ = 𝟙 _ ⊗≫ (P ⊗ A) ◁ κ ▷ (b.1 ⊗ (A' ⊗ G)) ⊗≫
          ((P ⊗ A) ⊗ S) ◁ (b.2.β P₁).inv ▷ (A' ⊗ G) ⊗≫
          ((((P ⊗ A) ⊗ S) ⊗ b.1) ◁ X ≫ (b.2.β ((P ⊗ A) ⊗ S)).inv ▷ _) ⊗≫
          b.1 ◁ (((α_ _ _ G').inv ≫ nestPairing ei eA eo ▷ G' ≫ (λ_ G').hom) ▷ R) ⊗≫ 𝟙 _ := by
          dsimp only [threadStep, insertCorner, crossThen, crossPair]
          monoidal
      _ = 𝟙 _ ⊗≫ ((P ⊗ A) ◁ (κ ▷ b.1 ≫ (α_ S P₁ b.1).hom ≫ S ◁ (b.2.β P₁).inv ≫
            (α_ S b.1 P₁).inv ≫ (b.2.β S).inv ▷ P₁ ≫ (α_ b.1 S P₁).hom)) ▷ (A' ⊗ G) ⊗≫
          (b.2.β (P ⊗ A)).inv ▷ ((S ⊗ P₁) ⊗ (A' ⊗ G)) ⊗≫ b.1 ◁ ((P ⊗ A) ⊗ S) ◁ X ⊗≫
          b.1 ◁ (((α_ _ _ G').inv ≫ nestPairing ei eA eo ▷ G' ≫ (λ_ G').hom) ▷ R) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, halfBraiding_tensor_inv' b (P ⊗ A) S]
        monoidal
      _ = 𝟙 _ ⊗≫ (((P ⊗ A) ⊗ b.1) ◁ κ ≫ (b.2.β (P ⊗ A)).inv ▷ (S ⊗ P₁)) ▷ (A' ⊗ G) ⊗≫
          b.1 ◁ ((P ⊗ A) ⊗ S) ◁ X ⊗≫
          b.1 ◁ (((α_ _ _ G').inv ≫ nestPairing ei eA eo ▷ G' ≫ (λ_ G').hom) ▷ R) ⊗≫ 𝟙 _ := by
        rw [hκ]
        monoidal
      _ = _ := by
        rw [whisker_exchange]
        dsimp only [threadStep, insertCorner]
        monoidal
  · calc _ = 𝟙 _ ⊗≫ P ◁ (b.2.β A).inv ▷ (A' ⊗ G) ⊗≫
          ((b.2.β P).inv ▷ ((A ⊗ A') ⊗ G) ≫ (b.1 ⊗ P) ◁ (eA ▷ G ≫ (λ_ G).hom)) ⊗≫
          b.1 ◁ (φ ▷ G) ⊗≫ b.1 ◁ c ⊗≫ 𝟙 _ := by
          rw [halfBraiding_tensor_inv']
          monoidal
      _ = _ := by
        rw [← whisker_exchange]
        dsimp only [crossPair, crossThen]
        monoidal

end ShortProofs.TuraevViroExtended
