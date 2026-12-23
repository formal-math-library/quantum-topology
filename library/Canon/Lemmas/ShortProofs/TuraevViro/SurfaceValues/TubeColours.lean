/-
The states of the tube and morphisms of the colours of the discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeCylinder
import Canon.Lemmas.StringNet.ExtendedColourMap

/-!
# The states of the tube and morphisms of the colours

The map from the states of two discs to those of the tube between them commutes with morphisms of
the colours of the other discs; morphisms of the colours of the two discs are absorbed by the
pairing of these colours.

## Main definitions

* `tubeDiscHom`: the morphisms of the colours left after the tube is made.

## Main results

* `tubeInsertion_comp_extendedStateSpaceMap`: the map to the states of the tube and morphisms of
  the colours.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet TensorCat StateSum
open scoped TensorProduct

section Object

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism of the colours of a 2-cell under other names of the colours. -/
def discHomCast {x x' y y' : Option (Center C)} (e : x = y) (e' : x' = y')
    (a : DiscHom y y') : DiscHom x x' :=
  e.symm ▸ e'.symm ▸ a

/-- The action of a morphism of the colours of a disc under other names, read at the colours. -/
theorem comp_discWordMap_discHomCast {x x' : Option (Center C)} {z z' : Center C} (e : x = some z)
    (e' : x' = some z') (a : z ⟶ z') {W X : C} (u : X ⟶ discWord x W) :
    (u ≫ discWordMap (discHomCast (y := some z) (y' := some z') e e' a) W) ≫
        eqToHom (congrArg (discWord · W) e') =
      (u ≫ eqToHom (congrArg (discWord · W) e)) ≫ a.f ▷ W := by
  subst e e'
  simp [discHomCast]
  rfl

/-- The action on an ordinary 2-cell under other names. -/
theorem discWordMap_discHomCast_none {x x' : Option (Center C)} (e : x = none) (e' : x' = none)
    (W : C) : discWordMap (discHomCast (y := none) (y' := none) e e' PUnit.unit) W =
      eqToHom ((congrArg (discWord · W) e).trans (congrArg (discWord · W) e').symm) := by
  subst e e'
  simp [discHomCast]
  rfl

/-- A morphism on the first leg of a mate may be moved into the pairing. -/
theorem contractLeg_comp_whiskerRight {A A' B W : C} (e : B ⊗ A' ⟶ 𝟙_ C) (a : A ⟶ A')
    (φ : 𝟙_ C ⟶ A ⊗ W) : contractLeg e (φ ≫ a ▷ W) = contractLeg (B ◁ a ≫ e) φ := by
  dsimp only [contractLeg]
  monoidal

/-- A morphism before a mate may be moved into the pairing. -/
theorem comp_contractLeg {A B B' W : C} (e : B' ⊗ A ⟶ 𝟙_ C) (b : B ⟶ B')
    (φ : 𝟙_ C ⟶ A ⊗ W) : b ≫ contractLeg e φ = contractLeg (b ▷ A ≫ e) φ := by
  calc
    _ = 𝟙 _ ⊗≫ (b ▷ 𝟙_ C ≫ B' ◁ φ) ⊗≫ e ▷ W ⊗≫ 𝟙 _ := by
      dsimp only [contractLeg]
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      dsimp only [contractLeg]
      monoidal

variable [RightRigidCategory C]

/-- A morphism of the colour at the leg of the second disc may be moved to the first. -/
theorem circleVertex_comp_whiskerRight {y y' : Center C} (a : y ⟶ y') {A B : C} (R : y'.1 ⟶ A)
    (v : 𝟙_ C ⟶ y.1 ⊗ B) (K : C) :
    circleVertex y' R (v ≫ a.f ▷ B) K = circleVertex y (a.f ≫ R) v K := by
  have hc : K ◁ a.f ≫ (y'.2.β K).inv = (y.2.β K).inv ≫ a.f ▷ K := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (a.comm K).symm
  calc
    _ = η_ K (Kᘁ : C) ≫ K ◁ ((λ_ (Kᘁ : C)).inv ≫ v ▷ (Kᘁ : C) ≫ (α_ _ B _).hom) ≫
        (α_ K y.1 (B ⊗ (Kᘁ : C))).inv ≫ (K ◁ a.f ≫ (y'.2.β K).inv) ▷ (B ⊗ (Kᘁ : C)) ≫
        (α_ y'.1 K (B ⊗ (Kᘁ : C))).hom ≫ R ▷ (K ⊗ (B ⊗ (Kᘁ : C))) := by
      dsimp only [circleVertex, crossCup]
      monoidal
    _ = _ := by
      rw [hc]
      dsimp only [circleVertex, crossCup]
      monoidal

end Object

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {f g : F} (o : Orientation M) (h : f ≠ g)
  {Y Y' : F → Option (Center C)}

omit [RightRigidCategory C] in
/-- The colour of the tube. -/
theorem tubeColours_of_eq (Y : F → Option (Center C)) {c : {c : F // c ≠ g}} (hc : c.1 = f) :
    tubeColours f g Y c = none :=
  if_pos hc

omit [RightRigidCategory C] in
/-- The colour of a 2-cell away from the tube. -/
theorem tubeColours_of_ne (Y : F → Option (Center C)) {c : {c : F // c ≠ g}} (hc : c.1 ≠ f) :
    tubeColours f g Y c = Y c.1 :=
  if_neg hc

open Classical in
/-- The morphisms of the colours left after the tube is made. -/
def tubeDiscHom (a : ∀ c, DiscHom (Y c) (Y' c)) (c : {c : F // c ≠ g}) :
    DiscHom (tubeColours f g Y c) (tubeColours f g Y' c) :=
  if hc : c.1 = f then
    discHomCast (y := none) (y' := none) (tubeColours_of_eq Y hc) (tubeColours_of_eq Y' hc)
      PUnit.unit
  else discHomCast (tubeColours_of_ne Y hc) (tubeColours_of_ne Y' hc) (a c.1)

variable (a : ∀ c, DiscHom (Y c) (Y' c)) {z₁ z₂ z₁' z₂' : Center C}

/-- On a 2-cell away from the tube. -/
theorem oldWord_comp_tubeDiscHom [Preadditive C] (X : E ⊕ PUnit.{t + 1} → C)
    (c : {c : F // c ≠ g}) (hc : c.1 ≠ f) :
    oldWord o h Y X c ≫ discWordMap (tubeDiscHom a c) _ =
      discWordMap (a c.1) (boundaryWord M o base.1 (fun e => X (Sum.inl e)) c.1) ≫
        oldWord (base := base) o h Y' X c := by
  classical
  suffices key : ∀ {y₁ y₂ : Option (Center C)} (a : DiscHom y₁ y₂) {x₁ x₂ : Option (Center C)}
      (e₁ : x₁ = y₁) (e₂ : x₂ = y₂) {W W' : C} (q : W = W')
      (p₁ : discWord y₁ W = discWord x₁ W') (p₂ : discWord y₂ W = discWord x₂ W'),
      eqToHom p₁ ≫ discWordMap (discHomCast e₁ e₂ a) W' = discWordMap a W ≫ eqToHom p₂ by
    simp only [oldWord, tubeDiscHom, dif_neg hc]
    exact key (a c.1) (tubeColours_of_ne Y hc) (tubeColours_of_ne Y' hc)
      ((listObj_eq_of_map (ι := Sum.inl) (leg_tubeMap_inl o h X) rfl).trans
        (congrArg (listObj _) (walk_tubeMap_of_ne M base h hc c.2).symm)) _ _
  intro y₁ y₂ a x₁ x₂ e₁ e₂ W W' q p₁ p₂
  subst e₁ e₂ q
  simp [discHomCast]

variable (hf : Y f = some z₁) (hg : Y g = some z₂) (hf' : Y' f = some z₁') (hg' : Y' g = some z₂')
  (a₁ : z₁ ⟶ z₁') (a₂ : z₂ ⟶ z₂')
  (hf₁ : a f = discHomCast (y := some z₁) (y' := some z₁') hf hf' a₁)
  (hg₂ : a g = discHomCast (y := some z₂) (y' := some z₂') hg hg' a₂)
  (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C)) (π' : z₂' ⊗ z₁' ⟶ 𝟙_ (Center C))
  (hπ : (a₂.f ⊗ₘ a₁.f) ≫ π'.f = π.f)

include hf₁ hg₂ hπ in
/-- On the tube. -/
theorem tubeVertex_comp_tubeDiscHom (X : E ⊕ PUnit.{t + 1} → C)
    (u : 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => X (Sum.inl e)) f))
    (v : 𝟙_ C ⟶ discWord (Y g) (boundaryWord M o base.1 (fun e => X (Sum.inl e)) g)) :
    tubeVertex o h Y' X hf' hg' π' (u ≫ discWordMap (a f) _) (v ≫ discWordMap (a g) _) =
      tubeVertex o h Y X hf hg π u v ≫ discWordMap (tubeDiscHom a ⟨f, h⟩) _ := by
  classical
  rw [tubeDiscHom, dif_pos rfl, discWordMap_discHomCast_none, hf₁, hg₂]
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))))).symm
  refine congrArg (· ≫ _) ((congrArg₂ (fun x y => circleVertex z₂' (contractLeg π'.f x) y
    (X (Sum.inr PUnit.unit))) (comp_discWordMap_discHomCast hf hf' a₁ u)
    (comp_discWordMap_discHomCast hg hg' a₂ v)).trans ?_)
  exact (circleVertex_comp_whiskerRight a₂ _ _ _).trans
    (congrArg (fun R => circleVertex z₂ R _ _)
      ((congrArg (a₂.f ≫ ·) (contractLeg_comp_whiskerRight _ _ _)).trans
        ((comp_contractLeg _ _ _).trans (congrArg (fun p => contractLeg p _)
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ π'.f)
            (MonoidalCategory.tensorHom_def a₂.f a₁.f).symm).trans hπ))))))

end Vertex

section Linear

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {f g : F} (o : Orientation M) (h : f ≠ g)
  {Y Y' : F → Option (Center C)} (a : ∀ c, DiscHom (Y c) (Y' c)) {z₁ z₂ z₁' z₂' : Center C}
  (hf : Y f = some z₁) (hg : Y g = some z₂) (hf' : Y' f = some z₁') (hg' : Y' g = some z₂')
  (a₁ : z₁ ⟶ z₁') (a₂ : z₂ ⟶ z₂')
  (hf₁ : a f = discHomCast (y := some z₁) (y' := some z₁') hf hf' a₁)
  (hg₂ : a g = discHomCast (y := some z₂) (y' := some z₂') hg hg' a₂)
  (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C)) (π' : z₂' ⊗ z₁' ⟶ 𝟙_ (Center C))
  (hπ : (a₂.f ⊗ₘ a₁.f) ≫ π'.f = π.f)

omit [IsAlgClosed k] in
include hf₁ hg₂ hπ in
open Classical in
/-- **The states of the tube and morphisms of the colours.** -/
theorem tubeInsertion_comp_extendedStateSpaceMap (r : SimpleClass C → k) :
    tubeInsertion (base := base) k o h Y' hf' hg' π' r ∘ₗ extendedStateSpaceMap k M o base a =
      extendedStateSpaceMap k (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h)
          (tubeDiscHom a) ∘ₗ tubeInsertion k o h Y hf hg π r := by
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let _ := Fintype.ofFinite (SimpleClass C)
  refine DirectSum.linearMap_ext k fun l => PiTensorProduct.ext (MultilinearMap.ext fun ψ => ?_)
  change tubeInsertion (base := base) k o h Y' hf' hg' π' r (extendedStateSpaceMap k M o base a
      (discLabelIncl k M o base Y l (PiTensorProduct.tprod k ψ))) =
    extendedStateSpaceMap k (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h)
      (tubeDiscHom a) (tubeInsertion k o h Y hf hg π r
        (discLabelIncl k M o base Y l (PiTensorProduct.tprod k ψ)))
  refine ((congrArg _ ((extendedStateSpaceMap_discLabelIncl k M o base a l _).trans
    (congrArg _ (PiTensorProduct.map_tprod _ _)))).trans
      (tubeInsertion_lof (base := base) k o h Y' hf' hg' π' r l _)).trans ?_
  refine Eq.trans ?_ ((congrArg _ (tubeInsertion_lof (base := base) k o h Y hf hg π r l _)).trans
    ((map_sum _ _ _).trans (Finset.sum_congr rfl fun κ _ => (map_smul _ _ _).trans (congrArg _
      (extendedStateSpaceMap_discLabelIncl k (tubeMap M base h) (tubeOrientation base o h)
        (tubeBase M base h) (tubeDiscHom a) (Sum.elim l fun _ => κ) _))))).symm
  refine Finset.sum_congr rfl fun κ _ => congrArg _ (congrArg _ ?_)
  refine (tubeTensor_tprod (base := base) k o h Y' (fun e => (Sum.elim l (fun _ => κ) e).out)
      hf' hg' π' (fun i => ψ i ≫ discWordMap (a i) _)).trans
    (Eq.trans ?_ (congrArg (discWordMapTensor k (tubeMap M base h) (tubeOrientation base o h)
      (tubeBase M base h).1 (tubeDiscHom a) fun e => (Sum.elim l (fun _ => κ) e).out)
      (tubeTensor_tprod (base := base) k o h Y (fun e => (Sum.elim l (fun _ => κ) e).out)
        hf hg π ψ)).symm)
  refine Eq.trans (congrArg _ (funext fun c => ?_)) (PiTensorProduct.map_tprod _ _).symm
  by_cases hc : c = ⟨f, h⟩
  · subst hc
    rw [Function.update_self, Function.update_self]
    exact tubeVertex_comp_tubeDiscHom o h a hf hg hf' hg' a₁ a₂ hf₁ hg₂ π π' hπ _ _ _
  · rw [Function.update_of_ne hc, Function.update_of_ne hc]
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (ψ c.1 ≫ ·) (oldWord_comp_tubeDiscHom o h a
      (fun e => (Sum.elim l (fun _ => κ) e).out) c fun e => hc (Subtype.ext e)).symm

end Linear

end ShortProofs.TuraevViroExtended
