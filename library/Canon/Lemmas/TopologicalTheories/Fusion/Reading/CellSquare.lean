/-
Cells of families of the opposite tensor product as squares over endofunctors.
-/
import Canon.HigherFusion.FusionTwo.HalfBraiding
import Canon.Lemmas.Bicategory.OverCell
import Canon.Lemmas.TopologicalTheories.Fusion.OppositeEnd.Coherence
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.OppEnd

/-!
# Cells over 1-morphisms as squares over endofunctors

In the opposite tensor product a cell over `f` between two families, at an endofunctor `X` and
an object `m`, reads as a square over `f` at `X m` and the image of `f` at `m` under `X`. Cells
over composites read as composite squares, and 2-morphisms are compatible with the cells when
their components lie over one another.

* `FarTopology.Fusion.OppEnd.cellSquare`: the square.
* `FarTopology.Fusion.OppEnd.cellCompatible_of_overCell`: compatibility from components.
* `FarTopology.Fusion.OppEnd.cellSquare_compCell`: composites.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion.OppEnd

open ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {p q r s t u : Q}

/-- Squares read from cells commute with read 2-morphisms, and then so do the cells. -/
theorem core_compatible {F₁ G₁ f g : p ⟶ q} {h' : q ⟶ s} {h : p ⟶ r} {F₂ G₂ Xf Xg : r ⟶ s}
    (rf : F₁ ≅ f) (rg : G₁ ≅ g) (lf : F₂ ≅ Xf) (lg : G₂ ≅ Xg) {φ : F₁ ⟶ G₁} {ψ : F₂ ⟶ G₂}
    {η : f ⟶ g} {θ : Xf ⟶ Xg} (hr : φ ≫ rg.hom = rf.hom ≫ η) (hl : ψ ≫ lg.hom = lf.hom ≫ θ)
    (γ : F₁ ≫ h' ≅ h ≫ F₂) (δ : G₁ ≫ h' ≅ h ≫ G₂)
    (e : LegsComm (whiskerRightIso rf.symm h' ≪≫ γ ≪≫ whiskerLeftIso h lf)
      (whiskerRightIso rg.symm h' ≪≫ δ ≪≫ whiskerLeftIso h lg) η θ) :
    φ ▷ h' ≫ δ.hom = γ.hom ≫ h ◁ ψ := by
  have hφ : φ = rf.hom ≫ η ≫ rg.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, hr]
  have hψ : ψ = lf.hom ≫ θ ≫ lg.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, hl]
  have e' := congrArg (fun z => rf.hom ▷ h' ≫ z ≫ h ◁ lg.inv) e
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
    whiskerLeft_hom_inv, Category.comp_id, hom_inv_whiskerRight_assoc] at e'
  rw [hφ, hψ]
  simpa only [comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc] using e'

/-- Squares read from cells over two 1-morphisms compose. -/
theorem core_compSquare {h : p ⟶ s} {h' : q ⟶ t} {h'' : r ⟶ u} {R : p ⟶ r}
    {F₁ f : p ⟶ q} {G₁ g : q ⟶ r} {L XL : s ⟶ u} {F₂ Xf : s ⟶ t} {G₂ Xg : t ⟶ u}
    (γ : F₁ ≫ h' ≅ h ≫ F₂) (δ : G₁ ≫ h'' ≅ h' ≫ G₂) (rf : F₁ ≅ f) (rg : G₁ ≅ g)
    (R₀ : R ≅ f ≫ g) (lf : F₂ ≅ Xf) (lg : G₂ ≅ Xg) (L₀ : L ≅ XL) (μ : XL ≅ Xf ≫ Xg)
    (rc : R ≅ F₁ ≫ G₁) (lc : L ≅ F₂ ≫ G₂)
    (hr : rc.hom ≫ (readComp rf rg).hom = R₀.hom ≫ 𝟙 (f ≫ g))
    (hl : lc.hom ≫ (readComp lf lg).hom = L₀.hom ≫ μ.hom) :
    R₀.inv ▷ h'' ≫ (rc.hom ▷ h'' ≫ (α_ _ _ _).hom ≫ F₁ ◁ δ.hom ≫ (α_ _ _ _).inv ≫
        γ.hom ▷ G₂ ≫ (α_ _ _ _).hom ≫ h ◁ lc.inv) ≫ h ◁ L₀.hom =
      (Bicategory.sqVPaste (whiskerRightIso rf.symm h' ≪≫ γ ≪≫ whiskerLeftIso h lf)
        (whiskerRightIso rg.symm h'' ≪≫ δ ≪≫ whiskerLeftIso h' lg)).hom ≫ h ◁ μ.inv := by
  have hr' : R₀.inv ≫ rc.hom = (readComp rf rg).inv := by
    rw [Iso.inv_comp_eq, Iso.eq_comp_inv, hr, Category.comp_id]
  have hl' : lc.inv ≫ L₀.hom = (readComp lf lg).hom ≫ μ.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, Iso.inv_comp_eq, hl]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, hr', ← Bicategory.whiskerLeft_comp, hl']
  simp only [Bicategory.sqVPaste, readComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ f ◁ rg.inv ▷ h'' ⊗≫ (rf.inv ▷ (G₁ ≫ h'') ≫ F₁ ◁ δ.hom) ⊗≫ γ.hom ▷ G₂ ⊗≫
          h ◁ lf.hom ▷ G₂ ⊗≫ h ◁ Xf ◁ lg.hom ⊗≫ h ◁ μ.inv := by bicategory
    _ = 𝟙 _ ⊗≫ f ◁ rg.inv ▷ h'' ⊗≫ f ◁ δ.hom ⊗≫ rf.inv ▷ h' ▷ G₂ ⊗≫ γ.hom ▷ G₂ ⊗≫
          (h ◁ lf.hom) ▷ G₂ ⊗≫ (h ≫ Xf) ◁ lg.hom ⊗≫ h ◁ μ.inv := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ f ◁ rg.inv ▷ h'' ⊗≫ f ◁ δ.hom ⊗≫
          ((rf.inv ▷ h' ≫ γ.hom ≫ h ◁ lf.hom) ▷ G₂ ≫ (h ≫ Xf) ◁ lg.hom) ⊗≫
          h ◁ μ.inv := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- An identity whiskered on the right reads as the identity it replaces. -/
theorem core_readVia_refl {f : p ⟶ q} {x : p ⟶ p} {ι : x ⟶ x} (hι : ι = 𝟙 x) (e : x ≅ 𝟙 p) :
    (ι ≫ e.hom) ▷ f ≫ (λ_ f).hom = e.hom ▷ f ≫ (λ_ f).hom := by
  rw [hι, Category.id_comp]

/-- Doubling an identity on the right reads as the composite it is read as. -/
theorem core_readDouble {z : p ⟶ q} {ι : z ⟶ z} (hι : ι = 𝟙 z) {y : p ⟶ r} {y' : r ⟶ q}
    (mc : z ≅ y ≫ y') :
    (ι ▷ 𝟙 q ≫ z ◁ (ρ_ (𝟙 q)).inv) ≫ (whiskerLeftIso z (λ_ (𝟙 q)) ≪≫ ρ_ z ≪≫ mc).hom =
      (ρ_ z).hom ≫ mc.hom := by
  simp [hι, unitors_equal]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a a' a'' : LinearModuleEnd k A} {h : BraidFamily (monoidal k A).toTensorAssociator a}
  {h' : BraidFamily (monoidal k A).toTensorAssociator a'}
  {h'' : BraidFamily (monoidal k A).toTensorAssociator a''}

/-- The square of a cell over `f` at an endofunctor and an object. -/
def cellSquare {f : a ⟶ a'} (γ : CellOver (monoidal k A).toTensorAssociator h h' f)
    (X : LinearModuleEnd k A) (m : M) :
    f.hom.trans.app (X.1.obj m) ≫ (h' X).hom.trans.app m ≅
      (h X).hom.trans.app m ≫ X.1.map (f.hom.trans.app m) :=
  whiskerRightIso (readRight k A f X m).symm _ ≪≫ cellIso k A (γ X) m ≪≫
    whiskerLeftIso _ (readLeft k A X f m)

/-- The component of a 2-morphism tensored with an identity on the right. -/
theorem reads_rightMap₂ {f g : a ⟶ a'} (η : f ⟶ g) (X : LinearModuleEnd k A) (m : M) :
    Reads (cellApp k A (rightMap₂ (S := (monoidal k A).toTensorAssociator) η X) m)
      (readRight k A f X m) (readRight k A g X m) (cellApp k A η (X.1.obj m)) := by
  change (a.1.map₂ (𝟙 (𝟙 (X.1.obj m))) ▷ _ ≫ a.1.map (𝟙 (X.1.obj m)) ◁ _) ≫ _ = _
  unfold readRight
  erw [a.1.map₂_id, id_whiskerRight, Category.id_comp, whisker_exchange_assoc,
    leftUnitor_naturality]
  exact (Category.assoc _ _ _).symm

/-- The component of a 2-morphism tensored with an identity on the left. -/
theorem reads_leftMap₂ {f g : a ⟶ a'} (η : f ⟶ g) (X : LinearModuleEnd k A) (m : M) :
    Reads (cellApp k A (leftMap₂ (S := (monoidal k A).toTensorAssociator) X η) m)
      (readLeft k A X f m) (readLeft k A X g m) (X.1.map₂ (cellApp k A η m)) := by
  change (X.1.map₂ (cellApp k A η m) ▷ 𝟙 _ ≫ _ ◁ 𝟙 _) ≫ (ρ_ _).hom = (ρ_ _).hom ≫ _
  rw [Bicategory.whiskerLeft_id, Category.comp_id]
  exact rightUnitor_naturality _

/-- **2-morphisms whose components lie over one another are compatible with the cells.** -/
theorem cellCompatible_of_overCell {f g : a ⟶ a'}
    {γ : CellOver (monoidal k A).toTensorAssociator h h' f}
    {δ : CellOver (monoidal k A).toTensorAssociator h h' g} {η : f ⟶ g}
    (H : ∀ (X : LinearModuleEnd k A) (m : M), X.1.toPseudofunctor.OverCell (cellSquare k A γ X m)
      (cellSquare k A δ X m) (cellApp k A η (X.1.obj m)) (cellApp k A η m)) :
    CellCompatible γ δ η := by
  intro X
  refine InducedBicategory.hom₂_ext (modification_ext fun m => ?_)
  exact core_compatible (readRight k A f X m) (readRight k A g X m) (readLeft k A X f m)
    (readLeft k A X g m) (reads_rightMap₂ k A η X m) (reads_leftMap₂ k A η X m)
    (cellIso k A (γ X) m) (cellIso k A (δ X) m) (H X m)

/-- The constraint of a composite tensored with an identity on the right. -/
theorem reads_rightComp (f : a ⟶ a') (g : a' ⟶ a'') (X : LinearModuleEnd k A) (m : M) :
    Reads (cellApp k A (rightComp (S := (monoidal k A).toTensorAssociator) f g X).hom m)
      (readRight k A (f ≫ g) X m) (readComp (readRight k A f X m) (readRight k A g X m))
      (𝟙 _) := by
  have e : cellApp k A ((tensorAssociator k A).tensorHomIso (Iso.refl (f ≫ g))
        (λ_ (𝟙 X)).symm).hom m ≫
      (cellIso k A (tensorator (tensorAssociator k A).tensor f g (𝟙 X) (𝟙 X)) m).inv =
    cellApp k A (rightComp (S := (monoidal k A).toTensorAssociator) f g X).hom m := rfl
  have hv : readRightVia k A (f ≫ g) m (g := 𝟙 X) (Iso.refl _) = readRight k A (f ≫ g) X m :=
    Iso.ext (core_readVia_refl (a.1.map₂_id _) (a.1.mapId (X.1.obj m)))
  have h := (reads_tensorHomIso_right k A (f ≫ g) (λ_ (𝟙 X)).symm m (Iso.refl _)
    (λ_ (𝟙 (X.1.obj m))) (Iso.inv_hom_id _)).comp (Reads.inv (η := cellIso k A
      (tensorator (tensorAssociator k A).tensor f g (𝟙 X) (𝟙 X)) m) (η' := Iso.refl _)
      (reads_tensorator_right k A f g X m))
  exact (hv ▸ h).of_eq e.symm (Category.comp_id _)

/-- The constraint of a composite tensored with an identity on the left. -/
theorem reads_leftComp (X : LinearModuleEnd k A) (f : a ⟶ a') (g : a' ⟶ a'') (m : M) :
    Reads (cellApp k A (leftComp (S := (monoidal k A).toTensorAssociator) X f g).hom m)
      (readLeft k A X (f ≫ g) m) (readComp (readLeft k A X f m) (readLeft k A X g m))
      (X.1.mapComp (f.hom.trans.app m) (g.hom.trans.app m)).hom := by
  have e : cellApp k A ((tensorAssociator k A).tensorHomIso (ρ_ (𝟙 X)).symm
        (Iso.refl (f ≫ g))).hom m ≫
      (cellIso k A (tensorator (tensorAssociator k A).tensor (𝟙 X) (𝟙 X) f g) m).inv =
    cellApp k A (leftComp (S := (monoidal k A).toTensorAssociator) X f g).hom m := rfl
  have h : Reads (cellApp k A ((tensorAssociator k A).tensorHomIso (ρ_ (𝟙 X)).symm
        (Iso.refl (f ≫ g))).hom m)
      (readLeft k A X (f ≫ g) m)
      (whiskerLeftIso (X.1.map (f.hom.trans.app m ≫ g.hom.trans.app m))
          (λ_ (𝟙 (X.1.obj (a''.1.obj m)))) ≪≫
        ρ_ _ ≪≫ X.1.mapComp (f.hom.trans.app m) (g.hom.trans.app m))
      (X.1.mapComp (f.hom.trans.app m) (g.hom.trans.app m)).hom := by
    exact core_readDouble (X.1.map₂_id _) _
  refine (h.comp (Reads.inv (η := cellIso k A
      (tensorator (tensorAssociator k A).tensor (𝟙 X) (𝟙 X) f g) m) (η' := Iso.refl _)
      (reads_tensorator_left k A X f g m))).of_eq e.symm (Category.comp_id _)

/-- **A cell over a composite reads as the composite square.** -/
theorem cellSquare_compCell {f : a ⟶ a'} {g : a' ⟶ a''}
    (γ : CellOver (monoidal k A).toTensorAssociator h h' f)
    (δ : CellOver (monoidal k A).toTensorAssociator h' h'' g) (X : LinearModuleEnd k A) (m : M) :
    cellSquare k A (compCell γ δ) X m =
      X.1.toPseudofunctor.compOver (cellSquare k A γ X m) (cellSquare k A δ X m) := by
  exact Iso.ext (core_compSquare (cellIso k A (γ X) m) (cellIso k A (δ X) m) (readRight k A f X m)
    (readRight k A g X m) (readRight k A (f ≫ g) X m) (readLeft k A X f m) (readLeft k A X g m)
    (readLeft k A X (f ≫ g) m) (X.1.mapComp (f.hom.trans.app m) (g.hom.trans.app m))
    (cellIso k A (rightComp (S := (monoidal k A).toTensorAssociator) f g X) m)
    (cellIso k A (leftComp (S := (monoidal k A).toTensorAssociator) X f g) m)
    (reads_rightComp k A f g X m) (reads_leftComp k A X f g m))

end FarTopology.Fusion.OppEnd

end
