/-
Natural and monoidal cells over 1-morphisms are closed under identities and composition.
-/
import Canon.Lemmas.Bicategory.OverNatural
import Canon.Lemmas.HigherFusion.FusionTwo.HalfBraidingNatural.Basic

/-!
# Closure of the cells of the Drinfeld centre

The cells over identities are natural and monoidal, and so are the cells over a composite of two
1-morphisms with natural and monoidal cells.  These are the facts by which the half-braided
objects of a monoidal bicategory form a bicategory.

## Main results

* `FarTopology.Fusion.cellNatural_idCell`, `FarTopology.Fusion.CellNatural.compCell`.
* `FarTopology.Fusion.cellMonoidal_idCell`, `FarTopology.Fusion.CellMonoidal.compCell`.
* `FarTopology.Fusion.CellCompatible.compCell`, `FarTopology.Fusion.cellCompatible_associator`.
* `FarTopology.Fusion.retractCell`, `FarTopology.Fusion.CellMonoidal.retractCell`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M}

/-- The interchange read upwards is the tensor of an inverted identity square and an identity
square. -/
theorem tensorInterchange_symm_eq {a a' x x' : M} (f : a ⟶ a') (g : x ⟶ x') :
    (S.tensorInterchange f g).symm = S.tensorNat (idNat f).symm (idNat g) := by
  ext
  simp [TensorAssociator.tensorInterchange, TensorAssociator.tensorNat,
    TensorAssociator.tensorHomIso, idNat]

/-- The interchange is the tensor of an identity square and an inverted identity square. -/
theorem tensorInterchange_eq {a a' x x' : M} (g : x ⟶ x') (f : a ⟶ a') :
    S.tensorInterchange g f = S.tensorNat (idNat g) (idNat f).symm := by
  ext
  simp [TensorAssociator.tensorInterchange, TensorAssociator.tensorNat,
    TensorAssociator.tensorHomIso, idNat]

/-- The inverted identity square of a composite is the pasting of those of the factors. -/
theorem pasteNat_idNat_symm {a b c : M} (f : a ⟶ b) (g : b ⟶ c) :
    pasteNat (idNat f).symm (idNat g).symm = (idNat (f ≫ g)).symm := by
  ext
  simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

variable {a a' a'' : M} {h : BraidFamily S a} {h' : BraidFamily S a'} {h'' : BraidFamily S a''}
  {n : FamilySquares S h} {n' : FamilySquares S h'} {n'' : FamilySquares S h''}

/-- The cells over a composite are natural when those over the factors are. -/
theorem CellNatural.compCell {f : a ⟶ a'} {f' : a' ⟶ a''} {γ : CellOver S h h' f}
    {δ : CellOver S h' h'' f'} (hγ : CellNatural n n' γ) (hδ : CellNatural n' n'' δ) :
    CellNatural n n'' (HigherFusion.compCell γ δ) := by
  intro x x' g
  have h₁ : SquareComm (pasteNat (S.tensorInterchange f g).symm (n' g))
      (pasteNat (n g) (S.tensorInterchange g f)) (γ x).hom (γ x').hom := hγ g
  have h₂ : SquareComm (pasteNat (S.tensorInterchange f' g).symm (n'' g))
      (pasteNat (n' g) (S.tensorInterchange g f')) (δ x).hom (δ x').hom := hδ g
  show SquareComm (pasteNat (S.tensorInterchange (f ≫ f') g).symm (n'' g))
    (pasteNat (n g) (S.tensorInterchange g (f ≫ f'))) (HigherFusion.compCell γ δ x).hom
    (HigherFusion.compCell γ δ x').hom
  have hr := rightComp_squareComm (S := S) (p := g) (idNat f).symm (idNat f').symm
  have hl := leftComp_inv_squareComm (S := S) (p := g) (idNat f).symm (idNat f').symm
  rw [pasteNat_idNat_symm, ← tensorInterchange_symm_eq, ← tensorInterchange_symm_eq,
    ← tensorInterchange_symm_eq] at hr
  rw [pasteNat_idNat_symm, ← tensorInterchange_eq, ← tensorInterchange_eq,
    ← tensorInterchange_eq] at hl
  simp only [HigherFusion.compCell, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  exact (hr.whiskerRight (n'' g)).comp <| (SquareComm.associator_hom _ _ _).comp <|
    (h₂.whiskerLeft _).comp <| (SquareComm.associator_inv _ _ _).comp <|
    (h₁.whiskerRight _).comp <| (SquareComm.associator_hom _ _ _).comp (hl.whiskerLeft (n g))

/-- The cells over an identity are natural. -/
theorem cellNatural_idCell (n : FamilySquares S h) : CellNatural n n (idCell h) := by
  intro x x' g
  show SquareComm (pasteNat (S.tensorInterchange (𝟙 a) g).symm (n g))
    (pasteNat (n g) (S.tensorInterchange g (𝟙 a))) (idCell h x).hom (idCell h x').hom
  have e : (idNat (𝟙 a)).symm = idNat (𝟙 a) := by
    ext
    simp [idNat, unitors_equal, unitors_inv_equal]
  have h₁ := S.tensorIdIso_squareComm (u := 𝟙 a) (v := g)
  have h₂ := S.tensorIdIso_inv_squareComm (u := g) (v := 𝟙 a)
  rw [tensorInterchange_symm_eq, tensorInterchange_eq, e]
  simp only [idCell, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  exact (h₁.whiskerRight (n g)).comp <| (SquareComm.leftUnitor_hom _).comp <|
    ((SquareComm.rightUnitor_hom _).inv (ρ_ _) (ρ_ _)).comp (h₂.whiskerLeft (n g))

/-- The cells over a composite are the cells of the factors pasted along the middle
half-braiding, up to the composition constraints of the legs. -/
theorem legsComm_sqVPaste_compCell {f : a ⟶ a'} {f' : a' ⟶ a''} (γ : CellOver S h h' f)
    (δ : CellOver S h' h'' f') (x : M) :
    LegsComm (sqVPaste (γ x) (δ x)) (HigherFusion.compCell γ δ x) (rightComp f f' x).inv
      (leftComp x f f').inv := by
  unfold LegsComm
  simp only [HigherFusion.compCell, Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, inv_hom_whiskerRight_assoc, Category.assoc]

/-- The comparison of a composite with an identity on the right, read backwards. -/
theorem rightComp_inv_eq {p q r : M} (f : p ⟶ q) (g : q ⟶ r) (x : M) :
    (rightComp (S := S) f g x).inv = (tensorator S.tensor f g (𝟙 x) (𝟙 x)).hom ≫
      S.tensor.map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 x)).hom) := by
  rw [rightComp_eq, Iso.trans_inv, Iso.symm_inv]
  rfl

/-- The comparison of a composite with an identity on the left, read backwards. -/
theorem leftComp_inv_eq {p q r : M} (x : M) (f : p ⟶ q) (g : q ⟶ r) :
    (leftComp (S := S) x f g).inv = (tensorator S.tensor (𝟙 x) (𝟙 x) f g).hom ≫
      S.tensor.map₂ ((λ_ (𝟙 x)).hom ×ₘ 𝟙 (f ≫ g)) := by
  rw [leftComp_eq, Iso.trans_inv, Iso.symm_inv, unitors_equal]
  rfl

/-- The associativity squares of composable 1-morphisms, pasted, against the square of 1-morphisms
to which their composites are compared. -/
theorem legsComm_assocNat_comp {X Y Z X' Y' Z' X'' Y'' Z'' : M} {f : X ⟶ X'} {g : Y ⟶ Y'}
    {k : Z ⟶ Z'} {f' : X' ⟶ X''} {g' : Y' ⟶ Y''} {k' : Z' ⟶ Z''} {F : X ⟶ X''} {G : Y ⟶ Y''}
    {K : Z ⟶ Z''} (s : f ≫ f' ⟶ F) (t : g ≫ g' ⟶ G) (r : k ≫ k' ⟶ K) :
    LegsComm (sqVPaste (S.assocNat f g k) (S.assocNat f' g' k')) (S.assocNat F G K)
      ((tensorator S.tensor (S.tensorHom f g) (S.tensorHom f' g') k k').hom ≫
        S.tensor.map₂ (((tensorator S.tensor f f' g g').hom ≫ S.tensor.map₂ (s ×ₘ t)) ×ₘ r))
      ((tensorator S.tensor f f' (S.tensorHom g k) (S.tensorHom g' k')).hom ≫
        S.tensor.map₂ (s ×ₘ ((tensorator S.tensor g g' k k').hom ≫
          S.tensor.map₂ (t ×ₘ r)))) := by
  have h := LegsComm.comp (S.assocNat_comp f g k f' g' k') (S.assocNat_legsComm s t r)
  rw [Category.assoc, Category.assoc, ← PrelaxFunctor.map₂_comp,
    ← PrelaxFunctor.map₂_comp] at h
  convert h using 4 <;> simp

/-- The unit comparisons of a tensor product compose to that of the composite. -/
theorem tensorIdIso_inv_comp (x y : M) :
    ((S.tensorIdIso x y).inv ▷ 𝟙 _ ≫ S.tensorHom (𝟙 x) (𝟙 y) ◁ (S.tensorIdIso x y).inv) ≫
        (tensorator S.tensor (𝟙 x) (𝟙 x) (𝟙 y) (𝟙 y)).hom ≫
        S.tensor.map₂ ((λ_ (𝟙 x)).hom ×ₘ (λ_ (𝟙 y)).hom) =
      (λ_ (𝟙 (S.tensorObj x y))).hom ≫ (S.tensorIdIso x y).inv := by
  have h := S.tensor.map₂_left_unitor (𝟙 (x, y))
  change (_ ≫ _) ≫ (S.tensor.mapComp (𝟙 (x, y)) (𝟙 (x, y))).inv ≫
    S.tensor.map₂ (λ_ (𝟙 (x, y))).hom = _
  rw [h, Iso.inv_hom_id_assoc, ← whisker_exchange, Category.assoc]
  simp [TensorAssociator.tensorIdIso]

/-- The cells at a tensor product of pasted cells, against the cell of the composite. -/
theorem legsComm_cellAtTensor_comp {f : a ⟶ a'} {f' : a' ⟶ a''} (γ : CellOver S h h' f)
    (δ : CellOver S h' h'' f') (x y : M) :
    LegsComm (sqVPaste (cellAtTensor γ x y) (cellAtTensor δ x y))
      (cellAtTensor (HigherFusion.compCell γ δ) x y)
      ((tensorator S.tensor f f' (S.tensorHom (𝟙 x) (𝟙 y)) (S.tensorHom (𝟙 x) (𝟙 y))).hom ≫
        S.tensor.map₂ (𝟙 (f ≫ f') ×ₘ ((tensorator S.tensor (𝟙 x) (𝟙 x) (𝟙 y) (𝟙 y)).hom ≫
          S.tensor.map₂ ((λ_ (𝟙 x)).hom ×ₘ (λ_ (𝟙 y)).hom))))
      ((tensorator S.tensor (S.tensorHom (𝟙 x) (𝟙 y)) (S.tensorHom (𝟙 x) (𝟙 y)) f f').hom ≫
        S.tensor.map₂ (((tensorator S.tensor (𝟙 x) (𝟙 x) (𝟙 y) (𝟙 y)).hom ≫
          S.tensor.map₂ ((λ_ (𝟙 x)).hom ×ₘ (λ_ (𝟙 y)).hom)) ×ₘ 𝟙 (f ≫ f'))) := by
  let i := S.tensorIdIso x y
  let s₁ := S.tensorHomIso (Iso.refl f) i.symm
  let s₂ := S.tensorHomIso (Iso.refl f') i.symm
  let t₁ := S.tensorHomIso i.symm (Iso.refl f)
  let t₂ := S.tensorHomIso i.symm (Iso.refl f')
  let s := whiskerRightIso s₁ _ ≪≫ whiskerLeftIso _ s₂
  let t := whiskerRightIso t₁ _ ≪≫ whiskerLeftIso _ t₂
  have hγδ : LegsComm (sqVPaste (γ (S.tensorObj x y)) (δ (S.tensorObj x y)))
      (sqVPaste (cellAtTensor γ x y) (cellAtTensor δ x y)) s.hom t.hom :=
    (legsComm_cellAtTensor γ x y).sqVPaste (legsComm_cellAtTensor δ x y)
  have hc := (legsComm_sqVPaste_compCell γ δ (S.tensorObj x y)).comp
    (legsComm_cellAtTensor (HigherFusion.compCell γ δ) x y)
  have hd := (LegsComm.inv s t hγδ).comp hc
  have hi := tensorIdIso_inv_comp (S := S) x y
  have e₁ : s.hom ≫ (tensorator S.tensor f f' (S.tensorHom (𝟙 x) (𝟙 y))
      (S.tensorHom (𝟙 x) (𝟙 y))).hom ≫
        S.tensor.map₂ (𝟙 (f ≫ f') ×ₘ ((tensorator S.tensor (𝟙 x) (𝟙 x) (𝟙 y) (𝟙 y)).hom ≫
          S.tensor.map₂ ((λ_ (𝟙 x)).hom ×ₘ (λ_ (𝟙 y)).hom))) =
      (rightComp f f' (S.tensorObj x y)).inv ≫ S.tensor.map₂ (𝟙 (f ≫ f') ×ₘ i.inv) := by
    rw [rightComp_inv_eq]
    calc _ = (S.tensor.map₂ (𝟙 f ×ₘ i.inv) ▷ _ ≫ _ ◁ S.tensor.map₂ (𝟙 f' ×ₘ i.inv)) ≫ _ := rfl
      _ = (S.tensor.mapComp (f ×ₘ 𝟙 (S.tensorObj x y)) (f' ×ₘ 𝟙 (S.tensorObj x y))).inv ≫
          S.tensor.map₂ ((𝟙 f ×ₘ i.inv) ▷ _ ≫ _ ◁ (𝟙 f' ×ₘ i.inv)) ≫
            S.tensor.map₂ (𝟙 (f ≫ f') ×ₘ ((tensorator S.tensor (𝟙 x) (𝟙 x) (𝟙 y) (𝟙 y)).hom ≫
              S.tensor.map₂ ((λ_ (𝟙 x)).hom ×ₘ (λ_ (𝟙 y)).hom))) := by
        rw [PrelaxFunctor.map₂_comp, S.tensor.map₂_whisker_left, S.tensor.map₂_whisker_right]
        simp [tensorator]
      _ = _ := by
        simp only [Category.assoc]
        rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
        refine congrArg (_ ≫ ·) (congrArg S.tensor.map₂ (Prod.ext ?_ ?_))
        · simp
        · simpa using hi
  have e₂ : t.hom ≫ (tensorator S.tensor (S.tensorHom (𝟙 x) (𝟙 y)) (S.tensorHom (𝟙 x) (𝟙 y))
      f f').hom ≫
        S.tensor.map₂ (((tensorator S.tensor (𝟙 x) (𝟙 x) (𝟙 y) (𝟙 y)).hom ≫
          S.tensor.map₂ ((λ_ (𝟙 x)).hom ×ₘ (λ_ (𝟙 y)).hom)) ×ₘ 𝟙 (f ≫ f')) =
      (leftComp (S.tensorObj x y) f f').inv ≫ S.tensor.map₂ (i.inv ×ₘ 𝟙 (f ≫ f')) := by
    rw [leftComp_inv_eq]
    calc _ = (S.tensor.map₂ (i.inv ×ₘ 𝟙 f) ▷ _ ≫ _ ◁ S.tensor.map₂ (i.inv ×ₘ 𝟙 f')) ≫ _ := rfl
      _ = (S.tensor.mapComp (𝟙 (S.tensorObj x y) ×ₘ f) (𝟙 (S.tensorObj x y) ×ₘ f')).inv ≫
          S.tensor.map₂ ((i.inv ×ₘ 𝟙 f) ▷ _ ≫ _ ◁ (i.inv ×ₘ 𝟙 f')) ≫
            S.tensor.map₂ (((tensorator S.tensor (𝟙 x) (𝟙 x) (𝟙 y) (𝟙 y)).hom ≫
              S.tensor.map₂ ((λ_ (𝟙 x)).hom ×ₘ (λ_ (𝟙 y)).hom)) ×ₘ 𝟙 (f ≫ f')) := by
        rw [PrelaxFunctor.map₂_comp, S.tensor.map₂_whisker_left, S.tensor.map₂_whisker_right]
        simp [tensorator]
      _ = _ := by
        simp only [Category.assoc]
        rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
        refine congrArg (_ ≫ ·) (congrArg S.tensor.map₂ (Prod.ext ?_ ?_))
        · simpa using hi
        · simp
  rw [← e₁, ← e₂, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at hd
  exact hd

/-- An identity square pasted above itself is the identity square, up to unitors on the legs. -/
theorem legsComm_idNat_sqVPaste (y : M) :
    LegsComm (sqVPaste (idNat (𝟙 y)) (idNat (𝟙 y))) (idNat (𝟙 y)) (λ_ (𝟙 y)).hom
      (λ_ (𝟙 y)).hom := by
  unfold LegsComm
  simp only [Bicategory.sqVPaste, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- Monoidal cells over composable 1-morphisms compose to monoidal cells. -/
theorem CellMonoidal.compCell {R : ∀ x y, MonoidalityCell S h x y}
    {R' : ∀ x y, MonoidalityCell S h' x y} {R'' : ∀ x y, MonoidalityCell S h'' x y}
    {f : a ⟶ a'} {f' : a' ⟶ a''} {γ : CellOver S h h' f} {δ : CellOver S h' h'' f'}
    (hγ : CellMonoidal R R' γ) (hδ : CellMonoidal R' R'' δ) :
    CellMonoidal R R'' (HigherFusion.compCell γ δ) := by
  intro x y
  have h₁ : SquareComm
      (pasteNat (S.assocNat f (𝟙 x) (𝟙 y))
        (pasteNat (cellAtTensor γ x y) (S.assocNat (𝟙 x) (𝟙 y) f)))
      (pasteNat (S.tensorNat (γ x) (idNat (𝟙 y)))
        (pasteNat (S.assocNat (𝟙 x) f (𝟙 y)) (S.tensorNat (idNat (𝟙 x)) (γ y))))
      (R x y).hom (R' x y).hom := hγ x y
  have h₂ : SquareComm
      (pasteNat (S.assocNat f' (𝟙 x) (𝟙 y))
        (pasteNat (cellAtTensor δ x y) (S.assocNat (𝟙 x) (𝟙 y) f')))
      (pasteNat (S.tensorNat (δ x) (idNat (𝟙 y)))
        (pasteNat (S.assocNat (𝟙 x) f' (𝟙 y)) (S.tensorNat (idNat (𝟙 x)) (δ y))))
      (R' x y).hom (R'' x y).hom := hδ x y
  have hv := h₁.sqVPaste h₂
  rw [← pasteNat_sqVPaste, ← pasteNat_sqVPaste, ← pasteNat_sqVPaste, ← pasteNat_sqVPaste] at hv
  have hy := (legsComm_sqVPaste_compCell γ δ y)
  have hx := (legsComm_sqVPaste_compCell γ δ x)
  rw [rightComp_inv_eq, leftComp_inv_eq] at hx hy
  have hA := legsComm_assocNat_comp (S := S) (𝟙 (f ≫ f')) (λ_ (𝟙 x)).hom (λ_ (𝟙 y)).hom
  have hC := legsComm_assocNat_comp (S := S) (λ_ (𝟙 x)).hom (λ_ (𝟙 y)).hom (𝟙 (f ≫ f'))
  have hM := legsComm_assocNat_comp (S := S) (λ_ (𝟙 x)).hom (𝟙 (f ≫ f')) (λ_ (𝟙 y)).hom
  have hN := LegsComm.comp (S.tensorNat_sqVPaste (γ x) (δ x) (idNat (𝟙 y)) (idNat (𝟙 y)))
    (S.tensorNat_legs hx (legsComm_idNat_sqVPaste y))
  have hP := LegsComm.comp (S.tensorNat_sqVPaste (idNat (𝟙 x)) (idNat (𝟙 x)) (γ y) (δ y))
    (S.tensorNat_legs (legsComm_idNat_sqVPaste x) hy)
  let r : S.tensorHom (S.tensorHom f (𝟙 x)) (𝟙 y) ≫ S.tensorHom (S.tensorHom f' (𝟙 x)) (𝟙 y) ≅
      S.tensorHom (S.tensorHom (f ≫ f') (𝟙 x)) (𝟙 y) :=
    tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (tensorator S.tensor _ _ _ _ ≪≫
      S.tensorHomIso (Iso.refl _) (λ_ _)) (λ_ _)
  let t : S.tensorHom (𝟙 x) (S.tensorHom (𝟙 y) f) ≫ S.tensorHom (𝟙 x) (S.tensorHom (𝟙 y) f') ≅
      S.tensorHom (𝟙 x) (S.tensorHom (𝟙 y) (f ≫ f')) :=
    tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (λ_ _) (tensorator S.tensor _ _ _ _ ≪≫
      S.tensorHomIso (λ_ _) (Iso.refl _))
  exact hv.of_legsComm_iso r t (hA.pasteNat ((legsComm_cellAtTensor_comp γ δ x y).pasteNat hC))
    (LegsComm.pasteNat hN (hM.pasteNat hP))

/-- The inverse of a tensor of squares is the tensor of the inverses. -/
theorem tensorNat_symm' {p p' q q' r r' t t' : M} {u : p ⟶ p'} {v : q ⟶ q'} {x : p ⟶ q}
    {x' : p' ⟶ q'} {w : r ⟶ r'} {z : t ⟶ t'} {y : r ⟶ t} {y' : r' ⟶ t'}
    (σ : u ≫ x' ≅ x ≫ v) (τ : w ≫ y' ≅ y ≫ z) :
    (S.tensorNat σ τ).symm = S.tensorNat σ.symm τ.symm := by
  ext
  simp [TensorAssociator.tensorNat, TensorAssociator.tensorHomIso]

/-- The tensor of two inverted identity squares is the inverted identity square of the tensor, up
to the unit comparisons of the legs. -/
theorem legsComm_tensorNat_idNat_symm {p p' q q' : M} (f : p ⟶ p') (g : q ⟶ q') :
    LegsComm (S.tensorNat (idNat f).symm (idNat g).symm) (idNat (S.tensorHom f g)).symm
      (S.tensorIdIso p q).hom (S.tensorIdIso p' q').hom :=
  LegsComm.of_squareComm_symm (by
    rw [tensorNat_symm']
    exact S.tensorIdIso_squareComm)

/-- The associativity square at identities is the inverted identity square of the associator, up
to the unit comparisons of the legs. -/
theorem legsComm_assocNat_id (x y z : M) :
    LegsComm (S.assocNat (𝟙 x) (𝟙 y) (𝟙 z)) (idNat (S.assocApp x y z)).symm
      (S.tensor.map₂ ((S.tensorIdIso x y).hom ×ₘ 𝟙 (𝟙 z)) ≫ (S.tensorIdIso _ z).hom)
      (S.tensor.map₂ (𝟙 (𝟙 x) ×ₘ (S.tensorIdIso y z).hom) ≫ (S.tensorIdIso x _).hom) := by
  have h := legsComm_naturality_id S.associator.hom ((x, y), z)
  have hr : ((tensorRightAssoc S.tensor).mapId ((x, y), z)).hom =
      S.tensor.map₂ (𝟙 (𝟙 x) ×ₘ (S.tensorIdIso y z).hom) ≫ (S.tensorIdIso x _).hom := by
    show _ ≫ _ = _
    exact ((congrArg (· ≫ _)
      ((((Pseudofunctor.id M).prod S.tensor).comp S.tensor).map₂_id _))).trans
        ((Category.id_comp _).trans rfl)
  rw [hr] at h
  exact h

/-- The cell over an identity is the inverted identity square, up to the unit comparisons of the
legs. -/
theorem legsComm_idCell (h : BraidFamily S a) (x : M) :
    LegsComm (idCell h x) (idNat (h x)).symm (S.tensorIdIso a x).hom (S.tensorIdIso x a).hom := by
  simp [LegsComm, idCell, idNat]

/-- The cells over an identity are monoidal. -/
theorem cellMonoidal_idCell (R : ∀ x y, MonoidalityCell S h x y) :
    CellMonoidal R R (idCell h) := by
  intro x y
  have hi := legsComm_cellAtTensor (idCell h) x y
  have hi' := LegsComm.inv (S.tensorHomIso (Iso.refl _) (S.tensorIdIso x y).symm)
    (S.tensorHomIso (S.tensorIdIso x y).symm (Iso.refl _)) hi
  have hid := hi'.comp (legsComm_idCell h (S.tensorObj x y))
  have hx := LegsComm.comp (S.tensorNat_legs (legsComm_idCell h x)
    (show LegsComm (idNat (𝟙 y)) (idNat (𝟙 y)).symm (𝟙 _) (𝟙 _) by
      simp [LegsComm, idNat, unitors_equal, unitors_inv_equal]))
    (legsComm_tensorNat_idNat_symm (h x) (𝟙 y))
  have hy := LegsComm.comp (S.tensorNat_legs
    (show LegsComm (idNat (𝟙 x)) (idNat (𝟙 x)).symm (𝟙 _) (𝟙 _) by
      simp [LegsComm, idNat, unitors_equal, unitors_inv_equal]) (legsComm_idCell h y))
    (legsComm_tensorNat_idNat_symm (𝟙 x) (h y))
  have h₁ := (legsComm_assocNat_id (S := S) a x y).pasteNat
    (hid.pasteNat (legsComm_assocNat_id (S := S) x y a))
  have h₂ := hx.pasteNat ((legsComm_assocNat_id (S := S) x a y).pasteNat hy)
  rw [pasteNat_idNat_symm, pasteNat_idNat_symm] at h₁ h₂
  have h₀ : SquareComm (idNat (S.assocApp a x y ≫ h (S.tensorObj x y) ≫ S.assocApp x y a)).symm
      (idNat (S.tensorHom (h x) (𝟙 y) ≫ S.assocApp x a y ≫ S.tensorHom (𝟙 x) (h y))).symm
      (R x y).hom (R x y).hom := by
    unfold SquareComm
    simp [idNat]
  let s : S.tensorHom (S.tensorHom (𝟙 a) (𝟙 x)) (𝟙 y) ≅ 𝟙 _ :=
    S.tensorHomIso (S.tensorIdIso a x) (Iso.refl _) ≪≫ S.tensorIdIso _ y
  let t : S.tensorHom (𝟙 x) (S.tensorHom (𝟙 y) (𝟙 a)) ≅ 𝟙 _ :=
    S.tensorHomIso (Iso.refl _) (S.tensorIdIso y a) ≪≫ S.tensorIdIso x _
  exact h₀.of_legsComm_iso s.symm t.symm (LegsComm.inv s t h₁) (LegsComm.inv s t h₂)

section Compatible

variable {a''' : M} {h''' : BraidFamily S a'''}

/-- The unit comparison of `- ⊗ x`. -/
theorem tensorRightBy_mapId (x a : M) :
    ((tensorRightBy S x).mapId a).hom = (S.tensorIdIso a x).hom := by
  show S.tensor.map₂ _ ≫ (S.tensor.mapId (a, x)).hom = _
  erw [S.tensor.map₂_id]
  exact Category.id_comp _

/-- The unit comparison of `x ⊗ -`. -/
theorem tensorLeftBy_mapId (x a : M) :
    ((tensorLeftBy S x).mapId a).hom = (S.tensorIdIso x a).hom := by
  show S.tensor.map₂ _ ≫ (S.tensor.mapId (x, a)).hom = _
  erw [S.tensor.map₂_id]
  exact Category.id_comp _

/-- Squares pasted along ends are associative up to the associators of the legs. -/
theorem legsComm_sqVPaste_assoc {p q r t p' q' r' t' : M} {u : p ⟶ q} {v : q ⟶ r} {w : r ⟶ t}
    {u' : p' ⟶ q'} {v' : q' ⟶ r'} {w' : r' ⟶ t'} {x : p ⟶ p'} {y : q ⟶ q'} {z : r ⟶ r'}
    {o : t ⟶ t'} (σ : u ≫ y ≅ x ≫ u') (τ : v ≫ z ≅ y ≫ v') (υ : w ≫ o ≅ z ≫ w') :
    LegsComm (sqVPaste (sqVPaste σ τ) υ) (sqVPaste σ (sqVPaste τ υ)) (α_ u v w).hom
      (α_ u' v' w').hom := by
  unfold LegsComm
  simp only [Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- An inverted identity square pasted before a square is the square, up to a unitor. -/
theorem legsComm_idNat_symm_sqVPaste {p q p' q' : M} {u : p ⟶ q} {u' : p' ⟶ q'} {x : p ⟶ p'}
    {y : q ⟶ q'} (σ : u ≫ y ≅ x ≫ u') :
    LegsComm (sqVPaste (idNat x).symm σ) σ (λ_ u).hom (λ_ u').hom := by
  unfold LegsComm
  simp only [Bicategory.sqVPaste, idNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- An inverted identity square pasted after a square is the square, up to a unitor. -/
theorem legsComm_sqVPaste_idNat_symm {p q p' q' : M} {u : p ⟶ q} {u' : p' ⟶ q'} {x : p ⟶ p'}
    {y : q ⟶ q'} (σ : u ≫ y ≅ x ≫ u') :
    LegsComm (sqVPaste σ (idNat y).symm) σ (ρ_ u).hom (ρ_ u').hom := by
  unfold LegsComm
  simp only [Bicategory.sqVPaste, idNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- Compatible 2-morphisms are closed under horizontal composition. -/
theorem CellCompatible.compCell {f f₂ : a ⟶ a'} {g g₂ : a' ⟶ a''} {γ : CellOver S h h' f}
    {γ₂ : CellOver S h h' f₂} {δ : CellOver S h' h'' g} {δ₂ : CellOver S h' h'' g₂}
    {η : f ⟶ f₂} {θ : g ⟶ g₂} (hη : CellCompatible γ γ₂ η) (hθ : CellCompatible δ δ₂ θ) :
    CellCompatible (HigherFusion.compCell γ δ) (HigherFusion.compCell γ₂ δ₂)
      (η ▷ g ≫ f₂ ◁ θ) := by
  intro x
  have h₁ : LegsComm (γ x) (γ₂ x) (rightMap₂ η x) (leftMap₂ x η) := hη x
  have h₂ : LegsComm (δ x) (δ₂ x) (rightMap₂ θ x) (leftMap₂ x θ) := hθ x
  have h₃ := ((LegsComm.inv (rightComp f g x).symm (leftComp x f g).symm
    (legsComm_sqVPaste_compCell γ δ x)).comp (h₁.sqVPaste h₂)).comp
        (legsComm_sqVPaste_compCell γ₂ δ₂ x)
  show LegsComm _ _ ((tensorRightBy S x).map₂ _) ((tensorLeftBy S x).map₂ _)
  rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_whisker_left]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  simp only [Category.assoc] at h₃
  exact h₃

/-- The associator is compatible with the cells over the two bracketings. -/
theorem cellCompatible_associator {f : a ⟶ a'} {g : a' ⟶ a''} {k : a'' ⟶ a'''}
    (γ : CellOver S h h' f) (δ : CellOver S h' h'' g) (ε : CellOver S h'' h''' k) :
    CellCompatible (HigherFusion.compCell (HigherFusion.compCell γ δ) ε)
      (HigherFusion.compCell γ (HigherFusion.compCell δ ε)) (α_ f g k).hom := by
  intro x
  have h₁ := LegsComm.inv (rightComp (f ≫ g) k x).symm (leftComp x (f ≫ g) k).symm
    (legsComm_sqVPaste_compCell (HigherFusion.compCell γ δ) ε x)
  have h₂ := LegsComm.inv (rightComp f g x).symm (leftComp x f g).symm
      (legsComm_sqVPaste_compCell γ δ x)
  have h₃ := (((h₁.comp (h₂.sqVPaste (LegsComm.refl (ε x)))).comp
    (legsComm_sqVPaste_assoc (γ x) (δ x) (ε x))).comp
    ((LegsComm.refl (γ x)).sqVPaste (legsComm_sqVPaste_compCell δ ε x))).comp
    (legsComm_sqVPaste_compCell γ (HigherFusion.compCell δ ε) x)
  show LegsComm _ _ ((tensorRightBy S x).map₂ _) ((tensorLeftBy S x).map₂ _)
  rw [Pseudofunctor.map₂_associator, Pseudofunctor.map₂_associator]
  simp only [Category.assoc, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
    at h₃
  exact h₃

/-- The left unitor is compatible with the cells. -/
theorem cellCompatible_leftUnitor {f : a ⟶ a'} (γ : CellOver S h h' f) :
    CellCompatible (HigherFusion.compCell (idCell h) γ) γ (λ_ f).hom := by
  intro x
  have h₁ := LegsComm.inv (rightComp (𝟙 a) f x).symm (leftComp x (𝟙 a) f).symm
    (legsComm_sqVPaste_compCell (idCell h) γ x)
  have h₃ := (h₁.comp ((legsComm_idCell h x).sqVPaste (LegsComm.refl (γ x)))).comp
    (legsComm_idNat_symm_sqVPaste (γ x))
  show LegsComm _ _ ((tensorRightBy S x).map₂ _) ((tensorLeftBy S x).map₂ _)
  rw [Pseudofunctor.map₂_left_unitor, Pseudofunctor.map₂_left_unitor, tensorRightBy_mapId,
    tensorLeftBy_mapId]
  simp only [Category.assoc, whiskerLeft_id, Category.comp_id] at h₃
  exact h₃

/-- The right unitor is compatible with the cells. -/
theorem cellCompatible_rightUnitor {f : a ⟶ a'} (γ : CellOver S h h' f) :
    CellCompatible (HigherFusion.compCell γ (idCell h')) γ (ρ_ f).hom := by
  intro x
  have h₁ := LegsComm.inv (rightComp f (𝟙 a') x).symm (leftComp x f (𝟙 a')).symm
    (legsComm_sqVPaste_compCell γ (idCell h') x)
  have h₃ := (h₁.comp ((LegsComm.refl (γ x)).sqVPaste (legsComm_idCell h' x))).comp
    (legsComm_sqVPaste_idNat_symm (γ x))
  show LegsComm _ _ ((tensorRightBy S x).map₂ _) ((tensorLeftBy S x).map₂ _)
  rw [Pseudofunctor.map₂_right_unitor, Pseudofunctor.map₂_right_unitor, tensorRightBy_mapId,
    tensorLeftBy_mapId]
  simp only [Category.assoc, id_whiskerRight, Category.id_comp] at h₃
  exact h₃

/-- The inverse of a compatible invertible 2-morphism is compatible. -/
theorem CellCompatible.symm {f g : a ⟶ a'} {γ : CellOver S h h' f} {δ : CellOver S h h' g}
    {e : f ≅ g} (he : CellCompatible γ δ e.hom) : CellCompatible δ γ e.inv := fun x =>
  LegsComm.inv ((tensorRightBy S x).map₂Iso e) ((tensorLeftBy S x).map₂Iso e) (he x)

end Compatible

section Retract

variable {f f' : a ⟶ a'} {γ : CellOver S h h' f} {i : f' ⟶ f} {r : f ⟶ f'}

/-- The modification law is transported along 2-cells between the legs the first of which has a
section. -/
theorem SquareComm.of_legsComm_section {p q p' q' : M} {u u₂ : p ⟶ p'} {v v₂ : q ⟶ q'}
    {x y : p ⟶ q} {x' y' : p' ⟶ q'} {n₁ : u ≫ x' ≅ x ≫ v} {n₂ : u ≫ y' ≅ y ≫ v}
    {m₁ : u₂ ≫ x' ≅ x ≫ v₂} {m₂ : u₂ ≫ y' ≅ y ≫ v₂} {s : u ⟶ u₂} {t : v ⟶ v₂} {j : u₂ ⟶ u}
    (hj : j ≫ s = 𝟙 u₂) (h₁ : LegsComm n₁ m₁ s t) (h₂ : LegsComm n₂ m₂ s t) {σ : x ⟶ y}
    {σ' : x' ⟶ y'} (hσ : SquareComm n₁ n₂ σ σ') : SquareComm m₁ m₂ σ σ' := by
  unfold SquareComm LegsComm at *
  have e : s ▷ x' ≫ u₂ ◁ σ' ≫ m₂.hom = s ▷ x' ≫ m₁.hom ≫ σ ▷ v₂ := by
    rw [← whisker_exchange_assoc, h₂, reassoc_of% h₁, reassoc_of% hσ, whisker_exchange]
  simpa [← comp_whiskerRight_assoc, hj] using congrArg (j ▷ x' ≫ ·) e

/-- Tensoring with an identity on the right respects composites of 2-morphisms. -/
theorem rightMap₂_comp {p q : M} {u v w' : p ⟶ q} (η : u ⟶ v) (θ : v ⟶ w') (x : M) :
    rightMap₂ (S := S) (η ≫ θ) x = rightMap₂ η x ≫ rightMap₂ θ x :=
  (tensorRightBy S x).map₂_comp η θ

/-- Tensoring with an identity on the left respects composites of 2-morphisms. -/
theorem leftMap₂_comp {p q : M} {u v w' : p ⟶ q} (η : u ⟶ v) (θ : v ⟶ w') (x : M) :
    leftMap₂ (S := S) x (η ≫ θ) = leftMap₂ x η ≫ leftMap₂ x θ :=
  (tensorLeftBy S x).map₂_comp η θ

/-- Tensoring with an identity on the right respects identity 2-morphisms. -/
theorem rightMap₂_id {p q : M} (u : p ⟶ q) (x : M) :
    rightMap₂ (S := S) (𝟙 u) x = 𝟙 _ :=
  (tensorRightBy S x).map₂_id u

/-- Tensoring with an identity on the left respects identity 2-morphisms. -/
theorem leftMap₂_id {p q : M} (u : p ⟶ q) (x : M) :
    leftMap₂ (S := S) x (𝟙 u) = 𝟙 _ :=
  (tensorLeftBy S x).map₂_id u

/-- The cells over a retract of a 1-morphism whose idempotent is compatible with the cells. -/
def retractCell (γ : CellOver S h h' f) (hir : i ≫ r = 𝟙 f')
    (he : CellCompatible γ γ (r ≫ i)) : CellOver S h h' f' := fun x =>
{ hom := rightMap₂ i x ▷ h' x ≫ (γ x).hom ≫ h x ◁ leftMap₂ x r
  inv := h x ◁ leftMap₂ x i ≫ (γ x).inv ≫ rightMap₂ r x ▷ h' x
  hom_inv_id := by
    have h₁ : (γ x).hom ≫ h x ◁ leftMap₂ x (r ≫ i) =
        rightMap₂ (r ≫ i) x ▷ h' x ≫ (γ x).hom := (he x).symm
    simp only [leftMap₂_comp, rightMap₂_comp, whiskerLeft_comp,
      comp_whiskerRight, Category.assoc] at h₁ ⊢
    rw [reassoc_of% h₁, Iso.hom_inv_id_assoc]
    simp [← comp_whiskerRight, ← rightMap₂_comp, hir, rightMap₂_id]
  inv_hom_id := by
    have h₁ : rightMap₂ (r ≫ i) x ▷ h' x ≫ (γ x).hom =
        (γ x).hom ≫ h x ◁ leftMap₂ x (r ≫ i) := he x
    simp only [leftMap₂_comp, rightMap₂_comp, whiskerLeft_comp,
      comp_whiskerRight, Category.assoc] at h₁ ⊢
    rw [reassoc_of% h₁, Iso.inv_hom_id_assoc]
    simp [← whiskerLeft_comp, ← leftMap₂_comp, hir, leftMap₂_id] }

variable (hir : i ≫ r = 𝟙 f') (he : CellCompatible γ γ (r ≫ i))

include hir in
/-- The retraction is compatible with the cells over a retract. -/
theorem cellCompatible_retraction : CellCompatible γ (retractCell γ hir he) r := by
  intro x
  have h₁ : rightMap₂ (r ≫ i) x ▷ h' x ≫ (γ x).hom =
      (γ x).hom ≫ h x ◁ leftMap₂ x (r ≫ i) := he x
  simp only [retractCell, leftMap₂_comp, rightMap₂_comp, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc] at h₁ ⊢
  rw [reassoc_of% h₁]
  simp [← whiskerLeft_comp, ← leftMap₂_comp, hir, leftMap₂_id]

include hir in
/-- The section is compatible with the cells over a retract. -/
theorem cellCompatible_section : CellCompatible (retractCell γ hir he) γ i := by
  intro x
  have h₁ : rightMap₂ (r ≫ i) x ▷ h' x ≫ (γ x).hom =
      (γ x).hom ≫ h x ◁ leftMap₂ x (r ≫ i) := he x
  simp only [retractCell, leftMap₂_comp, rightMap₂_comp, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc] at h₁ ⊢
  rw [← h₁]
  simp [← comp_whiskerRight_assoc, ← rightMap₂_comp, reassoc_of% hir]

/-- The cells over a retract are natural. -/
theorem CellNatural.retractCell (hγ : CellNatural n n' γ) :
    CellNatural n n' (FarTopology.Fusion.retractCell γ hir he) := by
  intro x x' g
  show SquareComm (pasteNat (S.tensorInterchange f' g).symm (n' g))
    (pasteNat (n g) (S.tensorInterchange g f')) (FarTopology.Fusion.retractCell γ hir he x).hom
    (FarTopology.Fusion.retractCell γ hir he x').hom
  have h₁ : SquareComm (pasteNat (S.tensorInterchange f g).symm (n' g))
      (pasteNat (n g) (S.tensorInterchange g f)) (γ x).hom (γ x').hom := hγ g
  have hi : SquareComm (S.tensorInterchange f' g).symm (S.tensorInterchange f g).symm
      (rightMap₂ i x) (rightMap₂ i x') := by
    rw [tensorInterchange_symm_eq, tensorInterchange_symm_eq]
    exact S.tensorNat_squareComm (by simp [SquareComm, idNat]) (SquareComm.refl _)
  have hr : SquareComm (S.tensorInterchange g f) (S.tensorInterchange g f')
      (leftMap₂ x r) (leftMap₂ x' r) := by
    rw [tensorInterchange_eq, tensorInterchange_eq]
    exact S.tensorNat_squareComm (SquareComm.refl _) (by simp [SquareComm, idNat])
  exact (hi.whiskerRight (n' g)).comp (h₁.comp (hr.whiskerLeft (n g)))

/-- The cells over a retract are monoidal. -/
theorem CellMonoidal.retractCell {R : ∀ x y, MonoidalityCell S h x y}
    {R' : ∀ x y, MonoidalityCell S h' x y} (hγ : CellMonoidal R R' γ) :
    CellMonoidal R R' (FarTopology.Fusion.retractCell γ hir he) := by
  intro x y
  have hc : ∀ z, LegsComm (γ z) (FarTopology.Fusion.retractCell γ hir he z) (rightMap₂ r z)
      (leftMap₂ z r) := cellCompatible_retraction hir he
  have ht : LegsComm (cellAtTensor γ x y) (cellAtTensor
      (FarTopology.Fusion.retractCell γ hir he) x y)
      (S.tensor.map₂ (r ×ₘ S.tensor.map₂ (𝟙 (𝟙 x) ×ₘ 𝟙 (𝟙 y))))
      (S.tensor.map₂ (S.tensor.map₂ (𝟙 (𝟙 x) ×ₘ 𝟙 (𝟙 y)) ×ₘ r)) := by
    convert (((LegsComm.inv (S.tensorHomIso (Iso.refl _) (S.tensorIdIso x y).symm)
      (S.tensorHomIso (S.tensorIdIso x y).symm (Iso.refl _))
      (legsComm_cellAtTensor γ x y)).comp (hc (S.tensorObj x y))).comp
      (legsComm_cellAtTensor (FarTopology.Fusion.retractCell γ hir he) x y)) using 1
    · show _ = (S.tensor.map₂ (𝟙 f ×ₘ (S.tensorIdIso x y).hom) ≫
        S.tensor.map₂ (r ×ₘ 𝟙 (𝟙 (S.tensorObj x y)))) ≫
          (S.tensorHomIso (Iso.refl f') (S.tensorIdIso x y).symm).hom
      rw [TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_hom]
      rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
      have e : S.tensor.map₂ (𝟙 (𝟙 x) ×ₘ 𝟙 (𝟙 y)) = 𝟙 (S.tensorHom (𝟙 x) (𝟙 y)) :=
        S.tensor.map₂_id _
      exact congrArg S.tensor.map₂ (Prod.ext (by simp) (by simp [e]))
    · show _ = (S.tensor.map₂ ((S.tensorIdIso x y).hom ×ₘ 𝟙 f) ≫
        S.tensor.map₂ (𝟙 (𝟙 (S.tensorObj x y)) ×ₘ r)) ≫
          (S.tensorHomIso (S.tensorIdIso x y).symm (Iso.refl f')).hom
      rw [TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_hom]
      rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
      have e : S.tensor.map₂ (𝟙 (𝟙 x) ×ₘ 𝟙 (𝟙 y)) = 𝟙 (S.tensorHom (𝟙 x) (𝟙 y)) :=
        S.tensor.map₂_id _
      exact congrArg S.tensor.map₂ (Prod.ext (by simp [e]) (by simp))
  refine SquareComm.of_legsComm_section (j := S.tensor.map₂
      (S.tensor.map₂ (i ×ₘ 𝟙 (𝟙 x)) ×ₘ 𝟙 (𝟙 y))) ?_
    ((S.assocNat_legsComm r (𝟙 _) (𝟙 _)).pasteNat
      (ht.pasteNat (S.assocNat_legsComm (𝟙 _) (𝟙 _) r)))
    (LegsComm.pasteNat (S.tensorNat_legs (hc x) (LegsComm.idNat (𝟙 (𝟙 y))))
      (LegsComm.pasteNat (S.assocNat_legsComm (𝟙 _) r (𝟙 _))
        (S.tensorNat_legs (LegsComm.idNat (𝟙 (𝟙 x))) (hc y))))
    (hγ x y)
  rw [← PrelaxFunctor.map₂_comp]
  have e : (S.tensor.map₂ (i ×ₘ 𝟙 (𝟙 x)) : S.tensorHom f' (𝟙 x) ⟶ S.tensorHom f (𝟙 x)) ≫
      rightMap₂ r x = 𝟙 _ := by
    refine (rightMap₂_comp i r x).symm.trans ?_
    rw [hir, rightMap₂_id]
  exact (congrArg S.tensor.map₂ (show _ = 𝟙 (S.tensorHom f' (𝟙 x) ×ₘ 𝟙 y) from
    Prod.ext e (Category.comp_id _))).trans (S.tensor.map₂_id _)

end Retract

end FarTopology.Fusion

end
