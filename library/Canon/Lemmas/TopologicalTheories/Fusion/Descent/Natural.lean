import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.HigherFusion.FusionTwo.SyllepticCentre
import Canon.Lemmas.Bicategory.OverPasting
import Canon.Lemmas.TopologicalTheories.Fusion.Descent.Squares
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.CrossNatural
import Canon.Lemmas.HigherFusion.FusionTwo.HalfBraidingNatural.BraidingCell

/-!
# Naturality of a trivialised double braiding under a central homomorphism

The braiding at `(𝟙, g)` lies under the square of the half-braiding at `g`, and the braiding at
`(g, 𝟙)` under the cell of the central homomorphism over `g`. So a trivialisation of the double
braiding that commutes with their pastings commutes with the naturality of the double braiding.

## Main results

* `FarTopology.Fusion.Descent.overCell_bNat_right`, `overCell_bNat_left`.
* `FarTopology.Fusion.Descent.overCell_natural`: the two sides of the naturality law.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod
open HigherFusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData

noncomputable section

namespace FarTopology.Fusion.Descent

section Cross

variable {M : Type u₂} [Bicategory.{w₂, v₂} M] {S : TensorAssociator M} {a a' x x' : M}
  {h : BraidFamily S a} {h' : BraidFamily S a'}

/-- An identity cell is a unit square, its legs read through the unit comparisons. -/
theorem legsComm_idCell (x : M) :
    LegsComm (idCell h x) (Bicategory.unitSquare (h x)) (S.tensorIdIso a x).hom
      (S.tensorIdIso x a).hom := by
  simp [LegsComm, idCell, Bicategory.unitSquare]

/-- A square pasted with a unit square below is the square. -/
theorem legsComm_sqVPaste_unit {p q p' q' : M} {u : p ⟶ q} {v : p' ⟶ q'} {e : p ⟶ p'}
    {e' : q ⟶ q'} (n : u ≫ e' ≅ e ≫ v) :
    LegsComm (Bicategory.sqVPaste n (Bicategory.unitSquare e')) n (ρ_ u).hom (ρ_ v).hom := by
  simp only [LegsComm, Bicategory.sqVPaste, Bicategory.unitSquare, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- A square pasted with a unit square above is the square. -/
theorem legsComm_unit_sqVPaste {p q p' q' : M} {u : p ⟶ q} {v : p' ⟶ q'} {e : p ⟶ p'}
    {e' : q ⟶ q'} (n : u ≫ e' ≅ e ≫ v) :
    LegsComm (Bicategory.sqVPaste (Bicategory.unitSquare e) n) n (λ_ u).hom (λ_ v).hom := by
  simp only [LegsComm, Bicategory.sqVPaste, Bicategory.unitSquare, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The merging of `p`, then a unit, through an isomorphism with a unit. -/
theorem merge_right {A B A' B' : M} {p : A ⟶ A'} {q : B ⟶ B'} {i : A' ⟶ A'} {j : B' ⟶ B'}
    (ei : i ≅ 𝟙 A') (ej : j ≅ 𝟙 B') :
    (tensorator S.tensor p i q j).inv ≫
        S.tensorHom p q ◁ (S.tensor.map₂ (ei.hom ×ₘ ej.hom) ≫ (S.tensorIdIso A' B').hom) ≫
        (ρ_ (S.tensorHom p q)).hom =
      S.tensor.map₂ ((p ◁ ei.hom ≫ (ρ_ p).hom) ×ₘ (q ◁ ej.hom ≫ (ρ_ q).hom)) := by
  have h := S.tensor.map₂_right_unitor (p ×ₘ q : (A, B) ⟶ (A', B'))
  have h' := S.tensor.map₂_whisker_left (p ×ₘ q : (A, B) ⟶ (A', B'))
    (show (i ×ₘ j : (A', B') ⟶ (A', B')) ⟶ (𝟙 A' ×ₘ 𝟙 B') from ei.hom ×ₘ ej.hom)
  change _ = S.tensor.map₂ ((((p ×ₘ q : (A, B) ⟶ (A', B')) ◁
    (show (i ×ₘ j : (A', B') ⟶ (A', B')) ⟶ (𝟙 A' ×ₘ 𝟙 B') from ei.hom ×ₘ ej.hom))) ≫
      (ρ_ (p ×ₘ q : (A, B) ⟶ (A', B'))).hom)
  rw [S.tensor.map₂_comp, h, h']
  simp [TensorAssociator.tensorIdIso, TensorAssociator.tensorHom]
  rfl

/-- The merging of a unit, then `p`, through an isomorphism with a unit. -/
theorem merge_left {A B A' B' : M} {p : A ⟶ A'} {q : B ⟶ B'} {i : A ⟶ A} {j : B ⟶ B}
    (ei : i ≅ 𝟙 A) (ej : j ≅ 𝟙 B) :
    (tensorator S.tensor i p j q).inv ≫
        (S.tensor.map₂ (ei.hom ×ₘ ej.hom) ≫ (S.tensorIdIso A B).hom) ▷ S.tensorHom p q ≫
        (λ_ (S.tensorHom p q)).hom =
      S.tensor.map₂ ((ei.hom ▷ p ≫ (λ_ p).hom) ×ₘ (ej.hom ▷ q ≫ (λ_ q).hom)) := by
  have h := S.tensor.map₂_left_unitor (p ×ₘ q : (A, B) ⟶ (A', B'))
  have h' := S.tensor.map₂_whisker_right
    (show (i ×ₘ j : (A, B) ⟶ (A, B)) ⟶ (𝟙 A ×ₘ 𝟙 B) from ei.hom ×ₘ ej.hom)
    (p ×ₘ q : (A, B) ⟶ (A', B'))
  change _ = S.tensor.map₂ (((show (i ×ₘ j : (A, B) ⟶ (A, B)) ⟶ (𝟙 A ×ₘ 𝟙 B) from
    ei.hom ×ₘ ej.hom) ▷ (p ×ₘ q : (A, B) ⟶ (A', B'))) ≫
      (λ_ (p ×ₘ q : (A, B) ⟶ (A', B'))).hom)
  rw [S.tensor.map₂_comp, h, h']
  simp [TensorAssociator.tensorIdIso, TensorAssociator.tensorHom]
  rfl

/-- A crossing of an endomorphism that is an identity of the centre is a naturality square. -/
theorem legsComm_crossSquare_unit {n : FamilySquares S h} {i : a ⟶ a} (γ : CellOver S h h i)
    (ei : i ≅ 𝟙 a) (hei : CellCompatible γ (idCell h) ei.hom) (g : x ⟶ x') :
    LegsComm (crossSquare n γ g) (n g) (S.tensorHomIso ei (Iso.refl g)).hom
      (S.tensorHomIso (Iso.refl g) ei).hom := by
  have h₁ := (LegsComm.refl (n g)).sqVPaste
    (LegsComm.comp (show LegsComm (γ x') (idCell h x') (rightMap₂ ei.hom x')
      (leftMap₂ x' ei.hom) from hei x') (legsComm_idCell x'))
  have h₂ := (legsComm_crossSquare n γ g).comp (h₁.comp (legsComm_sqVPaste_unit (n g)))
  refine h₂.of_eq ?_ ?_
  · have e := merge_right (S := S) (p := 𝟙 a) (q := g) ei (Iso.refl (𝟙 x'))
    simp only [Iso.refl_hom, whiskerLeft_id, Category.id_comp] at e
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, id_whiskerRight, Category.id_comp]
    erw [e]
    simp [TensorAssociator.tensorHomIso, ← PrelaxFunctor.map₂_comp, unitors_inv_equal]
  · have e := merge_right (S := S) (p := g) (q := 𝟙 a) (Iso.refl (𝟙 x')) ei
    simp only [Iso.refl_hom, whiskerLeft_id, Category.id_comp] at e
    simp only [Iso.trans_inv, Category.assoc, id_whiskerRight, Category.id_comp]
    erw [e]
    simp [TensorAssociator.tensorHomIso, ← PrelaxFunctor.map₂_comp, unitors_inv_equal]

end Cross

section Passed

variable {M : Type u₂} [Bicategory.{w₂, v₂} M] {C : MonoidalBicategory M} {b b' x : M}

/-- A crossing past an endomorphism that is an identity is the cell. -/
theorem legsComm_crossSquare_passed (k : TwoHalfBraiding C b)
    {k' : BraidFamily C.toTensorAssociator b'} {f : b ⟶ b'}
    (γ : CellOver C.toTensorAssociator k.app k' f) {i : x ⟶ x} (ei : i ≅ 𝟙 x) :
    LegsComm (crossSquare k.squares γ i) (γ x) (C.tensorHomIso (Iso.refl f) ei).hom
      (C.tensorHomIso ei (Iso.refl f)).hom := by
  have e₁ : ((tensorLeftBy C.toTensorAssociator b).mapId x).hom = (C.tensorIdIso b x).hom := by
    change C.tensor.map₂ (𝟙 _) ≫ _ = _
    rw [C.tensor.map₂_id]
    exact Category.id_comp _
  have e₂ : ((tensorRightBy C.toTensorAssociator b).mapId x).hom = (C.tensorIdIso x b).hom := by
    change C.tensor.map₂ (𝟙 _) ≫ _ = _
    rw [C.tensor.map₂_id]
    exact Category.id_comp _
  have h₀' := legsComm_naturality_id k.braid x
  rw [e₁, e₂] at h₀'
  have h₀ : LegsComm (k.squares (𝟙 x)) (Bicategory.unitSquare (k.app x))
      (C.tensorIdIso b x).hom (C.tensorIdIso x b).hom := h₀'
  have hn : LegsComm (k.squares i) (k.squares (𝟙 x)) (C.tensor.map₂ (𝟙 (𝟙 b) ×ₘ ei.hom))
      (C.tensor.map₂ (ei.hom ×ₘ 𝟙 (𝟙 b))) :=
    k.braid.naturality_naturality ei.hom
  have h₁ := (hn.comp h₀).sqVPaste (LegsComm.refl (γ x))
  have h₂ := (legsComm_crossSquare k.squares γ i).comp
    (h₁.comp (legsComm_unit_sqVPaste (γ x)))
  refine h₂.of_eq ?_ ?_
  · have e := merge_left (S := C.toTensorAssociator) (p := f) (q := 𝟙 x) (Iso.refl (𝟙 b)) ei
    simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp] at e
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, whiskerLeft_id, Category.comp_id]
    erw [e]
    simp [TensorAssociator.tensorHomIso, ← PrelaxFunctor.map₂_comp, unitors_equal]
  · have e := merge_left (S := C.toTensorAssociator) (p := 𝟙 x) (q := f) ei (Iso.refl (𝟙 b))
    simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp] at e
    simp only [Iso.trans_inv, Category.assoc, whiskerLeft_id, Category.comp_id]
    erw [e]
    simp [TensorAssociator.tensorHomIso, ← PrelaxFunctor.map₂_comp, unitors_equal]

end Passed

/-- An equation between pastings through an image of a cell is a law of cells over cells. -/
theorem overCell_of_pasteNat {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂}
    [Bicategory.{w₂, v₂} D] {F : A ⥤ᵖ D} {z₀ z₁ z₁' z₂ : D} {X₀ X₁ X₁' X₂ : A}
    {e₀ : z₀ ⟶ F.obj X₀} {e₁ : z₁ ⟶ F.obj X₁} {e₁' : z₁' ⟶ F.obj X₁'} {e₂ : z₂ ⟶ F.obj X₂}
    {u₁ : z₀ ⟶ z₁} {u₂ : z₁ ⟶ z₂} {v₁ : z₀ ⟶ z₁'} {v₂ : z₁' ⟶ z₂} {p₁ : X₀ ⟶ X₁}
    {p₂ : X₁ ⟶ X₂} {q₁ : X₀ ⟶ X₁'} {q₂ : X₁' ⟶ X₂} {a₁ : u₁ ≫ e₁ ≅ e₀ ≫ F.map p₁}
    {a₂ : u₂ ≫ e₂ ≅ e₁ ≫ F.map p₂} {b₁ : v₁ ≫ e₁' ≅ e₀ ≫ F.map q₁}
    {b₂ : v₂ ≫ e₂ ≅ e₁' ≫ F.map q₂} {R : u₁ ≫ u₂ ≅ v₁ ≫ v₂} {T : p₁ ≫ p₂ ≅ q₁ ≫ q₂}
    (h : u₁ ◁ a₂.hom ≫ (pasteNat a₁ (F.mapSquare T)).hom =
      (pasteNat R b₂).hom ≫ b₁.hom ▷ F.map q₂) :
    F.OverCell (F.compOver a₁ a₂) (F.compOver b₁ b₂) R.hom T.hom := by
  have h' := congrArg (fun t => (α_ u₁ u₂ e₂).hom ≫ t ≫ (α_ e₀ (F.map q₁) (F.map q₂)).hom ≫
    e₀ ◁ (F.mapComp q₁ q₂).inv) h
  simp [pasteNat, Pseudofunctor.mapSquare] at h'
  simpa [Pseudofunctor.OverCell, LegsComm, Pseudofunctor.compOver, Bicategory.sqVPaste] using
      h'.symm

/-- A cell over a cell, conjugated by cells over identities on two of its sides. -/
theorem overCell_conj {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂}
    [Bicategory.{w₂, v₂} D] {F : A ⥤ᵖ D} {z₀ z₁ z₁' z₂ : D} {X₀ X₁ X₁' X₂ : A}
    {e₀ : z₀ ⟶ F.obj X₀} {e₁ : z₁ ⟶ F.obj X₁} {e₁' : z₁' ⟶ F.obj X₁'} {e₂ : z₂ ⟶ F.obj X₂}
    {u₁ u₁' : z₀ ⟶ z₁} {u₂ : z₁ ⟶ z₂} {v₁ : z₀ ⟶ z₁'} {v₂ v₂' : z₁' ⟶ z₂} {p₁ : X₀ ⟶ X₁}
    {p₂ : X₁ ⟶ X₂} {q₁ : X₀ ⟶ X₁'} {q₂ : X₁' ⟶ X₂} {a : u₁ ≫ e₁ ≅ e₀ ≫ F.map p₁}
    {a' : u₁' ≫ e₁ ≅ e₀ ≫ F.map p₁} {c : u₂ ≫ e₂ ≅ e₁ ≫ F.map p₂}
    {d : v₁ ≫ e₁' ≅ e₀ ≫ F.map q₁} {b : v₂ ≫ e₂ ≅ e₁' ≫ F.map q₂}
    {b' : v₂' ≫ e₂ ≅ e₁' ≫ F.map q₂} {E : u₁ ≅ u₁'} {E' : v₂ ≅ v₂'}
    {X : u₁' ≫ u₂ ≅ v₁ ≫ v₂'} {S : u₁ ≫ u₂ ≅ v₁ ≫ v₂} {T : p₁ ≫ p₂ ⟶ q₁ ≫ q₂}
    (ha : F.OverCell a a' E.hom (𝟙 p₁)) (hb : F.OverCell b b' E'.hom (𝟙 q₂))
    (hX : F.OverCell (F.compOver a' c) (F.compOver d b') X.hom T)
    (hS : LegsComm X S E.inv E'.inv) :
    F.OverCell (F.compOver a c) (F.compOver d b) S.hom T := by
  have h := ((ha.whiskerRight c).comp hX).comp (Pseudofunctor.OverCell.inv
    (t := whiskerLeftIso v₁ E') (s := whiskerLeftIso q₁ (Iso.refl q₂))
    (show F.OverCell (F.compOver d b) (F.compOver d b') (v₁ ◁ E'.hom) (q₁ ◁ 𝟙 q₂) from
      hb.whiskerLeft d))
  have e : S.hom = (E.hom ▷ u₂ ≫ X.hom) ≫ v₁ ◁ E'.inv := by
    rw [Category.assoc, ← hS, hom_inv_whiskerRight_assoc]
  rw [e]
  simpa using h

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {MZ : MonoidalBicategory Z} {C : MonoidalBicategory M}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  (K : CentralHomomorphism Br C)

/-- The comparison `u` puts the crossing over the braiding. -/
theorem overCell_bNat {b b' d d' : Z} (f : b ⟶ d) (g : b' ⟶ d') :
    (hom K).toPseudofunctor.OverCell
      ((hom K).toPseudofunctor.compOver (tensorComparisonNat K.χ.hom f g) (K.u d d'))
      ((hom K).toPseudofunctor.compOver (K.u b b') (tensorComparisonNat K.χ.hom g f))
      (crossSquare (K.halfBraiding b).squares (K.cell f) (K.map g)).hom
      (Br.braiding.bNat f g).hom := by
  exact overCell_of_pasteNat (K.u_naturality f g)

variable (x : Z) {y y' : Z} (g : y ⟶ y')

/-- The square of `1 ⊗ g`. -/
def passSquare : C.tensorHom (𝟙 (K.obj x)) (K.map g) ≫ (hom K).χApp x y' ≅
    (hom K).χApp x y ≫ K.map (MZ.tensorHom (𝟙 x) g) :=
  whiskerRightIso (C.tensorHomIso (K.mapId x).symm (Iso.refl (K.map g))) _ ≪≫
    tensorComparisonNat K.χ.hom (𝟙 x) g

/-- The square of `g ⊗ 1`. -/
def passSquare' : C.tensorHom (K.map g) (𝟙 (K.obj x)) ≫ (hom K).χApp y' x ≅
    (hom K).χApp y x ≫ K.map (MZ.tensorHom g (𝟙 x)) :=
  whiskerRightIso (C.tensorHomIso (Iso.refl (K.map g)) (K.mapId x).symm) _ ≪≫
    tensorComparisonNat K.χ.hom g (𝟙 x)

/-- The square of `1 ⊗ g` is the naturality square of `χ`, its leg read through the unit. -/
theorem overCell_passSquare : (hom K).toPseudofunctor.OverCell (passSquare K x g)
    (tensorComparisonNat K.χ.hom (𝟙 x) g)
    (C.tensorHomIso (K.mapId x).symm (Iso.refl (K.map g))).hom (𝟙 _) := by
  unfold Pseudofunctor.OverCell LegsComm passSquare
  erw [PrelaxFunctor.map₂_id, whiskerLeft_id, Category.comp_id]
  rfl

/-- The square of `g ⊗ 1` is the naturality square of `χ`, its leg read through the unit. -/
theorem overCell_passSquare' : (hom K).toPseudofunctor.OverCell (passSquare' K x g)
    (tensorComparisonNat K.χ.hom g (𝟙 x))
    (C.tensorHomIso (Iso.refl (K.map g)) (K.mapId x).symm).hom (𝟙 _) := by
  unfold Pseudofunctor.OverCell LegsComm passSquare'
  erw [PrelaxFunctor.map₂_id, whiskerLeft_id, Category.comp_id]
  rfl

/-- The square of the half-braiding at `g` lies over the braiding at `(𝟙, g)`. -/
theorem overCell_bNat_right : (hom K).toPseudofunctor.OverCell
    ((hom K).toPseudofunctor.compOver (passSquare K x g) (K.u x y'))
    ((hom K).toPseudofunctor.compOver (K.u x y) (passSquare' K x g))
    ((K.halfBraiding x).squares (K.map g)).hom (Br.braiding.bNat (𝟙 x) g).hom := by
  exact overCell_conj (overCell_passSquare K x g) (overCell_passSquare' K x g)
    (overCell_bNat K (𝟙 x) g) (legsComm_crossSquare_unit (K.cell (𝟙 x)) (K.mapId x) (K.cell_id x)
      (K.map g))

/-- The cell over `g` lies over the braiding at `(g, 𝟙)`. -/
theorem overCell_bNat_left : (hom K).toPseudofunctor.OverCell
    ((hom K).toPseudofunctor.compOver (passSquare' K x g) (K.u y' x))
    ((hom K).toPseudofunctor.compOver (K.u y x) (passSquare K x g))
    (K.cell g (K.obj x)).hom (Br.braiding.bNat g (𝟙 x)).hom := by
  exact overCell_conj (overCell_passSquare' K x g) (overCell_passSquare K x g)
    (overCell_bNat K g (𝟙 x)) (legsComm_crossSquare_passed (K.halfBraiding y) (K.cell g)
      (K.mapId x))

variable {x g}
  {t : (K.halfBraiding x).app (K.obj y) ≫ (K.halfBraiding y).app (K.obj x) ≅ 𝟙 _}
  {t' : (K.halfBraiding x).app (K.obj y') ≫ (K.halfBraiding y').app (K.obj x) ≅ 𝟙 _}
  {τ : Br.braiding.bApp x y ≫ Br.braiding.bApp y x ≅ 𝟙 _}
  {τ' : Br.braiding.bApp x y' ≫ Br.braiding.bApp y' x ≅ 𝟙 _}

/-- The two sides of the naturality law lie under those in the centre. -/
theorem overCell_natural
    (hτ : (hom K).toPseudofunctor.OverCell ((hom K).toPseudofunctor.compOver (K.u x y) (K.u y x))
      ((hom K).toPseudofunctor.idOver ((hom K).χApp x y)) t.hom τ.hom)
    (hτ' : (hom K).toPseudofunctor.OverCell
      ((hom K).toPseudofunctor.compOver (K.u x y') (K.u y' x))
      ((hom K).toPseudofunctor.idOver ((hom K).χApp x y')) t'.hom τ'.hom) :
    (hom K).toPseudofunctor.OverCell
        ((hom K).toPseudofunctor.compOver (passSquare K x g)
          ((hom K).toPseudofunctor.compOver (K.u x y') (K.u y' x)))
        (passSquare K x g)
        ((pasteNat ((K.halfBraiding x).squares (K.map g)) (K.cell g (K.obj x))).hom ≫
          t.hom ▷ C.tensorHom (𝟙 (K.obj x)) (K.map g) ≫ (λ_ _).hom)
        (((doubleBraiding Br.braiding).naturality (𝟙 x ×ₘ g)).hom ≫
          τ.hom ▷ MZ.tensorHom (𝟙 x) g ≫ (λ_ _).hom) ∧
      (hom K).toPseudofunctor.OverCell
        ((hom K).toPseudofunctor.compOver (passSquare K x g)
          ((hom K).toPseudofunctor.compOver (K.u x y') (K.u y' x)))
        (passSquare K x g)
        (C.tensorHom (𝟙 (K.obj x)) (K.map g) ◁ t'.hom ≫ (ρ_ _).hom)
        (MZ.tensorHom (𝟙 x) g ◁ τ'.hom ≫ (ρ_ _).hom) := by
  refine ⟨?_, (hτ'.whiskerLeft (passSquare K x g)).comp
    (Pseudofunctor.OverCell.rightUnitor_hom _)⟩
  exact ((overCell_bNat_right K x g).pasteNat (overCell_bNat_left K x g)).comp
    ((hτ.whiskerRight (passSquare K x g)).comp (Pseudofunctor.OverCell.leftUnitor_hom _))

end FarTopology.Fusion.Descent
