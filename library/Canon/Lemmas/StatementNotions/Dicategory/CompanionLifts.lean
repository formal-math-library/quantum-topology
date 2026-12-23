/-
1-morphisms of a dicategory object that isomorphisms of 0-cells give, up to isomorphism.
-/
import Canon.Lemmas.StatementNotions.Dicategory.CompanionComposites

/-!
# Comparisons with companions

A 1-morphism that is isomorphic to the one that an isomorphism of 0-cells gives can take its place
in the squares of isomorphisms of 1-cells.

## Main definitions

* `StatementNotions.HomotopyTwoCategory.liftComp`: the comparison for a composite.
* `StatementNotions.HomotopyTwoCategory.Fits`: the squares with other sides.

## Main results

* `StatementNotions.HomotopyTwoCategory.Fits.paste`: such squares compose.
* `StatementNotions.HomotopyTwoCategory.Fits.modification`: the comparison of two choices of sides is
  compatible with the squares.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomotopyTwoCategory

open HomBicategory HomotopyOneCategory CellClasses

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K}
  {a b c a' b' c' a'' b'' : HomotopyTwoCategory C}

variable (a) in
/-- The 1-morphism of an identity is an identity. -/
def companionId : companionHom (𝟙 a.cell) ≅ 𝟙 a :=
  transport (isOver_companionArrow (𝟙 a.cell)) (isOver_id (𝟙 a)) (Iso.refl (𝟙 a))

/-- A composite of 1-morphisms that isomorphisms `φ` and `ψ` of 0-cells give. -/
def liftComp {φ : a.cell ⟶ a'.cell} {ψ : a'.cell ⟶ a''.cell} {H : a ⟶ a'} {H' : a' ⟶ a''}
    (u : companionHom φ ≅ H) (v : companionHom ψ ≅ H') : companionHom (φ ≫ ψ) ≅ H ≫ H' :=
  companionComp φ ψ ≪≫ whiskerRightIso u _ ≪≫ whiskerLeftIso H v

variable {D : a ⟶ b} {E : a' ⟶ b'} {φ : a.cell ⟶ a'.cell} {ψ : b.cell ⟶ b'.cell}
  {i : D.as.1 ⟶ E.as.1} {H : a ⟶ a'} {H' : b ⟶ b'}

/-- The isomorphism `s` fills the square of `i`, with `H` and `H'` for the 1-morphisms of `φ` and
`ψ`. -/
def Fits (u : companionHom φ ≅ H) (v : companionHom ψ ≅ H') (h : IsOver φ ψ i)
    (s : D ≫ H' ≅ H ≫ E) : Prop :=
  D ◁ v.hom ≫ s.hom = (companionSquare h).hom ≫ u.hom ▷ E

/-- The square of `i` itself. -/
theorem fits_refl (h : IsOver φ ψ i) : Fits (Iso.refl _) (Iso.refl _) h (companionSquare h) := by
  simp [Fits]

/-- The square of an identity. -/
theorem fits_idNat (D : a ⟶ b) : Fits (companionId a) (companionId b) (isOver_id D) (idNat D) := by
  have n (a : HomotopyTwoCategory C) : Corresponds (companionArrow (𝟙 a.cell))
      (𝟙 (𝟙 a : a ⟶ a).as.1) (𝟙 (𝟙 a)) (companionId a).hom :=
    corresponds_transport _ _ (Iso.refl (𝟙 a))
  have hD := isOver_id D
  have ha := isOver_companionArrow (𝟙 a.cell)
  have hb := isOver_companionArrow (𝟙 b.cell)
  have e : mapH (𝟙 D.as.1) (𝟙 (𝟙 b : b ⟶ b).as.1) (hD.composable (isOver_id _)) = 𝟙 _ :=
    C.hcomp.toFunctor.map_id _
  have e' : mapH (𝟙 (𝟙 a : a ⟶ a).as.1) (𝟙 D.as.1) ((isOver_id _).composable hD) = 𝟙 _ :=
    C.hcomp.toFunctor.map_id _
  have l := ((n b).whiskerLeft (hD.composable hb) (hD.composable (isOver_id _))).comp
    ((corresponds_self (idNat D).hom).congr e.symm e'.symm rfl)
  have r := (isSquare_companionSquare hD).comp ((n a).whiskerRight (ha.composable hD)
    ((isOver_id _).composable hD))
  exact (l.congr rfl rfl (by simp [idNat])).unique r

/-- Squares with a common side. -/
theorem Fits.paste {F : a'' ⟶ b''} {u : companionHom φ ≅ H} {v : companionHom ψ ≅ H'}
    {h : IsOver φ ψ i} {s : D ≫ H' ≅ H ≫ E} (hs : Fits u v h s) {φ' : a'.cell ⟶ a''.cell}
    {ψ' : b'.cell ⟶ b''.cell} {j : E.as.1 ⟶ F.as.1} {L : a' ⟶ a''} {L' : b' ⟶ b''}
    {u' : companionHom φ' ≅ L} {v' : companionHom ψ' ≅ L'} {h' : IsOver φ' ψ' j}
    {t : E ≫ L' ≅ L ≫ F} (ht : Fits u' v' h' t) :
    Fits (liftComp u u') (liftComp v v') (h.comp h') (pasteNat s t) := by
  have := companionSquare_paste h h'
  simp only [Fits, liftComp, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom] at *
  calc _ = D ◁ (companionComp ψ ψ').hom ⊗≫ D ◁ v.hom ▷ companionHom ψ' ⊗≫
        ((D ≫ H') ◁ v'.hom ≫ s.hom ▷ L') ⊗≫ H ◁ t.hom ≫ (α_ _ _ _).inv := by bicategory
    _ = D ◁ (companionComp ψ ψ').hom ⊗≫ (D ◁ v.hom ≫ s.hom) ▷ companionHom ψ' ⊗≫
        H ◁ (E ◁ v'.hom ≫ t.hom) ≫ (α_ _ _ _).inv := by
      rw [whisker_exchange]
      bicategory
    _ = D ◁ (companionComp ψ ψ').hom ⊗≫ (companionSquare h).hom ▷ companionHom ψ' ⊗≫
        (u.hom ▷ (E ≫ companionHom ψ') ≫ H ◁ (companionSquare h').hom) ⊗≫
          H ◁ u'.hom ▷ F ≫ (α_ _ _ _).inv := by
      rw [hs, ht]
      bicategory
    _ = (D ◁ (companionComp ψ ψ').hom ≫ (α_ _ _ _).inv ≫
        (companionSquare h).hom ▷ companionHom ψ' ≫ (α_ _ _ _).hom ≫
          companionHom φ ◁ (companionSquare h').hom ≫ (α_ _ _ _).inv) ≫
            (u.hom ▷ companionHom φ' ≫ H ◁ u'.hom) ▷ F := by
      rw [← whisker_exchange]
      bicategory
    _ = _ := by
      rw [this]
      simp

/-- Squares of one isomorphism are related by the comparisons of their sides. -/
theorem Fits.modification {u : companionHom φ ≅ H} {v : companionHom ψ ≅ H'} {h : IsOver φ ψ i}
    {s : D ≫ H' ≅ H ≫ E} (hs : Fits u v h s) {φ' : a.cell ⟶ a'.cell} {ψ' : b.cell ⟶ b'.cell}
    {j : D.as.1 ⟶ E.as.1} {L : a ⟶ a'} {L' : b ⟶ b'} {u' : companionHom φ' ≅ L}
    {v' : companionHom ψ' ≅ L'} {h' : IsOver φ' ψ' j} {t : D ≫ L' ≅ L ≫ E} (ht : Fits u' v' h' t)
    (hφ : φ = φ') (hψ : ψ = ψ') (hi : i = j) :
    D ◁ (v.symm ≪≫ eqToIso (congrArg companionHom hψ) ≪≫ v').hom ≫ t.hom =
      s.hom ≫ (u.symm ≪≫ eqToIso (congrArg companionHom hφ) ≪≫ u').hom ▷ E := by
  subst hφ hψ hi
  rw [← cancel_epi (D ◁ v.hom), Fits] at *
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso_refl, Iso.refl_hom, Category.id_comp,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_hom_inv_assoc,
    reassoc_of% hs, ht, hom_inv_whiskerRight_assoc]

end StatementNotions.HomotopyTwoCategory
