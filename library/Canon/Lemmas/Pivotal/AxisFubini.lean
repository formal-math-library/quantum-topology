/-
Loops around two axis strands: the trace of a loop around an axis on the left, encircled on the
right, is the trace of the mirror loop around an axis on the right, encircled on the left.
-/
import Canon.Lemmas.Pivotal.AxisLoop
import Canon.Lemmas.Pivotal.LeftLoop
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.RibbonSpherical

/-!
# Two readings of one trace for loops around two axes

Let `g : L ⊗ P ⟶ P ⊗ L` carry a strand `L` across a strand `P` in a ribbon category, and let
`X` and `A` be two further objects.  `Pivotal.leftAxisLoop X P L Lᘁ g` is an endomorphism of
`X ⊗ P` (the strand `L` runs once around the axis `X`), and `Pivotal.rightAxisLoop A L P Pᘁ g`
is an endomorphism of `L ⊗ A` (the strand `P` runs once around the axis `A`).

* `Pivotal.leftAxisCore_linking`: on the four strands `X`, `L`, `P`, `A`, the morphism under
  the first trace with the double braiding of `X ⊗ P` and `A`, and the morphism under the second
  trace with the double braiding of `X` and `L ⊗ A`, are the same closed braid cut at two
  different places (the hexagon identities and two interchanges of disjoint crossings).
* `TensorCat.IsRibbon.ribbonTrace_eq_ribbonTrace_leftPartialTrace`: for a ribbon structure the
  trace of an endomorphism of `X ⊗ V` is the trace of its left partial trace over `X`.
* `TensorCat.IsRibbon.ribbonTrace_leftAxisLoop_comp_encircle`: the trace of the loop around `X`
  followed by the loop coloured `A` around `X ⊗ P` is the trace of the loop around `A` followed
  by the loop coloured `X`, closed on the left, around `L ⊗ A`.

The last statement is the step of the proof of the congruence subgroup theorem of Ng and
Schauenburg that exchanges the two families of rotation operators by the S-matrix.  All duals
are the right duals `Yᘁ` with the pairings twisted by the ribbon structure
(`TensorCat.twistedPairing`).
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Encircling on the left is a natural endomorphism of the identity functor. -/
theorem encircleLeft_naturality (Y Y' : C) [ExactPairing Y Y'] [ExactPairing Y' Y] {V W : C}
    (g : V ⟶ W) : g ≫ encircleLeft Y Y' W = encircleLeft Y Y' V ≫ g := by
  dsimp only [encircleLeft]
  rw [← leftPartialTrace_comp_left, ← leftPartialTrace_comp_right, monodromy_naturality_right]

/-- The linked loops around two axes are one closed braid on the four strands `X`, `L`, `P`,
`A`.  Cut after the crossing of `X` over `L`, the morphism under the trace of the loop of `L`
around `X`, preceded by the double braiding of `X ⊗ P` with `A`, is (up to associators) the
morphism under the trace of the loop of `P` around `A`, preceded by the double braiding of `X`
with `L ⊗ A`, cut after the crossing of `P` over `A`. -/
theorem leftAxisCore_linking (X L P A : C) (g : L ⊗ P ⟶ P ⊗ L) :
    ((β_ X L).hom ▷ P ≫ (α_ L X P).hom) ▷ A ≫
      ((α_ L (X ⊗ P) A).hom ≫ L ◁ monodromy (X ⊗ P) A ≫ (α_ L (X ⊗ P) A).inv) ≫
      ((α_ L X P).inv ≫ (β_ L X).hom ▷ P ≫ (α_ X L P).hom ≫ X ◁ g ≫ X ◁ (β_ P L).hom ≫
        (α_ X L P).inv) ▷ A =
    (α_ (X ⊗ L) P A).hom ≫ (α_ X L (P ⊗ A)).hom ≫
      (X ◁ (L ◁ (β_ P A).hom ≫ (α_ L A P).inv) ≫
      ((α_ X (L ⊗ A) P).inv ≫ monodromy X (L ⊗ A) ▷ P ≫ (α_ X (L ⊗ A) P).hom) ≫
      X ◁ ((α_ L A P).hom ≫ L ◁ (β_ A P).hom ≫ (α_ L P A).inv ≫ g ▷ A ≫
          (β_ P L).hom ▷ A ≫ (α_ L P A).hom)) ≫
      (α_ X L (P ⊗ A)).inv ≫ (α_ (X ⊗ L) P A).inv := by
  calc
    _ = 𝟙 _ ⊗≫ ((β_ X L).hom ▷ (P ⊗ A) ≫ (L ⊗ X) ◁ (β_ P A).hom) ⊗≫ L ◁ (β_ X A).hom ▷ P ⊗≫
          L ◁ (β_ A X).hom ▷ P ⊗≫ ((L ⊗ X) ◁ (β_ A P).hom ≫ (β_ L X).hom ▷ (P ⊗ A)) ⊗≫
          X ◁ g ▷ A ⊗≫ X ◁ (β_ P L).hom ▷ A ⊗≫ 𝟙 _ := by
      rw [monodromy, braiding_tensor_left_hom, braiding_tensor_right_hom]
      monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ L) ◁ (β_ P A).hom ≫ (β_ X L).hom ▷ (A ⊗ P)) ⊗≫ L ◁ (β_ X A).hom ▷ P ⊗≫
          L ◁ (β_ A X).hom ▷ P ⊗≫ ((β_ L X).hom ▷ (A ⊗ P) ≫ (X ⊗ L) ◁ (β_ A P).hom) ⊗≫
          X ◁ g ▷ A ⊗≫ X ◁ (β_ P L).hom ▷ A ⊗≫ 𝟙 _ := by
      rw [whisker_exchange (β_ X L).hom, whisker_exchange (β_ L X).hom]
    _ = _ := by
      rw [monodromy, braiding_tensor_left_hom, braiding_tensor_right_hom]
      monoidal

end Pivotal

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- For a ribbon structure, the trace of an endomorphism of `X ⊗ V` is the trace on `V` of its
left partial trace over `X`. -/
theorem IsRibbon.ribbonTrace_eq_ribbonTrace_leftPartialTrace (hθ : IsRibbon θ) {X V : C}
    (h : X ⊗ V ⟶ X ⊗ V) :
    ribbonTrace θ h = ribbonTrace θ
      (@Pivotal.leftPartialTrace C _ _ X Xᘁ _ (twistedPairing θ X) V V h) := by
  let _ := twistedPairing θ X
  let _ := twistedPairing θ V
  rw [← hθ.leftTrace_eq_ribbonTrace V Vᘁ, ← Pivotal.leftTrace_tensor X Xᘁ h,
    ← hθ.leftTrace_eq_ribbonTrace (X ⊗ V) (X ⊗ V)ᘁ]
  exact @Pivotal.leftTrace_eq_of_matesAgree C _ _ (X ⊗ V) (X ⊗ V)ᘁ (Vᘁ ⊗ Xᘁ) _
    (twistedPairing θ (X ⊗ V)) _ _ (matesAgree_twistedPairing_tensor hθ.1 X V) h

/-- For a ribbon structure, the double braiding of `X` and `Y` traced over `X` on the left and
then over `Y` has trace `s_{X,Y}`. -/
theorem IsRibbon.ribbonTrace_encircleLeft (hθ : IsRibbon θ) (X Y : C) :
    ribbonTrace θ (@Pivotal.encircleLeft C _ _ _ X Xᘁ _ (twistedPairing θ X) Y) =
      sPairing θ X Y :=
  (hθ.ribbonTrace_eq_ribbonTrace_leftPartialTrace _).symm

/-- The first reading: for a ribbon structure, the trace of the loop coloured `A` around
`X ⊗ P` followed by the loop of `L` around the axis `X` is the trace, on the four strands
`L`, `X`, `P`, `A`, of the double braiding of `X ⊗ P` with `A` followed by the morphism under
the partial trace of the loop. -/
theorem IsRibbon.ribbonTrace_encircle_comp_leftAxisLoop (hθ : IsRibbon θ) (X L P A : C)
    (g : L ⊗ P ⟶ P ⊗ L) :
    ribbonTrace θ (@Pivotal.encircle C _ _ _ A Aᘁ _ (twistedPairing θ A) (X ⊗ P) ≫
        @Pivotal.leftAxisLoop C _ _ _ X P L Lᘁ _ (twistedPairing θ L) g) =
      ribbonTrace θ (((α_ L (X ⊗ P) A).hom ≫ L ◁ Pivotal.monodromy (X ⊗ P) A ≫
        (α_ L (X ⊗ P) A).inv) ≫ Pivotal.leftAxisCore X P L g ▷ A) := by
  let _ := twistedPairing θ L
  let _ := twistedPairing θ A
  calc
    _ = ribbonTrace θ (Pivotal.leftPartialTrace L Lᘁ (L ◁ Pivotal.encircle A Aᘁ (X ⊗ P) ≫
          Pivotal.leftAxisCore X P L g)) := by
      rw [Pivotal.leftPartialTrace_comp_left]; rfl
    _ = ribbonTrace θ (L ◁ Pivotal.encircle A Aᘁ (X ⊗ P) ≫ Pivotal.leftAxisCore X P L g) :=
      (hθ.ribbonTrace_eq_ribbonTrace_leftPartialTrace _).symm
    _ = ribbonTrace θ (Pivotal.rightPartialTrace A Aᘁ (((α_ L (X ⊗ P) A).hom ≫
          L ◁ Pivotal.monodromy (X ⊗ P) A ≫ (α_ L (X ⊗ P) A).inv) ≫
          Pivotal.leftAxisCore X P L g ▷ A)) := by
      rw [Pivotal.rightPartialTrace_comp_right, Pivotal.rightPartialTrace_whiskerLeft]; rfl
    _ = _ := (ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ.1 _).symm

/-- The second reading: for a ribbon structure, the trace of the loop coloured `X`, closed on
the left, around `L ⊗ A` followed by the loop of `P` around the axis `A` is the trace, on the
four strands `X`, `L`, `A`, `P`, of the double braiding of `X` with `L ⊗ A` followed by the
morphism under the partial trace of the loop. -/
theorem IsRibbon.ribbonTrace_encircleLeft_comp_rightAxisLoop (hθ : IsRibbon θ) (X L P A : C)
    (g : L ⊗ P ⟶ P ⊗ L) :
    ribbonTrace θ (@Pivotal.encircleLeft C _ _ _ X Xᘁ _ (twistedPairing θ X) (L ⊗ A) ≫
        @Pivotal.rightAxisLoop C _ _ _ A L P Pᘁ _ (twistedPairing θ P) g) =
      ribbonTrace θ (((α_ X (L ⊗ A) P).inv ≫ Pivotal.monodromy X (L ⊗ A) ▷ P ≫
        (α_ X (L ⊗ A) P).hom) ≫ X ◁ Pivotal.rightAxisCore A L P g) := by
  let _ := twistedPairing θ X
  let _ := twistedPairing θ P
  calc
    _ = ribbonTrace θ (Pivotal.rightPartialTrace P Pᘁ (Pivotal.encircleLeft X Xᘁ (L ⊗ A) ▷ P ≫
          Pivotal.rightAxisCore A L P g)) := by
      rw [Pivotal.rightPartialTrace_comp_left]; rfl
    _ = ribbonTrace θ (Pivotal.encircleLeft X Xᘁ (L ⊗ A) ▷ P ≫ Pivotal.rightAxisCore A L P g) :=
      (ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ.1 _).symm
    _ = ribbonTrace θ (Pivotal.leftPartialTrace X Xᘁ (((α_ X (L ⊗ A) P).inv ≫
          Pivotal.monodromy X (L ⊗ A) ▷ P ≫ (α_ X (L ⊗ A) P).hom) ≫
          X ◁ Pivotal.rightAxisCore A L P g)) := by
      rw [Pivotal.leftPartialTrace_comp_right, Pivotal.leftPartialTrace_whiskerRight]; rfl
    _ = _ := (hθ.ribbonTrace_eq_ribbonTrace_leftPartialTrace _).symm

/-- **Two readings of one trace.**  In a ribbon category let `g : L ⊗ P ⟶ P ⊗ L`.  The trace of
the loop of `L` around the axis `X` (an endomorphism of `X ⊗ P`) followed by the loop coloured
`A` around `X ⊗ P` equals the trace of the loop of `P` around the axis `A` (an endomorphism of
`L ⊗ A`) followed by the loop coloured `X`, closed on the left, around `L ⊗ A`. -/
theorem IsRibbon.ribbonTrace_leftAxisLoop_comp_encircle (hθ : IsRibbon θ) (X L P A : C)
    (g : L ⊗ P ⟶ P ⊗ L) :
    ribbonTrace θ (@Pivotal.leftAxisLoop C _ _ _ X P L Lᘁ _ (twistedPairing θ L) g ≫
        @Pivotal.encircle C _ _ _ A Aᘁ _ (twistedPairing θ A) (X ⊗ P)) =
      ribbonTrace θ (@Pivotal.rightAxisLoop C _ _ _ A L P Pᘁ _ (twistedPairing θ P) g ≫
        @Pivotal.encircleLeft C _ _ _ X Xᘁ _ (twistedPairing θ X) (L ⊗ A)) := by
  let _ := twistedPairing θ X
  let _ := twistedPairing θ L
  let _ := twistedPairing θ P
  let _ := twistedPairing θ A
  rw [Pivotal.encircle_naturality, Pivotal.encircleLeft_naturality,
    hθ.ribbonTrace_encircle_comp_leftAxisLoop, hθ.ribbonTrace_encircleLeft_comp_rightAxisLoop]
  calc
    _ = ribbonTrace θ ((((α_ L (X ⊗ P) A).hom ≫ L ◁ Pivotal.monodromy (X ⊗ P) A ≫
          (α_ L (X ⊗ P) A).inv) ≫
          ((α_ L X P).inv ≫ (β_ L X).hom ▷ P ≫ (α_ X L P).hom ≫ X ◁ g ≫ X ◁ (β_ P L).hom ≫
            (α_ X L P).inv) ▷ A) ≫ ((β_ X L).hom ▷ P ≫ (α_ L X P).hom) ▷ A) := by
      simp only [Pivotal.leftAxisCore, comp_whiskerRight, Category.assoc]
    _ = ribbonTrace θ (((α_ (X ⊗ L) P A) ≪≫ (α_ X L (P ⊗ A))).symm.inv ≫
          (X ◁ (L ◁ (β_ P A).hom ≫ (α_ L A P).inv) ≫
            ((α_ X (L ⊗ A) P).inv ≫ Pivotal.monodromy X (L ⊗ A) ▷ P ≫
              (α_ X (L ⊗ A) P).hom) ≫
            X ◁ ((α_ L A P).hom ≫ L ◁ (β_ A P).hom ≫ (α_ L P A).inv ≫ g ▷ A ≫
              (β_ P L).hom ▷ A ≫ (α_ L P A).hom)) ≫
          ((α_ (X ⊗ L) P A) ≪≫ (α_ X L (P ⊗ A))).symm.hom) := by
      rw [ribbonTrace_comm, Pivotal.leftAxisCore_linking]
      simp only [Iso.symm_inv, Iso.symm_hom, Iso.trans_hom, Iso.trans_inv, Category.assoc]
    _ = ribbonTrace θ (X ◁ (L ◁ (β_ P A).hom ≫ (α_ L A P).inv) ≫
          ((α_ X (L ⊗ A) P).inv ≫ Pivotal.monodromy X (L ⊗ A) ▷ P ≫ (α_ X (L ⊗ A) P).hom) ≫
          X ◁ ((α_ L A P).hom ≫ L ◁ (β_ A P).hom ≫ (α_ L P A).inv ≫ g ▷ A ≫
            (β_ P L).hom ▷ A ≫ (α_ L P A).hom)) :=
      ribbonTrace_conj θ _ _
    _ = _ := by
      rw [ribbonTrace_comm]
      simp only [Pivotal.rightAxisCore, MonoidalCategory.whiskerLeft_comp, Category.assoc]

end TensorCat
