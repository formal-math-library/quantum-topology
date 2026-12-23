/-
Isomorphisms of 2-cells and companions of a dicategory object, multiplied by scalars.
-/
import Canon.Lemmas.FurtherNotions.TricategoryScalar
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.Companionships
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.SideCells
import Canon.StatementNotions.Dicategory.Passes

/-!
# Isomorphisms of 2-cells and companions, multiplied by scalars

An isomorphism of 2-cells over an isomorphism of 1-cells gives a 3-morphism, and two companions of
one isomorphism of 1-cells are isomorphic. Multiplied by a scalar, they give multiples of these
3-morphisms.

## Main results

* `Supplements.ScaledCells.sideCell_over`: the 3-morphism of a multiple.
* `Supplements.ScaledCells.beside_left_over`, `Supplements.ScaledCells.beside_middle_over`,
  `Supplements.ScaledCells.beside_right_over`: an identity in a composite absorbed by a multiple.
* `Supplements.ScaledCells.compare_times`: the comparison with a multiple of a companion.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults StatementNotions StatementNotions.HomBicategory
open FurtherNotions.TricategoryScalar (Scalar)

namespace Supplements.ScaledCells

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b : ZeroCell C}
  (s : Scalar (composition C))

section Side

variable {D E F : HomBicategory C a b} {k : D ⟶ F} {l : E ⟶ F} {φ : Tight D E} {p : k.1 ≅ l.1}

/-- An isomorphism of 2-cells, divided by a scalar. -/
def over (p : k.1 ≅ l.1) : k.1 ≅ l.1 := p ≪≫ toCellIso (s.app l).symm

theorem isOver_over (h : IsOver φ.1.hom (𝟙 F.1) p.hom) : IsOver φ.1.hom (𝟙 F.1) (over s p).hom :=
  (h.comp (isOver_val _)).congr (Category.comp_id _) (Category.comp_id _)

theorem sideCell_over (h : IsOver φ.1.hom (𝟙 F.1) p.hom) :
    sideCell φ (over s p) (isOver_over s h) = sideCell φ p h ≪≫ (s.app _).symm := by
  have : (s.app (φ.companion ≫ l)).symm = whiskerLeftIso φ.companion (s.app l).symm :=
    Iso.ext (s.whiskerLeft_inv _ _).symm
  rw [this]
  refine Iso.ext (Subtype.ext ?_)
  refine (congrArg ((λ_ k).inv.1 ≫ ·) ((congrArg C.vcomp.toFunctor.map ?_).trans
    (C.vcomp.toFunctor.map_comp _ _))).trans (Category.assoc _ _ _).symm
  exact StrictPullback.Hom.ext (Category.comp_id _).symm rfl

end Side

theorem over_trans {D E : HomBicategory C a b} {x y z : D ⟶ E} (i : x ≅ y) (j : y ≅ z) :
    (i ≪≫ (s.app y).symm) ≪≫ j = (i ≪≫ j) ≪≫ (s.app z).symm :=
  Iso.ext (by simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, s.inv_naturality])

theorem modification_over {D D' E E' : HomBicategory C a b} {u : D ⟶ D'} {u' : E ⟶ E'} {x y : D ⟶ E}
    {x' y' : D' ⟶ E'} {m : x ≅ y} {m' : x' ≅ y'} {n : u ≫ x' ≅ x ≫ u'} {n' : u ≫ y' ≅ y ≫ u'}
    (h : u ◁ m'.hom ≫ n'.hom = n.hom ≫ m.hom ▷ u') :
    u ◁ (m' ≪≫ (s.app y').symm).hom ≫ n'.hom = n.hom ≫ (m ≪≫ (s.app y).symm).hom ▷ u' := by
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight,
    Category.assoc, s.whiskerLeft_inv, s.whiskerRight_inv, s.inv_naturality, reassoc_of% h]

theorem symm_over {D E : HomBicategory C a b} {x y : D ⟶ E} (i : x ≅ y) :
    (i ≪≫ (s.app y).symm).symm = i.symm ≪≫ s.app x :=
  Iso.ext (s.naturality i.inv)

/-! ### Identities in a composite -/

section Identities

variable {c : ZeroCell C} (A : HomBicategory C a b) (B : HomBicategory C b c)

/-- An identity before two 1-morphisms is absorbed by a multiple. -/
theorem beside_left_over : besideId (leftOne A) B ≪≫ sideCell (assocTight (idOne C a) A B)
      (over s (idExpandL A B)) (isOver_over s (isOver_idExpandL A B)) =
    (besideId (leftOne A) B ≪≫ sideCell (assocTight (idOne C a) A B) (idExpandL A B)
      (isOver_idExpandL A B)) ≪≫ (s.app _).symm := by
  rw [sideCell_over s (isOver_idExpandL A B), ← Iso.trans_assoc]

/-- An identity between two 1-morphisms is absorbed by a multiple. -/
theorem beside_middle_over : besideId (rightOne A) B ≪≫ sideCell (assocTight A (idOne C b) B)
      (over s (flip A B)) (isOver_over s (isOver_flip A B)) ≪≫
        whiskerLeftIso _ (idBeside A (leftOne B)).symm =
    (besideId (rightOne A) B ≪≫ sideCell (assocTight A (idOne C b) B) (flip A B)
      (isOver_flip A B) ≪≫ whiskerLeftIso _ (idBeside A (leftOne B)).symm) ≪≫ (s.app _).symm := by
  rw [sideCell_over s (isOver_flip A B), over_trans, ← Iso.trans_assoc]

/-- An identity after two 1-morphisms is absorbed by a multiple. -/
theorem beside_right_over : sideCell (assocTight A B (idOne C c)) (over s (idExpandR A B))
      (isOver_over s (isOver_idExpandR A B)) ≪≫
        whiskerLeftIso _ (idBeside A (rightOne B)).symm =
    (sideCell (assocTight A B (idOne C c)) (idExpandR A B) (isOver_idExpandR A B) ≪≫
      whiskerLeftIso _ (idBeside A (rightOne B)).symm) ≪≫ (s.app _).symm := by
  rw [sideCell_over s (isOver_idExpandR A B), over_trans]

end Identities

/-! ### Companions -/

/-- A companion of an isomorphism of 1-cells, times a scalar. -/
def times {D E : HomBicategory C a b} {φ : Tight D E} {f : D ⟶ E} (p : Companionship φ f) :
    Companionship φ f :=
  ⟨p.1 ≪≫ toCellIso (s.app f),
    (p.2.comp (isOver_val _)).congr (Category.comp_id _) (Category.comp_id _)⟩

theorem compare_times {D E : HomBicategory C a b} {φ φ' : Tight D E} {f f' : D ⟶ E}
    (p : Companionship φ f) (q : Companionship φ' f') (h : φ = φ') :
    p.compare (times s q) h = p.compare q h ≪≫ s.app f' :=
  Iso.ext (Subtype.ext (Category.assoc _ _ _).symm)

end Supplements.ScaledCells

end
