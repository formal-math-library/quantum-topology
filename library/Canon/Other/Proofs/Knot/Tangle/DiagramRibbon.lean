import Canon.Other.Proofs.Category.Ribbon
import Canon.Other.Proofs.Knot.Tangle.DiagramDual
import Canon.Other.Proofs.Lemmas.Category.BraidingEvaluation
import Canon.Other.Proofs.Lemmas.Category.Ribbon
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Turnable
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Turning
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The ribbon category of sliced diagrams

Carrying one bundle of strands over another makes the monoidal category of sliced diagrams
braided. Under the duals by nested minima and maxima the mate of a diagram is the diagram turned
half round. The twist of a bundle is a loop of the whole bundle, positive on each strand; it is
inverse to the Drinfeld morphism followed by the identification of the double dual.
-/

open CategoryTheory MonoidalCategory BraidedCategory ExactPairing

namespace Canon

universe u v

namespace SlicedTangle.DiagramCategory

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {X Y Z : DiagramCategory κ Coupon}

/-- The diagram in which the bundle `X` crosses the bundle `Y`, on top when `o` holds. -/
def crossingDiagram (o : Bool) (X Y : DiagramCategory κ Coupon) :
    SlicedTangle κ Coupon (X ⊗ Y).ends (Y ⊗ X).ends :=
  ⟨braidWord o X.ends Y.ends, isPath_braidWord o X.ends Y.ends⟩

/-- The braiding: the bundle from the lower left crosses on top of the other.

-/
def braiding (X Y : DiagramCategory κ Coupon) : X ⊗ Y ≅ Y ⊗ X where
  hom := homMk (crossingDiagram true X Y)
  inv := homMk (crossingDiagram false Y X)
  hom_inv_id := homMk_eq_of_wordIsotopic (wordIsotopic_braidWord_back _ X.ends Y.ends)
  inv_hom_id := homMk_eq_of_wordIsotopic (wordIsotopic_braidWord_back _ Y.ends X.ends)

theorem braiding_natural_right (U : DiagramCategory κ Coupon) {X Y : DiagramCategory κ Coupon}
    (f : X ⟶ Y) : U ◁ f ≫ (braiding U Y).hom = (braiding U X).hom ≫ f ▷ U := by
  induction f using hom_ind with | h d => ?_
  exact homMk_eq_of_wordIsotopic (wordIsotopic_braidWord_natural_right true U.ends d.isPath)

theorem braiding_natural_left {X Y : DiagramCategory κ Coupon} (f : X ⟶ Y)
    (U : DiagramCategory κ Coupon) : f ▷ U ≫ (braiding Y U).hom = (braiding X U).hom ≫ U ◁ f := by
  induction f using hom_ind with | h d => ?_
  exact homMk_eq_of_wordIsotopic (wordIsotopic_braidWord_natural_left true U.ends d.isPath)

theorem hexagon_forward (X Y Z : DiagramCategory κ Coupon) :
    (α_ X Y Z).hom ≫ (braiding X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (braiding X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (braiding X Z).hom := by
  simp only [associator_hom_eq, eqToHom_eq_homMk, braiding, whiskerLeft_homMk,
    homMk_whiskerRight, homMk_comp]
  refine homMk_eq_of_wordIsotopic ?_
  simpa [crossingDiagram] using
    (wordIsotopic_braidWord_append_right true X.ends Y.ends Z.ends).cast (by simp) (by simp)

theorem hexagon_reverse (X Y Z : DiagramCategory κ Coupon) :
    (α_ X Y Z).inv ≫ (braiding (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      X ◁ (braiding Y Z).hom ≫ (α_ X Z Y).inv ≫ (braiding X Z).hom ▷ Y := by
  simp only [associator_inv_eq, eqToHom_eq_homMk, braiding, whiskerLeft_homMk,
    homMk_whiskerRight, homMk_comp]
  exact homMk_eq_of_slices (by
    simp [crossingDiagram, braidWord_append_left])

/-- The braiding of sliced diagrams: one bundle of strands passes over the other.


-/
instance braidedCategory : BraidedCategory (DiagramCategory κ Coupon) where
  braiding := braiding
  braiding_naturality_right := braiding_natural_right
  braiding_naturality_left := braiding_natural_left
  hexagon_forward := hexagon_forward
  hexagon_reverse := hexagon_reverse

/-- The mate of a diagram is the diagram turned half round. -/
theorem rightAdjointMate_homMk {X Y : DiagramCategory κ Coupon}
    (d : SlicedTangle κ Coupon X.ends Y.ends) :
    (homMk d)ᘁ = homMk ⟨rightTurn X.ends Y.ends d.slices, isPath_rightTurn d.isPath⟩ := by
  simp only [rightAdjointMate, rightDual_eq, associator_inv_eq,
    rightUnitor_inv_eq, leftUnitor_hom_eq, eqToHom_eq_homMk, whiskerLeft_homMk, homMk_whiskerRight]
  exact homMk_eq_of_slices (by
    simp [SlicedTangle.copy, SlicedTangle.id, rightTurn, Function.comp_def, Slice.whisker_whisker])

theorem isPath_twistWord (s : List (TangleEnd κ)) :
    IsPath (Coupon := Coupon) s (twistWord s) s := by
  refine IsPath.append (t := s ++ (s ++ dualEnds s)) ?_
    (IsPath.append (t := s ++ (dualEnds s ++ s)) ?_ ?_)
  · simpa using (isPath_cupsWord (Coupon := Coupon) s).whisker s []
  · simpa using (isPath_braidWord (Coupon := Coupon) false s (dualEnds s)).whisker s []
  · simpa using (isPath_capsWord (Coupon := Coupon) s).whisker [] s

/-- The twist of a bundle as a morphism. -/
def twistHom (X : DiagramCategory κ Coupon) : X ⟶ X :=
  homMk ⟨twistWord X.ends, isPath_twistWord X.ends⟩

theorem twistHom_eq (X : DiagramCategory κ Coupon) :
    twistHom X = eqToHom (rightDual_rightDual X).symm ≫
      (rightDualIso (exactPairing_swap X Xᘁ)
        (HasRightDual.exact : ExactPairing Xᘁ (Xᘁ)ᘁ)).inv := by
  let := exactPairing_swap X Xᘁ
  change _ = _ ≫ ((ρ_ (Xᘁ)ᘁ).inv ≫ (Xᘁ)ᘁ ◁ (η_ X Xᘁ ≫ (β_ Xᘁ X).inv) ≫ (Xᘁ)ᘁ ◁ 𝟙 Xᘁ ▷ X ≫
    (α_ _ _ _).inv ≫ ε_ Xᘁ (Xᘁ)ᘁ ▷ X ≫ (λ_ X).hom)
  simp only [rightDual_eq, associator_inv_eq, rightUnitor_inv_eq,
    leftUnitor_hom_eq, eqToHom_eq_homMk, id_eq_homMk, whiskerLeft_homMk, homMk_whiskerRight,
    BraidedCategory.braiding, braiding]
  exact homMk_eq_of_slices (by
    simp [twistWord, crossingDiagram, rightDual_eq, SlicedTangle.copy, SlicedTangle.id])

theorem drinfeldMorphism_comp_twistHom (X : DiagramCategory κ Coupon) :
    (drinfeldMorphism X ≫ eqToHom (rightDual_rightDual X)) ≫ twistHom X = 𝟙 X := by
  simp [twistHom_eq, drinfeldMorphism_eq]

theorem twistHom_comp_drinfeldMorphism (X : DiagramCategory κ Coupon) :
    twistHom X ≫ drinfeldMorphism X ≫ eqToHom (rightDual_rightDual X) = 𝟙 X := by
  simp [twistHom_eq, drinfeldMorphism_eq]

/-- The twist of a bundle of strands; its inverse is the Drinfeld morphism followed by the
identification of the double dual. -/
def twistIso (X : DiagramCategory κ Coupon) : X ≅ X where
  hom := twistHom X
  inv := drinfeldMorphism X ≫ eqToHom (rightDual_rightDual X)
  hom_inv_id := twistHom_comp_drinfeldMorphism X
  inv_hom_id := drinfeldMorphism_comp_twistHom X

theorem doubleMate_comp_eqToHom {X Y : DiagramCategory κ Coupon} (f : X ⟶ Y) :
    (fᘁ)ᘁ ≫ eqToHom (rightDual_rightDual Y) = eqToHom (rightDual_rightDual X) ≫ f := by
  induction f using hom_ind with | h d => ?_
  refine (congrArg (· ≫ eqToHom _) ((congrArg (rightAdjointMate ·) (rightAdjointMate_homMk d)).trans
    (rightAdjointMate_homMk (X := Yᘁ) (Y := Xᘁ) ⟨_, isPath_rightTurn d.isPath⟩))).trans ?_
  simp only [eqToHom_eq_homMk, homMk_comp]
  refine homMk_eq_of_wordIsotopic ?_
  simpa [SlicedTangle.copy, SlicedTangle.id, SlicedTangle.comp, rightDual_eq] using
    (wordIsotopic_rightTurn_rightTurn d.isPath).cast (dualEnds_dualEnds X.ends).symm rfl

theorem twistHom_naturality {X Y : DiagramCategory κ Coupon} (f : X ⟶ Y) :
    f ≫ twistHom Y = twistHom X ≫ f := by
  have e : f ≫ (twistIso Y).inv = (twistIso X).inv ≫ f := by
    change f ≫ drinfeldMorphism Y ≫ _ = (drinfeldMorphism X ≫ _) ≫ f
    rw [drinfeldMorphism_naturality_assoc, doubleMate_comp_eqToHom, Category.assoc]
  exact ((Iso.eq_comp_inv (twistIso Y)).1 ((Category.assoc _ _ _).trans
    ((Iso.eq_inv_comp (twistIso X)).1 e)).symm)

theorem rightDualTensorIso_hom_eq (X Y : DiagramCategory κ Coupon) :
    (rightDualTensorIso X Y).hom =
      eqToHom (DiagramCategory.ext (by simp [rightDual_eq])) := by
  refine Eq.symm ?_
  apply @whiskerRight_comp_evaluation_injective _ _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) _ ExactPairing.tensor
  refine Eq.trans ?_ (rightDualIso_hom_whiskerRight_comp_evaluation HasRightDual.exact
    ExactPairing.tensor).symm
  rw [ExactPairing.tensor_evaluation]
  simp only [monoidalComp, Category.id_comp]
  simp
  simp only [rightDual_eq, associator_hom_eq, associator_inv_eq, leftUnitor_hom_eq,
    eqToHom_eq_homMk, whiskerLeft_homMk, homMk_whiskerRight]
  exact homMk_eq_of_slices (by
    simp [SlicedTangle.copy, SlicedTangle.id, capsWord_append, Function.comp_def,
      Slice.whisker_whisker])

theorem rightAdjointMate_eqToHom {X Y : DiagramCategory κ Coupon} (h : X = Y) :
    (eqToHom h)ᘁ = eqToHom (congrArg dualObj h).symm := by
  subst h; simp [rightDual_eq]

theorem eqToHom_tensorHom_eqToHom {X X' Y Y' : DiagramCategory κ Coupon} (h : X = X')
    (h' : Y = Y') : eqToHom h ⊗ₘ eqToHom h' = eqToHom (by rw [h, h']) := by
  subst h; subst h'; simp

theorem twistHom_tensor (X Y : DiagramCategory κ Coupon) :
    twistHom (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫ (twistHom X ⊗ₘ twistHom Y) := by
  have key : (twistIso X).inv ⊗ₘ (twistIso Y).inv =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ (twistIso (X ⊗ Y)).inv := by
    have hinv : (rightDualTensorIso X Y).inv =
        eqToHom (DiagramCategory.ext (by simp [rightDual_eq])) := by
      rw [← cancel_epi (rightDualTensorIso X Y).hom, Iso.hom_inv_id, rightDualTensorIso_hom_eq]
      simp
    change ((drinfeldMorphism X ≫ _) ⊗ₘ (drinfeldMorphism Y ≫ _)) = _
    rw [← MonoidalCategory.tensorHom_comp_tensorHom, drinfeldMorphism_tensor, hinv,
      rightAdjointMate_eqToHom, rightDualTensorIso_hom_eq, eqToHom_tensorHom_eqToHom]
    simp [twistIso]
  have natural : (twistHom X ⊗ₘ twistHom Y) ≫ (β_ X Y).hom ≫ (β_ Y X).hom =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ (twistHom X ⊗ₘ twistHom Y) := by
    rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality]
  rw [← natural]
  calc
    twistHom (X ⊗ Y) = ((twistHom X ⊗ₘ twistHom Y) ≫
        ((twistIso X).inv ⊗ₘ (twistIso Y).inv)) ≫ twistHom (X ⊗ Y) := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom,
        show twistHom X ≫ (twistIso X).inv = 𝟙 X from (twistIso X).hom_inv_id,
        show twistHom Y ≫ (twistIso Y).inv = 𝟙 Y from (twistIso Y).hom_inv_id]
      simp
    _ = _ := by
      rw [key]
      simp only [Category.assoc]
      rw [show (twistIso (X ⊗ Y)).inv ≫ twistHom (X ⊗ Y) = 𝟙 _ from
        (twistIso (X ⊗ Y)).inv_hom_id]
      simp

theorem twistHom_rightDual_singleton (a : TangleEnd κ) :
    twistHom (Coupon := Coupon) (dualObj ⟨[a]⟩) = (twistHom (Coupon := Coupon) ⟨[a]⟩)ᘁ := by
  have curlHom (b : TangleEnd κ) : WordIsotopic (Coupon := Coupon) [b] [b] (twistWord [b])
      [⟨[b], .cup b, []⟩, ⟨[], .crossing b b true, [b.flip]⟩, ⟨[b], .cap b, []⟩] := by
    have h := (wordIsotopic_crossing_cap (Coupon := Coupon) b b true).symm.appendLeft
      (u := [b]) (v := [⟨[b], .cup b, []⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    simpa [twistWord, cupsWord, capsWord, braidWord, passRight, Slice.whisker] using h
  rw [show twistHom (Coupon := Coupon) ⟨[a]⟩ = homMk ⟨_, (curlHom a).isPath_right⟩ from
      homMk_eq_of_wordIsotopic (curlHom a),
    show twistHom (Coupon := Coupon) (dualObj ⟨[a]⟩) = homMk ⟨_, (curlHom a.flip).isPath_right⟩
      from homMk_eq_of_wordIsotopic (curlHom a.flip)]
  refine Eq.trans ?_ (rightAdjointMate_homMk _).symm
  refine homMk_eq_of_wordIsotopic ?_
  have e₁ := ((wordIsotopic_cup_crossing (Coupon := Coupon) a a true).whisker [a.flip]
    [a.flip]).appendLeft (u := [a.flip]) (v := [⟨[a.flip], .cup a, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) |>.appendRight
    (u := [a.flip]) (v := [⟨[a.flip, a], .cap a, [a.flip]⟩, ⟨[], .cap a.flip, [a.flip]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have e₂ := ((wordIsotopic_comm (Coupon := Coupon) (s := [a.flip, a]) (t := [])
    (w := [⟨[], .cap a.flip, []⟩]) (s' := [a.flip, a, a.flip]) (t' := [a.flip])
    (v := [⟨[], .crossing a.flip a false, [a.flip]⟩, ⟨[], .cap a, [a.flip]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) []).symm.appendLeft
    (u := [a.flip]) (v := [⟨[a.flip], .cup a, []⟩, ⟨[a.flip], .cup a, [a, a.flip]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]))
  have e₃ := (wordIsotopic_cup_cap_left (Coupon := Coupon) a.flip [] [a, a.flip]).appendLeft
    (u := [a.flip]) (v := [⟨[a.flip], .cup a, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) |>.appendRight
    (u := [a.flip]) (v := [⟨[], .crossing a.flip a false, [a.flip]⟩, ⟨[], .cap a, [a.flip]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have e₄ := (wordIsotopic_cup_crossing (Coupon := Coupon) a.flip a false).appendRight
    (u := [a.flip]) (v := [⟨[], .cap a, [a.flip]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have e₅ := (WordIsotopic.of_move (s := [a.flip]) (t := [a.flip])
    (Or.inl (Move.curl (Coupon := Coupon) a.flip true))
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])).symm
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
    List.cons_append, TangleEnd.flip_flip, Bool.not_true, Bool.not_false] at e₁ e₂ e₃ e₄ e₅
  simp only [rightTurn, cupsWord, capsWord, dualEnds_cons,
    dualEnds_nil, List.map_cons, List.map_nil, Slice.whisker, List.append_nil,
    List.nil_append, List.cons_append, TangleEnd.flip_flip]
  exact (e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅)))).symm

theorem twistHom_rightDual (X : DiagramCategory κ Coupon) : twistHom Xᘁ = (twistHom X)ᘁ := by
  obtain ⟨s⟩ := X
  induction s with
  | nil =>
    refine Eq.trans ?_ (rightAdjointMate_homMk _).symm
    exact homMk_eq_of_slices (by
      simp [twistWord, rightTurn, cupsWord, capsWord, braidWord, rightDual_eq])
  | cons a s ih =>
    exact rightDual_tensor_of_balanced twistHom twistHom_naturality twistHom_tensor (X := ⟨[a]⟩)
      (Y := ⟨s⟩) (twistHom_rightDual_singleton a) ih

/-- Sliced diagrams up to isotopy form a ribbon category: the twist of a bundle of strands is a
positive full twist of the whole bundle.


-/
instance ribbonCategory : RibbonCategory (DiagramCategory κ Coupon) where
  twist := twistIso
  twist_naturality := twistHom_naturality
  twist_tensor := twistHom_tensor
  twist_rightDual := twistHom_rightDual

end SlicedTangle.DiagramCategory

end Canon
