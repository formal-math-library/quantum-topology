/-
The category of coloured ribbon graphs is a ribbon category.
-/
import Canon.Lemmas.Links3.Tangle.TurnedDiagram
import Canon.Lemmas.Pivotal.CurlRibbon
import Canon.Lemmas.TensorCat.PivotalTwistBalanced
import Canon.Published3.Tangle.RibbonGraphTwist

/-!
# The category of coloured ribbon graphs is a ribbon category

A ribbon graph slides through the evaluations of the duality on both sides, and becomes the graph
turned by half a turn, which is its mate.  Hence the dualities form a pivotal structure, and the
twist of rows of ends is the twist of this structure: it is natural, and it is compatible with the
braiding and with the duals.

## Main results

* `RibbonGraphCat.pivotalCategory`: the pivotal structure.
* `RibbonGraphCat.twist`: the twist, as an automorphism of the identity functor.
* `RibbonGraphCat.isRibbon_twist`: the category of coloured ribbon graphs is a ribbon category.
-/

universe u v

namespace Published3.RibbonGraphCat

open CategoryTheory MonoidalCategory SlicedTangle Diagram.Layered

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)} {X Y : RibbonGraphCat bot top}

/-- The mate of a ribbon graph is the graph turned by half a turn. -/
theorem rightAdjointMate_homMk (T : SlicedTangle bot top X.ends Y.ends) :
    rightAdjointMate (homMk T : X ⟶ Y) =
      homMk (X := dual Y) (Y := dual X) ⟨turnWord bot top T.1, isPath_turnWord T.2⟩ := by
  apply PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq (B := X) (B' := (Xᘁ : _))
  rw [rightAdjointMate_comp_evaluation]
  exact homMk_eq_of_wordEquivalent (wordEquivalent_turn_left T.2) rfl rfl

/-- A ribbon graph slides through the evaluations on the other side as its mate. -/
theorem whiskerRight_comp_evaluation (f : X ⟶ Y) :
    f ▷ (Yᘁ : RibbonGraphCat bot top) ≫ (exactPairingDual Y).evaluation' =
      X ◁ rightAdjointMate f ≫ (exactPairingDual X).evaluation' := by
  obtain ⟨T, rfl⟩ := homMk_surjective f
  rw [rightAdjointMate_homMk]
  exact homMk_eq_of_wordEquivalent (wordEquivalent_turn_right T.2) rfl rfl

/-- If the evaluations of two dualities are nested caps, then so is the evaluation of their tensor
product. -/
theorem evaluation_tensor_eq {X Y X' Y' : RibbonGraphCat bot top} (p : ExactPairing X X')
    (q : ExactPairing Y Y') (hY : dualEnds Y.ends = Y'.ends)
    {h₁ : IsPath TangleEnd.flip bot top (X'.ends ++ X.ends) (capsWord X.ends) []}
    {h₂ : IsPath TangleEnd.flip bot top (Y'.ends ++ Y.ends) (capsWord Y.ends) []}
    (hp : p.evaluation' = homMk ⟨capsWord X.ends, h₁⟩)
    (hq : q.evaluation' = homMk ⟨capsWord Y.ends, h₂⟩)
    (h : IsPath TangleEnd.flip bot top ((Y'.ends ++ X'.ends) ++ (X.ends ++ Y.ends))
      (capsWord (X.ends ++ Y.ends)) []) :
    (@ExactPairing.tensor _ _ _ X Y X' Y' p q).evaluation' =
      homMk ⟨capsWord (X.ends ++ Y.ends), h⟩ := by
  change 𝟙 _ ⊗≫ Y' ◁ (p.evaluation' ▷ Y) ⊗≫ q.evaluation' = _
  rw [hp, hq]
  refine homMk_eq_of_word ?_
  simp [SlicedTangle.comp, SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight, SlicedTangle.id,
    capsWord_append, SlicedWord.map_whisker_map_whisker, hY, -List.map_map]

/-- The dual of a tensor product is the tensor product of the duals in the opposite order. -/
theorem dual_tensor (X Y : RibbonGraphCat bot top) :
    (dual Y ⊗ dual X).ends = (dual (X ⊗ Y)).ends :=
  (dualEnds_append X.ends Y.ends).symm

/-- The canonical isomorphism between the tensor product of the duals and the dual of a tensor
product is given by vertical strands. -/
theorem rightDualTensorIso_inv (X Y : RibbonGraphCat bot top) :
    (rightDualTensorIso X Y).inv = (strands (dual_tensor X Y)).hom := by
  apply PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq (B := X ⊗ Y)
    (B' := ((X ⊗ Y)ᘁ : RibbonGraphCat bot top))
  refine (PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation ExactPairing.tensor
    HasRightDual.exact).trans ?_
  refine (evaluation_tensor_eq (exactPairing X) (exactPairing Y) rfl rfl rfl ?_).trans ?_
  · exact (congrArg (fun r => IsPath TangleEnd.flip bot top (r ++ (X.ends ++ Y.ends))
      (capsWord (X.ends ++ Y.ends)) []) (dual_tensor X Y)).mpr (isPath_capsWord _)
  · exact homMk_eq_of_word rfl

/-- The evaluation of a tensor product on the other side is the one of the tensor product of the
dualities. -/
theorem evaluation_tensor (X Y : RibbonGraphCat bot top) :
    (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫ (exactPairingDual (X ⊗ Y)).evaluation' =
      @ExactPairing.evaluation _ _ _
        ((Yᘁ : RibbonGraphCat bot top) ⊗ (Xᘁ : RibbonGraphCat bot top)) (X ⊗ Y)
        (@ExactPairing.tensor _ _ _ (Yᘁ : RibbonGraphCat bot top)
          (Xᘁ : RibbonGraphCat bot top) Y X (exactPairingDual Y) (exactPairingDual X)) := by
  rw [rightDualTensorIso_inv]
  symm
  refine (evaluation_tensor_eq (X := dual Y) (Y := dual X) (exactPairingDual Y) (exactPairingDual X)
    (dualEnds_dualEnds X.ends) rfl rfl ?_).trans ?_
  · have h := isPath_capsWord (bot := bot) (top := top) (dualEnds (X.ends ++ Y.ends))
    rwa [dualEnds_dualEnds, dualEnds_append] at h
  · exact homMk_eq_of_word (congrArg capsWord (dual_tensor X Y))

/-- The category of coloured ribbon graphs is pivotal: the duality on the other side identifies a
row with its double dual. -/
abbrev pivotalCategory : PivotalCategoryB (RibbonGraphCat bot top) :=
  PivotalCategoryB.ofLeftDualPairings exactPairingDual whiskerRight_comp_evaluation
    evaluation_tensor

attribute [local instance] pivotalCategory

/-- The twist of the category of coloured ribbon graphs, as an automorphism of the identity
functor. -/
noncomputable def twist (bot top : K → List (TangleEnd I)) :
    𝟭 (RibbonGraphCat bot top) ≅ 𝟭 (RibbonGraphCat bot top) :=
  TensorCat.pivotalTwist _ PivotalCategoryB.pivotalIso PivotalCategoryB.pivotalIso_naturality

/-- The component of the twist at a row is the positive full twist. -/
theorem twist_hom_app (X : RibbonGraphCat bot top) : (twist bot top).hom.app X = twistHom X := by
  have h := TensorCat.pivotalTwist_hom_app_comp_drinfeldMorphism (RibbonGraphCat bot top) X
  rw [← cancel_mono (TensorCat.drinfeldMorphism X)]
  exact h.trans (curlMorphism_comp_drinfeldMorphism X (exactPairingDual X)).symm

/-- The twist is compatible with the braiding. -/
theorem isTwist_twist : TensorCat.IsTwist (twist bot top) :=
  TensorCat.isTwist_pivotalTwist (RibbonGraphCat bot top)

/-- The mate of the twist of one strand is the twist of the dual strand. -/
theorem rightMate_twist_one (a : TangleEnd I) :
    let X : RibbonGraphCat bot top := ⟨[a]⟩
    Pivotal.rightMate X (Xᘁ : RibbonGraphCat bot top) X (Xᘁ : RibbonGraphCat bot top)
      ((twist bot top).hom.app X) = (twist bot top).hom.app (Xᘁ : RibbonGraphCat bot top) := by
  intro X
  let _ := exactPairingDual X
  have h₁ : Pivotal.rightPartialTrace X (Xᘁ : RibbonGraphCat bot top) (β_ X X).hom =
      (twist bot top).hom.app X := (twist_hom_app X).symm
  refine TensorCat.IsTwist.rightMate_app_of_curl isTwist_twist X (Xᘁ : RibbonGraphCat bot top) h₁ ?_
  rw [← cancel_epi ((twist bot top).hom.app X), Iso.hom_inv_id_app, ← h₁]
  exact homMk_eq ((wordEquivalent_curl_curl a true).2.2.mono fun _ _ h => .inl h)

/-- The twist is compatible with the duals, so that the category of coloured ribbon graphs is a
ribbon category. -/
theorem isRibbon_twist : TensorCat.IsRibbon (twist bot top) := by
  refine ⟨isTwist_twist, fun ⟨s⟩ => ?_⟩
  induction s with
  | nil => exact isTwist_twist.rightMate_app_unit ((𝟙_ (RibbonGraphCat bot top))ᘁ : _)
  | cons a s ih =>
    exact isTwist_twist.rightMate_app_tensor_rightDual (X := (⟨[a]⟩ : RibbonGraphCat bot top))
      (Y := ⟨s⟩) (rightMate_twist_one a) ih

end Published3.RibbonGraphCat
