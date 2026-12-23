import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SheavesAtLabels

/-!
# A sheaf at the marked labels, and one at all labels

The exterior product of a sheaf with one at its marked labels is restricted to the graph of the
marks.  The result is a tensor product, where the second factor is a pullback.

## Main definitions

* `CategoryTheory.TensorPullback.graphProduct`: the restriction of an exterior product to a graph.
* `SatakeTheory.graphColour`: a sheaf at all labels, with one at the marked ones.
* `SatakeTheory.ColourValues.allMarked`: values of colours whose labels are those of the module.
-/

universe v₁ v₂ u₁ u₂ u

open CategoryTheory Opposite MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  SatakeTheory.CoarseFunctor

noncomputable section

section

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜) {Y Y₀ Z : S}
  {p : Y ⟶ Z} {s : Z ⟶ Y} (hs : p ≫ s = 𝟙 Y) (f : Z ⟶ Y₀)

/-- **The restriction of an exterior product to the graph** of `p ≫ f`. -/
def CategoryTheory.TensorPullback.graphProduct (A : 𝒜 Y₀) (B : 𝒜 Y) :
    (F.map p).obj ((F.map s).obj B ⊗ (F.map f).obj A) ≅ B ⊗ (F.map (p ≫ f)).obj A :=
  (Functor.Monoidal.μIso (F.map p) _ _).symm ≪≫ (((F.comp hs).app B ≪≫ (F.idIso B).symm) ⊗ᵢ
    (F.comp rfl).app A)

end

namespace SatakeTheory

open NewLabels

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) {r : ℕ}
  (Q : NewLabels.{u + 1} (r + 1))

/-- The marked labels, among all. -/
abbrev graphSpread : (labelledSpreads X W).obj (op ((forgetMarks (r + 1)).obj Q)) ⟶
    (labelledSpreads X W).obj (op ⟨r, Fin.elim0⟩) :=
  (labelledSpreads X W).map ((joinMarks r).app Q).op ≫
    (firstLabels X W).app (op ((withFirst r).obj Q))

/-- All labels, among the marked ones and all. -/
theorem joinMarks_allLabels : (labelledSpreads X W).map ((joinMarks r).app Q).op ≫
    (secondLabels X W).app (op ((withFirst r).obj Q)) = 𝟙 _ := by
  refine (spreadDiagonal_comp X W _ _).symm.trans
    ((congrArg (spreadDiagonal X W) (funext fun i => ?_)).trans (spreadDiagonal_id X W))
  exact congrArg ULift.up (congrArg (Sum.elim Q.label id)
    (Equiv.symm_apply_apply (unionLabels r Q.card) (.inr i.down)))

variable {X W} {𝒜 : Prestack k → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜) {Q}

/-- **A sheaf at all labels, with one at the marked ones.** -/
abbrev graphColour (A : 𝒜 ((labelledSpreads X W).obj (op ⟨r, Fin.elim0⟩)))
    (B : 𝒜 ((labelledSpreads X W).obj (op ((forgetMarks (r + 1)).obj Q)))) :=
  F.graphProduct (joinMarks_allLabels X W Q) ((firstLabels X W).app (op ((withFirst r).obj Q))) A B

section

variable {𝒳 𝒴 𝒦 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒦]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳}

/-- The values of a colour with the labels of the module, which are all marked. -/
def ColourValues.allMarked {F : 𝒦 ⥤ 𝒳} {M N : 𝒦 ⥤ 𝒴} (v : ColourValues P P' c
      ((Functor.const 𝒦).map (MainEquivalence.actAt.{u} (r := r) id id)) F M N) :
    ColourValues P P' c (Functor.whiskerLeft ((Functor.const 𝒦).obj (NewLabels.allMarked r))
      (actMarked (r + 1))) F M N where
  pair := v.pair
  toModule := v.toModule
  colour := v.colour
  act := v.act
  isHomLift_pair f := (besideMarked (r + 1)).map_id (NewLabels.allMarked r) ▸ v.isHomLift_pair f
  isHomLift_value f := (NewLabels.over (PlainOperator.moduleObject (r + 1)) ⋙
    LabelledOperator.relabel).map_id (NewLabels.allMarked r) ▸ v.isHomLift_value f
  isStronglyCocartesian_toModule := v.isStronglyCocartesian_toModule
  isHomLift_colour := v.isHomLift_colour
  isStronglyCocartesian_act := v.isStronglyCocartesian_act

end

end SatakeTheory

end
