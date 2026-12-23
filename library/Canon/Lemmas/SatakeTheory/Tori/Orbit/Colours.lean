import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.LanglandsTheory.Tori.ColourInverse
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Structure

/-!
# The colours of a family embedded by an orbit

A family over operators is mapped to sections of colours with labels by the orbit of an object.  The
value of a section at a single label has the colours of the family beside the one that acts on the
module.  So a map between two such families that agrees with their maps to the sections keeps the
colours.

## Main results

* `SatakeTheory.ColourEmbedding.areNaturallyEquivalentOver_map_colours`: the colours of a section.
* `SatakeTheory.ColourEmbedding.areNaturallyEquivalentOver_colours`: maps that keep the colours.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory

/-- An operator with a single new label. -/
def LabelledOperator.atPoint : PlainOperator.{w} ⥤ LabelledOperator.{w} where
  obj X := ⟨X, 0, fun _ => 0⟩
  map f := ⟨f, id, Function.surjective_id, fun _ => rfl⟩

namespace ColourEmbedding

variable {E R : SSet.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}

/-- The value of a section at a single label. -/
def valueAtPoint (r : R ⟶ nerve FactorisationOperad.{w}) : colourSections r ⟶ newColours r :=
  SectionFamily.valueMap (𝟙 _) (SectionFamily.proj _ _ ≫ nerveMap LabelledOperator.atPoint) rfl

/-- The objects of a family with a single new label. -/
def withPoint (q : E ⟶ nerve PlainOperator.{w}) :
    E ⟶ (matchedPairs q (nerveMap LabelledOperator.proj) : SSet.{w}) :=
  Subcomplex.lift (CartesianMonoidalCategory.lift (𝟙 E) (q ≫ nerveMap LabelledOperator.atPoint))
    (by rintro n _ ⟨x, rfl⟩; rfl)

/-- Pulling the module back to other labels changes no colours. -/
theorem nerveHomotopy_toRelabel_colours :
    nerveMap LabelledOperator.atPoint.{w} ▷ Δ[1] ≫ nerveHomotopy LabelledOperator.toRelabel ≫
      nerveMap PlainOperator.colours = fst _ _ ≫ nerveMap PlainOperator.colours := by
  rw [nerveHomotopy_whiskerRight, nerveMap_whiskerRight_nerveHomotopy, ← nerveHomotopy_id]
  exact nerveHomotopy_congr rfl rfl fun X => HEq.rfl

variable {q : E ⟶ nerve PlainOperator.{w}} {col : E ⟶ R}
  (Y : ColourEmbedding q r col)

/-- The value at a single label of the section of an object. -/
theorem map_valueAtPoint : Y.map ≫ valueAtPoint r = withPoint q ≫ Y.restrict ≫ Y.adjoint := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
  have hz : (z, (q ≫ nerveMap LabelledOperator.atPoint).app n z) ∈
    (matchedPairs q (nerveMap LabelledOperator.proj)).obj n := ((withPoint q).app n z).2
  exact Y.eval_map z _ hz.symm hz

variable (hr : IsCoCartesianFibration r) (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)
  (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e))

include hr hcol hcc in
/-- **The colours of the section of an object** are those of the object. -/
theorem areNaturallyEquivalentOver_map_colours :
    AreNaturallyEquivalentOver r (Y.map ≫ valueAtPoint r ≫ Y.kept) col := by
  have := hr.1
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left (withPoint q ≫ Y.restrict)
    Y.adjoint_kept
  obtain ⟨H, hH, hH₀, hH₁, hHe⟩ := Y.isTransportOf_restrict
  have h₂ : AreNaturallyEquivalentOver r col
      (withPoint q ≫ Y.restrict ≫ pullback.fst _ _ ≫ col) := by
    refine (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hr).2
      ⟨withPoint q ▷ Δ[1] ≫ H ≫ col, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
    · have h : withPoint q ≫ (matchedPairs q (nerveMap LabelledOperator.proj)).ι ≫ snd _ _ =
          q ≫ nerveMap LabelledOperator.atPoint := rfl
      rw [Category.assoc, Category.assoc, hcol, reassoc_of% hH, ← comp_whiskerRight_assoc, h,
        comp_whiskerRight_assoc, nerveHomotopy_toRelabel_colours, whiskerRight_fst_assoc]
    · rw [lift_whiskerRight_assoc, const_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
      exact hcc _ (hHe _)
    · rw [ι₀_comp_assoc, reassoc_of% hH₀]
      rfl
    · rw [ι₁_comp_assoc, reassoc_of% hH₁]
  rw [← Category.assoc, map_valueAtPoint]
  simp only [Category.assoc] at h₁ ⊢
  exact CatTransfer.areNaturallyEquivalentOver_trans hr h₁
    (CatTransfer.areNaturallyEquivalentOver_symm hr h₂)

/-- The colours of a section lie over those of the operators. -/
theorem valueAtPoint_kept_comp : (valueAtPoint r ≫ Y.kept) ≫ r = SectionFamily.proj _ _ ≫
    nerveMap (LabelledOperator.atPoint ⋙ LabelledOperator.relabel ⋙ PlainOperator.colours) := by
  obtain ⟨H, hH, -, hH₁, -⟩ := Y.isTransportOf_kept
  rw [← hH₁, Category.assoc, Category.assoc, hH, ι₁_comp_assoc, ι₁_nerveHomotopy]
  have h : valueAtPoint r ≫ pullback.snd r (nerveMap LabelledOperator.colours) =
      SectionFamily.proj _ _ ≫ nerveMap LabelledOperator.atPoint :=
    SectionFamily.valueMap_comp _ _ _
  rw [reassoc_of% h]
  rfl

/-- **A map between two families that agrees with their maps to the sections keeps the
colours.** -/
theorem areNaturallyEquivalentOver_colours (hr : IsCoCartesianFibration r) {E₁ E₂ : SSet.{w}}
    {q₁ : E₁ ⟶ nerve PlainOperator.{w}} {q₂ : E₂ ⟶ nerve PlainOperator.{w}} {col₁ : E₁ ⟶ R}
    {col₂ : E₂ ⟶ R} (hcol₁ : col₁ ≫ r = q₁ ≫ nerveMap PlainOperator.colours)
    (hcol₂ : col₂ ≫ r = q₂ ≫ nerveMap PlainOperator.colours)
    (hcc₁ : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge r (col₁.app _ e))
    (hcc₂ : ∀ e, IsCoCartesianEdge q₂ e → IsCoCartesianEdge r (col₂.app _ e))
    (Y₁ : ColourEmbedding q₁ r col₁) (Y₂ : ColourEmbedding q₂ r col₂) {Φ : E₁ ⟶ E₂}
    (hΦ : AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ Y₂.map) Y₁.map) :
    AreNaturallyEquivalentOver r (Φ ≫ col₂) col₁ := by
  have := hr.1
  have h₀ := Y₂.isTransportOf_kept.equivalent hr Y₁.isTransportOf_kept
    (CatTransfer.areNaturallyEquivalentOver_rfl _)
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left Φ
    (Y₂.areNaturallyEquivalentOver_map_colours hr hcol₂ hcc₂)
  have h₂ := LanglandsTheory.areNaturallyEquivalentOver_comp_base (r := r) _
    Y₂.valueAtPoint_kept_comp hΦ
  have h₃ := CatTransfer.areNaturallyEquivalentOver_comp_left (Y₁.map ≫ valueAtPoint r) h₀
  have h₄ := Y₁.areNaturallyEquivalentOver_map_colours hr hcol₁ hcc₁
  simp only [Category.assoc] at h₁ h₂ h₃ h₄
  exact CatTransfer.areNaturallyEquivalentOver_trans hr
    (CatTransfer.areNaturallyEquivalentOver_symm hr h₁)
    (CatTransfer.areNaturallyEquivalentOver_trans hr h₂
      (CatTransfer.areNaturallyEquivalentOver_trans hr h₃ h₄))

end ColourEmbedding

end SatakeTheory
