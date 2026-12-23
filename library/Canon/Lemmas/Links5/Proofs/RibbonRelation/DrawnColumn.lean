/-
A graph with a drawing in the cube and straight rows below and above it shows the word in the
column.
-/
import Canon.Bridge.Proofs.CGP.Exists.Straight
import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.Faces
import Canon.Lemmas.Links5.Proofs.RibbonRelation.FlatRow
import Canon.Lemmas.Links5.Proofs.RibbonRelation.GlueCube

/-!
# A drawing between straight rows

A graph that agrees with a drawing in the cube of a chart and is straight at the places of nested
rows below and above it shows the word of the drawing in the column.

## Main results

* `Links5.RibbonRelation.isColumnWord_of_agreesWith`
-/

universe u v w

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace Links5.RibbonRelation

open Canon (ClosedEmbeddedRibbonGraph CouponColour ManifoldOrientation SlicedTangle TangleEnd)
open Canon.Skein (GraphAgreesWith IsDrawing IsFramedLeft IsPositiveEmbedding IsStraightRow
  RibbonPicture SpacePicture columnBox columnBox_subset isWordPicture_prolonged
  mem_closedBox_or_of_mem_columnBox)
open RibbonSkein.OtherBridge

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {δ : ℝ}
  {K : RibbonPicture V (CouponColour V) I M} {P : SpacePicture V (CouponColour V)}
  {R : ClosedEmbeddedRibbonGraph V (CouponColour V) I M} {s t : List (TangleEnd V)}
  {d : SlicedTangle V (CouponColour V) s t}

/-- **A drawing between straight rows** shows its word in the column. -/
theorem isColumnWord_of_agreesWith (hφ : IsPositiveEmbedding o φ) (hδ : 0 < δ)
    (hP : IsDrawing P d) (hR : GraphAgreesWith φ K P R) (hk : KeepsOffSides φ δ R.1)
    (hs : IsNestRow φ R s (-(1 + δ)) (-1)) (ht : IsNestRow φ R t 1 (1 + δ)) :
    IsColumnWord φ R d.slices s t (-(1 + δ)) (1 + δ) := by
  have hleft : ∀ e ∈ P.ribbons, IsFramedLeft e := fun e he =>
    Canon.Skein.RibbonLevel.isFramedLeft_of_isWordPicture hP.2.1 e he
      (abs_le.1 (hP.1 _ (.inl ⟨e, he, rfl⟩)).2.1)
  have hpic := (pictures_of_agreesWith hφ hP hR).1
  have hrow : ∀ {l : List (TangleEnd V)} {a b : ℝ}, IsNestRow φ R l a b →
      IsStraightRow (flatten (spacePicture φ R)) l (fun k => nestPlace k) a b := fun h =>
    IsStraightRow.congr h (by
      rw [slabPicture, flatten_restrict, RibbonPicture.restrict_restrict _ Subset.rfl])
  refine ⟨by linarith, d.isPath, ?_, fun q hq hm => ?_, fun c ⟨p, hp, hm⟩ => ?_, ?_, δ, hδ,
    by linarith, ?_, ?_⟩
  · have h := isWordPicture_prolonged hδ le_rfl (P := flatten (spacePicture φ R)) (d := d)
      (by
        rw [← flatten_restrict]
        refine (congrArg (fun Q => IsDrawing (flatten Q) d) ((congrArg (RibbonPicture.restrict _)
          closedBox_eq_columnBox).trans hpic)).mpr ?_
        rwa [flatten_eq_self hleft]) (hrow hs) (hrow ht)
    rwa [← flatten_restrict] at h
  · obtain ⟨e, he, heq⟩ := (ribbonSet_spacePicture hφ).symm.subset hq
    exact hk.abs_lt q hm ⟨mapPoint φ e, he, congrArg φ heq⟩
  · have hin : {z : EuclideanSpace ℝ (Fin 3) | ∀ k, |z k| < 1} ⊆
        {z | |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Ioo (-(1 + δ)) (1 + δ)} :=
      fun z hz => ⟨hz 0, hz 2, abs_lt.1 ((hz 1).trans (by linarith))⟩
    exact (hk.coupon c).elim (fun h p hp => image_mono hin (h p hp)) fun h => absurd hm (h p hp)
  · rintro _ ⟨e, ⟨he, hm⟩, rfl⟩
    rcases mem_closedBox_or_of_mem_columnBox hm with hm | hm | hm
    · have he' : e ∈ ((spacePicture φ R).restrict (columnBox (-1) 1)).ribbons :=
        ⟨he, closedBox_eq_columnBox ▸ hm⟩
      rw [hpic] at he'
      exact isFramedLeft_flattenPoint.2 (hleft e he').2
    · obtain ⟨-, -, -, h, -⟩ := hs.straight _ ⟨e, ⟨he, hm⟩, rfl⟩ hm
      exact h
    · obtain ⟨-, -, -, h, -⟩ := ht.straight _ ⟨e, ⟨he, hm⟩, rfl⟩ hm
      exact h
  · rwa [show -(1 + δ) + δ = -1 by ring]
  · rwa [show 1 + δ - δ = 1 by ring]

end Links5.RibbonRelation

end
