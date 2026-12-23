/-
Charts of an open subset of three-space which restrict a map of three-space.
-/
import Canon.Lemmas.Skein.TwoStrand.PairData
import Canon.Lemmas.Skein.PairPicture

/-!
# Images under a chart of an open subset of `ℝ³`, read in `ℝ³`

A chart `c` of an open subset `U` of `ℝ³` which agrees on `Z` with a map `χ` of `ℝ³` carries
the subsets of `Z` to subsets of `U` whose images in `ℝ³` are the images under `χ`.

* `Skein.TwoStrand.val_image_image`: `Subtype.val '' (c '' S) = χ '' S` for `S ⊆ Z`.
* `Skein.TwoStrand.eq_image_iff_val`, `Skein.TwoStrand.inter_image_eq_iff_val`: equalities of
  subsets of `U` with images under `c`, read in `ℝ³`.
-/

open Set

noncomputable section

namespace Skein.TwoStrand

variable {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {Z : Set (EuclideanSpace ℝ (Fin 3))}
  {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {c : EuclideanSpace ℝ (Fin 3) → U}

/-- The image of a subset of the domain under a chart of an open subset of `ℝ³`, read in
`ℝ³`. -/
theorem val_image_image (hcχ : ∀ p ∈ Z, (c p : EuclideanSpace ℝ (Fin 3)) = χ p)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : S ⊆ Z) : Subtype.val '' (c '' S) = χ '' S := by
  rw [image_image]
  exact image_congr fun p hp => hcχ p (hS hp)

/-- A point of the open subset lies in the image of a subset of the domain under the chart if
and only if it lies, as a point of `ℝ³`, in the image under the map. -/
theorem mem_image_iff_val (hcχ : ∀ p ∈ Z, (c p : EuclideanSpace ℝ (Fin 3)) = χ p)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : S ⊆ Z) {x : U} :
    x ∈ c '' S ↔ (x : EuclideanSpace ℝ (Fin 3)) ∈ χ '' S := by
  rw [← val_image_image hcχ hS]
  exact (Subtype.val_injective.mem_set_image).symm

/-- A subset of the open subset is the image of a subset of the domain under the chart if and
only if this holds in `ℝ³`. -/
theorem eq_image_iff_val (hcχ : ∀ p ∈ Z, (c p : EuclideanSpace ℝ (Fin 3)) = χ p)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : S ⊆ Z) {X : Set U} :
    X = c '' S ↔ Subtype.val '' X = χ '' S := by
  rw [← val_image_image hcχ hS]
  exact (Subtype.val_injective.image_injective.eq_iff).symm

/-- A subset of the open subset meets the image of one subset of the domain under the chart in
the image of another if and only if this holds in `ℝ³`. -/
theorem inter_image_eq_iff_val (hcχ : ∀ p ∈ Z, (c p : EuclideanSpace ℝ (Fin 3)) = χ p)
    {S T : Set (EuclideanSpace ℝ (Fin 3))} (hS : S ⊆ Z) (hT : T ⊆ Z) {X : Set U} :
    X ∩ c '' S = c '' T ↔ Subtype.val '' X ∩ χ '' S = χ '' T := by
  rw [eq_image_iff_val hcχ hT, image_inter Subtype.val_injective, val_image_image hcχ hS]

/-- The part of a subset of the open subset outside the image of a subset of the domain under
the chart, read in `ℝ³`. -/
theorem val_image_diff_image (hcχ : ∀ p ∈ Z, (c p : EuclideanSpace ℝ (Fin 3)) = χ p)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : S ⊆ Z) (X : Set U) :
    Subtype.val '' (X \ c '' S) = Subtype.val '' X \ χ '' S := by
  rw [image_sdiff Subtype.val_injective, val_image_image hcχ hS]

end Skein.TwoStrand
