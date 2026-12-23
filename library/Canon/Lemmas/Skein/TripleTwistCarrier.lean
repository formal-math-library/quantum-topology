/-
The carriers in three-space of the links of a setting of three strips.
-/
import Canon.Lemmas.Skein.TripleTwistPicture

/-!
# Carriers of the links of a setting of three strips

In the setting of the full twist of three strands (`Skein.TripleTwist.IsTripleSetting`) the
links are given inside the open subset `U` of `ℝ³`: the outside part `O` together with the image
of a picture under the chart `c`.  When the chart is given on its domain by a map `χ` of `ℝ³`,
these links are described by their carriers in `ℝ³`: the part outside the image of the cylinder
of a link showing the static triple, together with the image of the picture under `χ`.

## Main statements

* `Skein.TripleTwist.IsTripleSetting.image_val_union`: the carrier in `ℝ³` of the outside part
  together with a picture.
* `Skein.TripleTwist.IsTripleSetting.image_val_inter`: a link showing the static triple meets the
  image of the cylinder in the image of the static triple.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TripleTwist.IsTripleSetting

open StripTube

variable {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {c : EuclideanSpace ℝ (Fin 3) → U} {c' : U → EuclideanSpace ℝ (Fin 3)}
  {Z : Set (EuclideanSpace ℝ (Fin 3))} {O : Set U} {n : ℕ} {b : Fin n → ℝ × ℝ → U} {s w δ : ℝ}
  {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The image in `ℝ³` of the image under the chart of a subset of the cylinder is its image
under the map `χ` which gives the chart on its domain. -/
theorem image_val_image (hS : IsTripleSetting c c' Z O b s w δ)
    (hc : ∀ p ∈ Z, (c p : EuclideanSpace ℝ (Fin 3)) = χ p)
    {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : Q ⊆ cyl (Icc (-δ) δ) (16 * s)) :
    Subtype.val '' (c '' Q) = χ '' Q := by
  rw [image_image]
  exact image_congr fun p hp => hc p (hS.subset (hQ hp))

/-- In the setting of three strips in a cylinder of a chart which is given on its domain by a
map `χ` of `ℝ³`, the image in `ℝ³` of the outside part of the links together with a picture in
the cylinder is the set of the points outside the image of the cylinder of a link showing the
static triple, together with the image of the picture. -/
theorem image_val_union (hS : IsTripleSetting c c' Z O b s w δ)
    (hc : ∀ p ∈ Z, (c p : EuclideanSpace ℝ (Fin 3)) = χ p) {K : Set U}
    (hK : K = O ∪ c '' triPic w δ (fun k _ => pos s k) fun _ _ => 0)
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : P ⊆ cyl (Icc (-δ) δ) (16 * s)) :
    Subtype.val '' (O ∪ c '' P) =
      (Subtype.val '' K \ χ '' cyl (Icc (-δ) δ) (16 * s)) ∪ χ '' P := by
  have hO : Subtype.val '' K \ χ '' cyl (Icc (-δ) δ) (16 * s) = Subtype.val '' O := by
    rw [hK, image_union, hS.image_val_image hc hS.isPicture.subset,
      ← hS.image_val_image hc subset_rfl, union_sdiff_distrib,
      ← image_sdiff Subtype.val_injective, hS.disjoint.sdiff_eq_left,
      hS.image_val_image hc subset_rfl, sdiff_eq_empty.2 (image_mono hS.isPicture.subset),
      union_empty]
  rw [hO, image_union, hS.image_val_image hc hP]

/-- In the setting of three strips in a cylinder of a chart which is given on its domain by a
map `χ` of `ℝ³`, a link showing the static triple meets the image of the cylinder in the image
of the static triple. -/
theorem image_val_inter (hS : IsTripleSetting c c' Z O b s w δ)
    (hc : ∀ p ∈ Z, (c p : EuclideanSpace ℝ (Fin 3)) = χ p) {K : Set U}
    (hK : K = O ∪ c '' triPic w δ (fun k _ => pos s k) fun _ _ => 0) :
    Subtype.val '' K ∩ χ '' cyl (Icc (-δ) δ) (16 * s) =
      χ '' triPic w δ (fun k _ => pos s k) fun _ _ => 0 := by
  rw [hK, image_union, hS.image_val_image hc hS.isPicture.subset,
    ← hS.image_val_image hc subset_rfl, union_inter_distrib_right,
    ← image_inter Subtype.val_injective, hS.disjoint.inter_eq, image_empty, empty_union,
    hS.image_val_image hc subset_rfl]
  exact inter_eq_left.2 (image_mono hS.isPicture.subset)

end Skein.TripleTwist.IsTripleSetting
