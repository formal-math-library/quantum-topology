/-
Thin circles on the surface of a book exist.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinCircles
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinCrossings

/-!
# Thin circles exist

## Main results

* `RefinedNotions.OpenBookClass.nonempty_thinCircles`
-/

open Set Function Topology Manifold3 FloerAnalysis HeegaardFloer
open FloerAnalysis.Surgery hiding endHeight
open FurtherProofs.ContactClass FurtherProofs.ContactClass.BookFrame
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}

/-- **There are thin circles** with exits to every point off the lower circles and the upper halves
of the belts. -/
theorem nonempty_thinCircles (hF : B.IsFrame F) {w : B.Surface}
    (hw : w ∉ upperArcs ρ B.inclusion B.band) (hwL : ∀ i, w ∉ range (F.lower i)) :
    Nonempty (ThinCircles F w) := by
  obtain ⟨Θ⟩ := nonempty_thinChoice hF hw hwL
  have h3 : ∀ {t : ℝ}, t ∈ Ioo (-3 : ℝ) 3 → t ∈ Icc (-3 : ℝ) 3 := fun h => Ioo_subset_Icc_self h
  have hang : ∀ j, ∀ t ∈ Icc (-3 : ℝ) 3, _ := fun j t ht =>
    angle_thinArc Θ.strip_eq Θ.isLegData Θ.notMem_feet Θ.arc_eq j ht
  exact ⟨{
    circle := Θ.circle
    strip := Θ.strip
    height := fun _ => Θ.R / 4 / 2
    angle := fun j => Θ.f j (Θ.R / 4)
    isEmbedding := Θ.isEmbedding
    isDoubledFamily := Θ.isDoubledFamily
    mirror_mem := fun j p hp q hq => mirror_mem_thinCircle Θ.strip_eq Θ.isLegData Θ.notMem_feet
      Θ.arc_eq Θ.mem_circle_iff j hp hq
    re_neg := fun j u => re_angle_thinCircle_neg Θ.strip_eq Θ.isLegData Θ.notMem_feet Θ.arc_eq
      Θ.mem_circle_iff j (mem_range_self u)
    notMem_core := Θ.notMem_core
    arc := Θ.arc
    continuousOn_arc := continuousOn_thinArc_lift Θ.strip_eq Θ.isLegData Θ.notMem_feet Θ.arc_eq
    injOn_arc := injOn_thinArc_lift Θ.strip_eq Θ.isLegData Θ.notMem_feet Θ.arc_eq
    arc_mem := fun j t ht => (Θ.mem_circle_iff j _).2 (Or.inl (mem_image_of_mem _ ht))
    mem_arc := fun j p => mem_thinArc_of_im_nonpos Θ.strip_eq Θ.isLegData Θ.notMem_feet Θ.arc_eq
      Θ.mem_circle_iff j
    im_arc_neg := fun j t ht => lt_of_le_of_ne (hang j t (h3 ht)).2.1 fun h =>
      (abs_lt.2 ht).ne ((hang j t (h3 ht)).2.2.1 h)
    im_arc_end := fun j t ht => (hang j t (abs_le.1 ht.le)).2.2.2 ht
    slope := fun j => -Θ.κ j / Θ.R
    slope_ne_zero := fun j => div_ne_zero (neg_ne_zero.2 fun h => by
      have h1 := Θ.sign_sq j
      simp [h] at h1) Θ.isLegData.radius_mem.1.ne'
    arc_eq_strip := Θ.arc_eq_strip
    fixedSet := Θ.fixedSet
    isClosed_fixedSet := Θ.isClosed_fixedSet
    mem_fixedSet := fun p hp => by
      rcases hp with hp | hp | ⟨j, k, hj, hk⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl hp)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hp)))
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion₂.2 ⟨j, k, hj, hk⟩)))
    finite_inter := Θ.finite_inter hF
    exists_chart := fun p hp hi => Θ.exists_chart hF hp hi
    rank := fun j s => Θ.a (j, decide (0 < s)) 0
    exit := Θ.exit
    isPreconnected_exit := fun j s => Θ.isPreconnected_exit j
    mem_exit := fun j s _ => Or.inr (Θ.mem_way _)
    notMem_exit := fun j s hs => Θ.lower_notMem_exit hF j hs
    rank_lt := fun j s hs l t ht => Θ.position_lt j hs l (h3 ht)
    exit_subset := fun j s _ p hp him => by
      rcases hp with ⟨t, ht, rfl⟩ | hp
      · exact Or.inl (Or.inr (mem_iUnion.2 ⟨j, t, ht.1, rfl⟩))
      · exact Or.inr ⟨him, mem_iUnion.2 ⟨_, hp⟩⟩
    exists_start := fun j s hs U => Θ.exists_start j hs }⟩

end RefinedNotions.OpenBookClass

end
