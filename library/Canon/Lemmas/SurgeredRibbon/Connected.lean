/-
Connectedness of the surgery ribbons of a ribbon diagram with surgery ribbons: an invariant of
isotopy.
-/
import Canon.Lemmas.SurgeredRibbon.Round
import Canon.Lemmas.RibbonGraph.HeightMaps

/-!
# Connectedness of the surgery ribbons

The set of the points of the surgery ribbons of a ribbon diagram with surgery ribbons is
compact, and an isotopy carries it injectively onto the set of the points of the surgery
ribbons of the other diagram. Hence one of the two sets is connected exactly when the other
is: a single surgery ribbon is not isotopic to two.

## Main results

* `RibbonGraphB.ESRG.Rep.Isotopic.isPreconnected_iff`: isotopic ribbon diagrams with surgery
  ribbons both have a connected set of points of surgery ribbons, or neither has.
* `RibbonGraphB.isPreconnected_image_fst_roundBand`: a round ribbon is connected.
* `RibbonGraphB.not_isPreconnected_of_disjoint_closedBall`: two sets with points in two
  disjoint closed cubes are not connected together.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {P : Set C}

/-- The image of a compact set under a continuous map that is injective on it is connected
exactly when the set is. -/
theorem isPreconnected_image_iff_of_injOn {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {S : Set (ℝ × ℝ × ℝ)}
    (hS : IsCompact S) (hf : Continuous f) (hinj : InjOn f S) :
    IsPreconnected (f '' S) ↔ IsPreconnected S := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hg : Continuous fun x : S => f x := hf.comp continuous_subtype_val
  have hemb := hg.isClosedEmbedding fun x y h => Subtype.ext (hinj x.2 y.2 h)
  have h1 := hemb.isInducing.isPreconnected_image (s := (univ : Set S))
  have h2 : (fun x : S => f x) '' univ = f '' S := by
    ext p
    constructor
    · rintro ⟨x, -, rfl⟩
      exact ⟨x, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩
  rw [h2] at h1
  exact h1.trans ⟨fun h => isPreconnected_iff_preconnectedSpace.2 ⟨h⟩,
    fun h => (isPreconnected_iff_preconnectedSpace.1 h).isPreconnected_univ⟩

namespace ESRG.Rep

/-- An isotopy of ribbon diagrams with surgery ribbons keeps the connectedness of the set of
the points of the surgery ribbons. -/
theorem IsIsotopy.isPreconnected_iff {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {R R' : ESRG.Rep P A B}
    (h : R.IsIsotopy H R') :
    IsPreconnected ((fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons) ↔
      IsPreconnected
        ((fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R'.ribbons) := by
  have hr := h.ribbons_eq
  obtain ⟨Λ, Λ', E, E', hΛ, hΛ', hE, hE', hH, hg⟩ := h
  have hS : (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R'.ribbons =
      H 1 '' ((fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons) := by
    rw [hr, image_image, image_image]
  have hc : IsCompact
      ((fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons) := by
    rw [← hΛ.support_eq]
    exact Λ.isCompact_support
  have hsub : (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons ⊆
      E.support := by
    rw [← hΛ.support_eq, Diagram.support_eq_union_of_figure_eq_sup E R.graph Λ hE]
    exact subset_union_right
  rw [hS]
  exact (isPreconnected_image_iff_of_injOn hc (contDiff_slice hH.1 1).continuous
    ((hH.2.2.2.1 1 ⟨zero_le_one, le_rfl⟩).1.mono hsub)).symm

/-- Isotopic ribbon diagrams with surgery ribbons both have a connected set of points of
surgery ribbons, or neither has. -/
theorem Isotopic.isPreconnected_iff {R R' : ESRG.Rep P A B} (h : R.Isotopic R') :
    IsPreconnected ((fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons) ↔
      IsPreconnected
        ((fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R'.ribbons) := by
  induction h with
  | rel R R' h =>
    obtain ⟨H, hH⟩ | ⟨hr, -⟩ := h
    · exact hH.isPreconnected_iff
    · rw [hr]
  | refl R => exact Iff.rfl
  | symm R R' _ ih => exact ih.symm
  | trans R R' R'' _ _ ih ih' => exact ih.trans ih'

end ESRG.Rep

/-- A round ribbon is connected: the set of its points is the image of a circle. -/
theorem isPreconnected_image_fst_roundBand (q : ℝ × ℝ × ℝ) (ρ : ℝ) (k : ℤ) :
    IsPreconnected
      ((fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' roundBand q ρ k) := by
  rw [image_fst_roundBand]
  exact isPreconnected_range (contDiff_roundCircle q ρ).continuous

/-- A set which has a point in each of two disjoint closed cubes and lies in their union is
not connected. -/
theorem not_isPreconnected_of_disjoint_closedBall {S : Set (ℝ × ℝ × ℝ)} {q q' : ℝ × ℝ × ℝ}
    {ρ ρ' : ℝ} (hd : Disjoint (Metric.closedBall q ρ) (Metric.closedBall q' ρ'))
    (hS : S ⊆ Metric.closedBall q ρ ∪ Metric.closedBall q' ρ')
    (h1 : (S ∩ Metric.closedBall q ρ).Nonempty) (h2 : (S ∩ Metric.closedBall q' ρ').Nonempty) :
    ¬IsPreconnected S := by
  intro h
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 h _ _ Metric.isClosed_closedBall
    Metric.isClosed_closedBall hS (by rw [hd.inter_eq, inter_empty]) with h' | h'
  · obtain ⟨p, hp, hp'⟩ := h2
    exact disjoint_left.1 hd (h' hp) hp'
  · obtain ⟨p, hp, hp'⟩ := h1
    exact disjoint_left.1 hd hp' (h' hp)

end RibbonGraphB
