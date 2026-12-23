/-
The bands whose projection is two crossing arcs.
-/
import Canon.Lemmas.MixedLemmas.Skein.CrossedArcs
import Canon.Skein.DiagramSkein.Statements.DrawnLink

/-!
# Two crossing arcs as the projection of two bands

Two arcs of parabola of the half-plane cross once.  The diagram of the two arcs is the projection of
a band about the first arc and a band about the second exactly when the first band is the higher one
at the crossing.

## Main results

* `MixedLemmas.Skein.CrossedArcs.isDiagramOf_iff`
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein _root_.Skein.SurfaceDiagram _root_.Skein.SurfaceDiagram.Parabolas

noncomputable section

namespace MixedLemmas.Skein

/-- A diagram of bands depends on the rectangles only. -/
theorem IsDiagramOf.congr {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {o : Manifold.Orientation (𝓡∂ 2) F} {D : SurfaceDiagram B}
    {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a a' : Fin m → ℝ × ℝ → F × ℝ} (h : IsDiagramOf o D c a)
    (ha : ∀ j, EqOn (a' j) (a j) bandRect) : IsDiagramOf o D c a' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hK : relCoreSet c a' = relCoreSet c a := by
    ext x
    refine or_congr_right (exists_congr fun j => exists_congr fun s => ?_)
    refine and_congr_right fun h0 => and_congr_right fun h1 => ?_
    rw [ha j ⟨⟨h0, h1⟩, by norm_num⟩]
  refine ⟨h1, fun j p hp => ?_, fun j p hp he => by rw [ha j hp, h3 j p hp he], hK ▸ h4, hK ▸ h5⟩
  rw [mfderivWithin_congr (fun q hq => congrArg Prod.fst (ha j hq)) (congrArg Prod.fst (ha j hp))]
  exact h2 j p hp

namespace CrossedArcs

variable {ζ ξ : EuclideanHalfSpace 2 → ℝ}

/-- **Which arc is the upper one.**  The two crossing arcs are the diagram of two bands about them
if and only if the band about the first arc is the higher one at the crossing. -/
theorem isDiagramOf_iff (hζ : Continuous ζ) (hξ : Continuous ξ)
    (hends : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → ζ (arcPoint 0 p) = 0 ∧ ξ (arcPoint 1 p) = 0)
    (hne : ζ c₀ ≠ ξ c₀) : IsDiagramOf _root_.Skein.halfPlaneOrientation twoArcs Fin.elim0
      ![arcBand 0 ζ, arcBand 1 ξ] ↔ ξ c₀ < ζ c₀ := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨e, he, hx, h0, ho, -, hm, h1, h2⟩ := h.2.2.2.2 (c₀, ξ c₀)
      (mem_relCoreSet_iff.2 (Or.inr ⟨c₀_mem_arc_one, rfl⟩)) (c₀, ζ c₀)
      (mem_relCoreSet_iff.2 (Or.inl ⟨c₀_mem_arc_zero, rfl⟩)) rfl (hne.lt_of_le (not_lt.1 hlt))
    exact not_swapped he hx h0 ho hm
      (eventually_of_mem_arc (P := fun q => e q 1 = 0) hξ
        (fun q hq => mem_relCoreSet_iff.2 (Or.inr ⟨hq, rfl⟩)) h1)
      (eventually_of_mem_arc (P := fun q => e q 0 = 0) hζ
        (fun q hq => mem_relCoreSet_iff.2 (Or.inl ⟨hq, rfl⟩)) h2)
  · intro hlt
    refine ⟨fun i => i.elim0, fun j => ?_, fun j p hp hpe => ?_, (image_fst_relCoreSet ζ ξ).symm,
      fun x hx y hy hxy hlt' => ?_⟩
    · fin_cases j
      exacts [isFlatBand_arcBand 0 ζ, isFlatBand_arcBand 1 ξ]
    · fin_cases j
      exacts [(hends p hp hpe).1, (hends p hp hpe).2]
    · obtain ⟨rfl, rfl⟩ := (eq_of_mem_relCoreSet hx hy hxy hlt').resolve_right
        fun ⟨h1, h2⟩ => hlt.not_gt (h1 ▸ h2 ▸ hlt' :)
      refine ⟨orientedCoords, isSmoothChart_orientedCoords, c₀_mem_source, orientedCoords_c₀,
        preservesAt_orientedCoords, ?_, ?_, ?_, ?_⟩
      · rw [image_inter_source_eq_iff]
        exact fun q _ => (or_congr (mem_arc_iff q).1 (mem_arc_iff q).2).trans or_comm
      · rw [twoArcs_mark_c₀]
        exact congrArg _ (funext fun q => congrArg (0 < ·) (mul_comm _ _))
      · exact (eventually_mem_arc hζ hξ hne).1.mono fun z hz => (mem_arc_iff z.1).1.1 hz
      · exact (eventually_mem_arc hζ hξ hne).2.mono fun z hz => (mem_arc_iff z.1).2.1 hz

end CrossedArcs

end MixedLemmas.Skein
