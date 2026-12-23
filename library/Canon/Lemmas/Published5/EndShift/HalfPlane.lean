/-
The half-plane with two marked points, slid along its boundary.
-/
import Canon.Lemmas.Export.Skein.UTurnSlide
import Canon.Lemmas.Published5.EndShift.Forward
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Lemmas.MixedLemmas.Skein.BoundarySlide

/-!
# Sliding the half-plane with two marked points

The translation of the half-plane down its boundary line moves the marked points `(0, 0)` and
`(0, 1)` forward.  It carries the U-turn between them to the arc from `(0, -1/2)` to `(0, 1/2)`.

## Main results

* `Published5.EndShift.isPunctured_compl`: the surface without its marked points is punctured.
* `Published5.EndShift.isOrientedHalfDisc_comp_flipChart`: a reflected half-disc is one for the
  opposite orientation.
* `Published5.EndShift.movesForward_slideDown`: the translation moves the marked points forward.
* `Published5.EndShift.image_raised`: it carries the U-turn to the arc.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.MarkedHalfPlane Skein.HalfPlaneBoundary Skein.RelFibred
  MixedLemmas.Skein Export

noncomputable section

namespace Published5.EndShift

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The surface without finitely many points of its boundary is a punctured surface. -/
theorem isPunctured_compl {U : TopologicalSpace.Opens S} (hf : (U : Set S)ᶜ.Finite)
    (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S) : IsPunctured (U : Set S)ᶜ U :=
  ⟨hf, fun _ hx => hx, fun _ hx => hb hx, fun _ hx hx' => absurd hx hx'⟩

/-- The reflection of the half-plane changes the sign of the second coordinate. -/
theorem flipChart_eq_halfPoint (z : EuclideanHalfSpace 2) :
    SurfaceDiagram.flipChart z = halfPoint (z.1 0) (-z.1 1) := by
  conv_lhs => rw [← halfPoint_eta z, flipChart_halfPoint]

/-- The reflection on the boundary line. -/
theorem flipChart_bpt (u : ℝ) : SurfaceDiagram.flipChart (bpt u) = bpt (-u) := by
  rw [bpt_eq_halfPoint, flipChart_halfPoint, ← bpt_eq_halfPoint]

/-- The reflection is an involution. -/
theorem flipChart_flipChart (z : EuclideanHalfSpace 2) :
    SurfaceDiagram.flipChart (SurfaceDiagram.flipChart z) = z := by
  rw [← halfPoint_eta z, flipChart_halfPoint, flipChart_halfPoint, neg_neg]

/-- The reflection carries the standard half-disc to itself. -/
theorem flipChart_mem_standardHalfDisc {z : EuclideanHalfSpace 2} (hz : z ∈ standardHalfDisc) :
    SurfaceDiagram.flipChart z ∈ standardHalfDisc := by
  intro i
  rw [flipChart_eq_halfPoint]
  fin_cases i
  · show |(halfPoint (z.1 0) (-z.1 1)).1 0| ≤ 3
    rw [halfPoint_val_zero, max_eq_left z.2]
    exact hz 0
  · show |(halfPoint (z.1 0) (-z.1 1)).1 1| ≤ 3
    rw [halfPoint_val_one, abs_neg]
    exact hz 1

/-- A half-disc for the opposite orientation, after the reflection of the half-plane, is one for the
given orientation. -/
theorem isOrientedHalfDisc_comp_flipChart [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {ψ : EuclideanHalfSpace 2 → S}
    (hψ : IsOrientedHalfDisc (-o) ψ) : IsOrientedHalfDisc o (ψ ∘ SurfaceDiagram.flipChart) := by
  have hc : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ SurfaceDiagram.flipChart :=
    contMDiffOn_univ.1 SurfaceDiagram.isSmoothChart_flipChart.1
  refine ⟨hψ.1.comp hc, fun z => ?_, fun z hz w hw h => ?_, fun z => ?_⟩
  · have h := (hψ.2.1 (SurfaceDiagram.flipChart z)).neg_neg
    rw [Manifold.Orientation.neg_neg] at h
    exact h.comp (preservesAt_neg_flipChart z) (hψ.1.mdifferentiable (by simp) _)
      (hc.mdifferentiable (by simp) z)
  · have h' := hψ.2.2.1 (flipChart_mem_standardHalfDisc hz) (flipChart_mem_standardHalfDisc hw) h
    rw [← flipChart_flipChart z, h', flipChart_flipChart]
  · rw [Function.comp_apply, hψ.2.2.2, flipChart_eq_halfPoint, halfPoint_val_zero, max_eq_left z.2]

end General

/-- The half-plane without the marked points `(0, 0)` and `(0, 1)`. -/
theorem isPunctured_opens :
    IsPunctured ((opens : Set (EuclideanHalfSpace 2))ᶜ) opens := by
  refine isPunctured_compl ?_ ?_
  · rw [compl_opens]
    refine ((Set.finite_singleton (bpt 1)).insert (bpt 0)).subset fun x hx => ?_
    rcases hx.2 with h | h
    · exact Or.inl ((eq_bpt hx.1).trans (congrArg bpt h))
    · exact Or.inr ((eq_bpt hx.1).trans (congrArg bpt h))
  · rw [compl_opens]
    exact marks_subset_boundary

/-- The boundary of the half-plane is connected. -/
theorem connectedComponentIn_boundary_eq {x : EuclideanHalfSpace 2}
    (hx : x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) x = range bpt := by
  have hb : (𝓡∂ 2).boundary (EuclideanHalfSpace 2) = range bpt := by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · exact ⟨_, (eq_bpt ((Manifold.mem_boundary_euclideanHalfSpace_iff _).1 hx)).symm⟩
    · rintro _ ⟨u, rfl⟩
      exact (Manifold.mem_boundary_euclideanHalfSpace_iff _).2 (bpt_val_zero u)
  rw [hb] at hx ⊢
  exact (isPreconnected_range continuous_bpt).connectedComponentIn hx

/-- The half-plane has no boundary component without marked points. -/
theorem compl_opens_eq_union : (opens : Set (EuclideanHalfSpace 2))ᶜ = (opens : Set _)ᶜ ∪
    {x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) |
      Disjoint (connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) x)
        (opens : Set _)ᶜ} := by
  refine (union_eq_left.2 fun x hx => ?_).symm
  have h := hx.2
  rw [connectedComponentIn_boundary_eq hx.1] at h
  exact (disjoint_left.1 h (mem_range_self 0) fun h =>
    h ⟨bpt_val_zero 0, Or.inl (bpt_val_one 0)⟩).elim

/-- The translation of the half-plane by `1/2` down its boundary line. -/
def slideDown : (ℝ × EuclideanHalfSpace 2) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯
    (ℝ × EuclideanHalfSpace 2) :=
  SurfaceDiagram.slide !₂[0, -1 / 2] (by simp)

/-- The translation at the time `t`. -/
theorem slideDown_apply (t : ℝ) (x : EuclideanHalfSpace 2) :
    slideDown (t, x) = (t, slideFlow (-1 / 2) t x) :=
  rfl

/-- The translation moves the marked points forward. -/
theorem movesForward_slideDown :
    MovesForward halfPlaneOrientation ((opens : Set (EuclideanHalfSpace 2))ᶜ) slideDown := by
  refine ⟨fun _ => rfl, fun x => by rw [slideDown_apply, slideFlow_zero], fun b hb t ht h => ?_,
    fun b hb => ?_⟩
  · rw [compl_opens] at hb h
    have h1 : (slideFlow (-1 / 2) t b).1 1 = 0 ∨ (slideFlow (-1 / 2) t b).1 1 = 1 := h.2
    rw [slideFlow_val_one] at h1
    rcases hb.2 with hb | hb <;> rw [hb] at h1 <;> rcases h1 with h1 | h1 <;>
      linarith [ht.1, ht.2]
  · rw [compl_opens] at hb
    refine ⟨stretch 1 (b.1 1), isOrientedHalfDisc_stretch one_pos _, ?_, ?_⟩
    · rw [stretch_one_zero, ← eq_bpt hb.1]
    · filter_upwards [eventually_stretch_eq_slideFlow (-1 / 2) (b.1 1), self_mem_nhdsWithin]
        with t ht ht0
      refine ⟨_, ht.1, bpt_val_zero _, ?_, ?_⟩
      · rw [bpt_val_one]
        have : 0 < t := ht0
        linarith
      · rw [ht.2, ← eq_bpt hb.1, slideDown_apply]

/-- The translation carries the U-turn to the arc from `(0, -1/2)` to `(0, 1/2)`. -/
theorem image_raised :
    (fun p : opens × ℝ => ((p.1 : EuclideanHalfSpace 2), p.2)) '' (UTurnSlide.raised 0).1.1 =
      (fun p : EuclideanHalfSpace 2 × ℝ => ((slideDown (1, p.1)).2, p.2)) ''
        ShiftedUTurn.tangle.1.1 := by
  rw [UTurnSlide.image_raised, UTurnSlide.tangle_bands 0, ← TangleStack.bandSystemSet_comp]
  have h0 : UTurnSlide.profile 0 = 0 := Real.smoothTransition.zero
  have h1 : UTurnSlide.profile 1 = 1 := Real.smoothTransition.one
  congr 1
  · funext i
    exact i.elim0
  · funext j p
    refine Prod.ext (MarkedHalfPlane.halfPlane_ext ?_ ?_) ?_
    · show (UTurnSlide.core 1 p.1).1 0 = (slideFlow (-1 / 2) 1 (UTurnSlide.core 0 p.1)).1 0
      rw [slideFlow_val_zero]
      rfl
    · show (UTurnSlide.core 1 p.1).1 1 = (slideFlow (-1 / 2) 1 (UTurnSlide.core 0 p.1)).1 1
      rw [slideFlow_val_one, UTurnSlide.core, UTurnSlide.core, arch_val_one, arch_val_one, h0, h1]
      ring
    · simp [UTurnSlide.family, verticalBand]

end Published5.EndShift
