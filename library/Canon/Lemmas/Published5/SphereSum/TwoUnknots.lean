/-
One unknot in each of two 3-spheres.
-/
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.RibbonGraph.InManifoldFigure
import Canon.Lemmas.RibbonGraph.RoundPair

/-!
# One unknot in each of two 3-spheres

* `Published5.TwoUnknots.twoUnknots X d`: the ribbon graph of the disjoint union of two 3-spheres
  that has an unknot of the colour `X` in each of them.
-/

universe v u

open CategoryTheory MonoidalCategory Set Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published5.TwoUnknots

open RibbonGraphB

/-- The map of space into two 3-spheres that draws the lower circle of `Diagram.roundPair` in the
first and the upper circle in the second. -/
def pairChart (p : ℝ × ℝ × ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  if p.2.2 < 5 / 8 then Sum.inl (roundChart p) else Sum.inr (roundChart (p - (0, 0, 1 / 4)))

/-- About the lower circle the map goes to the first sphere. -/
theorem pairChart_eventuallyEq_inl {p : ℝ × ℝ × ℝ} (h : p.2.2 < 5 / 8) :
    pairChart =ᶠ[𝓝 p] Sum.inl ∘ roundChart := by
  filter_upwards [(isOpen_lt continuous_snd.snd continuous_const).mem_nhds h] with q hq
    using if_pos hq

/-- About the upper circle the map goes to the second sphere. -/
theorem pairChart_eventuallyEq_inr {p : ℝ × ℝ × ℝ} (h : 5 / 8 < p.2.2) :
    pairChart =ᶠ[𝓝 p] Sum.inr ∘ fun q => roundChart (q - (0, 0, 1 / 4)) := by
  filter_upwards [(isOpen_lt continuous_const continuous_snd.snd).mem_nhds h] with q hq
    using if_neg (not_lt.2 (le_of_lt hq))

/-- The shift of space that takes the upper circle to the lower one, followed by the chart. -/
theorem mfderiv_shift (p v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun q => roundChart (q - (0, 0, 1 / 4))) p v :
      EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) roundChart (p - (0, 0, 1 / 4)) v := by
  have h : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q - (0, 0, 1 / 4)) (.id ℝ _) p :=
    (hasFDerivAt_id p).sub_const _
  have h2 := mfderiv_comp p (contMDiff_roundChart.mdifferentiableAt (x := p - (0, 0, 1 / 4))
    (by simp)) h.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, h.fderiv] at h2
  exact congrArg (fun A => A v) h2

/-- The differential of the chart on the points of the lower circle. -/
theorem mfderiv_pairChart_inl {p : ℝ × ℝ × ℝ} (h : p.2.2 < 5 / 8) (v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) pairChart p v : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) roundChart p v := by
  rw [(pairChart_eventuallyEq_inl h).mfderiv_eq, Manifold.mfderiv_inl_comp]
  rfl

/-- The differential of the chart on the points of the upper circle. -/
theorem mfderiv_pairChart_inr {p : ℝ × ℝ × ℝ} (h : 5 / 8 < p.2.2) (v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) pairChart p v : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) roundChart (p - (0, 0, 1 / 4)) v := by
  rw [(pairChart_eventuallyEq_inr h).mfderiv_eq, Manifold.mfderiv_inr_comp]
  exact mfderiv_shift p v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The two circles do not meet the plane of height `5 / 8`. -/
theorem pairStrand_ne (r : Fin 2) (s : ℝ) : (pairStrand r s).2.2 ≠ 5 / 8 := by
  show 1 / 2 + ((r : ℕ) : ℝ) / 4 ≠ 5 / 8
  obtain rfl | rfl := (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) r <;> norm_num

/-- The second chart preserves the orientation. -/
theorem preserves_shift :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (Manifold.sphereOrientation 3) fun q => roundChart (q - (0, 0, 1 / 4)) := fun p => by
  obtain ⟨A, hA, h⟩ := preserves_roundChart (p - (0, 0, 1 / 4))
  exact ⟨A, fun v => (hA v).trans (mfderiv_shift p v).symm, h⟩

/-- The drawing of one unknot in each of two 3-spheres, both of the colour `X`. -/
def twoUnknotsDrawing (X : C) (d : Bool) : InManifold.Drawing C
    ((Manifold.sphereOrientation 3).sum (Manifold.sphereOrientation 3)) :=
  InManifold.Drawing.mk (Diagram.roundPair X d) {p | p.2.2 ≠ 5 / 8} pairChart
    (isOpen_ne_fun continuous_snd.snd continuous_const)
    (by
      rintro _ (h | h)
      · obtain ⟨r, s, -, rfl⟩ := mem_iUnion.1 h
        exact pairStrand_ne r s
      · exact (mem_iUnion.1 h).choose.elim0)
    (fun p hp => by
      rcases lt_or_gt_of_ne hp with h | h
      · exact ((ContMDiff.inl.comp contMDiff_roundChart).contMDiffAt.congr_of_eventuallyEq
          (pairChart_eventuallyEq_inl h)).contMDiffWithinAt
      · have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ fun q => roundChart (q - (0, 0, 1 / 4)) :=
          contMDiff_roundChart.comp (contDiff_id.sub contDiff_const).contMDiff
        exact ((ContMDiff.inr.comp hs).contMDiffAt.congr_of_eventuallyEq
          (pairChart_eventuallyEq_inr h)).contMDiffWithinAt)
    (fun p hp q hq hpq => by
      rcases lt_or_gt_of_ne hp with h | h <;> rcases lt_or_gt_of_ne hq with h' | h'
      · rw [(pairChart_eventuallyEq_inl h).eq_of_nhds, (pairChart_eventuallyEq_inl h').eq_of_nhds]
          at hpq
        exact injective_roundChart (Sum.inl_injective hpq)
      · rw [(pairChart_eventuallyEq_inl h).eq_of_nhds, (pairChart_eventuallyEq_inr h').eq_of_nhds]
          at hpq
        exact absurd hpq Sum.inl_ne_inr
      · rw [(pairChart_eventuallyEq_inr h).eq_of_nhds, (pairChart_eventuallyEq_inl h').eq_of_nhds]
          at hpq
        exact absurd hpq Sum.inr_ne_inl
      · rw [(pairChart_eventuallyEq_inr h).eq_of_nhds, (pairChart_eventuallyEq_inr h').eq_of_nhds]
          at hpq
        exact sub_left_injective (injective_roundChart (Sum.inr_injective hpq)))
    fun p hp => by
      rcases lt_or_gt_of_ne hp with h | h
      · exact ((Manifold.Orientation.preservesAt_inl_comp_iff _ _ _ _ _).2
          (preserves_roundChart p)).congr_of_eventuallyEq (pairChart_eventuallyEq_inl h).symm
      · exact ((Manifold.Orientation.preservesAt_inr_comp_iff _ _ _ _ _).2
          (preserves_shift p)).congr_of_eventuallyEq (pairChart_eventuallyEq_inr h).symm

/-- One unknot in each of two 3-spheres, both of the colour `X`. -/
def twoUnknots (X : C) (d : Bool) : InManifold C
    ((Manifold.sphereOrientation 3).sum (Manifold.sphereOrientation 3)) :=
  (twoUnknotsDrawing X d).graph

end Published5.TwoUnknots
