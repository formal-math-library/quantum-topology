/-
Arcs of the closed disc with marked points.
-/
import Canon.MarkedSurface.TaggedArc.Arc
import Canon.Manifold.Models.ClosedBall
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Mathlib.Tactic

/-!
# Arcs of a marked disc

A simple curve of the closed disc cuts out no monogon or digon free of marked points as soon as
its complement in the open disc is covered by connected sets each of which has in its closure a
marked point off the curve.
-/

open Set Metric Manifold Module
open scoped Manifold Topology

noncomputable section

namespace MarkedSurface.DiscModel

open Classical in
/-- A map of the closed unit disc of `ℂ` into the closed disc, read in the plane. -/
def planeRead (e : closedBall (0 : ℂ) 1 → ClosedBall 2) (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  if h : z ∈ closedBall (0 : ℂ) 1 then (e ⟨z, h⟩).val else 0

/-- The map read in the plane, at a point of the disc. -/
theorem planeRead_coe (e : closedBall (0 : ℂ) 1 → ClosedBall 2) (z : closedBall (0 : ℂ) 1) :
    planeRead e z = (e z).val := by
  rw [planeRead, dif_pos z.2]

/-- A continuous map of the closed disc, injective inside, read in the plane sends the open disc
onto an open set. -/
theorem isOpen_planeRead_image {e : closedBall (0 : ℂ) 1 → ClosedBall 2} (hc : Continuous e)
    (hinj : InjOn e {z | (z : ℂ) ∈ ball (0 : ℂ) 1}) : IsOpen (planeRead e '' ball 0 1) := by
  have hf : ContinuousOn (planeRead e) (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (ClosedBall.continuous_val.comp hc).congr fun z => (planeRead_coe e z).symm
  refine isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two Complex.finrank_real_complex
    (by simp) isOpen_ball (hf.mono ball_subset_closedBall) ?_
  intro a ha b hb h
  lift a to closedBall (0 : ℂ) 1 using ball_subset_closedBall ha
  lift b to closedBall (0 : ℂ) 1 using ball_subset_closedBall hb
  rw [planeRead_coe, planeRead_coe] at h
  exact congrArg Subtype.val (hinj ha hb (ClosedBall.ext h))

/-- A map as in the definition of a cut out monogon or digon is injective inside the disc. -/
theorem injOn_ball {S : Type*} {M : Finset S} {e : closedBall (0 : ℂ) 1 → S}
    (h : ∀ z w, e z = e w → z = w ∨
      (e z ∈ M ∧ (((z : ℂ) = 1 ∧ (w : ℂ) = -1) ∨ ((z : ℂ) = -1 ∧ (w : ℂ) = 1)))) :
    InjOn e {z | (z : ℂ) ∈ ball (0 : ℂ) 1} := by
  intro a ha b _ hab
  rcases h a b hab with h' | ⟨-, ⟨h', -⟩ | ⟨h', -⟩⟩
  · exact h'
  · simp [h'] at ha
  · simp [h'] at ha

/-- A curve of the closed disc cuts out no unpunctured monogon or digon if its image in the plane
has empty interior and its complement in the open disc is covered by preconnected subsets of
the open disc that miss it, each having a marked point off the curve in its closure. -/
theorem not_cutsOut_of_cover (M : Finset (ClosedBall 2)) {C : Set (ClosedBall 2)} {κ : Type*}
    (U : κ → Set (EuclideanSpace ℝ (Fin 2))) (hC : interior (ClosedBall.val '' C) = ∅)
    (hU : ∀ i, U i ⊆ ball 0 1 \ ClosedBall.val '' C) (hUc : ∀ i, IsPreconnected (U i))
    (hcover : ball 0 1 \ ClosedBall.val '' C ⊆ ⋃ i, U i)
    (hmark : ∀ i, ∃ m ∈ M, m ∉ C ∧ m.val ∈ closure (U i)) :
    ¬ CutsOutUnpuncturedPolygon (𝓡∂ 2) M C := by
  rintro ⟨e, hc, hinj, -, hsub, hM⟩
  have hB := injOn_ball hinj
  have hopen := isOpen_planeRead_image hc hB
  have hne : (planeRead e '' ball 0 1).Nonempty := ⟨planeRead e 0, 0, by simp, rfl⟩
  have hle : planeRead e '' ball 0 1 ⊆ ball 0 1 := by
    have h1 : planeRead e '' ball 0 1 ⊆ closedBall 0 1 := by
      rintro _ ⟨w, hw, rfl⟩
      lift w to closedBall (0 : ℂ) 1 using ball_subset_closedBall hw
      simpa [planeRead_coe] using (e w).norm_val_le
    exact (interior_maximal h1 hopen).trans (interior_closedBall _ one_ne_zero).le
  have hK : IsClosed (ClosedBall.val '' range e) :=
    ((isCompact_range hc).image ClosedBall.continuous_val).isClosed
  obtain ⟨v, hv, hvC⟩ : ∃ v ∈ planeRead e '' ball 0 1, v ∉ ClosedBall.val '' C := by
    by_contra h
    push Not at h
    have := interior_maximal (s := ClosedBall.val '' C) h hopen
    rw [hC] at this
    exact this hne.choose_spec
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover ⟨hle hv, hvC⟩)
  -- inside `U i` the closed image of the disc is the open image of its interior
  have hin : ∀ u ∈ U i, u ∈ ClosedBall.val '' range e → u ∈ planeRead e '' ball 0 1 := by
    rintro _ hu ⟨_, ⟨z, rfl⟩, rfl⟩
    refine ⟨z, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h => ?_),
      planeRead_coe e z⟩
    obtain ⟨hu1, hu2⟩ := hU i hu
    rcases hsub ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩ with hd | hb
    · exact hu2 ⟨_, hd, rfl⟩
    · rw [ClosedBall.boundary_eq] at hb
      exact absurd hb (mem_ball_zero_iff.1 hu1).ne
  have hsubK : planeRead e '' ball 0 1 ⊆ ClosedBall.val '' range e := by
    rintro _ ⟨w, hw, rfl⟩
    lift w to closedBall (0 : ℂ) 1 using ball_subset_closedBall hw
    exact ⟨e w, mem_range_self _, (planeRead_coe e w).symm⟩
  have hside : U i ⊆ ClosedBall.val '' range e := by
    intro w hw
    by_contra hwK
    obtain ⟨u, -, hu1, hu2⟩ := hUc i _ (ClosedBall.val '' range e)ᶜ hopen hK.isOpen_compl
      (fun u hu => (em _).imp (hin u hu) id) ⟨v, hi, hv⟩ ⟨w, hw, hwK⟩
    exact hu2 (hsubK hu1)
  obtain ⟨m, hm, hmC, hmcl⟩ := hmark i
  obtain ⟨y, ⟨z, rfl⟩, hym⟩ := hK.closure_subset_iff.2 hside hmcl
  obtain rfl := ClosedBall.ext hym
  exact hmC (hM z hm).2

end MarkedSurface.DiscModel
