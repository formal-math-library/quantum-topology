/-
Whitney rectangles of one height represent all classes of rectangles.
-/
import Canon.Lemmas.Published5.LeftArc
import Canon.Published5.HolomorphicRectangle

/-!
# Rectangles of a fixed height

Every class of rectangles has a representative of each height, and two rectangles of one height give
one class exactly when they are homotopic through rectangles of this height.

## Main results

* `Published5.IsWhitneyRectangle.slide`: a rectangle of height `k` becomes one of height `h`.
* `Published5.mk_slide`: it is in the same class.
* `Published5.rectangleClass_mk_eq_iff`: classes and homotopies for a fixed height.
-/

noncomputable section

open Complex Metric Set HeegaardFloer
open scoped Topology

namespace Published5

variable {X : Type*} [TopologicalSpace X] {Tα Tβ Tγ Tδ : Set X} {x y v w : X}
  {u : C(closedBall (0 : ℂ) 1, X)} {h k : Ioi (0 : ℝ)}

/-- The fourth vertex in terms of half the height. -/
theorem fourthVertex_eq_arcPoint (h : ℝ) :
    fourthVertex h = arcPoint (Real.tanh (Real.pi * h / 2)) :=
  stripPoint_zero_eq_arcPoint h

omit [TopologicalSpace X] in
/-- On the upper left arc the map `slide` respects the side of the fourth vertex. -/
theorem im_slide_fourthVertex {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1)
    (hre : (z : ℂ).re ≤ 0) (him : 0 ≤ (z : ℂ).im) : 0 ≤ (slide h k z : ℂ).im ∧
      ((z : ℂ).im ≤ (fourthVertex h).im → (slide h k z : ℂ).im ≤ (fourthVertex k).im) ∧
      ((fourthVertex h).im ≤ (z : ℂ).im → (fourthVertex k).im ≤ (slide h k z : ℂ).im) :=
  im_slide hz hre him

/-- A rectangle of height `k` becomes one of height `h`. -/
theorem IsWhitneyRectangle.slide (hu : IsWhitneyRectangle k Tα Tβ Tγ Tδ x y v w u) :
    IsWhitneyRectangle h Tα Tβ Tγ Tδ x y v w (u.comp (Published5.slide h k)) := by
  obtain ⟨-, ⟨hx, hy, hv, hw⟩, ha, hr⟩ := hu
  refine ⟨h.2, ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩, fun z hz h0 => ?_,
    fun z hz h0 => ⟨fun hi => ?_, fun hi hi' => ?_, fun hi => ?_⟩⟩
  · exact hx _ (by rw [slide_of_im_nonpos (by simp [hz]), hz])
  · exact hy _ (by rw [slide_of_im_nonpos (by simp [hz]), hz])
  · exact hv _ ((slide_vertices z).2 hz)
  · exact hw _ ((slide_vertices z).1 hz)
  · exact ha _ (norm_slide hz) ((re_slide h k z).1 h0)
  · exact (hr _ (norm_slide hz) ((re_slide h k z).2 h0)).1 (by rwa [slide_of_im_nonpos hi])
  · obtain ⟨i1, i2, -⟩ := im_slide (h := h) (k := k) hz h0 hi
    exact (hr _ (norm_slide hz) ((re_slide h k z).2 h0)).2.1 i1 (i2 hi')
  · have h1 : 0 ≤ (fourthVertex h).im := by
      rw [fourthVertex_eq_arcPoint]
      exact im_arcPoint_nonneg (tanh_mem h.2).1.le
    exact (hr _ (norm_slide hz) ((re_slide h k z).2 h0)).2.2 ((im_slide hz h0 (h1.trans hi)).2.2 hi)

/-- For equal heights nothing moves. -/
theorem comp_slide_self (h : Ioi (0 : ℝ)) (u : C(closedBall (0 : ℂ) 1, X)) :
    u.comp (Published5.slide h h) = u := by
  rw [slide_self, ContinuousMap.comp_id]

/-- A path of maps with a property is a homotopy with this property. -/
theorem homotopicWith_of_path {P : C(closedBall (0 : ℂ) 1, X) → Prop}
    {G : unitInterval → C(closedBall (0 : ℂ) 1, X)} (hG : Continuous G) (h : ∀ t, P (G t)) :
    ContinuousMap.HomotopicWith (G 0) (G 1) P :=
  ⟨{ toFun := fun p => G p.1 p.2
     continuous_toFun := (hG.comp continuous_fst).eval continuous_snd
     map_zero_left := fun _ => rfl
     map_one_left := fun _ => rfl
     prop' := h }⟩

/-- A rectangle moved to another height stays in its class. -/
theorem mk_slide (hu : IsWhitneyRectangle k Tα Tβ Tγ Tδ x y v w u) :
    (Quotient.mk _ ⟨(h, u.comp (slide h k)), hu.slide⟩ : RectangleClass Tα Tβ Tγ Tδ x y v w) =
      Quotient.mk _ ⟨(k, u), hu⟩ := by
  have hF : Continuous fun m : Ioi (0 : ℝ) =>
      (⟨(m, u.comp (slide m k)), hu.slide⟩ : WhitneyRectangle Tα Tβ Tγ Tδ x y v w) :=
    Continuous.subtype_mk (continuous_subtype_val.prodMk ((ContinuousMap.continuous_postcomp u).comp
      (continuous_slide.comp (continuous_id.prodMk continuous_const)))) _
  have : PathConnectedSpace (Ioi (0 : ℝ)) :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_Ioi 0).isPathConnected ⟨1, mem_Ioi.2 one_pos⟩)
  have hj := (PathConnectedSpace.joined h k).map hF
  have he : (⟨(k, u.comp (slide k k)), hu.slide⟩ : WhitneyRectangle Tα Tβ Tγ Tδ x y v w) =
      ⟨(k, u), hu⟩ := Subtype.ext (Prod.ext rfl (comp_slide_self k u))
  exact Quotient.sound (he ▸ hj)

/-- Two rectangles of one height are in one class exactly when they are homotopic through
rectangles of this height. -/
theorem rectangleClass_mk_eq_iff {u' : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyRectangle h Tα Tβ Tγ Tδ x y v w u)
    (hu' : IsWhitneyRectangle h Tα Tβ Tγ Tδ x y v w u') :
    (Quotient.mk _ ⟨(h, u), hu⟩ : RectangleClass Tα Tβ Tγ Tδ x y v w) =
        Quotient.mk _ ⟨(h, u'), hu'⟩ ↔
      ContinuousMap.HomotopicWith u u' (IsWhitneyRectangle h Tα Tβ Tγ Tδ x y v w) := by
  constructor
  · intro he
    obtain ⟨γ⟩ : Joined (⟨(h, u), hu⟩ : WhitneyRectangle Tα Tβ Tγ Tδ x y v w) ⟨(h, u'), hu'⟩ :=
      Quotient.exact he
    have hγ : Continuous fun t => (γ t).1 := continuous_subtype_val.comp γ.continuous
    obtain ⟨κ, hκ⟩ : ∃ κ : unitInterval → Ioi (0 : ℝ), ∀ t, (κ t : ℝ) = (γ t).1.1 :=
      ⟨fun t => ⟨(γ t).1.1, (γ t).2.1⟩, fun _ => rfl⟩
    have h1 : Continuous κ :=
      continuous_induced_rng.2 ((continuous_fst.comp hγ).congr fun t => (hκ t).symm)
    have h2 := continuous_slide.comp ((continuous_const (y := h)).prodMk h1)
    have hG : Continuous fun t => (γ t).1.2.comp (slide h (κ t)) :=
      (continuous_snd.comp hγ).compCM h2
    have hP : ∀ t, IsWhitneyRectangle h Tα Tβ Tγ Tδ x y v w ((γ t).1.2.comp (slide h (κ t))) :=
      fun t => IsWhitneyRectangle.slide (hκ t ▸ (γ t).2)
    have key := homotopicWith_of_path hG hP
    have e0 : κ 0 = h := Subtype.ext (by rw [hκ, γ.source])
    have e1 : κ 1 = h := Subtype.ext (by rw [hκ, γ.target])
    rwa [γ.source, γ.target, e0, e1, comp_slide_self, comp_slide_self] at key
  · rintro ⟨H⟩
    refine Quotient.sound ⟨{ toFun := fun t => ⟨(h, H.toHomotopy.curry t), H.prop t⟩
                             continuous_toFun := Continuous.subtype_mk
                              (continuous_const.prodMk H.toHomotopy.curry.continuous) _
                             source' := Subtype.ext (Prod.ext rfl ?_)
                             target' := Subtype.ext (Prod.ext rfl ?_) }⟩
    · exact ContinuousMap.ext fun z => H.apply_zero z
    · exact ContinuousMap.ext fun z => H.apply_one z

end Published5
