/-
A nice pointed diagram of genus zero, and one that is not nice.
-/
import Canon.FloerAnalysis.Domain.Sanity
import Canon.Lemmas.FloerAnalysis.Diagram.SphereDiagrams
import Canon.Models.FloerAnalysis.SpherePair

/-!
# Nice and non-nice diagrams on the sphere

The two great circles with a basepoint in two opposite regions form a nice pointed diagram: all
four regions are bigons.  Two concentric circles with basepoints `0` and `3` form a pointed diagram
that is not nice, as the annulus between them has no basepoint and no corner.

## Main results

* `FloerAnalysis.NiceSphere.isNiceDiagram_diagram`: the two great circles form a nice diagram.
* `FloerAnalysis.NiceSphere.not_isNiceDiagram_concentric`: two concentric circles do not.
-/

open Set Manifold3 HeegaardFloer HeegaardFloer.SphereMaslov
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace FloerAnalysis.NiceSphere

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The two families of one great circle, as point sets. -/
theorem circleSet_eq :
    circleSet (fun _ : Fin 1 => GreatCircles.realCurve) = curveUnion realCircle ∧
      circleSet (fun _ : Fin 1 => GreatCircles.unitCurve) = curveUnion unitCircle :=
  ⟨iUnion_congr fun k => (GreatCircles.range_realCurve).trans
      (congrArg realCircle (Subsingleton.elim 0 k)),
    iUnion_congr fun k => (GreatCircles.range_unitCurve).trans
      (congrArg unitCircle (Subsingleton.elim 0 k))⟩

/-- The two great circles cut the sphere into bigons only, so they are nice for any basepoints. -/
theorem isNiceDiagram_greatCircles (b : Set (OnePoint ℂ)) :
    IsNiceDiagram univ (fun _ : Fin 1 => GreatCircles.realCurve)
      (fun _ => GreatCircles.unitCurve) b := by
  intro y hy _
  refine Or.inl ?_
  rw [circleSet_eq.1, circleSet_eq.2] at hy ⊢
  rw [← DomainSanity.offCurves_eq] at hy ⊢
  have hR : connectedComponentIn (offCurves realCircle unitCircle) y ∈
      regions realCircle unitCircle := mem_image_of_mem _ hy
  rw [DomainSanity.regions_greatCircles] at hR
  obtain ⟨i, hi⟩ := hR
  exact hi ▸ DomainSanity.isPolygonRegion_sphereRegion i

/-- The pointed diagram of the two great circles is nice. -/
theorem isNiceDiagram_diagram :
    IsNiceDiagram (univ : Set SpherePair.diagram.Surface) SpherePair.diagram.lower
      SpherePair.diagram.upper (range SpherePair.diagram.w) :=
  isNiceDiagram_greatCircles _

/-- The circles of radius one and two about `0`, with basepoints `0` and `3`. -/
abbrev concentric : PointedDiagram :=
  SphereDiagrams.twoPointed 0 0 1 2 0 3 one_pos two_pos (by norm_num) (by norm_num)
    (Or.inl ⟨by norm_num, by norm_num⟩) (Or.inl ⟨by norm_num, by norm_num⟩)

/-- Two concentric circles form a diagram that is not nice: a polygon has corners, and the
circles do not meet. -/
theorem not_isNiceDiagram_concentric :
    ¬ IsNiceDiagram (univ : Set (OnePoint ℂ)) concentric.lower concentric.upper
      (range concentric.w) := by
  intro h
  have hA : circleSet concentric.lower = range (PlaneCircles.planeCircle 0 1) :=
    SphereDiagrams.iUnion_one _
  have hB : circleSet concentric.upper = range (PlaneCircles.planeCircle 0 2) :=
    SphereDiagrams.iUnion_one _
  have hAB : circleSet concentric.lower ∩ circleSet concentric.upper = ∅ := by
    rw [hA, hB, ← disjoint_iff_inter_eq_empty]
    refine PlaneCircles.disjoint_range_planeCircle one_pos two_pos fun z a b => ?_
    linarith
  let m : OnePoint ℂ := ((3 / 2 : ℂ) : OnePoint ℂ)
  have hm : m ∈ (univ : Set (OnePoint ℂ)) \
      (circleSet concentric.lower ∪ circleSet concentric.upper) := by
    refine ⟨mem_univ _, ?_⟩
    rw [hA, hB, mem_union, PlaneCircles.coe_mem_range_planeCircle one_pos,
      PlaneCircles.coe_mem_range_planeCircle two_pos]
    norm_num
  set U : Set (OnePoint ℂ) :=
    univ \ (circleSet concentric.lower ∪ circleSet concentric.upper) with hU
  have hfree : Disjoint (connectedComponentIn U m) (range concentric.w) := by
    let V : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2}
    let W : Set (OnePoint ℂ) := (((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2})ᶜ
    have hVo : IsOpen V := OnePoint.isOpenEmbedding_coe.isOpenMap _
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))
    have hWo : IsOpen W := by
      refine (IsCompact.image ?_ OnePoint.continuous_coe).isClosed.isOpen_compl
      exact (Metric.isCompact_iff_isClosed_bounded).2
        ⟨(isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const),
          (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset
            fun z hz => mem_closedBall_zero_iff.2 hz.2⟩
    have hVW : Disjoint V W := disjoint_left.2 fun x hx hx' => by
      obtain ⟨z, hz, rfl⟩ := hx
      exact hx' ⟨z, ⟨hz.1.le, hz.2.le⟩, rfl⟩
    have hsub : U ⊆ V ∪ W := by
      intro x hx
      by_contra hn
      rw [mem_union, not_or, mem_compl_iff, not_not] at hn
      obtain ⟨hV, z, hz, rfl⟩ := hn
      have h1 := hx.2
      rw [hA, hB, mem_union, PlaneCircles.coe_mem_range_planeCircle one_pos,
        PlaneCircles.coe_mem_range_planeCircle two_pos, sub_zero, not_or] at h1
      exact hV ⟨z, ⟨lt_of_le_of_ne hz.1 (Ne.symm h1.1), lt_of_le_of_ne hz.2 h1.2⟩, rfl⟩
    have hin : connectedComponentIn U m ⊆ V :=
      isPreconnected_connectedComponentIn.subset_left_of_subset_union hVo hWo hVW
        ((connectedComponentIn_subset _ _).trans hsub)
        ⟨m, mem_connectedComponentIn hm, ⟨3 / 2, by norm_num, rfl⟩⟩
    refine disjoint_left.2 fun x hx hw => ?_
    obtain ⟨i, rfl⟩ := hw
    obtain ⟨z, hz, he⟩ := hin hx
    obtain rfl := OnePoint.coe_injective he
    fin_cases i <;> simp [concentric] at hz <;> norm_num at hz
  have key : ∀ n, n ≠ 0 → ¬ IsPolygonRegion (univ : Set (OnePoint ℂ))
      (circleSet concentric.lower) (circleSet concentric.upper) n (connectedComponentIn U m) := by
    rintro n hn ⟨-, -, c, -, hc⟩
    have hempty : IsEmpty ↥(circleSet concentric.lower ∩ circleSet concentric.upper) :=
      isEmpty_coe_sort.2 hAB
    rw [eq_empty_of_isEmpty (α := ↥(circleSet concentric.lower ∩ circleSet concentric.upper) × ZMod 4)
      {d | cornerSet (c d.1) d.2 ⊆ connectedComponentIn U m}, encard_empty] at hc
    exact hn (by exact_mod_cast hc.symm)
  rcases h m hm hfree with h2 | h4
  · exact key 2 two_ne_zero h2
  · exact key 4 (by norm_num) h4

end FloerAnalysis.NiceSphere
