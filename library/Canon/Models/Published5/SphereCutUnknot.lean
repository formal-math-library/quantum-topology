/-
The unknot of the 3-sphere over the half-space, cut along a sphere.
-/
import Canon.CGP.DecoratedCobordism
import Canon.Lemmas.CGP.SphereUnknot
import Canon.Lemmas.Published5.SphereSumUnion
import Canon.Lemmas.Published5.SphereSum.UnknotBalls

/-!
# Two balls of the 3-sphere over the half-space

The two stereographic charts of `Published5.UnknotBalls`, read in the 3-sphere charted over the
half-space, are two balls whose complements cover each other.

* `Published5.UnknotBalls.halfChart`: the two charts.
* `Published5.UnknotBalls.isGluing_halfChart`: the 3-sphere is the sum of two 3-spheres along them.
* `Published5.UnknotBalls.isArc_halfChart`: the unknot is a straight arc in each of them.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Published5.UnknotBalls

open CGP.SphereUnknot IsSphereSum RibbonGraphB

/-- The identity of the 3-sphere, as a diffeomorphism onto the 3-sphere over the half-space. -/
abbrev half : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ Carrier :=
  Manifold.OverHalfSpace.diffeomorph (2 + 1) (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1) ∞

/-- The orientation of the 3-sphere over the half-space. -/
abbrev halfOrientation : Manifold.Orientation (𝓡∂ (2 + 1)) Carrier :=
  Manifold.OverHalfSpace.orientation (2 + 1) (Manifold.sphereOrientation (2 + 1))

/-- The two stereographic charts of the 3-sphere over the half-space. -/
def halfChart (ε : Bool) (x : EuclideanSpace ℝ (Fin 3)) : Carrier :=
  half (chart ε x)

theorem isBall_halfChart (ε : Bool) :
    IsBall (if ε then halfOrientation else -halfOrientation) (halfChart ε) := by
  have h : IsBall (if ε then Manifold.sphereOrientation 3 else -Manifold.sphereOrientation 3)
      (chart ε) := ⟨isLocalDiffeomorph_chart ε, injective_chart ε, preserves_chart ε⟩
  refine h.comp (fun x _ => half.isLocalDiffeomorph x) half.injective.injOn fun x _ => ?_
  have hp : (Manifold.sphereOrientation 3).PreservesAt halfOrientation half x :=
    Manifold.ModelChange.preserves_equiv _ _ _ x
  cases ε
  · exact hp.neg_neg
  · exact hp

theorem range_halfChart (ε : Bool) : range (halfChart ε) = {halfChart (!ε) 0}ᶜ := by
  have h : range (halfChart ε) = half '' range (chart ε) := range_comp half (chart ε)
  rw [h, range_chart, image_compl_eq (f := half) half.bijective, image_singleton]
  rfl

theorem halfChart_eq_halfChart_not_inversion (ε : Bool) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) : halfChart ε x = halfChart (!ε) (EuclideanGeometry.inversion 0 1 x) :=
  congrArg half (chart_eq_chart_not_inversion ε hx)

/-- The unit balls of the two charts do not meet. -/
theorem disjoint_halfChart_image_ball :
    Disjoint (halfChart false '' ball 0 1) (halfChart true '' ball 0 1) := by
  have h : ∀ ε, halfChart ε '' ball 0 1 = half '' (chart ε '' ball 0 1) := fun ε =>
    image_comp half (chart ε) _
  rw [h, h, disjoint_image_iff (f := half) half.injective]
  exact disjoint_image_ball

/-- A 3-sphere is made of two 3-spheres without the unit balls of the two charts. -/
theorem isGluing_halfChart {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) N] [IsManifold (𝓡∂ (2 + 1)) ∞ N]
    {o : Manifold.Orientation (𝓡∂ (2 + 1)) N} {b : Carrier → N}
    (hb : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ b) (hbij : Function.Bijective b)
    (hp : halfOrientation.Preserves o b) :
    IsGluing halfOrientation halfOrientation o (halfChart false) (halfChart true) b b := by
  have h0 : halfChart false 0 ≠ halfChart true 0 := fun h =>
    (range_halfChart true).subset (mem_range_self 0) h.symm
  refine ⟨isBall_halfChart false, isBall_halfChart true, hb.isLocalDiffeomorphOn _,
    hbij.injective.injOn, hb.isLocalDiffeomorphOn _, hbij.injective.injOn, fun x _ => hp x,
    fun x _ => hp x, ?_, ?_, fun x hx => congrArg b (halfChart_eq_halfChart_not_inversion false hx)⟩
  · rw [← image_union, ← compl_inter, (disjoint_singleton.2 h0).inter_eq, compl_empty, image_univ,
      hbij.surjective.range_eq]
  · rw [← image_inter hbij.injective, image_compl_eq_range_sdiff_image (isBall_halfChart false).2.1,
      image_singleton, range_halfChart, inter_comm]
    rfl

open CGP QuantumGroup.UnrolledSl2

variable {r : ℕ} [NeZero r] (X : WeightModuleB r) (d : Bool)

/-- The figure of the unknot in the 3-sphere over the half-space. -/
theorem ofChart_figure_roundAnnulus :
    ManifoldFigure.ofChart SphereUnknot.chart (Diagram.roundAnnulus X d).figure =
      (move (𝓡∂ (2 + 1)) (𝓡 3) half (roundGraph X d).strands, ∅) := by
  refine Prod.ext ?_ ?_
  · show (fun z => _) '' _ = (fun z => _) '' ((fun z => _) '' (Diagram.roundAnnulus X d).figure.1)
    rw [image_image]
    refine image_congr fun z _ => ?_
    have h := mfderiv_comp z.1 (half.mdifferentiable (by simp) (roundChart z.1))
      (contMDiff_roundChart.mdifferentiableAt (by simp))
    refine sigma_tangent_ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · exact congrArg (fun A => A z.2.1) h
    · exact congrArg (fun A => A z.2.2.1) h
  · refine image_eq_empty.2 (eq_empty_iff_forall_notMem.2 ?_)
    rintro w ⟨c, -⟩
    exact c.elim0

/-- In both charts the unknot is a straight arc, with opposite directions. -/
theorem isArc_halfChart (ε : Bool) :
    IsArc (halfChart ε) (ManifoldFigure.ofChart SphereUnknot.chart
      (Diagram.roundAnnulus X d).figure) (some X) (-sign (ε ^^ d) • EuclideanSpace.single 0 1)
      (EuclideanSpace.single 1 1) := by
  have e : ManifoldFigure.ofChart SphereUnknot.chart (Diagram.roundAnnulus X d).figure =
      outside (𝓡∂ (2 + 1)) (roundGraph X d).figure ∅ half ⊔ ⊥ := by
    have h : (roundGraph X d).figure = ((roundGraph X d).strands, ∅) :=
      Prod.ext rfl (coupons_roundGraph X d)
    rw [ofChart_figure_roundAnnulus, h]
    simp [outside]
  rw [e]
  exact (isArc_chart X d ε).embedding (isLocalDiffeomorph_chart ε) half.isLocalDiffeomorph
    half.injective (by simp [points])

end Published5.UnknotBalls
