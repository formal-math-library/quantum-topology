/-
Multicurves as subsets of a surface against multicurves as link diagrams without marked points.
-/
import Canon.Lemmas.Surface.SmoothMulticurveEssential
import Canon.Lemmas.SurfaceDiagram.SmoothMulticurve

/-!
# Multicurves as subsets and as diagrams

`Surface.IsMulticurve` is a property of subsets: disjoint simple closed curves none of which
bounds a disc.  `Skein.SurfaceDiagram.IsMulticurve` is a property of link diagrams: no crossing,
and no component is a contractible loop.  On a surface without marked points the second gives
the first when the components are simple closed curves; on an oriented surface the two agree
when the components are smooth simple closed curves, and every smooth multicurve carries a
diagram with both properties.

## Main statements

* `Surface.IsContractibleCurve.exists_loopHomotopic_const`: a closed curve on a contractible
  simple closed curve is freely homotopic to a constant curve.
* `Surface.IsSmoothMulticurve.not_isContractibleCurve_connectedComponentIn`: on an oriented
  surface no component of a smooth multicurve is contractible.
* `Skein.SurfaceDiagram.IsMulticurve.isMulticurve_carrier`,
  `Skein.SurfaceDiagram.isMulticurve_iff_isMulticurve_carrier`: the comparison.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface

/-- A continuous closed curve which runs on a contractible simple closed curve is freely
homotopic to a constant curve: compose it with the contraction of the simple closed curve. -/
theorem IsContractibleCurve.exists_loopHomotopic_const {X : Type*} [TopologicalSpace X]
    {C : Set X} (hC : IsContractibleCurve C) {γ : ℝ → X} (hγ : Continuous γ)
    (hp : Function.Periodic γ 1) (hm : ∀ t, γ t ∈ C) :
    ∃ x : X, LoopHomotopic γ fun _ => x := by
  obtain ⟨g, hg, rfl, x, ⟨H⟩⟩ := hC
  let θ : ℝ → Circle := fun t => hg.toHomeomorph.symm ⟨γ t, hm t⟩
  have hθ : Continuous θ := hg.toHomeomorph.symm.continuous.comp (hγ.subtype_mk hm)
  have hgθ : ∀ t, g (θ t) = γ t := fun t =>
    congrArg Subtype.val (hg.toHomeomorph.apply_symm_apply ⟨γ t, hm t⟩)
  have hθp : ∀ t, θ (t + 1) = θ t := fun t => hg.injective (by rw [hgθ, hgθ]; exact hp t)
  refine ⟨x, fun q => H (projIcc 0 1 zero_le_one q.1, θ q.2), ?_, fun t => ?_, fun t => ?_,
    fun u t => ?_⟩
  · exact H.continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk (hθ.comp continuous_snd))
  · show H (projIcc (0 : ℝ) 1 zero_le_one 0, θ t) = γ t
    rw [projIcc_left]
    exact (H.apply_zero _).trans (hgθ t)
  · show H (projIcc (0 : ℝ) 1 zero_le_one 1, θ t) = x
    rw [projIcc_right]
    exact H.apply_one _
  · show H (_, θ (t + 1)) = H (_, θ t)
    rw [hθp]

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- On an oriented surface no component of a smooth multicurve is a contractible curve. -/
theorem IsSmoothMulticurve.not_isContractibleCurve_connectedComponentIn
    (o : Manifold.Orientation (𝓡∂ 2) F) {C : Set F} (hC : IsSmoothMulticurve C) {p : F}
    (hp : p ∈ C) : ¬ IsContractibleCurve (_root_.connectedComponentIn C p) := by
  obtain ⟨n, γ, hγ, rfl⟩ := hC.exists_isCurveSystem
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  rw [connectedComponentIn_iUnion_of_mem
    (fun j => (hγ.isSmoothSimpleClosedCurve j).isPreconnected)
    (fun j => (hγ.isSmoothSimpleClosedCurve j).isCompact.isClosed)
    hγ.pairwise_disjoint_range hi]
  intro h
  obtain ⟨x, hx⟩ := h.exists_loopHomotopic_const (hγ.contMDiff i).continuous (hγ.periodic i)
    fun t => mem_range_self t
  exact hγ.not_nullHomotopic o hC i x hx

end Surface

namespace Skein.SurfaceDiagram

open Surface

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

omit [T2Space F] in
/-- The underlying subset of a multicurve diagram all of whose components are simple closed
curves is a multicurve: a curve that bounds a disc is contractible. -/
theorem IsMulticurve.isMulticurve_carrier {B : Set F} {D : SurfaceDiagram B}
    (hD : D.IsMulticurve)
    (hc : ∀ p ∈ D.carrier, IsSimpleClosedCurve (connectedComponentIn D.carrier p)) :
    Surface.IsMulticurve D.carrier := by
  classical
  have hfin := finite_components D.isCompact_carrier (exists_isCrossingAt_of_local_model D)
  set f := hfin.toFinset.equivFin
  have hmem : ∀ i, ∃ p ∈ D.carrier, (f.symm i : Set F) = connectedComponentIn D.carrier p :=
    fun i => hfin.mem_toFinset.1 (f.symm i).2
  refine ⟨hfin.toFinset.card, fun i => (f.symm i : Set F), fun i => ?_, fun i j hij => ?_, ?_⟩
  · obtain ⟨p, hp, hpC⟩ := hmem i
    simp only [hpC]
    exact ⟨hc p hp, fun hb => hD.2 p hp hb.isContractibleCurve⟩
  · obtain ⟨p, -, hpC⟩ := hmem i
    obtain ⟨q, -, hqC⟩ := hmem j
    refine Set.disjoint_left.2 fun x hxi hxj => hij (f.symm.injective (Subtype.ext ?_))
    have hxi' : x ∈ connectedComponentIn D.carrier p := hpC ▸ hxi
    have hxj' : x ∈ connectedComponentIn D.carrier q := hqC ▸ hxj
    rw [hpC, hqC, connectedComponentIn_eq hxi', connectedComponentIn_eq hxj']
  · refine subset_antisymm (fun x hx => ?_) (iUnion_subset fun i => ?_)
    · refine mem_iUnion.2 ⟨f ⟨_, hfin.mem_toFinset.2 ⟨x, hx, rfl⟩⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
      exact mem_connectedComponentIn hx
    · obtain ⟨p, -, hpC⟩ := hmem i
      rw [hpC]
      exact connectedComponentIn_subset _ _

/-- A diagram without crossings on a smooth multicurve of an oriented surface is a multicurve
diagram. -/
theorem isMulticurve_of_isSmoothMulticurve (o : Manifold.Orientation (𝓡∂ 2) F) {B : Set F}
    {D : SurfaceDiagram B} (h0 : D.crossings = ∅) (hC : IsSmoothMulticurve D.carrier) :
    D.IsMulticurve :=
  ⟨h0, fun _ hp => hC.not_isContractibleCurve_connectedComponentIn o hp⟩

/-- On an oriented surface, for a diagram without crossings whose components are smooth simple
closed curves, being a multicurve as a diagram is being a multicurve as a subset. -/
theorem isMulticurve_iff_isMulticurve_carrier (o : Manifold.Orientation (𝓡∂ 2) F) {B : Set F}
    {D : SurfaceDiagram B} (h0 : D.crossings = ∅)
    (hs : ∀ p ∈ D.carrier, IsSmoothSimpleClosedCurve (connectedComponentIn D.carrier p)) :
    D.IsMulticurve ↔ Surface.IsMulticurve D.carrier :=
  ⟨fun h => h.isMulticurve_carrier fun p hp => (hs p hp).isSimpleClosedCurve,
    fun h => isMulticurve_of_isSmoothMulticurve o h0 (h.isSmoothMulticurve hs)⟩

/-- Every smooth multicurve of an oriented surface is the underlying subset of a multicurve
diagram without marked points, and is a multicurve as a subset. -/
theorem exists_isMulticurve_carrier_eq (o : Manifold.Orientation (𝓡∂ 2) F) {C : Set F}
    (hC : IsSmoothMulticurve C) :
    ∃ D : SurfaceDiagram (∅ : Set F), D.carrier = C ∧ D.IsMulticurve ∧
      Surface.IsMulticurve C := by
  obtain ⟨D, hDC, h0⟩ := exists_carrier_eq_of_isSmoothMulticurve hC
  exact ⟨D, hDC, isMulticurve_of_isSmoothMulticurve o h0 (hDC.symm ▸ hC), hC.isMulticurve o⟩

end Skein.SurfaceDiagram
