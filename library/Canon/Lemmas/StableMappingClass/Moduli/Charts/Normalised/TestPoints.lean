/-
Test points in the outer part of the core.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarDimension
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarTestPoints
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Curve

/-!
# Test points for normalised families

A function with simple poles which vanishes off the discs of radius `3 / 2` and the poles is zero,
so test points for such functions may be taken there.

## Main results

* `CoverDiscs.exists_testPoints_testSet`.
-/

open Set Filter Topology Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- A function with simple poles is meromorphic. -/
theorem polarFunctions.meromorphicOn {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {ι κ : Type*} [Finite ι] {node : κ → X × X} {p : ι → X} {F : X → ℂ}
    (hF : F ∈ polarFunctions node p) : RiemannSurface.MeromorphicOn F univ := fun x _ => by
  by_cases hx : x ∈ range p
  · obtain ⟨j, rfl⟩ := hx
    obtain ⟨a, g, hg, hFg⟩ := polarFunctions.exists_principalPart hF j
    exact MeromorphicAt.congr (MeromorphicAt.add (by fun_prop) hg.meromorphicAt) hFg.symm
  · exact (polarFunctions.analyticAt_comp_symm hF (IsManifold.chart_mem_maximalAtlas x)
      (mem_chart_target ℂ x) (by rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)])).meromorphicAt

/-- A function with simple poles which vanishes off the poles on an open set meeting every
component is zero. -/
theorem polarFunctions.eq_zero_of_isOpen {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {ι κ : Type*} [Finite ι] {node : κ → X × X} {p : ι → X} {U : Set X}
    (hU : IsOpen U) (hmeet : ∀ x, (U ∩ connectedComponent x).Nonempty) {F : X → ℂ}
    (hF : F ∈ polarFunctions node p) (h : ∀ x ∈ U \ range p, F x = 0) : F = 0 := by
  refine funext fun x => ?_
  by_cases hx : x ∈ range p
  · obtain ⟨j, rfl⟩ := hx
    exact hF.2.1 j
  obtain ⟨u, hu, hux⟩ := hmeet x
  have hsymm := tendsto_chartAt_symm_punctured u
  have htop : RiemannSurface.order F u = ⊤ := by
    refine meromorphicOrderAt_eq_top_iff.2 ?_
    have hne : (range p \ {u})ᶜ ∈ 𝓝 u :=
      ((finite_range p).sdiff).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [hsymm.eventually (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hu)),
      hsymm.eventually (mem_nhdsWithin_of_mem_nhds hne), hsymm.eventually self_mem_nhdsWithin]
      with w hw hw' hwu
    exact h _ ⟨hw, fun hr => hw' ⟨hr, hwu⟩⟩
  have hxtop := order_eq_top_of_mem_connectedComponent (polarFunctions.meromorphicOn hF) htop
    (show x ∈ connectedComponent u by
      rw [← connectedComponent_eq hux]; exact mem_connectedComponent)
  have ha := polarFunctions.analyticAt_comp_symm hF (IsManifold.chart_mem_maximalAtlas x)
    (mem_chart_target ℂ x) (by rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)])
  have h0 := tendsto_nhds_unique (ha.continuousAt.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' ((meromorphicOrderAt_eq_top_iff.1 hxtop).mono fun w hw => hw.symm))
  rwa [Function.comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at h0

namespace CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)

/-- The points off all closed discs of radius `ρ`. -/
def testSet (ρ : ℝ) : Set C.carrier :=
  {x | ∀ s, x ∉ (F.coord s).symm '' closedBall 0 ρ}

/-- The points off the closed discs of one radius form an open set. -/
theorem isOpen_testSet {ρ : ℝ} (hρ : ρ ≤ 2) : IsOpen (F.testSet ρ) := by
  simp only [testSet, ofPred_forall]
  exact isOpen_iInter_of_finite fun s => (F.isCompact_closedDisc s hρ).isClosed.isOpen_compl

/-- The discs of larger radius leave less outside. -/
theorem testSet_anti {ρ ρ' : ℝ} (h : ρ ≤ ρ') : F.testSet ρ' ⊆ F.testSet ρ :=
  fun _ hx s hs => hx s (image_mono (closedBall_subset_closedBall h) hs)

/-- Off the discs of radius at least `1` lies the core. -/
theorem testSet_subset_core {ρ : ℝ} (hρ : 1 ≤ ρ) : F.testSet ρ ⊆ F.core := fun x hx => by
  by_contra h
  obtain ⟨s, hs⟩ := mem_iUnion.1 (not_not.1 h)
  exact hx (.inl s) (image_mono (closedBall_subset_closedBall hρ) hs)

/-- Every component has a point off the discs of radius less than `2`. -/
theorem nonempty_testSet_inter {ρ : ℝ} (hρ : ρ < 2) (x : C.carrier) :
    (F.testSet ρ ∩ connectedComponent x).Nonempty := by
  by_cases hx : x ∈ F.testSet ρ
  · exact ⟨x, hx, mem_connectedComponent⟩
  obtain ⟨s, z, hz, rfl⟩ : ∃ s, x ∈ (F.coord s).symm '' closedBall 0 ρ :=
    not_forall_not.1 hx
  have hz0 : 0 ≤ ρ := dist_nonneg.trans hz
  set u : ℂ := (((ρ + 2) / 2 : ℝ) : ℂ) with hu
  have hun : ‖u‖ = (ρ + 2) / 2 := by rw [hu, Complex.norm_real, Real.norm_of_nonneg]; linarith
  refine ⟨(F.coord s).symm u, fun t ⟨v, hv, hvu⟩ => ?_,
    ((convex_closedBall (0 : ℂ) 2).isPreconnected.image _
      ((F.coord s).continuousOn_symm.mono (F.closedBall_subset s))).subset_connectedComponent
        ⟨z, closedBall_subset_closedBall hρ.le hz, rfl⟩
        ⟨u, mem_closedBall_zero_iff.2 (by rw [hun]; linarith), rfl⟩⟩
  have hv' := mem_closedBall_zero_iff.1 hv
  obtain ⟨-, rfl⟩ := F.eq_of_symm_eq (hv'.trans hρ.le) (by rw [hun]; linarith) hvu
  rw [hun] at hv'
  linarith

/-- **Test points.**  Points off the discs of radius `3 / 2` and the poles at which the values are
coordinates on a finite-dimensional space of functions with simple poles. -/
theorem exists_testPoints_testSet {ι κ : Type*} [Finite ι] {node : κ → C.carrier × C.carrier}
    {p : ι → C.carrier} :
    ∃ y : Fin (finrank ℂ (polarFunctions node p)) → C.carrier, Function.Injective y ∧
      (∀ i, y i ∈ F.testSet (3 / 2) ∧ y i ∉ range p) ∧
      Function.Bijective fun (f : polarFunctions node p) i => (f : C.carrier → ℂ) (y i) := by
  have := C.compactSpace
  have := Fintype.ofFinite ι
  exact exists_testPoints_of_separating (T := F.testSet (3 / 2) \ range p) fun G hG h =>
    polarFunctions.eq_zero_of_isOpen (F.isOpen_testSet (by norm_num))
      (F.nonempty_testSet_inter (by norm_num)) hG h

end CoverDiscs

end StableMappingClass.Moduli
