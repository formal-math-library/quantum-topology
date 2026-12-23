import Canon.Lemmas.SimplyConnectedFour.Position.PlaneRemoval
import Canon.Published3.Topology.PlaneChart

/-!
# Plane charts and their meridians

In the proofs a chart in which a set is the plane `z = 0` is a homeomorphism of an open set onto
`ℂ × E`.  The official charts are maps the other way, open embeddings of `ℂ × E`.

## Main definition and result

* `Published3.Links.PlaneCharts.planeChartEquiv`: the charts correspond, by passing to the inverse.
* `Published3.Links.PlaneCharts.meridian_apply`: the meridian of the proofs is the official one over
  the origin, run through once.
-/

open Set Topology

noncomputable section

namespace Published3.Links.PlaneCharts

open SimplyConnectedFour (PlaneChart)

variable {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y] {C : Set Y}

/-- A chart is determined by its inverse. -/
theorem ext_symm {c c' : PlaneChart E Y C}
    (h : ∀ p, (c.toHomeomorph.symm p : Y) = c'.toHomeomorph.symm p) : c = c' := by
  have hr : ∀ c : PlaneChart E Y C, range (fun p => (c.toHomeomorph.symm p : Y)) = c.source :=
    fun c => (range_comp _ _).trans (by simp [c.toHomeomorph.symm.surjective.range_eq])
  have hs : c.source = c'.source := (hr c).symm.trans ((congrArg range (funext h)).trans (hr c'))
  obtain ⟨S, hS, φ, hφ⟩ := c
  obtain ⟨S', hS', φ', hφ'⟩ := c'
  obtain rfl : S = S' := hs
  obtain rfl : φ = φ' := Homeomorph.symm_bijective.injective
    (Homeomorph.ext fun p => Subtype.ext (h p))
  rfl

/-- **Plane charts.**  A chart of the proofs is the inverse of an official one, a homeomorphism of
its image. -/
def planeChartEquiv : PlaneChart E Y C ≃ {e : ℂ × E → Y // IsPlaneChart C e} where
  toFun c := ⟨fun p => c.toHomeomorph.symm p,
    c.isOpen_source.isOpenEmbedding_subtypeVal.comp c.toHomeomorph.symm.isOpenEmbedding,
    fun p => by rw [c.mem_iff, Homeomorph.apply_symm_apply]⟩
  invFun e :=
    { source := range e.1
      isOpen_source := e.2.isOpenEmbedding.isOpen_range
      toHomeomorph := e.2.isOpenEmbedding.isEmbedding.toHomeomorph.symm
      mem_iff := by
        intro x
        obtain ⟨p, rfl⟩ := e.2.isOpenEmbedding.isEmbedding.toHomeomorph.surjective x
        rw [Homeomorph.symm_apply_apply]
        exact e.2.mem_iff p }
  left_inv c := ext_symm fun p => rfl
  right_inv e := rfl

/-- **Meridians.**  The meridian of a chart in the proofs is the official one over the origin, run
through once. -/
theorem meridian_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : PlaneChart E Y C)
    (t : unitInterval) :
    c.meridian t = (planeChartEquiv c).2.meridian 0 (Circle.exp (2 * Real.pi * t)) := by
  refine Subtype.ext (congrArg (fun z => (c.toHomeomorph.symm (z, 0) : Y)) ?_)
  rw [Circle.coe_exp]
  push_cast
  rfl

end Published3.Links.PlaneCharts
