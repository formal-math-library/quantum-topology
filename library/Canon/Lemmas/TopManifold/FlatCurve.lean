/-
The components of locally flat curves.
-/
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Canon.Lemmas.Topology.LineOrCircle

/-!
# The components of locally flat curves

## Main results

* `TopManifold.isOpen_connectedComponent_of_flat`: they are open in the curve.
* `TopManifold.nonempty_homeomorph_real_or_circle_of_flat`: each of them is a line or a circle.
-/

open Set Metric Topology

namespace TopManifold

variable {M : Type*} [TopologicalSpace M] {n : ℕ} [NeZero n] {E : Set M}

/-- Every point of a locally flat curve lies in an open arc of the curve. -/
theorem HasFlatChartAt.exists_isOpenEmbedding_real {x : E} (h : HasFlatChartAt n 1 E x) :
    ∃ g : ℝ → E, IsOpenEmbedding g ∧ x ∈ range g := by
  obtain ⟨ψ, hψ⟩ := h.exists_chart_subtype NeZero.one_le x.2
  obtain ⟨r, hr, hball⟩ := isOpen_iff.1 ψ.open_target _ (ψ.map_source hψ)
  let b := OpenPartialHomeomorph.univBall (ψ x) r
  have hb : b.target ⊆ ψ.target := by
    rwa [OpenPartialHomeomorph.univBall_target _ hr]
  have hs : (b.trans ψ.symm).source = univ := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.univBall_source, univ_inter]
    exact eq_univ_of_forall fun y => hb (b.map_source (by
      rw [OpenPartialHomeomorph.univBall_source]
      exact mem_univ y))
  let e : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  refine ⟨b.trans ψ.symm ∘ e, ((b.trans ψ.symm).isOpenEmbedding hs).comp
    e.toHomeomorph.isOpenEmbedding, 0, ?_⟩
  simp [b, ψ.left_inv hψ]

variable (h : ∀ x ∈ E, HasFlatChartAt n 1 E x)

include h

theorem isOpen_connectedComponent_of_flat (x : E) : IsOpen (connectedComponent x) :=
  isOpen_iff_forall_mem_open.2 fun y hy => by
    obtain ⟨g, hg, hy'⟩ := (h y y.2).exists_isOpenEmbedding_real
    refine ⟨range g, ?_, hg.isOpen_range, hy'⟩
    rw [connectedComponent_eq hy]
    exact (isPreconnected_range hg.continuous).subset_connectedComponent hy'

/-- A component of a locally flat curve is a line or a circle. -/
theorem nonempty_homeomorph_real_or_circle_of_flat [T2Space M] [SecondCountableTopology M] (x : E) :
    Nonempty (connectedComponent x ≃ₜ ℝ) ∨ Nonempty (connectedComponent x ≃ₜ Circle) := by
  have : ConnectedSpace (connectedComponent x) :=
    Subtype.connectedSpace isConnected_connectedComponent
  refine OpenArc.nonempty_homeomorph_real_or_circle fun y => ?_
  obtain ⟨g, hg, t, ht⟩ := (h y.1 y.1.2).exists_isOpenEmbedding_real
  have hr : ∀ t, g t ∈ connectedComponent x := fun s => by
    rw [connectedComponent_eq y.2]
    exact (isPreconnected_range hg.continuous).subset_connectedComponent ⟨t, ht⟩ ⟨s, rfl⟩
  exact ⟨fun t => ⟨g t, hr t⟩, .of_comp _
    (isOpen_connectedComponent_of_flat h x).isOpenEmbedding_subtypeVal hg, t, Subtype.ext ht⟩

end TopManifold
