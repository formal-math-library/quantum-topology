/-
The fibres of a 3-manifold that fibres over the circle are surfaces.
-/
import Canon.Lemmas.PlanarSpace.Proofs.SurfaceFactor
import Canon.TopManifold.Basic
import Canon.Topology.FiberBundle.Classical
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The fibres of a 3-manifold over the circle

Let `p : W → S¹` be a fibre bundle whose total space is a 3-manifold without boundary.  The fibre is
not assumed to be a manifold.  A small open piece of `W` is the product of the fibre with an
interval, so that the fibre is a factor of a 3-manifold with the line, and such a factor is a
surface.

## Main results

* `Bundle.IsFiberBundle.exists_chart_plane`: every point of the fibre has a neighbourhood
  homeomorphic to an open subset of the plane.
* `Bundle.IsFiberBundle.isTopologicalManifold_two`: the fibre is a surface.
-/

open Topology

namespace Bundle.IsFiberBundle

variable {F W : Type*} [TopologicalSpace F] [TopologicalSpace W] {p : W → Circle}

/-- The fibre of a bundle over the circle is a closed subspace of the total space. -/
theorem exists_isClosedEmbedding (hp : IsFiberBundle F p) : ∃ f : F → W, IsClosedEmbedding f := by
  obtain ⟨e, he⟩ := hp 1
  have hc : Continuous p := continuous_iff_continuousAt.2 fun w => by
    obtain ⟨e, he⟩ := hp (p w)
    exact e.continuousAt_proj (e.mem_source.2 he)
  exact ⟨_, (isClosed_singleton.preimage hc).isClosedEmbedding_subtypeVal.comp
    (e.preimageSingletonHomeomorph he).symm.isClosedEmbedding⟩

/-- The product of the fibre with the line has charts to the same space as the total space. -/
theorem exists_chart_prod_real {H : Type*} [TopologicalSpace H] (hp : IsFiberBundle F p)
    (hW : ∀ w : W, ∃ c : OpenPartialHomeomorph W H, w ∈ c.source) (x : F) :
    ∃ c : OpenPartialHomeomorph (F × ℝ) H, (x, 0) ∈ c.source := by
  obtain ⟨e, he⟩ := hp 1
  obtain ⟨g, hg, hge⟩ := isLocalHomeomorph_circleExp 0
  obtain ⟨c, hc⟩ := hW (e.toOpenPartialHomeomorph.symm (1, x))
  have hg1 : g 0 = 1 := by rw [← hge, Circle.exp_zero]
  refine ⟨(Homeomorph.prodComm F ℝ).toOpenPartialHomeomorph.trans
    ((g.prod (OpenPartialHomeomorph.refl F)).trans
      (e.toOpenPartialHomeomorph.symm.trans c)), ?_⟩
  simp [hg, hg1, hc, e.target_eq, he]

variable (hp : IsFiberBundle F p)
  (hW : ∀ w : W, ∃ c : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 3)), w ∈ c.source)
include hp hW

/-- **The fibre of a 3-manifold over the circle is locally a plane**: every point of the fibre has a
neighbourhood that is homeomorphic to an open subset of the plane. -/
theorem exists_chart_plane (x : F) :
    ∃ c : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)), x ∈ c.source := by
  obtain ⟨c, hc⟩ := hp.exists_chart_prod_real hW x
  exact Jordan.exists_openPartialHomeomorph_of_prod c hc

/-- **The fibre of a 3-manifold over the circle is a surface.** -/
theorem isTopologicalManifold_two [T2Space W] [SecondCountableTopology W] :
    TopManifold.IsTopologicalManifold 2 F := by
  obtain ⟨f, hf⟩ := hp.exists_isClosedEmbedding
  exact ⟨hf.isEmbedding.secondCountableTopology, hf.isEmbedding.t2Space,
    fun x => .inl (hp.exists_chart_plane hW x)⟩

end Bundle.IsFiberBundle
