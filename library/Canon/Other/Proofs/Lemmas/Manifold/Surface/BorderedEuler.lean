import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SurfaceTypes

/-!
# The Euler characteristic of a surface with boundary

A surface of type `(g, b)` with `b > 0` is homotopy equivalent to a non-compact surface without
boundary, so its Euler characteristic is determined by the rank of its first homology.

## Main results

* `Canon.IsSurfaceOfType.hasEulerChar`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- A surface of type `(g, b)` with boundary has Euler characteristic `2 - 2g - b`. -/
theorem IsSurfaceOfType.hasEulerChar {S : Type} [TopologicalSpace S] {g b : ℕ}
    (h : IsSurfaceOfType g b S) (hb : 0 < b) : HasEulerChar S (surfaceEulerChar g b) := by
  have := h.compactSpace
  have := h.connectedSpace
  have := h.orientable.1.t2Space
  have : LocallyPathConnectedSpace S := h.orientable.1.locallyPathConnectedSpace
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨κ, _, ⟨B⟩⟩ := h.orientable.1.nonempty_circleBoundary
  obtain ⟨σ⟩ := B.nonempty_connectedComponents_equiv
  obtain ⟨τ⟩ := h.boundaryComponents
  have : Nonempty κ := ⟨(τ.symm.trans σ) ⟨0, hb⟩⟩
  have hconnC := B.connectedSpace_cappedSet
  have : CompactSpace B.cappedSet := isCompact_iff_compactSpace.1 B.isCompact_cappedSet
  have hC := B.isOrientableManifold_cappedSet h.orientable
  have hintC := B.manifoldInterior_cappedSet h.orientable.1
  have := hC.1.t2Space
  have := hC.1.secondCountable
  obtain ⟨cs, hcs⟩ := exists_chartedSpace_isManifold_of_surface hintC
  let U : TopologicalSpace.Opens B.cappedSet := ⟨B.puncturedSet, B.isOpen_puncturedSet⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) B.puncturedSet :=
    (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) U)
  have : IsManifold (𝓡 2) ∞ B.puncturedSet := (inferInstance : IsManifold (𝓡 2) ∞ U)
  have := B.noncompactSpace_puncturedSet
  obtain ⟨e⟩ := B.nonempty_homotopyEquiv_puncturedSet
  obtain ⟨x⟩ := h.connectedSpace.toNonempty
  obtain ⟨H⟩ := e.right_inv
  have : PathConnectedSpace B.puncturedSet := by
    have hj : ∀ p, Joined (e.toFun (e.invFun p)) p := fun p =>
      ⟨(H.evalAt p).cast (by simp) (by simp)⟩
    refine ⟨⟨e.toFun x⟩, fun p q => ?_⟩
    have hm : Joined (e.toFun (e.invFun p)) (e.toFun (e.invFun q)) :=
      ⟨(PathConnectedSpace.somePath (e.invFun p) (e.invFun q)).map e.toFun.continuous⟩
    exact ((hj p).symm.trans hm).trans (hj q)
  obtain ⟨c⟩ := e.nonempty_fundamentalGroup_mulEquiv x
  obtain ⟨a⟩ := h.firstHomology x
  have hχ := (hasEulerChar_noncompactSurface (X := B.puncturedSet) (x := e.toFun x)
    ((MulEquiv.toAdditive c.symm.abelianizationCongr).trans a)).of_homotopyEquiv e.symm
  convert hχ using 1
  simp only [surfaceEulerChar, Fintype.card_fin]
  omega

end Canon

end
