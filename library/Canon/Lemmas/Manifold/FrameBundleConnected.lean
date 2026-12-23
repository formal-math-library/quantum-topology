/-
The oriented frame bundle of a connected manifold is path connected.
-/
import Canon.Lemmas.Manifold.FrameBundleLift
import Canon.Lemmas.Manifold.ModelTopology

/-!
# The oriented frame bundle of a connected manifold is path connected

On a connected oriented manifold any two positively oriented frames are joined by a path of
frames: the manifold is path connected, a path between the base points of the two frames lifts
to a path of frames (`Manifold.OrientedFrameBundle.exists_lift`), and the frames over one point
form a path connected set (`Manifold.OrientedFrameBundle.exists_path_forall_proj_eq`).

## Main statement

* `Manifold.OrientedFrameBundle.joined`: any two frames are joined.
-/

open scoped Manifold Topology

namespace Manifold

namespace OrientedFrameBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M}

/-- On a connected manifold any two positively oriented frames are joined by a path of frames:
a path of the manifold between their base points lifts to a path of frames, and the fibre is
path connected. -/
theorem joined [ConnectedSpace M] (p q : OrientedFrameBundle o) : Joined p q := by
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  obtain ⟨γ⟩ := PathConnectedSpace.joined (proj p) (proj q)
  obtain ⟨ℓ, h0, hℓ⟩ := exists_lift o γ.toContinuousMap p γ.source.symm
  have h1 : proj (ℓ 1) = proj q := (hℓ 1).trans γ.target
  obtain ⟨δ, -⟩ := exists_path_forall_proj_eq (ℓ 1) q h1
  exact Joined.trans ⟨⟨ℓ, h0, rfl⟩⟩ ⟨δ⟩

end OrientedFrameBundle

end Manifold
