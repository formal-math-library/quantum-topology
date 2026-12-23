import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TraceBordism
import Canon.Other.Proofs.Lemmas.Manifold.SpinBall.Ball

/-!
# A filling of the result of surgery on any link

Surgery on the empty link gives the three-sphere, which the ball bounds; surgery on any other link
is bounded by the trace. So every result of integral surgery bounds a connected four-manifold.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_connected_filling`.
-/

noncomputable section

open Set Function Topology Metric Module
open scoped Manifold ContDiff

namespace Canon.RokhlinTrace

open SpinBall

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {M : ClosedOrientedManifold 3} {ψ : SphereThree → M.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → M.carrier}

instance : ConnectedSpace ballBordism.carrier :=
  isConnected_iff_connectedSpace.1 (show IsConnected {z : V | ‖z‖ ≤ 1} by
    convert (convex_closedBall (0 : V) 1).isConnected ⟨0, mem_closedBall_self zero_le_one⟩
    ext z
    simp)

theorem sphereImage_eq_empty (h : L.numComponents = 0) : L.sphereImage = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, hx, _⟩ ↦ by
    obtain ⟨i, -⟩ := mem_iUnion.1 hx
    exact Fin.elim0 (h ▸ i)

/-- The exterior map of surgery on the empty link is a diffeomorphism. -/
def sphereDiffeomorph (g : L.IsSurgeryGluing M.orientation τ ψ σ) (h : L.numComponents = 0) :
    SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier :=
  IsLocalDiffeomorph.diffeomorphOfBijective
    (fun q ↦ g.exterior_localDiffeomorph q (by simp [sphereImage_eq_empty h]))
    ⟨injOn_univ.1 (by simpa [sphereImage_eq_empty h] using g.exterior_injective),
      fun y ↦ by
        rcases g.cover y with ⟨q, -, hq⟩ | ⟨i, -⟩
        exacts [⟨q, hq⟩, Fin.elim0 (h ▸ i)]⟩

theorem isOrientationPreserving_sphereDiffeomorph (g : L.IsSurgeryGluing M.orientation τ ψ σ)
    (h : L.numComponents = 0) :
    IsOrientationPreserving (ManifoldOrientation.sphere 3) M.orientation
      (sphereDiffeomorph g h) := fun q ↦
  g.preservesOrientationAt_exterior (q := q) (by simp [sphereImage_eq_empty h])
    L.isClosed_sphereImage

/-- The ball, bounded by the result of surgery on the empty link. -/
def ballFilling (g : L.IsSurgeryGluing M.orientation τ ψ σ) (h : L.numComponents = 0) :
    Bordism M (ClosedOrientedManifold.empty 3) :=
  ballBordism.precomp (X₀ := M) (sphereDiffeomorph g h).symm
    (isOrientationPreserving_sphereDiffeomorph g h).symm_diffeomorph

instance (g : L.IsSurgeryGluing M.orientation τ ψ σ) (h : L.numComponents = 0) :
    ConnectedSpace (ballFilling g h).carrier :=
  inferInstanceAs (ConnectedSpace ballBordism.carrier)

end Canon.RokhlinTrace

/-- A result of integral surgery on a link bounds a connected four-manifold. -/
theorem Canon.Link.IsSurgeryGluing.exists_connected_filling {L : Canon.Link}
    {M : Canon.ClosedOrientedManifold 3}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ : Canon.SphereThree → M.carrier} {σ : Fin L.numComponents → ℝ × ℂ → M.carrier}
    (g : L.IsSurgeryGluing M.orientation τ ψ σ) :
    ∃ W : Canon.Bordism M (Canon.ClosedOrientedManifold.empty 3),
      ConnectedSpace W.carrier := by
  by_cases h : L.numComponents = 0
  · exact ⟨Canon.RokhlinTrace.ballFilling g h, inferInstance⟩
  · have : NeZero L.numComponents := ⟨h⟩
    exact ⟨Canon.RokhlinTrace.traceBordism g, inferInstance⟩

end
