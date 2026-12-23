import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AdaptedSubdivision
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero

/-!
# Tubes of a link in the exterior of another

A link off a closed set, for instance off a surgery link, has tubes that miss it, and tubes around
the components of a link are local diffeomorphisms.

## Main results

* `Canon.Link.exists_isOpenTubeFamily_notMem`
-/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff
open Canon.Link Canon.SolidTorusCore

namespace Canon

namespace Link

variable {U : Link}

/-- Tubes around the components of a link are local diffeomorphisms. -/
theorem IsOpenTubeFamily.isLocalDiffeomorphAt
    {τ : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (h : U.IsOpenTubeFamily τ) (i : Fin U.numComponents) (p : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (τ i) p :=
  isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ (h.smooth i).contMDiff.contMDiffOn
    (mem_univ p) (by rw [mfderiv_eq_fderiv]; exact h.deriv_bijective i p)

/-- A link off another has tubes off it. -/
theorem exists_isOpenTubeFamily_notMem (U : Link) {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : IsClosed C) (hd : Disjoint U.image C) :
    ∃ τ, U.IsOpenTubeFamily τ ∧ ∀ j q, τ j q ∉ C := by
  obtain ⟨v, hv, -⟩ := SpatialFramedLink.exists_framingNumber_eq_apply U 0
  obtain ⟨τ, hτ, -⟩ := (⟨U, v, hv⟩ : SpatialFramedLink).exists_hasTubeFramings
  choose δ hδ hoff using fun j => hτ.exists_thin j hC fun t =>
    disjoint_left.1 hd (mem_iUnion.2 ⟨j, t, rfl⟩)
  exact ⟨_, hτ.shrink hδ, fun j q => hoff j _ _ (norm_squeeze_lt (hδ j) q.2)⟩

end Link

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [CWComplex (univ : Set M)] (T : SmoothTriangulation 3 M)

variable {L : Link} {o : ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

end Canon

end
