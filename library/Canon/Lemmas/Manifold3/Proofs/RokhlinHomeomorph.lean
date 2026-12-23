/-
The Rokhlin invariant of a homology sphere is a topological invariant.
-/
import Canon.Bridge.Proofs.Manifold.HomologySphereModel
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.Manifold.SignatureNeg
import Canon.Lemmas.Manifold.SpinReverse
import Canon.Lemmas.Manifold3.RokhlinDiffeomorph
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# The Rokhlin invariant modulo two is a topological invariant

The Rokhlin invariant modulo two of an integral homology sphere does not change with the
orientation, since its sign is lost modulo two, and smooth 3-manifolds which are homeomorphic are
diffeomorphic, so homeomorphic integral homology spheres have the same invariant.

## Main results

* `Manifold3.IsRokhlinInvariantMod2.neg_orientation`: the opposite orientation;
* `Manifold3.IsRokhlinInvariantMod2.of_homeomorph`: homeomorphic manifolds.
-/

open Module Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {c : ZMod 2}

/-- The Rokhlin invariant modulo two does not change with the orientation: the bounding manifold is
taken with the opposite orientation. -/
theorem IsRokhlinInvariantMod2.neg_orientation (h : IsRokhlinInvariantMod2 o c) :
    IsRokhlinInvariantMod2 (-o) c := by
  obtain ⟨hM, hMc, p₀, σ, W, _, _, _, _, oW, j, F, τ, k, h1, h2, hj, hb, hs, rfl⟩ := h
  let i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨0, by simp⟩
  have hn : ∀ x, o.toFun x = -(-o).toFun x := fun x => (neg_neg (o.toFun x)).symm
  obtain ⟨q₀, rfl⟩ : ∃ q, Manifold.OrientedFrameBundle.negSingle hn i q = p₀ :=
    ⟨Manifold.OrientedFrameBundle.negSingle (fun _ => rfl) i p₀,
      Manifold.OrientedFrameBundle.negSingle_negSingle (fun _ => rfl) hn i p₀⟩
  have hb' := hb.pullNeg hn (fun _ => rfl) (oW' := -oW) (fun _ => rfl)
    (fun x => (neg_neg (oW.toFun x)).symm) i (by simp)
  refine ⟨hM, hMc, q₀, _, W, inferInstance, inferInstance, inferInstance, inferInstance, -oW, j, _,
    _, -k, h1, h2, hj, hb', ?_, ?_⟩
  · rw [mul_neg]
    exact hs.neg_orientation
  · rw [Int.cast_neg, ZMod.neg_eq_self_mod_two]

/-- **The Rokhlin invariant modulo two is a topological invariant**: smooth 3-manifolds which are
homeomorphic have the same one, whatever their orientations. -/
theorem IsRokhlinInvariantMod2.of_homeomorph {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} (h : IsRokhlinInvariantMod2 o' c) (e : M ≃ₜ M') :
    IsRokhlinInvariantMod2 o c := by
  have hM : IsIntegralHomologySphere (𝓡 3) M := h.1.of_homeomorph_model (by simp) e.symm
  have := hM.2.1
  have := hM.2.2.1
  have := hM.2.2.2.2.1
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨Φ, -⟩ := SmoothUniqueness.exists_diffeomorph_eqOn e isClosed_empty (empty_subset _)
  rcases o.preserves_or_neg_of_diffeomorph o' Φ with hΦ | hΦ
  · exact h.of_diffeomorph hM hΦ
  · exact h.neg_orientation.of_diffeomorph hM hΦ

end Manifold3
