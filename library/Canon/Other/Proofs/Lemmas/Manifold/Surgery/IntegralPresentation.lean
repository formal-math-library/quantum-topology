import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold

/-!
# Integral surgeries as presentations by framed links

A link with an integer on each component presents its surgery as soon as it carries framings with
these numbers, and it always does. When no two components link the linking matrix is diagonal.

## Main results

* `Canon.Link.IsIntegralSurgery.isPresentedBy`
* `Canon.Link.IsIntegralSurgery.exists_isPresentedBy_diagonal`
-/

noncomputable section

open Matrix

namespace Canon.Link.IsIntegralSurgery

variable {M : ClosedOrientedManifold 3} {L : Link} {f : Fin L.numComponents → ℤ}

/-- Integral surgery is presented by the link with any framings with these numbers. -/
theorem isPresentedBy (h : L.IsIntegralSurgery f M.orientation)
    {v : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ i, IsFraming (L.curve i) (v i))
    (hf : ∀ i, (⟨L, v, hv⟩ : SpatialFramedLink).framingNumber i = f i) :
    M.IsPresentedBy ⟨L, v, hv⟩ := by
  rw [← show (⟨L, v, hv⟩ : SpatialFramedLink).framingNumber = f from funext hf] at h
  exact ⟨M, ⟨_, SpatialFramedLink.isIsotopicUnoriented_refl _, h⟩,
    AreOrientedHomeomorphic.refl _⟩

/-- Integral surgery on a link whose linking numbers vanish is presented by the link framed so
that its linking matrix is diagonal, with the given integers. -/
theorem exists_isPresentedBy_diagonal (h : L.IsIntegralSurgery f M.orientation)
    (hlk : ∀ i j (hij : i ≠ j), L.linkingNumber hij = 0) :
    ∃ (v : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hv : ∀ i, IsFraming (L.curve i) (v i)),
      (⟨L, v, hv⟩ : SpatialFramedLink).linkingMatrix = diagonal f ∧
        M.IsPresentedBy ⟨L, v, hv⟩ := by
  obtain ⟨v, hv, hf⟩ := SpatialFramedLink.exists_framingNumber_eq_apply L f
  refine ⟨v, hv, Matrix.ext fun i j => ?_, h.isPresentedBy hv hf⟩
  rcases eq_or_ne i j with rfl | hij
  · exact (dif_pos rfl).trans ((hf i).trans (diagonal_apply_eq f i).symm)
  · exact (dif_neg hij).trans ((hlk i j hij).trans (diagonal_apply_ne _ hij).symm)

end Canon.Link.IsIntegralSurgery

end
