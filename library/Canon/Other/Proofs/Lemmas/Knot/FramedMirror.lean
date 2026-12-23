import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber
import Canon.Other.Proofs.Lemmas.Knot.LinkingReflection

/-!
# The mirror image of a framed link

Reflecting a framed link in a plane negates its linking matrix.
-/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace Canon.SpatialFramedLink

open Link

/-- The mirror image of a framed link, curves and framings reflected in the horizontal plane. -/
def mirrorImage (F : SpatialFramedLink) : SpatialFramedLink where
  toLink := F.toLink.mirror
  framing i t := zReflection (F.framing i t)
  isFraming i := by
    obtain ⟨R, hR⟩ := zReflection_eq_linear
    refine
      { smooth := by rw [← hR]; exact R.contDiff.comp (F.isFraming i).smooth
        periodic := fun t => congrArg zReflection ((F.isFraming i).periodic t)
        ne_smul_deriv := fun t c h => (F.isFraming i).ne_smul_deriv t c ?_ }
    have hd : deriv (fun u => zReflection (F.curve i u)) t = R (deriv (F.curve i) t) := by
      rw [← hR]
      exact (R.hasFDerivAt.comp_hasDerivAt t
        ((F.smooth i).differentiable (by simp) t).hasDerivAt).deriv
    change zReflection (F.framing i t) = c • deriv (fun u => zReflection (F.curve i u)) t at h
    rw [hd, ← map_smul, hR] at h
    simpa [zReflection_zReflection] using congrArg zReflection h

/-- Reflection negates the linking matrix. -/
theorem linkingMatrix_mirrorImage (F : SpatialFramedLink) :
    F.mirrorImage.linkingMatrix = -F.linkingMatrix := by
  obtain ⟨R, hR⟩ := zReflection_eq_linear
  ext (i : Fin F.numComponents) (j : Fin F.numComponents)
  have hd : ∀ i, Differentiable ℝ (F.curve i) := fun i => (F.smooth i).differentiable (by simp)
  show (if h : i = j then F.mirrorImage.framingNumber i else
      F.toLink.mirror.linkingNumber h) = -(F.linkingMatrix i j)
  by_cases h : i = j
  · subst h
    rw [dif_pos rfl, show F.linkingMatrix i i = F.framingNumber i from dif_pos rfl]
    refine F.mirrorImage.framingNumber_eq_of_hasPushOffLinking i ?_
    filter_upwards [F.hasPushOffLinking_framingNumber i] with ε hε
    have key := gaussLinkingIntegral_zReflection (hd i)
      ((hd i).add (((F.isFraming i).smooth.differentiable (by simp)).const_smul ε))
    simp only [Pi.add_apply, Pi.smul_apply, ← hR, map_add, map_smul] at key
    simp only [hR] at key
    rw [Pi.add_def] at key
    push_cast
    rw [← hε]
    exact key
  · rw [dif_neg h, show F.linkingMatrix i j = F.toLink.linkingNumber h from dif_neg h]
    refine linkingNumber_eq_of_eq_intCast _ ((gaussLinkingIntegral_zReflection (hd i) (hd j)).trans ?_)
    rw [← linkingNumber_cast (F.toLink.areDisjointLoops h)]
    exact (Int.cast_neg _).symm

end Canon.SpatialFramedLink

end
