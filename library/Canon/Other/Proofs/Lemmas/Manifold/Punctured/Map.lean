import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.Surface.Marked

/-!
# Maps of punctured surfaces

A map of marked surfaces that sends marked points, and only them, to marked points restricts to
the punctured surfaces. The restriction is smooth, orientation preserving or closed as soon as the
map is so away from the marked points.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon.MarkedSurface

variable {S T : MarkedSurface} {f : S.carrier → T.carrier}
  (hf : ∀ z, f z ∈ T.marked ↔ z ∈ S.marked)

/-- The restriction of a map to the punctured surfaces. -/
def puncturedMap (z : S.punctured) : T.punctured := ⟨f z, fun h => z.2 ((hf _).1 h)⟩

lemma contMDiff_puncturedMap (hd : ∀ z, z ∉ S.marked → ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ f z) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (puncturedMap hf) := fun z =>
  (ContMDiffAt.subtypeVal_comp_iff _ _ z).1 <|
    (hd _ z.2).comp z contMDiff_subtype_val.contMDiffAt

lemma isOrientationPreserving_puncturedMap
    (hd : ∀ z, z ∉ S.marked → ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ f z)
    (ho : ∀ z, z ∉ S.marked → PreservesOrientationAt S.orientation T.orientation f z) :
    IsOrientationPreserving S.puncturedOrientation T.puncturedOrientation (puncturedMap hf) :=
  fun z => by
  refine PreservesOrientationAt.of_comp_left (g := (Subtype.val : T.punctured → T.carrier))
    (o'' := T.orientation) (ManifoldOrientation.isOrientationPreserving_restrict _ _ _) ?_
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_puncturedMap hf hd).mdifferentiableAt (by simp))
  exact PreservesOrientationAt.comp (g := f) (f := (Subtype.val : S.punctured → S.carrier))
    (ho _ z.2) (ManifoldOrientation.isOrientationPreserving_restrict _ _ _)
    ((hd _ z.2).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))

lemma isClosedMap_puncturedMap (hc : Continuous f) : IsClosedMap (puncturedMap hf) := fun A hA => by
  obtain ⟨K, hK, rfl⟩ := isClosed_induced_iff.1 hA
  have he : puncturedMap hf '' (Subtype.val ⁻¹' K) = Subtype.val ⁻¹' (f '' K) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.1, hz, rfl⟩
    · rintro ⟨z, hz, e⟩
      exact ⟨⟨z, fun h => y.2 (e ▸ (hf z).2 h)⟩, hz, Subtype.ext e⟩
  rw [he]
  exact (hK.isCompact.image hc).isClosed.preimage continuous_subtype_val

end Canon.MarkedSurface

end
