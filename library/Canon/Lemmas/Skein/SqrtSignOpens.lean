/-
The sign of a framed link of an open subset of a manifold.
-/
import Canon.Lemmas.Skein.SqrtSign
import Canon.Lemmas.Skein.BandFamilyOpens

/-!
# The sign of a framed link of an open subset

The sign of a framed link for a complex function is computed band by band, and a function has a
continuous square root on a compact subset of an open subset `U` of a manifold exactly when it
has one on the same set seen in the manifold.  So the sign of a framed link of `U` for the
restriction of a function is the sign of its image for the function.

## Main results

* `Skein.FramedLink.sqrtSign_comp_val`: the sign of a framed link of an open subset.
-/

open Set SqrtSection
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [T2Space N]
  {U : TopologicalSpace.Opens N}

/-- The sign of a framed link of an open subset `U` for the restriction of a complex function
is the sign for the function of the framed link of the ambient manifold with the same points. -/
theorem FramedLink.sqrtSign_comp_val (u : N → ℂ) {K : FramedLink I U} {L : FramedLink I N}
    (h : Subtype.val '' (K : Set U) = (L : Set N)) :
    K.sqrtSign (fun p : U => u p) = L.sqrtSign u := by
  obtain ⟨n, b, hb, hK⟩ := K.exists_bands
  have hK' : (K : Set U) = bandSet b := hK
  have hL : (L : Set N) = bandSet fun i p => (b i p : N) := by
    rw [← h, hK', bandSet_comp]
  rw [K.sqrtSign_eq_prod_band hb hK', L.sqrtSign_eq_prod_band hb.subtype_val hL]
  refine Finset.prod_congr rfl fun i _ => pieceSign_eq_of_iff ?_
  have himg : band (fun i p => (b i p : N)) i = Subtype.val '' band b i := by
    unfold band
    rw [image_image]
  rw [himg]
  exact (hasSqrtOn_image_iff continuous_subtype_val.continuousOn Subtype.val_injective.injOn
    (hb.isCompact_band i) fun _ _ => rfl).symm

end Skein
