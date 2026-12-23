/-
A framed link inside an open subset is a framed link of that subset.
-/
import Canon.Lemmas.Skein.OpensRestrict

/-!
# Framed links inside an open subset

* `Skein.FramedLink.exists_opens`: a framed link inside an open subset is a framed link of it.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- A framed link of a manifold all of whose points lie in the open subset `U` is the image of a
framed link of `U`. -/
theorem FramedLink.exists_opens (L : FramedLink I M) {U : TopologicalSpace.Opens M}
    (h : (L : Set M) ⊆ U) : ∃ K : FramedLink I U, Subtype.val '' (K : Set U) = (L : Set M) := by
  have := L.isManifold
  have := L.t2Space
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  have hLb : (L : Set M) = bandSet b := hLb
  obtain ⟨b', hb', hbb'⟩ := hb.exists_opens (U := U) fun i s t ht =>
    h (hLb ▸ ⟨i, s, t, ht, rfl⟩)
  exact ⟨⟨bandSet b', n, b', hb', rfl⟩, (image_val_bandSet hbb').trans hLb.symm⟩

end Skein
