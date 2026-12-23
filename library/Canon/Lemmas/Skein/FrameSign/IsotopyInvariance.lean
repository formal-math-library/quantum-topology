/-
The frame sign of a framed link of a parallelized manifold is an isotopy invariant.
-/
import Canon.Lemmas.Skein.FrameSign.Isotopy
import Canon.Lemmas.Skein.FrameSign.Presentation

/-!
# The frame sign of a framed link is an isotopy invariant

Framed links of a parallelized manifold that are joined by an isotopy of bands have the same
frame sign, since the frame sign of a family of bands does not change along the isotopy and does
not depend on the family that sweeps out the link; hence isotopic framed links have the same
frame sign.

## Main results

* `Skein.FramedLink.BandIsotopic.frameSign_eq`: framed links joined by an isotopy of bands have
  the same frame sign.
* `Skein.FramedLink.IsotopicB.frameSign_eq`: isotopic framed links have the same frame sign.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] [T2Space M] {τ : TangentBundle J M → Fin 3 → ℝ}

/-- Framed links of a parallelized manifold joined by an isotopy of bands have the same frame
sign. -/
theorem BandIsotopic.frameSign_eq (hτ : FrameSign.IsParallelization J τ) {L L' : FramedLink J M}
    (h : L.BandIsotopic L') : L.frameSign J τ = L'.frameSign J τ := by
  obtain ⟨n, F, hF, hb, h0, h1⟩ := h
  rw [FramedLink.frameSign_eq hτ (hb 0 (by simp)) h0,
    FramedLink.frameSign_eq hτ (hb 1 (by simp)) h1]
  exact FrameSign.linkSignOf_eq_of_family hτ hF hb

/-- **The frame sign is an isotopy invariant** of framed links of a parallelized manifold. -/
theorem IsotopicB.frameSign_eq (hτ : FrameSign.IsParallelization J τ) {L L' : FramedLink J M}
    (h : L.IsotopicB L') : L.frameSign J τ = L'.frameSign J τ := by
  induction h with
  | rel _ _ h => exact h.frameSign_eq hτ
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Skein.FramedLink
