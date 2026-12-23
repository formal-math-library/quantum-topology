/-
The segment between the punctures `q` and `r` of the half-plane, notched at `q`.
-/
import Canon.MarkedSurface.TaggedArc.Tagged
import Canon.Lemmas.MarkedSurface.TaggedArc.HalfPlaneExample

/-!
# The arc `q r` notched at `q`

On the half-plane with the punctures `p`, `q`, `r` the segment `q r` cuts out no monogon, so it is
a tagged arc with either tag at `q`.

* `MarkedSurface.HalfPlaneExample.ends_qr`: its ends.
* `MarkedSurface.HalfPlaneExample.qrNotched`: the segment notched at `q`.
-/

namespace MarkedSurface

noncomputable section

open Set Metric
open scoped Manifold

namespace HalfPlaneExample

attribute [local instance] t2Space

/-- The segment `q r` meets marked points only at its ends. -/
theorem segQR_ends {t : unitInterval} (h : segQR t ∈ M) : t = 0 ∨ t = 1 := by
  rcases mem_M.1 h with h | h | h <;> have h' := congrArg toC h <;>
    simp [toC_segQR, toC_p, toC_q, toC_r, Complex.ext_iff] at h'
  · rw [h'.2] at h'
    norm_num at h'
  · exact Or.inl h'
  · exact Or.inr (Subtype.ext (show (t : ℝ) = 1 by linarith [h'.1]))

/-- The ends of the arc `q r` are `q` and `r`. -/
theorem ends_qr : qr.ends = {q, r} := by
  change range segQR ∩ ↑M = {q, r}
  ext x
  constructor
  · rintro ⟨⟨t, rfl⟩, ht⟩
    rcases segQR_ends ht with rfl | rfl
    · exact Or.inl segQR_zero
    · exact Or.inr segQR_one
  · rintro (rfl | rfl)
    · exact ⟨⟨0, segQR_zero⟩, mem_M.2 (Or.inr (Or.inl rfl))⟩
    · exact ⟨⟨1, segQR_one⟩, mem_M.2 (Or.inr (Or.inr rfl))⟩

/-- The arc `q r`, notched at `q`. -/
def qrNotched : TaggedArc (𝓡∂ 2) M :=
  ⟨qr, {q}, singleton_subset_iff.2 ⟨q_r_mem_ends_qr.1, isPuncture (mem_M.2 (Or.inr (Or.inl rfl)))⟩,
    fun ⟨_, hC, _, he, hcirc, _⟩ => no_embedded_circle q_ne_r ends_qr hC he hcirc⟩

end HalfPlaneExample

end

end MarkedSurface
