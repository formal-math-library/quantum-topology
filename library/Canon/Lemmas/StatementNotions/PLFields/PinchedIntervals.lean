/-
Pinched products with an interval.
-/
import Canon.Lemmas.StatementNotions.PLProducts.Intervals

/-!
# Pinched products with an interval are regions

A pinched product `π : E → Y` whose fibres are intervals or points and which lies in `Y × ℝ` is the
region between `0` and a function on `Y`, if it is pinched nowhere or over the whole boundary.

## Main results

* `PLBlob.isIntervalProduct_iff_isProduct`: these pinched products are exactly the regions.
-/

open Set
open scoped Manifold

namespace PLBlob

/-- **Pinched products with an interval are regions.** Let `P` be empty or the boundary of `Y`. The
map `π` from a manifold of one dimension more is the projection of the region between `0` and a
function on `Y` that is zero exactly on `P` if and only if it is a pinched product, pinched to a
point exactly over `P`, whose total space lies in `Y × ℝ`. -/
theorem isIntervalProduct_iff_isProduct {k : ℕ} {Y : Manifold k} {E : Manifold (k + 1)} {π : E → Y}
    {P : Set Y} (hP : P = ∅ ∨ P = Y.rim) :
    IsIntervalProduct P π ↔ IsProduct π ∧ (∀ y, (π ⁻¹' {y}).Subsingleton ↔ y ∈ P) ∧
      ∃ g : E → ℝ, PL.IsPLMap 𝓘(ℝ, ℝ) g ∧ ∀ y, InjOn g (π ⁻¹' {y}) := by
  refine ⟨fun h => ⟨h.isProduct hP, fun y => h.subsingleton_iff, h.exists_height⟩, ?_⟩
  rintro ⟨h, hy, g, hg, hinj⟩
  obtain rfl : {y | (π ⁻¹' {y}).Subsingleton} = P := ext hy
  exact h.isIntervalProduct hg hinj

end PLBlob
