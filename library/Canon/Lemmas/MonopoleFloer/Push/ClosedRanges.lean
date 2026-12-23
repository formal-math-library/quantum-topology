/-
Finite sets of classes on and beyond a hill that no trajectory leaves.
-/
import Canon.Lemmas.MonopoleFloer.Push.Datum

/-!
# Closed sets of classes near a hill

The classes on and beyond a hill whose rates are small lie in finite sets which no trajectory
leaves.  Such a set has a complex of its own.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.IsClosedRange`: these sets.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.IsClosedRange.subset`: sets with smaller rates are
  smaller.
-/

open Set MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.Push

variable {D : SliceDatum} {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ} {P : D.Push p σ k}
  {R R' L L' : ℝ} {n : ℕ} {A A' : Set (P.datum n).BlownUpClass}

theorem IsRange.mono (h : P.IsRange R A) (hR : R' ≤ R) : P.IsRange R' A := fun x =>
  ⟨fun ⟨c, hc, hc', hr⟩ => (h x).1 ⟨c, hc, hc', hr.trans hR⟩, (h x).2⟩

variable (P) in
/-- The finite set `A` of classes contains all classes on and beyond the inner slope whose rate is
at most `R`.  All rates in it are at most `L`, and trajectories do not leave it. -/
structure IsClosedRange (R L : ℝ) {n : ℕ} (A : Set (P.datum n).BlownUpClass) : Prop where
  finite : A.Finite
  isRange : P.IsRange R A
  rate_le {x : (P.datum n).BlownUpClass} {c : BlownUp D.Slice} : x ∈ A →
    x.IsRepresentedBy _ _ _ c → rate D.isLocalFrameOn D.field D.perturbation c ≤ L
  mem_of_isTrajectory {x y : (P.datum n).BlownUpClass} {γ : ℝ → BlownUp D.Slice} : x ∈ A →
    IsTrajectory _ _ _ x y γ → y ∈ A

namespace IsClosedRange

theorem mono (h : P.IsClosedRange R L A) (hR : R' ≤ R) : P.IsClosedRange R' L A :=
  { h with isRange := h.isRange.mono hR }

/-- Sets with smaller rates are smaller. -/
theorem subset (h : P.IsClosedRange R L A) (h' : P.IsClosedRange R' L' A') (hL : L ≤ R') :
    A ⊆ A' := fun x hx =>
  let ⟨c, hc, hr⟩ := (h.isRange x).2 hx
  (h'.isRange x).1 ⟨c, hc, hr, (h.rate_le hx hc).trans hL⟩

end IsClosedRange

end FurtherProofs.MonopoleKnot.SliceDatum.Push
