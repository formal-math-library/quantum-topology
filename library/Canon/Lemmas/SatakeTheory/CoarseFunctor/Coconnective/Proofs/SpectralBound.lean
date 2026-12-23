import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanOrthogonal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.BoundedCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.PushforwardBound
import Canon.Lemmas.SatakeTheory.Tori.Localisation.MarkedRan
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.MarkedCounits
import Canon.SatakeTheory.EventuallyCoconnective

/-!
# Sheaves on local systems that the colours see to be bounded below

Let `M` be a quasi-coherent sheaf on the local systems on a curve.  For each tuple of points the
sheaves on the classifying stack spread over the curve act on it by restriction of local systems to
the points.  If out of those of large degree there are only zero maps to the pullback of `M`, with
one bound for all tuples, then `M` is bounded below.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
open SatakeTheory.DerivedFoundations (exists_isShift isShift_add)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Stable

variable {C : SSet.{u}}

/-- A suspension is the shift by one. -/
theorem isShift_one_of_isSuspension {x y : C _⦋0⦌} (h : InfinityCat.IsSuspension C x y) :
    IsShift C 1 x y :=
  ⟨y, h, ⟨Iso.refl _⟩⟩

/-- An object whose shifts receive only zero maps from the connective objects is bounded below. -/
theorem mem_coconnectiveUpTo_of_subsingleton_hom (hC : IsStableCategory C) {P : Set (C _⦋0⦌)}
    {M : C _⦋0⦌} {n : ℤ} (h : ∀ x ∈ P, ∀ y, IsShift C (-(n + 1)) M y →
      Subsingleton (hoObj x ⟶ hoObj y)) : M ∈ coconnectiveUpTo C (rightOrthogonal C P) n := by
  obtain ⟨y, hy⟩ := exists_isShift hC (-n) M
  have hMy := (hy y).2 ⟨Iso.refl _⟩
  refine ⟨y, fun x hx y' hy' => h x hx y' ?_, neg_neg n ▸ hMy.neg hC⟩
  rw [neg_add]
  exact isShift_add hC hMy ((isShift_one_of_isSuspension hy').neg hC)

end Stable

variable {k : Type u} [Field k] [CharZero k]

end SatakeTheory.CoarseFunctor

end
