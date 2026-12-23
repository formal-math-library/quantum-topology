/-
Signed numbers of the strips between two paths of almost complex structures.
-/
import Canon.Lemmas.FloerApplications.Signs.MemberSign
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.DiscSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.ClassCharacter

/-!
# Signed strips

The strips of index zero of a family of paths of almost complex structures have absolute signs for
two families of circles that cross.  Twisted by a character of classes they are counted at points
that they avoid.

## Main definitions

* `RefinedNotions.SignedNaturality.strips`: the signed numbers of strips.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FarFloer.Signs (memberSign)
open FloerTheory.SignedRectangles (levelCount)
open FloerAnalysis.Degeneration (Gen Point)
open scoped Manifold

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Circle → S}

variable (a b) in
/-- The strips of index zero of the paths `K t`. -/
abbrev Strip (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (x x' : Gen a b) : Type _ :=
  Point (fun p q : Gen a b =>
    Continuation.discs K (torus (range ∘ a)) (torus (range ∘ b)) p.1 q.1) x x'

open Classical in
/-- The signed number of the strips of index zero of the paths `K t` from `x` to `x'` that avoid the
point `z`, by their absolute orientations twisted by `χ`. -/
def strips (χ : ClassCharacter S d)
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (z : S)
    (x x' : Gen a b) : ℤ :=
  if h : IsSmoothFamily a ∧ IsSmoothFamily b ∧ Crosses a b then
    levelCount (fun t : Strip a b K x x' =>
      χ.disc t.1.1 * memberSign (a := x) (b := x') (discOrientation h.1 h.2.1 h.2.2) K t.1.1 t.2.1)
      (fun t => IsClassMultiplicity (range ∘ a) (range ∘ b) z t.1.1) 0
  else 0

/-- There is a strip where the number is not zero. -/
theorem exists_strip_of_strips_ne_zero {χ : ClassCharacter S d}
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {z : S} {x x' : Gen a b}
    (h : strips χ K z x x' ≠ 0) :
    ∃ t : Strip a b K x x', IsClassMultiplicity (range ∘ a) (range ∘ b) z t.1.1 0 := by
  by_cases hc : IsSmoothFamily a ∧ IsSmoothFamily b ∧ Crosses a b
  · obtain ⟨t, -⟩ := not_forall.1 fun h0 => h ((dif_pos hc).trans
      (finsum_eq_zero_of_forall_eq_zero h0))
    exact ⟨t.1, t.2⟩
  · exact absurd (dif_neg hc) h

end RefinedNotions.SignedNaturality
