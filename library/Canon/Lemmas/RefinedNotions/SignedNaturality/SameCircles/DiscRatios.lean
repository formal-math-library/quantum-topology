/-
The absolute orientations of discs for other parametrisations of the same circles.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateUnique
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.CoordinateSystem
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.AgreeingSystems

/-!
# Discs of the same circles

The absolute orientations of discs depend on the order, the directions and the parameters of the
circles only up to signs at the generators, as they are coordinate systems of the two tori.

## Main result

* `RefinedNotions.SignedNaturality.exists_sign_eq_of_isCoordinateSystem`: the signs at the generators.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FarFloer.Signs FloerAnalysis
open FloerAnalysis.Orientation
open FurtherProofs.ContactClass (class_eq_of_map_eq points_eq_of_isOver)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  [NeZero d] {a b : Fin d → Circle → S}

/-- **Every coordinate system of the two tori**, as the absolute one of any other circles with these
tori, has the absolute signs of the discs up to signs at the generators. -/
theorem exists_sign_eq_of_isCoordinateSystem (ha : IsSmoothFamily a) (hb : IsSmoothFamily b)
    (hab : Crosses a b) {A B : Set (SymmetricProductSpace S d)} (hA : A = torus (range ∘ a))
    (hB : B = torus (range ∘ b)) {o : CoherentOrientation
      {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) | IsTamedPath A B J} A B}
    (ho : IsCoordinateSystem o) :
    ∃ ε : SymmetricProductSpace S d → ℤˣ,
      ∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄ (φ : WhitneyClass (torus (range ∘ a))
        (torus (range ∘ b)) (x : SymmetricProductSpace S d) y) ⦃x' y' : ↥(A ∩ B)⦄
        (φ' : WhitneyClass A B (x' : SymmetricProductSpace S d) y') J r β,
        IsTamedPath A B J → r.IsOver φ → r.IsOver φ' →
        β.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
          o.sign φ' J r β = ε x * ε y * (discOrientation ha hb hab).sign φ J r β := by
  subst hA hB
  obtain ⟨μ, hμ⟩ := exists_hasSignRatio_of_isCoordinateSystem ha.1 hb.1 hab ha.2 hb.2
    (isCoordinateSystem_discOrientation ha hb hab) ho
  classical
  refine ⟨fun x => if h : x ∈ torus (range ∘ a) ∩ torus (range ∘ b) then μ ⟨x, h⟩ else 1,
    fun x y φ x' y' φ' J r β hJ hr hr' hβ => ?_⟩
  obtain ⟨hx, hy⟩ := points_eq_of_isOver hr hr'
  obtain rfl : x = x' := Subtype.ext hx
  obtain rfl : y = y' := Subtype.ext hy
  obtain rfl := class_eq_of_map_eq hr hr' fun _ _ => rfl
  simpa [dif_pos x.2, dif_pos y.2] using hμ x y φ' J r hJ hr β hβ

end RefinedNotions.SignedNaturality

end
