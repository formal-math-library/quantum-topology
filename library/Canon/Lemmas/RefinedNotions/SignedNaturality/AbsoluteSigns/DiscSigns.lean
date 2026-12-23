/-
Orientations of discs that depend on the circles alone.
-/
import Canon.Lemmas.FloerApplications.Signs.Transport.Extension
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateFrames.RigidSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.SteadySigns

/-!
# Absolute orientations of discs

One steady system of signs is chosen for each dimension.  In rigid frames it orients the discs of
two families of circles, and this system of orientations depends on the circles with their order and
their parameters alone.

## Main definitions

* `RefinedNotions.SignedNaturality.stripSigns`, `RefinedNotions.SignedNaturality.triangleSigns`: the
  systems of signs.
* `RefinedNotions.SignedNaturality.discOrientation`: the orientations of discs.

## Main results

* `RefinedNotions.SignedNaturality.sign_discOrientation`,
  `RefinedNotions.SignedNaturality.diskSign_discOrientation`: the signs in any rigid frames.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FarFloer.Signs FloerAnalysis
open FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

section Systems

variable (d : ℕ)

/-- A steady system of signs for the operators on the strip. -/
def stripSigns : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d :=
  (exists_steady_systems d).choose

/-- A system of signs for the operators on the triangle, over that on the strip. -/
def triangleSigns : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d :=
  (exists_steady_systems d).choose_spec.choose

/-- The signs on the strip are a system of signs. -/
theorem isSignSystem_stripSigns : IsSignSystem (stripSigns d) :=
  (exists_steady_systems d).choose_spec.choose_spec.1

/-- The system on the strip is normalised. -/
theorem isNormalised_stripSigns : IsNormalised (stripSigns d) :=
  (exists_steady_systems d).choose_spec.choose_spec.2.1

/-- The signs on the triangle are a system of signs. -/
theorem isTriangleSignSystem_triangleSigns :
    IsTriangleSignSystem (stripSigns d) (triangleSigns d) :=
  (exists_steady_systems d).choose_spec.choose_spec.2.2.1

/-- The system on the strip is steady. -/
theorem isSteady_stripSigns : IsSteady (stripSigns d) :=
  (exists_steady_systems d).choose_spec.choose_spec.2.2.2

end Systems

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Circle → S} {L L' U U' : Set (Fin d → Circle → S)}
  (ha : IsSmoothFamily a) (hb : IsSmoothFamily b) (hab : Crosses a b)

include ha hb hab

/-- The torus below has a rigid frame. -/
theorem nonempty_lowerFrame : Nonempty (RigidFrame a ∅ {b}) :=
  nonempty_rigidFrame ha.1 finite_empty (finite_singleton b) (empty_disjoint _) (by simp)
    (by simpa using ⟨hb.1, hab⟩) (by simp)

/-- The torus above has a rigid frame. -/
theorem nonempty_upperFrame : Nonempty (RigidFrame b {a} ∅) :=
  nonempty_rigidFrame hb.1 (finite_singleton a) finite_empty (disjoint_empty _)
    (by simpa using ⟨ha.1, hab⟩) (by simp) (by simp)

/-- Rigid frames of both tori. -/
def discFrames : FramedTori (d := d) (torus (range ∘ a)) (torus (range ∘ b)) :=
  (nonempty_lowerFrame ha hb hab).some.field.tori (nonempty_upperFrame ha hb hab).some.field ha hb
    hab rfl rfl

/-- The frames extend smoothly near each point. -/
theorem extendsLocally_discFrames : (discFrames ha hb hab).ExtendsLocally :=
  (nonempty_lowerFrame ha hb hab).some.field.extendsLocally_tori
    (nonempty_upperFrame ha hb hab).some.field ha hb hab rfl rfl

/-- The *absolute orientations* of the discs of two families of circles. -/
def discOrientation : CoherentOrientation
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
      IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J}
    (torus (range ∘ a)) (torus (range ∘ b)) :=
  orientationOfSigns (isSignSystem_stripSigns d) (isNormalised_stripSigns d)
    (extendsLocally_discFrames ha hb hab) fun _ hJ => hJ

variable (A : RigidFrame a L U) (B : RigidFrame b L' U') (hU : b ∈ U) (hL : a ∈ L')
  {x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
  {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **The absolute orientations** in any rigid frames. -/
theorem sign_discOrientation {r : StripRep d (SymmetricProductSpace S d)} (hr : r.IsOver φ)
    (hJ : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J) (β : StripBorder d) :
    (discOrientation ha hb hab).sign φ J r β =
      orientationSign (stripSigns d) (A.field.tori B.field ha hb hab hU hL) (x : _) y J r β :=
  orientationSign_eq_of_rigid ha hb hab (isSignSystem_stripSigns d).isModelSign A B hU hL
    (nonempty_lowerFrame ha hb hab).some (nonempty_upperFrame ha hb hab).some rfl rfl hr hJ β

/-- **The absolute signs of orbits of discs** in any rigid frames. -/
theorem diskSign_discOrientation
    {P : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (hP : ∀ J ∈ P, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J) (hJ : J ∈ P)
    (O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) :
    (discOrientation ha hb hab).diskSign J φ O =
      (orientationOfSigns (F := A.field.tori B.field ha hb hab hU hL) (isSignSystem_stripSigns d)
        (isNormalised_stripSigns d) (A.field.extendsLocally_tori B.field ha hb hab hU hL)
        hP).diskSign J φ O :=
  diskSign_eq_of_sign_eq hJ (hP J hJ) (fun _ β hr _ =>
    sign_discOrientation ha hb hab A B hU hL hr (hP J hJ) β) O

end RefinedNotions.SignedNaturality

end
