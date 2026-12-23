/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Teichmuller.TwistCoordinate

/-!
# All seam displacements along a curve

The displacements between all seam feet on the two sides of a curve, which are the twists of all
auxiliary curves through it that cross it in the orientation of a triangulation.

## Main definitions

* `Teichmuller.twistDisplacements`, `Teichmuller.twistValues`.

## Main statements

* `Teichmuller.mem_twistValues_of_auxiliary`: a twist of auxiliary loops is such a displacement.
-/

open UpperHalfPlane Topology Filter
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]

/-- The differences `log R₋ - log R₊` over all seam feet at the heights `R₊` on the right and
`R₋` on the left of the imaginary axis, in the coordinate of the projection `q`, the curves of the
system having the union `U`. -/
def twistDisplacements (ι : S → Sbar) (q : ℍ → S) (U : Set S) : Set ℝ :=
  {τ | ∃ Rr Rl : {R : ℝ // 0 < R},
    IsSeamFoot ι q U 1 Rr ∧ IsSeamFoot ι q U (-1) Rl ∧ τ = Real.log Rl - Real.log Rr}

/-- The values of the twist along the curve `c i` at a point of the Teichmüller space: in a
representing metric, with the closed geodesics freely homotopic to the curves of the system as
the system and an axis over the one of `c i` taken as the imaginary axis, the displacements
between seam feet on the two sides. -/
def twistValues {κ F E : Type*} (ι : S → Sbar) (T : Surface.IdealTriangulation S F E)
    (c : κ → C(Circle, S)) (i : κ) (x : FiniteAreaSpace S) : Set ℝ :=
  {τ | ∃ p hp, FiniteAreaSpace.mk p hp = x ∧ PreservesFaceOrder T p ∧
    ∃ γ : κ → C(Circle, S), (∀ j, IsGeodesicRepresentative p (c j) (γ j)) ∧
      ∃ g : SL(2, ℝ), (∀ r, p (g • radialPoint r 0) ∈ Set.range (γ i)) ∧
        τ ∈ twistDisplacements ι (fun z => p (g • z)) (⋃ j, Set.range (γ j))}

/-- A twist of auxiliary loops is a displacement between seam feet. -/
theorem mem_twistValues_of_auxiliary {κ F E : Type*} {ι : S → Sbar}
    {T : Surface.IdealTriangulation S F E} {c : κ → C(Circle, S)} {i : κ}
    {aR aL : C(Circle, S)} {p : ℍ → S} {hp : IsFiniteAreaUniformization p}
    (hord : PreservesFaceOrder T p) {t : ℝ} (ht : t ∈ auxiliaryTwists ι p c i aR aL) :
    t ∈ twistValues ι T c i (FiniteAreaSpace.mk p hp) := by
  obtain ⟨γ, hγ, g, z, hrange, -, δr, δl, Rr, Rl, -, -, -, -, hr, hl, rfl⟩ := ht
  exact ⟨p, hp, rfl, hord, γ, hγ, g, hrange, Rr, Rl, hr, hl, rfl⟩

end Teichmuller
