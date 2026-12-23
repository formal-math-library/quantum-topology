/-
Developing maps, shear parameters and lifts of the holonomy under a change of the covering
space by a homeomorphism.
-/
import Canon.Teichmuller.HolonomyLift
import Canon.Teichmuller.Shear

/-!
# Change of the covering space

A hyperbolic structure given by a developing map `dev : X → ℍ` on a covering space `X` of a
surface, with projection `π`, is the same structure when `X` is replaced by a homeomorphic
space `X'`: for a homeomorphism `h : X' ≃ₜ X`, the maps `π ∘ h` and `dev ∘ h` form a developing
map again, with the same shear parameters and the same lifts of the holonomy.  This applies to
the copies `ULift X` of a space in higher universes, and to the universal covering space, which
is only determined up to a homeomorphism.

## Main statements

* `Teichmuller.IsDevelopment.comp_homeomorph`
* `Teichmuller.IsShearCoordinates.comp_homeomorph`
* `Teichmuller.IsHolonomyLift.comp_homeomorph`
-/

open UpperHalfPlane Topology
open scoped MatrixGroups

namespace Teichmuller

variable {S X X' : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace X']

/-- A developing map composed with a homeomorphism of covering spaces is a developing map. -/
theorem IsDevelopment.comp_homeomorph {π : X → S} {dev : X → ℍ} (h : IsDevelopment π dev)
    (e : X' ≃ₜ X) : IsDevelopment (π ∘ e) (dev ∘ e) := by
  obtain ⟨hπ, hdev, hinj, hdeck⟩ := h
  refine ⟨hπ.comp_homeomorph e, hdev.comp e.continuous, fun a => ?_, fun a b hab => ?_⟩
  · obtain ⟨U, hU, hUinj⟩ := hinj (e a)
    exact ⟨e ⁻¹' U, e.continuous.continuousAt hU, hUinj.comp e.injective.injOn fun _ hx => hx⟩
  · obtain ⟨φ, g, hφ, hφπ, hφdev⟩ := hdeck (e a) (e b) hab
    refine ⟨e.trans (φ.trans e.symm), g, ?_, fun c => ?_, fun c => ?_⟩
    · simp [hφ]
    · simp [hφπ]
    · simp [hφdev]

variable {F E : Type*}

/-- The shear parameters of a hyperbolic structure do not change when the covering space is
replaced by a homeomorphic one. -/
theorem IsShearCoordinates.comp_homeomorph {T : Surface.IdealTriangulation S F E} {π : X → S}
    {dev : X → ℍ} {x : E → ℝ} (h : IsShearCoordinates T π dev x) (e : X' ≃ₜ X) :
    IsShearCoordinates T (π ∘ e) (dev ∘ e) x := by
  obtain ⟨⟨hsc, hcov, hsurj⟩, ⟨hcont, hinj⟩, hpos, hbd, h1, h2⟩ := h
  have := hsc
  refine ⟨⟨e.toHomotopyEquiv.simplyConnectedSpace, hcov.comp_homeomorph e,
    hsurj.comp e.surjective⟩, ⟨hcont.comp e.continuous, fun a => ?_⟩, hpos, hbd,
    fun f J hJ => ?_, fun f f' k k' hne hs J J' hJ hJ' hag => ?_⟩
  · obtain ⟨U, hU, hUinj⟩ := hinj (e a)
    exact ⟨e ⁻¹' U, e.continuous.continuousAt hU, hUinj.comp e.injective.injOn fun _ hx => hx⟩
  · exact h1 f (e ∘ J) ⟨e.continuous.comp hJ.1, hJ.2⟩
  · exact h2 f f' k k' hne hs (e ∘ J) (e ∘ J') ⟨e.continuous.comp hJ.1, hJ.2⟩
      ⟨e.continuous.comp hJ'.1, hJ'.2⟩ fun y y' hy hy' hyy => congrArg e (hag y y' hy hy' hyy)

/-- The lifts of the holonomy along a closed curve do not change when the covering space is
replaced by a homeomorphic one. -/
theorem IsHolonomyLift.comp_homeomorph {π : X → S} {dev : X → ℍ} {γ : ℝ → S} {M : SL(2, ℝ)}
    (h : IsHolonomyLift π dev γ M) (e : X' ≃ₜ X) : IsHolonomyLift (π ∘ e) (dev ∘ e) γ M := by
  obtain ⟨hdev, hper, κ, hκ, hκπ, hsm, hreg, hM⟩ := h
  refine ⟨hdev.comp_homeomorph e, hper, e.symm ∘ κ, e.symm.continuous.comp hκ, fun t => ?_, ?_, ?_,
    ?_⟩
  · simpa using hκπ t
  · simpa using hsm
  · simpa using hreg
  · simpa using hM

end Teichmuller
