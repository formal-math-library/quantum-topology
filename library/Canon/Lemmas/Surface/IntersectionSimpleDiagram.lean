/-
The geometric intersection number as an infimum over pairs of isotopies.
-/
import Canon.Surface.Intersection
import Canon.Skein.Surface.SimpleDiagram

/-!
# Geometric intersection numbers by pairs of isotopies

`Surface.geometricIntersection` is an infimum over pairs of sets isotopic to the two given
sets.  The isotopies may be made the variables of the infimum in their place.

## Main results

* `Surface.geometricIntersection_eq_root`: `geometricIntersection` of
  `Canon.Skein.Surface.SimpleDiagram` is `Surface.geometricIntersection`.
* `geometricIntersection_eq_iInf`: the infimum over pairs of isotopies.
-/

open Set
open scoped unitInterval

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- The geometric intersection number of `Canon.Surface.Intersection` is the geometric
intersection number of `Canon.Skein.Surface.SimpleDiagram`. -/
theorem geometricIntersection_eq_root (α β : Set X) :
    Surface.geometricIntersection α β = _root_.geometricIntersection α β :=
  rfl

end Surface

/-- The geometric intersection number, with a pair of isotopies of compact support as the
variable of the infimum. -/
theorem geometricIntersection_eq_iInf {X : Type*} [TopologicalSpace X] (α β : Set X) :
    geometricIntersection α β = ⨅ (H : Bool → I → X ≃ₜ X)
      (_ : ∀ b, Continuous (fun p : I × X => H b p.1 p.2) ∧
        H b 0 = .refl X ∧ ∃ K, IsCompact K ∧ ∀ t, ∀ x ∉ K, H b t x = x),
      (H true 1 '' α ∩ H false 1 '' β).encard := by
  apply le_antisymm
  · refine le_iInf₂ fun H hH => iInf₂_le_of_le (H true 1 '' α) (H false 1 '' β) ?_
    obtain ⟨hc, h0, hS⟩ := hH true
    obtain ⟨kc, k0, kS⟩ := hH false
    exact iInf₂_le_of_le ⟨H true, hc, h0, hS, rfl⟩ ⟨H false, kc, k0, kS, rfl⟩ le_rfl
  · refine le_iInf₂ fun α' β' => le_iInf₂ fun hα hβ => ?_
    obtain ⟨h, hc, h0, hS, rfl⟩ := hα
    obtain ⟨k, kc, k0, kS, rfl⟩ := hβ
    exact iInf₂_le_of_le (fun b => if b then h else k)
      (fun b => by cases b; exacts [⟨kc, k0, kS⟩, ⟨hc, h0, hS⟩]) le_rfl
