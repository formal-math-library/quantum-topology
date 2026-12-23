/-
The Euler characteristic of one component of a surface given by flags.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.Complexity
import Canon.Lemmas.Links3.Surface.FlagSurfacePart

/-!
# The Euler characteristic of a component

The bound on the complexity of compressed surfaces uses the Euler characteristic of the component of
a flag, for a surface given by three involutions. It is the official Euler characteristic of the
official surface made of this component.

## Main results

* `Published3.Links.ComponentEuler.component_eq`: the two components of a flag agree.
* `Published3.Links.ComponentEuler.classEuler_eq`: the two Euler characteristics agree.
-/

namespace Published3.Links.ComponentEuler

open _root_.FlagSurface NormalSurfaces.FlagMove NormalSurfaces.Knottedness

variable {Φ : Type*} (S : FlagSurface Φ)

/-- The flags that the three involutions join to a flag form its component. -/
theorem component_eq (x : Φ) :
    Component (S.switch 0) (S.switch 1) (S.switch 2) x = S.component x := by
  refine Set.Subset.antisymm (fun y hy => FlagSurface.mem_component_iff.2 ?_)
    (FlagSurface.component_subset ?_ fun k y hy => ?_)
  · exact flagSetoid_le (r := Relation.EqvGen.setoid fun a b => ∃ j, b = S.switch j a)
      (fun z => .rel _ _ ⟨0, rfl⟩) (fun z => .rel _ _ ⟨1, rfl⟩) (fun z => .rel _ _ ⟨2, rfl⟩) hy
  · exact Setoid.refl' (flagSetoid _ _ _) x
  · refine Setoid.trans' (flagSetoid _ _ _) hy ?_
    fin_cases k
    exacts [flagSetoid_apply₀ _ _ _ y, flagSetoid_apply₁ _ _ _ y, flagSetoid_apply₂ _ _ _ y]

/-- **The Euler characteristic of the component of a flag** is that of the official surface made of
this component. By `FlagSurface.ofBordered` this covers all the triples of involutions. -/
theorem classEuler_eq [Finite Φ] (x : Φ) : classEuler (S.switch 0) (S.switch 1) (S.switch 2) x =
    (S.restrict (S.component x) fun _ _ => FlagSurface.switch_mem_component_iff).eulerChar := by
  let E := Equiv.setCongr (component_eq S x)
  rw [FlagSurface.eulerChar_eq, classEuler, _root_.FlagSurface.eulerChar,
    _root_.FlagSurface.eulerChar]
  congr 1
  · congr 2
    · exact NormalSurfaces.numCircles_congr E (fun _ => rfl) fun _ => rfl
    · exact NormalSurfaces.numCircles_congr E (fun _ => rfl) fun _ => rfl
  · exact congrArg _ (NormalSurfaces.numCircles_congr E (fun _ => rfl) fun _ => rfl)

end Published3.Links.ComponentEuler
