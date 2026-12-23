import Canon.Lemmas.StableHomotopy.FiberSequence

/-!
# Vanishing and injectivity in the long exact sequence of a homotopy fibre

Three consequences of the long exact sequence of homotopy groups of the homotopy fibre of a map
of spectra `f : X → Y`: the group `π_n (fiber f)` is trivial when `π_n X` and `π_{n+1} Y` are, or
when `π_n X` is trivial and `π_{n+1} f` is onto; and the projection of the fibre is injective on
`π_n` when `π_{n+1} Y` is trivial.
-/

universe u

namespace SequentialSpectrum

variable {X Y : SequentialSpectrum.{u}} (f : X ⟶ Y)

/-- The projection `π_n (fiber f) → π_n X` is injective when `π_{n+1} Y` is trivial. -/
theorem injective_homotopyGroupMap_fiberProj (n : ℤ)
    (hY : Subsingleton (Y.homotopyGroup (n + 1))) :
    Function.Injective ((fiberProj f).homotopyGroupMap n) := by
  refine (injective_iff_map_eq_one _).2 fun z hz => ?_
  obtain ⟨w, rfl⟩ := exists_fiberBoundary_eq f n z hz
  rw [Subsingleton.elim w 1, map_one]

/-- The group `π_n (fiber f)` is trivial when `π_n X` is trivial and `π_{n+1} f` is onto. -/
theorem subsingleton_homotopyGroup_fiber_of_surjective (n : ℤ)
    (hX : Subsingleton (X.homotopyGroup n))
    (hf : Function.Surjective (f.homotopyGroupMap (n + 1))) :
    Subsingleton ((fiber f).homotopyGroup n) := by
  have key : ∀ z : (fiber f).homotopyGroup n, z = 1 := by
    intro z
    obtain ⟨w, rfl⟩ := exists_fiberBoundary_eq f n z (Subsingleton.elim _ _)
    obtain ⟨v, rfl⟩ := hf w
    exact fiberBoundary_homotopyGroupMap f n v
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- The group `π_n (fiber f)` is trivial when `π_n X` and `π_{n+1} Y` are trivial. -/
theorem subsingleton_homotopyGroup_fiber (n : ℤ) (hX : Subsingleton (X.homotopyGroup n))
    (hY : Subsingleton (Y.homotopyGroup (n + 1))) : Subsingleton ((fiber f).homotopyGroup n) :=
  subsingleton_homotopyGroup_fiber_of_surjective f n hX fun _ => ⟨1, Subsingleton.elim _ _⟩

end SequentialSpectrum
