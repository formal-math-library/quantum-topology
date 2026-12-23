/-
Homotopy fibres of composites, in one degree.
-/
import Canon.Lemmas.StableHomotopy.Basic
import Canon.Lemmas.StableHomotopy.FiberLift

/-!
# Homotopy fibres of composites

For maps of spectra `g : X → Y` and `h : Y → Z`: the group `π_p (fiber g)` is trivial exactly when
`π_{p+1} g` is onto and `π_p g` is injective, and when `π_p (fiber h)` is trivial the map
`π_p (fiber g) → π_p (fiber (g ≫ h))` is onto.
-/

open CategoryTheory

universe u

namespace SequentialSpectrum

variable {X Y Z : SequentialSpectrum.{u}} (g : X ⟶ Y) (p : ℤ)

/-- With trivial `π_p` of the fibre, the map is injective in degree `p`. -/
theorem injective_homotopyGroupMap_of_subsingleton_fiber
    (h : Subsingleton ((fiber g).homotopyGroup p)) :
    Function.Injective (g.homotopyGroupMap p) :=
  (injective_iff_map_eq_one _).2 fun x hx => by
    obtain ⟨z, rfl⟩ := exists_homotopyGroupMap_fiberProj_eq g p x hx
    rw [Subsingleton.elim z 1, map_one]

/-- With trivial `π_p` of the fibre, the map is onto in degree `p + 1`. -/
theorem surjective_homotopyGroupMap_of_subsingleton_fiber
    (h : Subsingleton ((fiber g).homotopyGroup p)) :
    Function.Surjective (g.homotopyGroupMap (p + 1)) :=
  fun w => exists_homotopyGroupMap_eq_of_fiberBoundary g p w (Subsingleton.elim _ _)

/-- A map that is injective in degree `p` and onto in degree `p + 1` has trivial `π_p` of the
fibre. -/
theorem subsingleton_homotopyGroup_fiber_of_injective_of_surjective
    (hi : Function.Injective (g.homotopyGroupMap p))
    (hs : Function.Surjective (g.homotopyGroupMap (p + 1))) :
    Subsingleton ((fiber g).homotopyGroup p) := by
  have key : ∀ z : (fiber g).homotopyGroup p, z = 1 := fun z => by
    obtain ⟨w, rfl⟩ := exists_fiberBoundary_eq g p z
      (hi ((homotopyGroupMap_fiberProj_comp g p z).trans (map_one _).symm))
    obtain ⟨v, rfl⟩ := hs w
    exact fiberBoundary_homotopyGroupMap g p v
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-- When `π_p (fiber h)` is trivial, the map of fibres of `g` and of `g ≫ h` is onto in
degree `p`. -/
theorem surjective_homotopyGroupMap_fiberMap_of_subsingleton_fiber (h : Y ⟶ Z) (k : X ⟶ Z)
    (e : g ≫ h = 𝟙 X ≫ k) (hh : Subsingleton ((fiber h).homotopyGroup p)) :
    Function.Surjective ((fiberMap (𝟙 X) h e).homotopyGroupMap p) := by
  intro z
  have e' : k = g ≫ h := by rw [e, Category.id_comp]
  have hx : g.homotopyGroupMap p ((fiberProj k).homotopyGroupMap p z) = 1 := by
    refine injective_homotopyGroupMap_of_subsingleton_fiber h p hh ?_
    rw [← Hom.homotopyGroupMap_comp g h p, ← e', map_one]
    exact homotopyGroupMap_fiberProj_comp k p z
  obtain ⟨w, hw⟩ := exists_homotopyGroupMap_fiberProj_eq g p _ hx
  obtain ⟨y, hy⟩ := exists_fiberBoundary_mul_eq k p
    (x := (fiberMap (𝟙 X) h e).homotopyGroupMap p w) (x' := z) (by
      rw [homotopyGroupMap_fiberProj_fiberMap, Hom.homotopyGroupMap_id, hw])
  obtain ⟨y, rfl⟩ := surjective_homotopyGroupMap_of_subsingleton_fiber h p hh y
  exact ⟨fiberBoundary g p y * w,
    (homotopyGroupMap_fiberMap_fiberBoundary_mul p (𝟙 X) h e y w).trans hy⟩

end SequentialSpectrum
