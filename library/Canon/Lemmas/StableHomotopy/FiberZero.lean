import Canon.Lemmas.StableHomotopy.FiberLift
import Canon.AlgebraicTopology.StableHomotopy.ZeroMorphisms

/-!
# The homotopy fibre of the zero map

The homotopy fibre of the zero map `X → Y` of spectra contains `X`, as the points with the
constant path. This section of the projection is natural in `X` and in `Y`, so every class `s` of
`π_n X` has a distinguished lift to the homotopy fibre; the lifts of `s` are the classes
`∂w * σ(s)` for `w` in `π_{n+1} Y`, each for exactly one `w`.
-/

universe u

open CategoryTheory
open scoped unitInterval

namespace SequentialSpectrum

variable (X Y : SequentialSpectrum.{u})

/-- The section of the homotopy fibre of the zero map `X → Y`: a point of `X` with the constant
path at the base point of `Y`. -/
def fiberZeroSection : X ⟶ fiber (0 : X ⟶ Y) where
  app n := ⟨fun x => ⟨(x, ContinuousMap.const I (Y.base n)), rfl, rfl⟩,
    Continuous.subtype_mk (continuous_id.prodMk continuous_const) _⟩
  app_base _ := rfl
  app_structMap n t _ := ContinuousMap.MappingFiber.ext rfl fun _ => (Y.structMap_base n t).symm

/-- The section of the homotopy fibre of the zero map is a section of the projection. -/
theorem fiberZeroSection_fiberProj : fiberZeroSection X Y ≫ fiberProj (0 : X ⟶ Y) = 𝟙 X := rfl

variable {X Y}

/-- The section of the homotopy fibre of the zero map is natural in both spectra. -/
theorem fiberZeroSection_fiberMap {X' Y' : SequentialSpectrum.{u}} (a : X ⟶ X') (b : Y ⟶ Y')
    (h : (0 : X ⟶ Y) ≫ b = a ≫ (0 : X' ⟶ Y')) :
    fiberZeroSection X Y ≫ fiberMap a b h = a ≫ fiberZeroSection X' Y' :=
  hom_ext fun n _ => ContinuousMap.MappingFiber.ext rfl fun _ => b.app_base n

variable (Y) in
/-- The distinguished lift of a class of `π_n X` to the homotopy fibre of the zero map projects
to the class. -/
theorem homotopyGroupMap_fiberProj_fiberZeroSection (n : ℤ) (s : X.homotopyGroup n) :
    (fiberProj (0 : X ⟶ Y)).homotopyGroupMap n ((fiberZeroSection X Y).homotopyGroupMap n s) =
      s := by
  rw [← Hom.homotopyGroupMap_comp, fiberZeroSection_fiberProj, Hom.homotopyGroupMap_id]

/-- The map of homotopy fibres of zero maps induced by a pair of maps of spectra sends the
distinguished lift of a class to the distinguished lift of its image. -/
theorem homotopyGroupMap_fiberMap_fiberZeroSection {X' Y' : SequentialSpectrum.{u}} (a : X ⟶ X')
    (b : Y ⟶ Y') (h : (0 : X ⟶ Y) ≫ b = a ≫ (0 : X' ⟶ Y')) (n : ℤ) (s : X.homotopyGroup n) :
    (fiberMap a b h).homotopyGroupMap n ((fiberZeroSection X Y).homotopyGroupMap n s) =
      (fiberZeroSection X' Y').homotopyGroupMap n (a.homotopyGroupMap n s) := by
  rw [← Hom.homotopyGroupMap_comp, ← Hom.homotopyGroupMap_comp, fiberZeroSection_fiberMap]

variable (X Y) in
/-- The connecting homomorphism of the homotopy fibre of the zero map is injective. -/
theorem fiberBoundary_zero_injective (n : ℤ) :
    Function.Injective (fiberBoundary (0 : X ⟶ Y) n) :=
  fiberBoundary_injective_of_forall_eq_one _ n fun v => by
    obtain ⟨j, x, rfl⟩ := exists_homotopyGroupOf (n + 1) v
    have hx : Hom.mapHomotopyGroup (0 : X ⟶ Y) ((-(n + 1)).toNat + 2 + j)
        ((n + 1).toNat + 2 + j) x = 1 := by
      induction x using Quotient.inductionOn with
      | _ γ => exact congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)
    rw [Hom.homotopyGroupMap_of, hx, map_one]

/-- The lifts of a class `s` of `π_n X` to the homotopy fibre of the zero map `X → Y` are the
classes `∂w * σ(s)`, for a unique class `w` of `π_{n+1} Y`: they form a torsor under
`π_{n+1} Y`, with the distinguished lift as a point. -/
theorem existsUnique_fiberBoundary_mul_fiberZeroSection (n : ℤ) (s : X.homotopyGroup n)
    (x : (fiber (0 : X ⟶ Y)).homotopyGroup n)
    (hx : (fiberProj (0 : X ⟶ Y)).homotopyGroupMap n x = s) :
    ∃! w : Y.homotopyGroup (n + 1),
      fiberBoundary (0 : X ⟶ Y) n w * (fiberZeroSection X Y).homotopyGroupMap n s = x := by
  obtain ⟨w, hw⟩ := exists_fiberBoundary_mul_eq (0 : X ⟶ Y) n
    (x := (fiberZeroSection X Y).homotopyGroupMap n s) (x' := x)
    ((homotopyGroupMap_fiberProj_fiberZeroSection Y n s).trans hx.symm)
  exact ⟨w, hw, fun w' hw' => fiberBoundary_zero_injective X Y n
    (mul_right_cancel (hw'.trans hw.symm))⟩

end SequentialSpectrum
