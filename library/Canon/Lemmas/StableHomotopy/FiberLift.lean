import Canon.Lemmas.StableHomotopy.FiberSequence

/-!
# Lifts of a homotopy class to the homotopy fibre

For a map of spectra `f : X → Y` and a class `s` of `π_n X`, the classes of `π_n (fiber f)` that
project to `s` are the lifts of `s` to the homotopy fibre. The group `π_{n+1} Y` acts on
`π_n (fiber f)` through the connecting homomorphism, by `w • x = ∂w * x`; this action preserves
the set of lifts of `s`, it is transitive on it, and the stabiliser of every lift is the image
of `π_{n+1} X`. So the lifts of `s`, if there are any, form a torsor under the cokernel of
`π_{n+1} X → π_{n+1} Y`. A commutative square of maps of spectra induces a map of homotopy fibres
that is compatible with the projections and with the connecting homomorphisms.
-/

universe u

open CategoryTheory

namespace SequentialSpectrum

variable {X Y : SequentialSpectrum.{u}} (f : X ⟶ Y) (n : ℤ)

/-- The action of `π_{n+1} Y` on `π_n (fiber f)` through the connecting homomorphism does not
change the projection to `π_n X`. -/
theorem homotopyGroupMap_fiberProj_fiberBoundary_mul (w : Y.homotopyGroup (n + 1))
    (x : (fiber f).homotopyGroup n) :
    (fiberProj f).homotopyGroupMap n (fiberBoundary f n w * x) =
      (fiberProj f).homotopyGroupMap n x := by
  rw [map_mul, homotopyGroupMap_fiberProj_fiberBoundary, one_mul]

/-- Two classes of the homotopy fibre with the same projection differ by the action of a class
of `π_{n+1} Y`: the action on the lifts of a class is transitive. -/
theorem exists_fiberBoundary_mul_eq {x x' : (fiber f).homotopyGroup n}
    (h : (fiberProj f).homotopyGroupMap n x = (fiberProj f).homotopyGroupMap n x') :
    ∃ w : Y.homotopyGroup (n + 1), fiberBoundary f n w * x = x' := by
  obtain ⟨w, hw⟩ := exists_fiberBoundary_eq f n (x' * x⁻¹)
    (by rw [map_mul, map_inv, h, mul_inv_cancel])
  exact ⟨w, by rw [hw, inv_mul_cancel_right]⟩

/-- A class of `π_{n+1} Y` fixes a class of the homotopy fibre if and only if it comes from
`π_{n+1} X`: the stabiliser of a lift is the image of `π_{n+1} X`. -/
theorem fiberBoundary_mul_eq_self_iff (w : Y.homotopyGroup (n + 1))
    (x : (fiber f).homotopyGroup n) :
    fiberBoundary f n w * x = x ↔ ∃ v, f.homotopyGroupMap (n + 1) v = w := by
  rw [mul_eq_right]
  exact ⟨exists_homotopyGroupMap_eq_of_fiberBoundary f n w,
    fun ⟨v, hv⟩ => hv ▸ fiberBoundary_homotopyGroupMap f n v⟩

/-- If `π_{n+1} X → π_{n+1} Y` is trivial, the action of `π_{n+1} Y` on the classes of the
homotopy fibre is free. -/
theorem fiberBoundary_injective_of_forall_eq_one
    (h : ∀ v, f.homotopyGroupMap (n + 1) v = 1) : Function.Injective (fiberBoundary f n) := by
  refine (injective_iff_map_eq_one _).2 fun w hw => ?_
  obtain ⟨v, rfl⟩ := exists_homotopyGroupMap_eq_of_fiberBoundary f n w hw
  exact h v

section Naturality

variable {f} {X' Y' : SequentialSpectrum.{u}} {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
  (h : f ≫ b = a ≫ f')

/-- The map of homotopy fibres induced by a commutative square commutes with the projections,
on homotopy groups. -/
theorem homotopyGroupMap_fiberProj_fiberMap (z : (fiber f).homotopyGroup n) :
    (fiberProj f').homotopyGroupMap n ((fiberMap a b h).homotopyGroupMap n z) =
      a.homotopyGroupMap n ((fiberProj f).homotopyGroupMap n z) := by
  rw [← Hom.homotopyGroupMap_comp, ← Hom.homotopyGroupMap_comp, fiberMap_fiberProj]

/-- The connecting homomorphism of the homotopy fibre is natural in commutative squares. -/
theorem homotopyGroupMap_fiberMap_fiberBoundary (w : Y.homotopyGroup (n + 1)) :
    (fiberMap a b h).homotopyGroupMap n (fiberBoundary f n w) =
      fiberBoundary f' n (b.homotopyGroupMap (n + 1) w) := by
  obtain ⟨v, rfl⟩ := (Y.loopHomotopyGroupEquiv n).surjective w
  have h1 : fiberBoundary f n (Y.loopHomotopyGroupEquiv n v) =
      (fiberIncl f).homotopyGroupMap n v :=
    congrArg ((fiberIncl f).homotopyGroupMap n) ((Y.loopHomotopyGroupEquiv n).symm_apply_apply v)
  have h2 : fiberBoundary f' n (b.homotopyGroupMap (n + 1) (Y.loopHomotopyGroupEquiv n v)) =
      (fiberIncl f').homotopyGroupMap n ((loopMap b).homotopyGroupMap n v) := by
    rw [← loopHomotopyGroupEquiv_homotopyGroupMap]
    exact congrArg ((fiberIncl f').homotopyGroupMap n)
      ((Y'.loopHomotopyGroupEquiv n).symm_apply_apply _)
  rw [h1, h2, ← Hom.homotopyGroupMap_comp, ← Hom.homotopyGroupMap_comp, fiberIncl_fiberMap]

/-- The map of homotopy fibres induced by a commutative square is equivariant for the actions
through the connecting homomorphisms, along `π_{n+1} Y → π_{n+1} Y'`. -/
theorem homotopyGroupMap_fiberMap_fiberBoundary_mul (w : Y.homotopyGroup (n + 1))
    (x : (fiber f).homotopyGroup n) :
    (fiberMap a b h).homotopyGroupMap n (fiberBoundary f n w * x) =
      fiberBoundary f' n (b.homotopyGroupMap (n + 1) w) *
        (fiberMap a b h).homotopyGroupMap n x := by
  rw [map_mul, homotopyGroupMap_fiberMap_fiberBoundary]

end Naturality

end SequentialSpectrum
