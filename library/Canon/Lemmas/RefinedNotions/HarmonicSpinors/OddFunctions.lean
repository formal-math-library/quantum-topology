import Canon.Supergeometry.EuclideanFieldTheory.Bordism.Spinors

/-!
# Odd functions as spinors

An odd function on a family of dimension `0|1` is a spinor: its value in a spin frame is the
coefficient of the odd coordinate in its pullback along the line.

## Main definitions

* `RefinedNotions.HarmonicSpinor.ofFunction`: the spinor of an odd function.
-/

open TopologicalSpace

noncomputable section

universe u

namespace RefinedNotions

open Supermanifold OddFamily SuperCommAlgebra

variable {S T T' : Supermanifold.{u}} {Y : OddFamily S} {U : Opens S.space}

/-- The part of the family over an open set. -/
abbrev partOver (Y : OddFamily S) (U : Opens S.space) : Opens Y.total.space :=
  Opens.comap Y.proj.toContinuousMap U

namespace HarmonicSpinor

theorem top_le_partOver {f : Hom T S} (φ : Isometry f (line T) Y)
    (h : ⊤ ≤ Opens.comap f.toContinuousMap U) :
    ⊤ ≤ Opens.comap φ.map.toContinuousMap (partOver Y U) := fun t _ =>
  (congrArg (fun k : Hom (oddLine T) S => k.toContinuousMap t ∈ U) φ.proj_comp).mpr
    (h (x := t) trivial)

theorem coeff_oddLineMap (r : Hom T' T) (g : OddIsometry (T'.functions ⊤))
    (x : (oddLine T).functions ⊤) (h : ⊤ ≤ Opens.comap (oddLineMap r g).toContinuousMap ⊤) :
    ThetaPair.coeff ((oddLineMap r g).pullTo h x) = g.sign * r.onGlobal (ThetaPair.coeff x) := by
  refine (map_mul (T'.restrict h).toAlgHom _ _).trans (congrArg (· * _) ?_)
  exact (T'.restrict_restrict _ _ _).trans (T'.restrict_refl _ _)

/-- The spinor of an odd function on the family: its value in a spin frame is the coefficient of the
odd coordinate. -/
def ofFunction (a : (Y.total.functions (partOver Y U)).oddPart) : HarmonicSpinor Y U where
  coeff φ h := ⟨ThetaPair.coeff (φ.map.pullTo (top_le_partOver φ h) a.1), by
    have := ((φ.map.pullTo (top_le_partOver φ h)).map_parity a.1).symm.trans
      ((congrArg (φ.map.pullTo (top_le_partOver φ h)) a.2).trans
        (map_neg (φ.map.pullTo (top_le_partOver φ h)).toAlgHom _))
    exact neg_injective (congrArg ThetaPair.coeff this)⟩
  coeff_comp {T T' f r} φ e h := by
    obtain ⟨g, rfl⟩ := exists_eq_lineIsometry e
    rw [sign_lineIsometry]
    refine Eq.trans (congrArg ThetaPair.coeff ?_) (coeff_oddLineMap r g
      (φ.map.pullTo (top_le_partOver φ h) a.1) le_rfl)
    exact congrArg (fun r : SuperCommAlgebra.Hom _ _ => r a.1)
      (φ.map.pullTo_comp_pullTo (oddLineMap r g) (top_le_partOver φ h) le_rfl).symm

end HarmonicSpinor

end RefinedNotions

end
