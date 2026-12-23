import Canon.Lemmas.Links3.Seifert.RegularPoints
import Canon.Lemmas.NormalSurfaces.SeifertBase.Charts

/-!
# The base of a Seifert fibration

The proofs on normal surfaces in Seifert fibred spaces use their own versions of the projection of a
fibred solid torus onto its disc of fibres, of the exceptional points of the base and of the
interior of the base. They are the official ones.

## Main results

* `toDisc_eq_orbitMap`: the projection of a fibred solid torus.
* `exceptional_eq_exceptionalPoints`: the exceptional points.
* `baseInterior_eq`: the interior of the base.
-/

open Manifold3

namespace Published3.Links.SeifertBase

/-- **The disc of fibres.**  The projections of the fibred solid torus of type `(p, q)` are equal.
-/
theorem toDisc_eq_orbitMap (p : ℤ) (q : ℕ) :
    NormalSurfaces.SeifertBase.toDisc p q = Seifert.orbitMap p q :=
  rfl

variable {M : Type*} [TopologicalSpace M] (S : SeifertFibration M)

/-- **The exceptional points** of the base: a fibre is exceptional if and only if the projection has
no local trivialisation there. -/
theorem exceptional_eq_exceptionalPoints :
    NormalSurfaces.SeifertBase.exceptional S = Seifert.exceptionalPoints S := by
  ext b
  exact ⟨fun h hb => (Seifert.exists_trivialization hb).elim h,
    fun h e he => h (Seifert.mem_regularPoints_of_trivialization e he)⟩

/-- **The interior of the base**: the fibres without boundary points. -/
theorem baseInterior_eq :
    NormalSurfaces.SeifertBase.baseInterior S = Seifert.baseInterior S :=
  rfl

end Published3.Links.SeifertBase
