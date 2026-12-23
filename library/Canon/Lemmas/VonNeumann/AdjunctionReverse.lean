import Canon.Lemmas.VonNeumann.AdjunctionTriangle

/-!
# Reversing an adjunction of bimodules

If `Y` is adjoint to `X` then `X` is adjoint to `Y`: the adjoint operator of the counit is a unit
and the adjoint operator of the unit is a counit, on the same two fusions in the opposite order.

## Main results

* `VonNeumannAlgebra.Bimodule.Adjunction.nonempty_symm`: the reversed adjunction.
* `VonNeumannAlgebra.Bimodule.Adjunction.exists_symm`: its fusions, unit and counit.
-/

universe u

open CategoryTheory

noncomputable section

namespace VonNeumannAlgebra.Bimodule.Adjunction

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {S : StandardForm M} {T : StandardForm N}
  {X : Bimodule M N} {Y : Bimodule N M}

/-- The reversed adjunction: the fusions are exchanged, and unit and counit are the adjoint
operators of counit and unit. -/
theorem exists_symm (a : Adjunction S T X Y) :
    ∃ b : Adjunction T S Y X, b.fusion = a.fusion' ∧ b.fusion' = a.fusion ∧
      HEq b.unit (Hom.adjoint a.counit) ∧ HEq b.counit (Hom.adjoint a.unit) :=
  ⟨ofTriangle a.fusion' a.fusion (Hom.adjoint a.counit) (Hom.adjoint a.unit) a.triangle'
    (by simpa [adjoint_adjoint_hom] using a.triangle), rfl, rfl, HEq.rfl, HEq.rfl⟩

/-- An adjoint of `X` has `X` as adjoint. -/
theorem nonempty_symm (a : Adjunction S T X Y) : Nonempty (Adjunction T S Y X) :=
  ⟨a.exists_symm.choose⟩

end VonNeumannAlgebra.Bimodule.Adjunction
