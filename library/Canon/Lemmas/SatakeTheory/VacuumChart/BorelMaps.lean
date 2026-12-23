import Canon.LanglandsStatement.BunUnipotent

/-!
# Maps of bundles that preserve the reductions to `B`

## Main definition

* `LanglandsStatement.BunUnipotentPoint.PreservesBorel`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra

universe u

namespace LanglandsStatement.BunUnipotentPoint

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup X}
  {y y' : BunUnipotentPoint P X F}

/-- A map of the `G`-bundles of two points preserves the reductions to `B`. -/
def PreservesBorel (f : y.groupPoint ⟶ y'.groupPoint) : Prop :=
  ∃ g : y.borel ⟶ y'.borel, g.map = f.map ∧
    g.torsor.hom ≫ y.toGroup = y'.toGroup ≫ f.torsor.hom

/-- Maps of points preserve the reductions. -/
theorem preservesBorel_group (g : y ⟶ y') : PreservesBorel g.group :=
  ⟨g.borel, g.group_map.symm, g.hom_toGroup⟩

end LanglandsStatement.BunUnipotentPoint
