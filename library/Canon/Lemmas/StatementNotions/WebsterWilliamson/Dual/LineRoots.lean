import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.LineUnits

/-!
# Systems of roots of the units on algebras with a line bundle

The homogeneous units with a system of successive roots in a resolution are an extension of the
integers by such units of the algebra. The units that a power of `ℓ` kills come from the field;
together with their systems of roots in the field they are an extension by the Tate twist.

## Main definitions

All names are in `WebsterWilliamson.LineChart`.

* `unitRoots`, `lineRoots`: the units, and the homogeneous units, with a system of roots.
* `torsionRoots`, `constantRoots`: the units killed by a power of `ℓ`, with a system of roots, and
  with another one in the field.
-/

open CategoryTheory StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.LineChart

variable {k : Type} (F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (ℓ : ℕ) (J : UnitsResolution.{0, 0} k)

/-- The homogeneous units with a system of roots. -/
abbrev lineRoots : (LineChart k F)ᵒᵖ ⥤ ModuleCat.{0} ℤ := rootPresheaf ℓ (augmentation J)

/-- The units with a system of roots. -/
abbrev unitRoots : (LineChart k F)ᵒᵖ ⥤ ModuleCat.{0} ℤ :=
  rootPresheaf ℓ (unitsι ≫ augmentation J)

/-- The units whose order is a power of `ℓ`, with a system of roots. -/
abbrev torsionRoots : (LineChart k F)ᵒᵖ ⥤ ModuleCat.{0} ℤ :=
  rootPresheaf ℓ (torsionPresheafι ℓ (units k F) ≫ unitsι ≫ augmentation J)

/-- The units whose order is a power of `ℓ`, with a system of roots and one in the field. -/
abbrev constantRoots : (LineChart k F)ᵒᵖ ⥤ ModuleCat.{0} ℤ :=
  rootPresheaf ℓ (fieldRootsπ ℓ ≫ torsionPresheafι ℓ (units k F) ≫ unitsι ≫ augmentation J)

/-- The units among the homogeneous units. -/
abbrev unitRootsι : unitRoots F ℓ J ⟶ lineRoots F ℓ J := rootPresheafMap ℓ unitsι rfl

/-- The power of the coordinate. -/
abbrev rootDegree : lineRoots F ℓ J ⟶ (Functor.const _).obj (.of ℤ ℤ) := rootPresheafπ ℓ _ ≫ degree

/-- The torsion among the units. -/
abbrev torsionRootsι : torsionRoots F ℓ J ⟶ unitRoots F ℓ J :=
  rootPresheafMap ℓ (torsionPresheafι ℓ (units k F)) rfl

/-- Forget the system of roots in the field. -/
abbrev constantRootsπ : constantRoots F ℓ J ⟶ torsionRoots F ℓ J :=
  rootPresheafMap ℓ (fieldRootsπ ℓ) rfl

variable [Fact ℓ.Prime] [NeZero (ℓ : k)] [IsAlgClosed F]

theorem tateTwistι_comp : tateTwistι (k := k) (F := F) ℓ ≫ fieldRootsπ ℓ = 0 :=
  NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
    Subtype.ext (map_zero (fieldUnitsι.app _).hom)

/-- The systems of roots of one in the field. -/
abbrev constantRootsι : tateTwist k F ℓ ⟶ constantRoots F ℓ J :=
  rootPresheafι ℓ (tateTwistι ℓ) (by rw [← Category.assoc, tateTwistι_comp, Limits.zero_comp])

end WebsterWilliamson.LineChart
