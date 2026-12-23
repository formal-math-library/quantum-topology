import Canon.Lemmas.StringNet.ExtendedCrossRelations
import Canon.Lemmas.StringNet.ExtendedCylinderIdempotent

/-!
# The string-net space of an extended surface is its Turaev–Viro space

For a spherical fusion category over an algebraically closed field of characteristic zero, the
string-net space of an extended surface with the boundary values `Y` is linearly equivalent to
the Turaev–Viro space of the surface whose embedded discs are coloured by the right duals of
the `Y f`. This file puts the equivalence together: the map from the state space to the
string-net space of the surface without the vertices is bijective and carries the range of the
cylinder operator to the space of the vectors fixed by every operator `B_p`, and this space
maps bijectively to the string-net space of the extended surface.

## Main statements

* `StringNet.nonempty_extendedClosedSpace_linearEquiv_extendedTuraevViroSpace`: the string-net
  space for the boundary values `Y` and the Turaev–Viro space for their right duals.
* `StringNet.nonempty_extendedTuraevViroSpace_linearEquiv_extendedClosedSpace_leftDual`: the
  Turaev–Viro space for any colours `Z` and the string-net space for their left duals.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- **The string-net space of an extended surface is the Turaev–Viro space for the dual
colours.** The string-net space of the extended surface with the boundary values `Y f` is
linearly equivalent to the range of the cylinder operator of the surface whose embedded discs
are coloured by the right duals of the `Y f`. -/
theorem nonempty_extendedClosedSpace_linearEquiv_extendedTuraevViroSpace
    (Y : F → Option (DrinfeldCenter C))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    Nonempty (extendedClosedSpace k C M o base Y ≃ₗ[k]
      extendedTuraevViroSpace k M o base (fun f => (Y f).map fun X => (Xᘁ : DrinfeldCenter C))
        r) := by
  have hr0 : ∀ i : SimpleClass C, r.1 i ≠ 0 := fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2 i)
  have hπ := bijective_extendedWeightedDualGraphMap k M o base Y r.1 hr0
  have hmap := map_extendedTuraevViroSpace k M o base Y r
  have hq := bijective_mkQ_extendedCrossRelations_comp_subtype k o base.1 Y base.2
  exact ⟨((Submodule.equivMapOfInjective _ hπ.1 _).trans
    ((LinearEquiv.ofEq _ _ hmap).trans (LinearEquiv.ofBijective _ hq))).symm⟩

/-- **The Turaev–Viro space of an extended surface is the string-net space for the left dual
colours.** For every colouring `Z` of the embedded discs by objects of the Drinfeld centre, the
range of the cylinder operator is linearly equivalent to the string-net space of the extended
surface whose boundary values are the left duals of the `Z f`: every colour is isomorphic to
the right dual of its left dual. -/
theorem nonempty_extendedTuraevViroSpace_linearEquiv_extendedClosedSpace_leftDual
    (Z : F → Option (DrinfeldCenter C))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    Nonempty (extendedTuraevViroSpace k M o base Z r ≃ₗ[k]
      extendedClosedSpace k C M o base fun f => (Z f).map fun X => (ᘁX : DrinfeldCenter C)) := by
  obtain ⟨e₁⟩ := nonempty_linearEquiv_extendedTuraevViroSpace_of_rel k M o base
    (fun f => rel_map_leftDual_map_rightDual (Z f)) r
  obtain ⟨e₂⟩ := nonempty_extendedClosedSpace_linearEquiv_extendedTuraevViroSpace k M o base
    (fun f => (Z f).map fun X : DrinfeldCenter C => (ᘁX : DrinfeldCenter C)) r
  exact ⟨e₁.trans e₂.symm⟩

end StringNet
