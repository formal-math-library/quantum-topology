import Canon.Lemmas.StringNet.ExtendedCylinderLoops
import Canon.Lemmas.StringNet.ExtendedCylinderTransport

/-!
# The cylinder operator of an extended surface is a projector

The cylinder operator `A` of an extended surface (`TuraevViro.cylinderOperator`)
satisfies `A ∘ A = A`, for every colouring of the embedded discs by objects of the Drinfeld
centre. For discs coloured by right duals this follows from the string-net side: the map to
the string-net space of the surface without the vertices is injective and carries `A` to the
product of the commuting idempotents `B_p`. An arbitrary colour is isomorphic in the centre to
the right dual of its left dual, and isomorphic colours have conjugate cylinder operators.

## Main statements

* `StringNet.cylinderOperator_comp_self_rightDual`: `A ∘ A = A` for discs coloured by
  right duals.
* `StringNet.cylinderOperator_comp_self`: `A ∘ A = A` for all colours.
* `StringNet.mem_extendedTuraevViroSpace_iff`: the Turaev–Viro space of an extended surface is
  the space of the vectors fixed by the cylinder operator.
* `StringNet.nonempty_linearEquiv_extendedTuraevViroSpace_of_rel`: isomorphic colours of the
  discs give isomorphic Turaev–Viro spaces.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- **The cylinder operator is a projector, for discs coloured by right duals**: the cylinder
operator of an extended surface whose embedded discs are coloured by the right duals of
objects `Y f` of the Drinfeld centre is idempotent. -/
theorem cylinderOperator_comp_self_rightDual (Y : F → Option (DrinfeldCenter C))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    TuraevViro.cylinderOperator k M o base
          (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) r ∘ₗ
        TuraevViro.cylinderOperator k M o base
          (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) r =
      TuraevViro.cylinderOperator k M o base
        (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) r := by
  classical
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype V := Fintype.ofFinite V
  have hr0 : ∀ i : SimpleClass C, r.1 i ≠ 0 := fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2 i)
  have hπ := bijective_extendedWeightedDualGraphMap k M o base Y r.1 hr0
  have hA := extendedWeightedDualGraphMap_comp_cylinderOperator_eq_noncommProd k M o
    base Y r
  have hP := isIdempotentElem_noncommProd (extendedPlaquette k (C := C) M o base.1 Y)
    (isIdempotentElem_extendedPlaquette k M o base.1 Y base.2) Finset.univ
    (fun p _ q _ _ => commute_extendedPlaquette k M o base.1 Y p q)
  refine LinearMap.ext fun x => hπ.1 ?_
  have h1 := fun y => LinearMap.congr_fun hA y
  simp only [LinearMap.comp_apply] at h1 ⊢
  rw [h1, h1, ← Module.End.mul_apply, hP.eq]

omit [Preadditive C] [PivotalCategoryB C] in
/-- The colour of a 2-cell of an extended surface is related to the right dual of its left dual:
an ordinary 2-cell to an ordinary 2-cell, and an object of the Drinfeld centre to an isomorphic
object. -/
theorem rel_map_leftDual_map_rightDual (z : Option (DrinfeldCenter C)) :
    Option.Rel (fun y y' : DrinfeldCenter C => Nonempty (y ≅ y')) z
      ((z.map fun X : DrinfeldCenter C => (ᘁX : DrinfeldCenter C)).map
        fun X : DrinfeldCenter C => (Xᘁ : DrinfeldCenter C)) := by
  cases z with
  | none => exact Option.Rel.none
  | some z =>
    exact Option.Rel.some ⟨rightDualIso (HasLeftDual.exact : ExactPairing (ᘁz : DrinfeldCenter C) z)
      (@HasRightDual.exact _ _ _ (ᘁz : DrinfeldCenter C)
        (RightRigidCategory.rightDual (ᘁz : DrinfeldCenter C)))⟩

/-- **The cylinder operator is a projector**: the cylinder operator of an extended surface is
idempotent, for every colouring of the embedded discs by objects of the Drinfeld centre. Every
colour is isomorphic to the right dual of its left dual, and isomorphic colours have conjugate
cylinder operators. -/
theorem cylinderOperator_comp_self (Z : F → Option (DrinfeldCenter C))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    TuraevViro.cylinderOperator k M o base Z r ∘ₗ TuraevViro.cylinderOperator k M o base Z r =
      TuraevViro.cylinderOperator k M o base Z r := by
  obtain ⟨T, hT⟩ := exists_linearEquiv_comp_cylinderOperator_of_rel k M o base
    (fun f => rel_map_leftDual_map_rightDual (Z f)) r
  have hidem := cylinderOperator_comp_self_rightDual k M o base
    (fun f => (Z f).map fun X : DrinfeldCenter C => (ᘁX : DrinfeldCenter C)) r
  refine LinearMap.ext fun x => T.injective ?_
  have h1 := fun y => LinearMap.congr_fun hT y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 ⊢
  rw [h1, h1]
  exact LinearMap.congr_fun hidem (T x)

/-- **The Turaev–Viro space of an extended surface is the space of the vectors fixed by the
cylinder operator.** -/
theorem mem_extendedTuraevViroSpace_iff (Z : F → Option (DrinfeldCenter C))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (x : extendedStateSpace k C M o base Z) :
    x ∈ extendedTuraevViroSpace k M o base Z r ↔
      TuraevViro.cylinderOperator k M o base Z r x = x := by
  refine ⟨?_, fun h => ⟨x, h⟩⟩
  rintro ⟨y, rfl⟩
  exact LinearMap.congr_fun (cylinderOperator_comp_self k M o base Z r) y

/-- **Isomorphic colours of the discs give isomorphic Turaev–Viro spaces.** Two colourings of
an extended surface that have embedded discs at the same 2-cells, with colours that are
isomorphic in the Drinfeld centre, have linearly equivalent Turaev–Viro spaces. -/
theorem nonempty_linearEquiv_extendedTuraevViroSpace_of_rel {Y Y' : F → Option (Center C)}
    (h : ∀ f, Option.Rel (fun y y' => Nonempty (y ≅ y')) (Y f) (Y' f))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    Nonempty (extendedTuraevViroSpace k M o base Y r ≃ₗ[k]
      extendedTuraevViroSpace k M o base Y' r) := by
  obtain ⟨T, hT⟩ := exists_linearEquiv_comp_cylinderOperator_of_rel k M o base h r
  have hmap : (extendedTuraevViroSpace k M o base Y r).map T.toLinearMap =
      extendedTuraevViroSpace k M o base Y' r := by
    rw [extendedTuraevViroSpace, extendedTuraevViroSpace, ← LinearMap.range_comp, hT,
      LinearMap.range_comp, LinearMap.range_eq_top.2 T.surjective, Submodule.map_top]
  exact ⟨(Submodule.equivMapOfInjective T.toLinearMap T.injective _).trans
    (LinearEquiv.ofEq _ _ hmap)⟩

end StringNet
