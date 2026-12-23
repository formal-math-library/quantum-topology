import Canon.Lemmas.StableMappingClass.GroupCompletion.Proofs.UniqueLifts

/-!
# Precomposition by edges

For a map of bisimplicial sets with unique lifts from the last vertex an edge over any base sends
the part over its targets to the part over its sources, as precomposition does on the elements of
a presheaf.

## Main definitions

* `StableMappingClass.GroupCompletion.precompEdge`: precomposition by a family of edges.

## Main results

* `StableMappingClass.GroupCompletion.precompEdge_app`,
  `StableMappingClass.GroupCompletion.precompEdge_map`.
-/

universe u

open CategoryTheory Simplicial Opposite
open SSet (baseChange.complex baseChange.map)
open CobordismProgram.Descent CobordismProgram.Bisimplicial

noncomputable section

namespace StableMappingClass.GroupCompletion

variable {W W' Z : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {α : W ⟶ Z} {α' : W' ⟶ Z}
  {K K' : SSet.{u}}

/-- The end of the edge is its last vertex. -/
theorem lastVertex_zero_δ :
    lastVertex 0 ≫ SimplexCategory.δ (0 : Fin 2) = lastVertex 1 := by
  ext i
  fin_cases i
  rfl

/-- The lifts of a family of edges over their sources. -/
abbrev atSource (α : W ⟶ Z) (η : K ⟶ Z.obj (op ⦋1⦌)) :
    (baseChange.complex η (α.app (op ⦋1⦌)) : SSet.{u}) ⟶
      baseChange.complex (η ≫ Z.map (SimplexCategory.δ 1).op) (α.app (op ⦋0⦌)) :=
  pairMap (W.map (SimplexCategory.δ 1).op) (Z.map (SimplexCategory.δ 1).op) (α.naturality _) η

/-- The lifts of a family of edges over their targets. -/
abbrev atTarget (α : W ⟶ Z) (η : K ⟶ Z.obj (op ⦋1⦌)) :
    (baseChange.complex η (α.app (op ⦋1⦌)) : SSet.{u}) ⟶
      baseChange.complex (η ≫ Z.map (SimplexCategory.δ 0).op) (α.app (op ⦋0⦌)) :=
  pairMap (W.map (SimplexCategory.δ 0).op) (Z.map (SimplexCategory.δ 0).op) (α.naturality _) η

/-- The lifts of edges are given by their values at the targets. -/
theorem LiftsUniquely.bijective_atTarget (hα : LiftsUniquely α) (η : K ⟶ Z.obj (op ⦋1⦌)) :
    ∀ l, Function.Bijective ((atTarget α η).app l) :=
  bijective_pairMap_act hα _ lastVertex_zero_δ η

/-- The inverse of a map that is bijective in each degree. -/
def inverseMap {X Y : SSet.{u}} (f : X ⟶ Y) (h : ∀ l, Function.Bijective (f.app l)) : Y ⟶ X where
  app l := ↾(Equiv.ofBijective _ (h l)).symm
  naturality l l' g := by
    ext y
    obtain ⟨x, rfl⟩ := (h l).2 y
    change (Equiv.ofBijective _ (h l')).symm (Y.map g (f.app l x)) =
      X.map g ((Equiv.ofBijective _ (h l)).symm (f.app l x))
    rw [← NatTrans.naturality_apply, Equiv.ofBijective_symm_apply_apply,
      Equiv.ofBijective_symm_apply_apply]

/-- The inverse undoes the map. -/
theorem inverseMap_app {X Y : SSet.{u}} (f : X ⟶ Y) (h : ∀ l, Function.Bijective (f.app l))
    {l : SimplexCategoryᵒᵖ} (x : X.obj l) : (inverseMap f h).app l (f.app l x) = x :=
  Equiv.ofBijective_symm_apply_apply _ _ x

/-- Precomposition by a family of edges. -/
def precompEdge (hα : LiftsUniquely α) (η : K ⟶ Z.obj (op ⦋1⦌)) :
    (baseChange.complex (η ≫ Z.map (SimplexCategory.δ 0).op) (α.app (op ⦋0⦌)) : SSet.{u}) ⟶
      baseChange.complex (η ≫ Z.map (SimplexCategory.δ 1).op) (α.app (op ⦋0⦌)) :=
  inverseMap (atTarget α η) (hα.bijective_atTarget η) ≫ atSource α η

/-- Precomposition takes the target of each lift to its source. -/
theorem precompEdge_app (hα : LiftsUniquely α) (η : K ⟶ Z.obj (op ⦋1⦌)) {l : SimplexCategoryᵒᵖ}
    (y : (baseChange.complex η (α.app (op ⦋1⦌)) : SSet.{u}).obj l) :
    (precompEdge hα η).app l ((atTarget α η).app l y) = (atSource α η).app l y :=
  congrArg ((atSource α η).app l) (inverseMap_app _ _ y)

/-- Precomposition is natural in maps over the base. -/
theorem precompEdge_map (hα : LiftsUniquely α) (hα' : LiftsUniquely α') (β : W ⟶ W')
    (h : β ≫ α' = α) (η : K ⟶ Z.obj (op ⦋1⦌)) :
    precompEdge hα η ≫ baseChange.map _ (β.app (op ⦋0⦌)) (NatTrans.congr_app h _) =
      baseChange.map _ (β.app (op ⦋0⦌)) (NatTrans.congr_app h _) ≫ precompEdge hα' η := by
  ext l z
  obtain ⟨y, rfl⟩ := (hα.bijective_atTarget η l).2 z
  let y' := (baseChange.map η (β.app (op ⦋1⦌)) (NatTrans.congr_app h _)).app l y
  have e₀ : (baseChange.map _ (β.app (op ⦋0⦌)) (NatTrans.congr_app h _)).app l
      ((atTarget α η).app l y) = (atTarget α' η).app l y' :=
    Subtype.ext (Prod.ext (app_act β _ y.1.1) rfl)
  refine (((congrArg ((baseChange.map _ (β.app (op ⦋0⦌)) (NatTrans.congr_app h _)).app l)
      (precompEdge_app hα η y)).trans (?_ : _ = (atSource α' η).app l y')).trans
    ((congrArg ((precompEdge hα' η).app l) e₀).trans (precompEdge_app hα' η y')).symm :)
  exact Subtype.ext (Prod.ext (app_act β _ y.1.1) rfl)

end StableMappingClass.GroupCompletion
