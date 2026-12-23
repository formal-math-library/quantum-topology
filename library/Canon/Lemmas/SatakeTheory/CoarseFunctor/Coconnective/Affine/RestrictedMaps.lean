import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.AffineTransport

/-!
# Isomorphisms of restrictions of torsors as maps

An isomorphism of the restrictions of two torsors to `V ⟶ Y` is a map from the restriction of the
first to a scheme isomorphic to `V` to the second torsor.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.MapOver.ofRestriction`: the map of an isomorphism.

## Main results

* `AlgebraicGeometry.SchemeTorsor.MapOver.ofRestriction_comm_iff`: squares of isomorphisms are
  squares of maps.
* `AlgebraicGeometry.SchemeTorsor.MapOver.exists_ofRestriction_eq`: every map occurs.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits

namespace AlgebraicGeometry.SchemeTorsor.MapOver

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' U U' V V' : Over B}
  {P Q : SchemeTorsor G Y} {P' Q' : SchemeTorsor G Y'} {j : V ⟶ Y} {j' : V' ⟶ Y'}

variable (P) in
/-- The map of restrictions to a scheme over another one. -/
def pullbackMap {l : U ⟶ Y} (i : U ⟶ V) (w : i ≫ j = l) : MapOver i (P.pullback l) (P.pullback j) :=
  (ofPullback P j).lift (ofPullback P l) i w

/-- It lies over the torsor. -/
@[reassoc]
theorem pullbackMap_hom_fst {l : U ⟶ Y} (i : U ⟶ V) (w : i ≫ j = l) :
    (pullbackMap P i w).hom ≫ P.pullbackFst j = P.pullbackFst l :=
  lift_hom_fst (ofPullback P j) (ofPullback P l) i w

/-- **The map of an isomorphism of restrictions**, on a scheme over the one where they live. -/
def ofRestriction (β : P.pullback j ≅ Q.pullback j) {l : U ⟶ Y} (i : U ⟶ V) (w : i ≫ j = l) :
    MapOver l (P.pullback l) Q :=
  (pullbackMap P i w).compOver ((ofIso β).compOver (ofPullback Q j) (Category.id_comp j)) w

/-- The map of an isomorphism on total spaces. -/
theorem ofRestriction_hom (β : P.pullback j ≅ Q.pullback j) {l : U ⟶ Y} (i : U ⟶ V)
    (w : i ≫ j = l) :
    (ofRestriction β i w).hom = (pullbackMap P i w).hom ≫ β.hom.hom ≫ Q.pullbackFst j :=
  rfl

/-- **Squares of isomorphisms of restrictions are squares of maps.** -/
theorem ofRestriction_comm_iff {f : Y' ⟶ Y} (s : MapOver f P' P) (t : MapOver f Q' Q)
    {β : P.pullback j ≅ Q.pullback j} {β' : P'.pullback j' ≅ Q'.pullback j'} {l : U ⟶ Y}
    {l' : U' ⟶ Y'} {i : U ⟶ V} {i' : U' ⟶ V'} [IsIso i'] (w : i ≫ j = l) (w' : i' ≫ j' = l')
    {fV : V' ⟶ V} {fU : U' ⟶ U} (wV : fV ≫ j = j' ≫ f) (wU : fU ≫ l = l' ≫ f)
    (h : fU ≫ i = i' ≫ fV) :
    β'.hom.hom ≫ Q'.pullbackFst j' ≫ t.hom =
        (s.restrict fV wV).hom ≫ β.hom.hom ≫ Q.pullbackFst j ↔
      (ofRestriction β' i' w').hom ≫ t.hom =
        (s.restrict fU wU).hom ≫ (ofRestriction β i w).hom := by
  have key : (s.restrict fU wU).hom ≫ (pullbackMap P i w).hom =
      (pullbackMap P' i' w').hom ≫ (s.restrict fV wV).hom := by
    apply (P.isPullback_pullbackFst j).hom_ext
    · rw [Category.assoc, Category.assoc, pullbackMap_hom_fst, restrict_hom_fst, restrict_hom_fst,
        pullbackMap_hom_fst_assoc]
    · rw [Category.assoc, Category.assoc, (pullbackMap P i w).isPullback.w, restrict_hom_proj,
        restrict_hom_proj_assoc, (pullbackMap P' i' w').isPullback.w_assoc, h]
  have := (pullbackMap P' i' w').isIso_hom
  rw [ofRestriction_hom, ofRestriction_hom, reassoc_of% key, Category.assoc, Category.assoc,
    cancel_epi]

/-- **Every map from a restriction is that of an isomorphism**, on an isomorphic scheme. -/
theorem exists_ofRestriction_eq {l : U ⟶ Y} (i : U ⟶ V) [IsIso i] (w : i ≫ j = l)
    (m : MapOver l (P.pullback l) Q) :
    ∃ β : P.pullback j ≅ Q.pullback j, ofRestriction β i w = m := by
  let e := (pullbackMap P i w).inverse.compOver m (by rw [← w, IsIso.inv_hom_id_assoc])
  refine ⟨((ofPullback Q j).lift e (𝟙 V) (Category.id_comp j)).toIso rfl, MapOver.ext ?_⟩
  rw [ofRestriction_hom, toIso_hom_hom]
  refine (congrArg (_ ≫ ·) (lift_hom_fst (ofPullback Q j) e (𝟙 V) (Category.id_comp j))).trans ?_
  have := (pullbackMap P i w).isIso_hom
  have h : (pullbackMap P i w).hom ≫ (pullbackMap P i w).inverse.hom = 𝟙 _ := by
    rw [← cancel_mono (pullbackMap P i w).hom, Category.assoc, inverse_hom_comp, Category.comp_id,
      Category.id_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m.hom) h).trans (Category.id_comp _))

end AlgebraicGeometry.SchemeTorsor.MapOver
