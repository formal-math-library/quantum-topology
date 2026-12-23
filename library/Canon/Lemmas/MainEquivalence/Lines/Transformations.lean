import Canon.LanglandsStatement.StackLine.Tensor

/-!
# Inverse images of lines along isomorphic morphisms

Inverse images of a line along a composite are taken in two steps, and a transformation between two
morphisms of prestacks identifies the inverse images of a line along them.

## Main definitions

* `LanglandsStatement.StackLine.pullbackIdIso`: the inverse image along the identity.
* `LanglandsStatement.StackLine.pullbackCompIso`: inverse images in two steps.
* `LanglandsStatement.StackLine.pullbackTransform`: inverse images along a transformation.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry

namespace LanglandsStatement

variable {k : Type u} [CommRing k]

/-- A module over an algebra equal to a second and to a third one. -/
def transportTrans {R S T : CommAlgCat.{u} k} (h : R = S) (h' : S = T) (M : ModuleCat.{u} T) :
    transportModule h (transportModule h' M) ≃ₗ[R] transportModule (h.trans h') M where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' r x := by subst h h'; rfl
  left_inv _ := rfl
  right_inv _ := rfl

namespace StackLine

variable {X Y Z : ClassicalPrestack k} (L : StackLine X)

/-- The inverse image along the identity. -/
def pullbackIdIso : Iso (L.pullback (BasedFunctor.id X.toBasedCategory)) L where
  app _ :=
    { toFun := fun x => x
      invFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  naturality _ _ := rfl

/-- **The inverse image along a composite** is taken in two steps. -/
def pullbackCompIso (G : Z.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) :
    Iso ((L.pullback F).pullback G) (L.pullback (G.comp F)) where
  app a := transportTrans _ _ (L.module (F.obj (G.obj a)))
  naturality _ _ := rfl

variable {F F' : Y.toBasedCategory ⥤ᵇ X.toBasedCategory} (α : F ⟶ F')

/-- The map of the values of a line given by a transformation. -/
def transformMap (a : Y.obj) : (L.pullback F).module a →ₗ[Y.p.obj a] (L.pullback F').module a :=
  { transportMap (F.w_obj a).symm (F'.w_obj a).symm (L.map (α.app a)) with
    map_smul' := transportMap_smul (F.w_obj a).symm (F'.w_obj a).symm (L.map (α.app a))
      (g := 𝟙 (Y.p.obj a)) (IsHomLift.fac' X.p (𝟙 (Y.p.obj a)) (α.app a)) (L.map_smul (α.app a)) }

theorem surjective_transformMap (a : Y.obj) : Function.Surjective (L.transformMap α a) := by
  refine LinearMap.range_eq_top.1 (top_unique ?_)
  exact (span_transportModule_eq_top (F'.w_obj a).symm _ (L.span_range_map (α.app a))).ge.trans
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun x => ⟨x, rfl⟩))

/-- **Inverse images along a transformation** of morphisms are isomorphic. -/
def pullbackTransform : Iso (L.pullback F) (L.pullback F') where
  app a := LinearEquiv.ofBijective (L.transformMap α a)
    (Module.Invertible.bijective_of_surjective (L.surjective_transformMap α a))
  naturality {a b} φ x := (L.map_comp (F.map φ) (α.app b) x).symm.trans
    ((congrArg (fun ψ => L.map ψ x) (α.naturality φ)).trans (L.map_comp (α.app a) (F'.map φ) x))

end StackLine

end LanglandsStatement

end
