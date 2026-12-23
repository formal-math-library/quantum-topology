import Canon.Lemmas.MainEquivalence.Covectors.BaseChange
import Canon.Lemmas.MainEquivalence.Covectors.SplitThickenings

/-!
# Images of covectors under isomorphisms

## Main results

* `DerivedGeometry.ClassicalPrestack.Covector.isMap_id`: the identity.
* `DerivedGeometry.ClassicalPrestack.Covector.exists_isMap_of_isIso`: isomorphisms of points.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {w x y : X.obj}

theorem tangentPush_add (u : x ⟶ y) {g : w ⟶ x} {g' : w ⟶ y} (h : g ≫ u = g')
    (D D' : tangentVectors (X.p.map g).hom) :
    tangentPush u h (D + D') = tangentPush u h D + tangentPush u h D' :=
  Subtype.ext (LinearMap.ext fun a => map_add (X.p.map u).hom (D.1 a) (D'.1 a))

theorem tangentPush_smul (u : x ⟶ y) {g : w ⟶ x} {g' : w ⟶ y} (h : g ≫ u = g') (b : X.p.obj x)
    (D : tangentVectors (X.p.map g).hom) :
    tangentPush u h (b • D) = (X.p.map u).hom b • tangentPush u h D :=
  Subtype.ext (LinearMap.ext fun a => map_mul (X.p.map u).hom b (D.1 a))

theorem map_map_inv (u : x ⟶ y) [IsIso u] (b : X.p.obj y) :
    (X.p.map u).hom ((X.p.map (inv u)).hom b) = b := by
  have h : X.p.map (inv u) ≫ X.p.map u = 𝟙 _ := by
    rw [← X.p.map_comp, IsIso.inv_hom_id, X.p.map_id]
  exact congrArg (fun f => f.hom b) h

/-- A map of points over an isomorphism of algebras is an isomorphism. -/
theorem isIso_of_isIso_map (u : x ⟶ y) [IsIso (X.p.map u)] : IsIso u :=
  have := X.isStronglyCocartesian u
  Functor.IsStronglyCocartesian.isIso_of_base_isIso X.p (X.p.map u) u

namespace Covector

/-- Every covector is its own image under the identity. -/
theorem isMap_id (ξ : Covector x) : ξ.IsMap (𝟙 x) ξ := fun w g D => by
  have h (b : X.p.obj x) : (X.p.map (𝟙 x)).hom b = b := by simp
  rw [h]
  refine ξ.toFun_eq (m := 𝟙 w) (by rw [Category.id_comp, Category.comp_id]) fun a => ?_
  rw [tangentPush_apply, h]
  simp

/-- The image of a covector under an isomorphism, at a point that maps to it. -/
def isoForm (ξ : Covector x) (u : x ⟶ y) [IsIso u] (g : w ⟶ y) :
    tangentVectors (X.p.map g).hom →ₗ[X.p.obj y] X.p.obj y where
  toFun D := (X.p.map u).hom (ξ.toFun (g ≫ inv u) (tangentPush (inv u) rfl D))
  map_add' D D' := by rw [tangentPush_add, map_add, map_add]
  map_smul' b D := by
    rw [tangentPush_smul, map_smul, smul_eq_mul, map_mul, map_map_inv]
    rfl

/-- **Covectors have images under isomorphisms.** -/
theorem exists_isMap_of_isIso (ξ : Covector x) (u : x ⟶ y) [IsIso u] :
    ∃ ξ' : Covector y, ξ.IsMap u ξ' := by
  refine ⟨⟨fun w g => ξ.isoForm u g, fun w w' m g D => ?_⟩, fun w g D => ?_⟩
  · exact congrArg (X.p.map u).hom (ξ.toFun_eq (m := m) (Category.assoc _ _ _).symm fun a => rfl)
  · refine congrArg (X.p.map u).hom (ξ.toFun_eq (m := 𝟙 w) (by simp) fun a => ?_)
    have h := map_map_inv (inv u) ((D : X.p.obj w →ₗ[k] X.p.obj x) a)
    rw [IsIso.inv_inv] at h
    refine h.trans ?_
    rw [X.p.map_id]
    rfl

/-- The image under the inverse. -/
theorem IsMap.inv {ξ : Covector x} {ξ' : Covector y} {u : x ⟶ y} [IsIso u] (h : ξ.IsMap u ξ') :
    ξ'.IsMap (CategoryTheory.inv u) ξ := fun w g D => by
  let D' := tangentPush (CategoryTheory.inv u) rfl D
  have h₁ : (X.p.map u).hom (ξ.toFun (g ≫ CategoryTheory.inv u) D') = ξ'.toFun g D := by
    rw [← h (g ≫ CategoryTheory.inv u)]
    refine ξ'.toFun_eq (m := 𝟙 w) (by simp) fun a => ?_
    rw [X.p.map_id]
    exact map_map_inv u _
  have h₂ := map_map_inv (CategoryTheory.inv u) (ξ.toFun (g ≫ CategoryTheory.inv u) D')
  rw [IsIso.inv_inv, h₁] at h₂
  exact h₂.symm

end Covector

end DerivedGeometry.ClassicalPrestack

end
