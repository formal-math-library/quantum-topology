import Canon.Lemmas.MainEquivalence.Covectors.BaseChange

/-!
# The module of covectors at a point

## Main results

* Instances: the covectors at a point are a module over its algebra.
* `DerivedGeometry.ClassicalPrestack.Covector.coordinates_smul`: multiples in coordinates.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack.Covector

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {w x y : X.obj}

variable (x) in
/-- The compatible families of functionals. -/
def families : Submodule (X.p.obj x) (∀ (w : X.obj) (g : w ⟶ x),
    tangentVectors (X.p.map g).hom →ₗ[X.p.obj x] X.p.obj x) where
  carrier := {f | ∀ ⦃w w' : X.obj⦄ (m : w ⟶ w') (g : w' ⟶ x) (D : tangentVectors (X.p.map g).hom),
    f w (m ≫ g) ⟨_, comp_mem_tangentVectors m g D.2⟩ = f w' g D}
  add_mem' hf hf' _ _ m g D := congrArg₂ (· + ·) (hf m g D) (hf' m g D)
  zero_mem' _ _ _ _ _ := rfl
  smul_mem' a _ hf _ _ m g D := congrArg (a * ·) (hf m g D)

/-- Covectors as compatible families of functionals. -/
def equivFamilies : Covector x ≃ families x where
  toFun ξ := ⟨ξ.toFun, ξ.map_comp⟩
  invFun f := ⟨f.1, f.2⟩

instance : AddCommGroup (Covector x) := equivFamilies.addCommGroup

instance : Module (X.p.obj x) (Covector x) := equivFamilies.module _

@[simp]
theorem toFun_smul (a : X.p.obj x) (ξ : Covector x) (g : w ⟶ x) :
    (a • ξ).toFun g = a • ξ.toFun g := rfl

@[simp]
theorem toFun_add (ξ ξ' : Covector x) (g : w ⟶ x) :
    (ξ + ξ').toFun g = ξ.toFun g + ξ'.toFun g := rfl

/-- Multiples in coordinates. -/
theorem coordinates_smul (a : X.p.obj x) (ξ : Covector x) {n : ℕ}
    (c : CoordinateSystem k (X.p.obj w) (Fin n)) (g : w ⟶ x) :
    (a • ξ).coordinates c g = a • ξ.coordinates c g := rfl

end DerivedGeometry.ClassicalPrestack.Covector
