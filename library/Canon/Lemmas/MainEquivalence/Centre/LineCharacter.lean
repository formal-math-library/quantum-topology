import Canon.LanglandsStatement.StackLine.Tensor
import Canon.Lemmas.DerivedGeometry.ClassicalDeRham.CentreAction

/-!
# Scalars on lines

An endomorphism of a point of a prestack over the identity of its algebra acts on a line by a
scalar. The scalars multiply for tensor products. For a group in the centre of the prestack they are
the values of a character, which is constant in families.

## Main results

* `LanglandsStatement.StackLine.Iso.map_eq_smul`, `LanglandsStatement.StackLine.tensor_map_eq_smul`.
* `LanglandsStatement.StackLine.exists_character`: the character of a central group.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry TensorProduct

namespace LanglandsStatement.StackLine

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

section Scalars

variable {L M : StackLine X} {a : X.obj} {φ : a ⟶ a} {c d : X.p.obj a}

/-- Isomorphic lines have the same scalars. -/
theorem Iso.map_eq_smul (e : Iso L M) (h : ∀ y : M.module a, M.map φ y = c • y) (y : L.module a) :
    L.map φ y = c • y :=
  (e.app a).injective ((e.naturality φ y).trans ((h _).trans ((e.app a).map_smul c y).symm))

/-- The scalar on a tensor product is the product of the scalars. -/
theorem tensor_map_eq_smul (h : ∀ y : L.module a, L.map φ y = c • y)
    (h' : ∀ y : M.module a, M.map φ y = d • y) (y : (L.tensor M).module a) :
    (L.tensor M).map φ y = (c * d) • y := by
  let s := DistribSMul.toAddMonoidHom ((L.tensor M).module a) (c * d)
  change (L.tensor M).map φ y = s y
  induction y using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero s).symm
  | tmul x y =>
    exact (congrArg₂ (· ⊗ₜ[X.p.obj a] ·) (h x) (h' y)).trans (TensorProduct.smul_tmul_smul c d x y)
  | add x y hx hy =>
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add s _ _).symm)

end Scalars

variable (N : StackLine X) {Γ : Type*} [Group Γ]

/-- Only one acts as the identity. -/
theorem eq_one_of_smul_eq {a : X.obj} {c : X.p.obj a} (h : ∀ y : N.module a, c • y = y) : c = 1 :=
  (Module.Invertible.toModuleEnd_bijective (X.p.obj a) (N.module a)).1
    (LinearMap.ext fun y => (h y).trans (one_smul _ y).symm)

/-- **A group in the centre of a prestack acts on a line by a character** at the points under a
point over the base ring. -/
theorem exists_character (β : Γ →* X.baseCenter) {a₀ : X.obj}
    (h₀ : Function.Bijective (algebraMap k (X.p.obj a₀))) :
    ∃ r : Γ →* kˣ, ∀ {a : X.obj}, (a₀ ⟶ a) → ∀ (z : Γ) (y : N.module a),
      N.map ((β z).1.app a) y = algebraMap k (X.p.obj a) (r z : k) • y := by
  let E : Γ →* Module.End (X.p.obj a₀) (N.module a₀) :=
    { toFun z :=
        { toFun := N.map ((β z).1.app a₀)
          map_add' := map_add _
          map_smul' c y := by
            rw [N.map_smul, (β z).2 a₀]
            rfl }
      map_one' := LinearMap.ext fun y => by
        rw [map_one]
        exact N.map_id a₀ y
      map_mul' z w := LinearMap.ext fun y => by
        rw [map_mul]
        exact N.map_comp ((β w).1.app a₀) ((β z).1.app a₀) y }
  let e : k ≃+* Module.End (X.p.obj a₀) (N.module a₀) :=
    (RingEquiv.ofBijective _ h₀).trans
      (RingEquiv.ofBijective _ (Module.Invertible.toModuleEnd_bijective _ _))
  let r : Γ →* k := e.symm.toMonoidHom.comp E
  have hr (z : Γ) (y : N.module a₀) :
      N.map ((β z).1.app a₀) y = algebraMap k (X.p.obj a₀) (r z) • y :=
    LinearMap.congr_fun (e.apply_symm_apply (E z)).symm y
  refine ⟨r.toHomUnits, fun {a} m z y => ?_⟩
  have hy : y ∈ Submodule.span (X.p.obj a) (Set.range (N.map m)) :=
    (N.span_range_map m).ge Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    refine (N.map_comp m ((β z).1.app a) x).symm.trans
      ((congrArg (fun φ => N.map φ x) ((β z).1.naturality m)).trans
        ((N.map_comp ((β z).1.app a₀) m x).trans ((congrArg (N.map m) (hr z x)).trans ?_)))
    rw [N.map_smul]
    exact congrArg (· • N.map m x) ((X.p.map m).hom.commutes (r z))
  | zero => rw [map_zero, smul_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul c y _ hy =>
    rw [N.map_smul, hy, (β z).2 a, smul_comm]
    rfl

end LanglandsStatement.StackLine

end
