/-
Morphism spaces of the quotient of the tilting modules of quantum `sl₂` by the negligible
morphisms: finiteness, the endomorphisms of the unit and of the fundamental object, the skein
relation.
-/
import Canon.Lemmas.QuantumSl2.TiltingFunctor
import Canon.Lemmas.QuantumSl2.TiltingFundamental
import Canon.Lemmas.QuantumSl2.TiltingNotFull

/-!
# Morphism spaces of the quotient of the tilting modules

For every `s`, in the quotient `QuantumSl2.VerlindeCat s` of the tilting modules of quantum
`sl₂` by the negligible morphisms:

* the morphism spaces are finite-dimensional (`QuantumSl2.VerlindeCat.finite_hom`);
* the endomorphisms of the unit object and of the fundamental object are scalars
  (`QuantumSl2.VerlindeCat.end_tensorUnit`, `QuantumSl2.VerlindeCat.end_fundamental`);
* the braiding `c` of the fundamental object with itself satisfies the skein relation
  `s c - s⁻¹ c⁻¹ = (q - q⁻¹) id`, `q = s ^ 2`
  (`QuantumSl2.VerlindeCat.braiding_fundamental_skein`);
* the `n`-th tensor power of the fundamental object is the class of the `n`-th tensor power of
  the fundamental tilting module, on which the divided power `E^(n)` does not vanish
  (`QuantumSl2.VerlindeCat.divE_tensorPow_fundamental_ne_zero`).

On the tilting modules themselves, the entries of the braiding of the fundamental module with
itself (`QuantumSl2.TiltingCat.braiding_fundamental_apply`).
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory WeightModuleB

universe u

variable {k : Type u} [Field k]

namespace TiltingCat

/-- The entries of the braiding of the fundamental tilting module `V` with itself, in the basis
`vᵢ ⊗ vⱼ`: it multiplies `v₀ ⊗ v₀` and `v₁ ⊗ v₁` by `s`, sends `v₀ ⊗ v₁` to `s⁻¹ v₁ ⊗ v₀`, and
sends `v₁ ⊗ v₀` to `s⁻¹ v₀ ⊗ v₁ + s⁻¹ (q - q⁻¹) v₁ ⊗ v₀`, where `q = s ^ 2`. -/
theorem braiding_fundamental_apply (s : kˣ) (i j a b : Fin 2) :
    (β_ (fundamental (s ^ 2)) (fundamental (s ^ 2))).hom.hom.1.1 (i, j) (a, b) =
      if i = b ∧ j = a then (if i = j then (s : k) else (s : k)⁻¹)
      else if i = 1 ∧ j = 0 ∧ a = 1 ∧ b = 0 then (s : k)⁻¹ * ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹)
      else 0 := by
  refine (braidingMatrix_stdModule_apply s i j a b).trans ?_
  simp [lam]

/-- The weight module with divided powers that underlies the `n`-th tensor power of the
fundamental tilting module is the `n`-th tensor power of the fundamental module with its divided
powers. -/
theorem obj_tensorPow_fundamental (q : kˣ) (n : ℕ) :
    (BraidRep.tensorPow (fundamental q) n).obj = BraidRep.tensorPow (LusztigModule.std q) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (LusztigModule.std q ⊗ ·) ih

/-- For every `q` the divided power `E^(n)` does not vanish on the `n`-th tensor power of the
fundamental tilting module. -/
theorem divE_tensorPow_fundamental_ne_zero (q : kˣ) (n : ℕ) :
    (BraidRep.tensorPow (fundamental q) n).obj.divE n ≠ 0 := by
  rw [obj_tensorPow_fundamental]
  exact LusztigModule.divE_tensorPow_std_ne_zero q n

end TiltingCat

namespace VerlindeCat

/-- The morphism spaces of the quotient of the tilting modules by the negligible morphisms are
finite-dimensional. -/
theorem finite_hom (s : kˣ) (A B : VerlindeCat s) : Module.Finite k (A ⟶ B) := by
  obtain ⟨X, rfl⟩ := functor_obj_surjective A
  obtain ⟨Y, rfl⟩ := functor_obj_surjective B
  have hfin : Module.Finite k (X.obj.obj ⟶ Y.obj.obj) :=
    inferInstanceAs (Module.Finite k (WeightModuleB.homSubmodule X.obj.obj Y.obj.obj))
  have hfin' : Module.Finite k (X.obj ⟶ Y.obj) :=
    inferInstanceAs (Module.Finite k (LusztigModule.homSubmodule X.obj Y.obj))
  let φ : (X.obj ⟶ Y.obj) →ₗ[k] ((functor s).obj X ⟶ (functor s).obj Y) :=
    { toFun := fun f => (functor s).map (ObjectProperty.homMk f)
      map_add' := fun f g => by
        rw [← Functor.map_add]
        rfl
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← Functor.map_smul]
        rfl }
  refine Module.Finite.of_surjective φ fun f => ?_
  obtain ⟨g, rfl⟩ := functor_map_surjective X Y f
  exact ⟨g.hom, rfl⟩

/-- Every endomorphism of the unit object of the quotient is a scalar. -/
theorem end_tensorUnit (s : kˣ) (f : 𝟙_ (VerlindeCat s) ⟶ 𝟙_ (VerlindeCat s)) :
    ∃ c : k, f = c • 𝟙 (𝟙_ (VerlindeCat s)) := by
  obtain ⟨g, rfl⟩ := functor_map_surjective _ _ f
  let M : Matrix Unit Unit k := g.hom.1.1
  refine ⟨M () (), ?_⟩
  have hg : g = M () () • 𝟙 (𝟙_ (TiltingCat (s ^ 2))) := by
    refine ObjectProperty.hom_ext _ (LusztigModule.hom_ext (WeightModuleB.hom_ext ?_))
    change M = M () () • (1 : Matrix Unit Unit k)
    ext i j
    simp
  have h : (functor s).map g = M () () • 𝟙 ((functor s).obj (𝟙_ (TiltingCat (s ^ 2)))) := by
    rw [hg, Functor.map_smul, CategoryTheory.Functor.map_id]
  exact h

/-- Every endomorphism of the fundamental object of the quotient is a scalar. -/
theorem end_fundamental (s : kˣ) (f : fundamental s ⟶ fundamental s) :
    ∃ c : k, f = c • 𝟙 (fundamental s) := by
  obtain ⟨g, rfl⟩ := functor_map_surjective _ _ f
  obtain ⟨c, hc⟩ := end_stdModule g.hom.1
  refine ⟨c, ?_⟩
  have hg : g = c • 𝟙 (TiltingCat.fundamental (s ^ 2)) :=
    ObjectProperty.hom_ext _ (LusztigModule.hom_ext hc)
  have h : (functor s).map g = c • 𝟙 ((functor s).obj (TiltingCat.fundamental (s ^ 2))) := by
    rw [hg, Functor.map_smul, CategoryTheory.Functor.map_id]
  exact h

/-- The skein relation: for the braiding `c` of the fundamental object with itself,
`s c - s⁻¹ c⁻¹ = (q - q⁻¹) id`, `q = s ^ 2`. -/
theorem braiding_fundamental_skein (s : kˣ) :
    (s : k) • (β_ (fundamental s) (fundamental s)).hom -
        (s : k)⁻¹ • (β_ (fundamental s) (fundamental s)).inv =
      ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) • 𝟙 (fundamental s ⊗ fundamental s) := by
  have hs : (s : k) ≠ 0 := s.ne_zero
  have hU : (cap s ≫ cup s) ≫ cap s ≫ cup s =
      (-((s : k) ^ 2) - (s : k)⁻¹ ^ 2) • (cap s ≫ cup s) := by
    rw [Category.assoc, ← Category.assoc (cup s), cup_comp_cap, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp]
  have hinv : (β_ (fundamental s) (fundamental s)).inv =
      (s : k)⁻¹ • 𝟙 (fundamental s ⊗ fundamental s) + (s : k) • (cap s ≫ cup s) := by
    refine Iso.inv_ext ?_
    rw [braiding_fundamental]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id, hU, smul_smul]
    match_scalars <;> field_simp
    ring
  rw [hinv, braiding_fundamental]
  match_scalars <;> field_simp
  ring

/-- The `n`-th tensor power of the fundamental object is the class of the `n`-th tensor power of
the fundamental tilting module. -/
theorem as_tensorPow_fundamental (s : kˣ) (n : ℕ) :
    (BraidRep.tensorPow (fundamental s) n).as =
      BraidRep.tensorPow (TiltingCat.fundamental (s ^ 2)) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (TiltingCat.fundamental (s ^ 2) ⊗ ·) ih

/-- For every `q` the divided power `E^(n)` does not vanish on the tilting module whose class is
the `n`-th tensor power of the fundamental object. -/
theorem divE_tensorPow_fundamental_ne_zero (s : kˣ) (n : ℕ) :
    (BraidRep.tensorPow (fundamental s) n).as.obj.divE n ≠ 0 := by
  rw [as_tensorPow_fundamental]
  exact TiltingCat.divE_tensorPow_fundamental_ne_zero (s ^ 2) n

end VerlindeCat

end QuantumSl2
