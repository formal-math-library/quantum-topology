import Canon.PrTensor.DeligneKelly
import Canon.RepresentationTheory.QuantumGroup.LusztigForm.FrobeniusBialgebra
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The regular module as a retract

Representations of an algebra `U` over a field are the same as modules over `U`. A finite sum of
copies of a representation contains the regular module as a retract if the values of some maps to
the regular representation add up to `1`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits PrTensor

universe u

namespace StatementNotions.VectorProduct

/-- The equivalence between representations and modules is cocontinuous and linear. -/
theorem isCocontinuousLinear_equivModuleCat (k U : Type u) [Field k] [Ring U] [Algebra k U] :
    IsCocontinuousLinear k (BialgebraRep.equivModuleCat k U).functor :=
  ⟨⟨rfl⟩, ⟨fun {X Y} f c => ModuleCat.hom_ext (LinearMap.ext fun (v : X) => by
    change c • f.toLinearMap v = Y.ρ (algebraMap k U c) (f.toLinearMap v)
    rw [AlgHom.commutes, Module.algebraMap_end_apply])⟩, inferInstance⟩

/-- A representation of finite dimension is a finitely generated module. -/
theorem finite_toModuleCat {k U : Type u} [Field k] [Ring U] [Algebra k U] (X : BialgebraRep k U)
    [Module.Finite k X] : Module.Finite U ((BialgebraRep.equivModuleCat k U).functor.obj X) := by
  let _ : Module U X := Module.compHom X X.ρ.toRingHom
  have : IsScalarTower k U X := ⟨fun c a x => by
    change X.ρ (c • a) x = c • X.ρ a x
    rw [map_smul, LinearMap.smul_apply]⟩
  exact Module.Finite.of_restrictScalars_finite k U X

/-- Maps of representations to the regular representation whose values at some vectors add up to `1`
express the identity of the regular module. -/
theorem exists_sum_comp_eq_id {k U : Type u} [Field k] [Ring U] [Algebra k U] {X : BialgebraRep k U}
    {n : ℕ} {f : Fin n → X →ₗ[k] U} (hf : ∀ i a, f i ∘ₗ X.ρ a = Algebra.lmul k U a ∘ₗ f i)
    {x : Fin n → X} (h : ∑ i, f i (x i) = 1) :
    ∃ (s : Fin n → (ModuleCat.of U U ⟶ (BialgebraRep.equivModuleCat k U).functor.obj X))
      (r : Fin n → ((BialgebraRep.equivModuleCat k U).functor.obj X ⟶ ModuleCat.of U U)),
        ∑ i, s i ≫ r i = 𝟙 _ := by
  let _ : Module U X := Module.compHom X X.ρ.toRingHom
  refine ⟨fun i => ModuleCat.ofHom (LinearMap.toSpanSingleton U X (x i)), fun i => ModuleCat.ofHom
    { toFun := f i
      map_add' := map_add (f i)
      map_smul' := fun a v => LinearMap.congr_fun (hf i a) v },
    ModuleCat.hom_ext (LinearMap.ext_ring ?_)⟩
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  exact congrArg (f i) (one_smul U (x i))

/-- An object is a retract of the value of an additive functor at a finite sum of copies of `m` if
its identity is a sum of composites through the value at `m`. -/
theorem exists_retract_biproduct {C D : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive] {X : D} {m : C} {n : ℕ}
    (s : Fin n → (X ⟶ F.obj m)) (r : Fin n → (F.obj m ⟶ X)) (h : ∑ i, s i ≫ r i = 𝟙 X) :
    ∃ (s' : X ⟶ F.obj (⨁ fun _ : Fin n => m)) (r' : F.obj (⨁ fun _ : Fin n => m) ⟶ X),
      s' ≫ r' = 𝟙 X := by
  refine ⟨∑ i, s i ≫ F.map (biproduct.ι (fun _ : Fin n => m) i),
    ∑ j, F.map (biproduct.π (fun _ : Fin n => m) j) ≫ r j, ?_⟩
  rw [← h, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [Category.assoc, ← F.map_comp_assoc, biproduct.ι_π_self, F.map_id, Category.id_comp]
  · intro j _ hj
    rw [Category.assoc, ← F.map_comp_assoc, biproduct.ι_π_ne _ hj.symm, F.map_zero, zero_comp,
      comp_zero]
  · simp

end StatementNotions.VectorProduct
