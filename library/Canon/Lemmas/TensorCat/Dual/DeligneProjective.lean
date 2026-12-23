/-
The universal functor of a Deligne tensor product sends a pair of projective objects to a
projective object.
-/
import Canon.Lemmas.TensorCat.Finite.DeligneHom

/-!
# Pure tensors of projective objects in a Deligne tensor product

Let `T : M × N → P` be a Deligne tensor product of finite linear abelian categories over a field
`k`. If `m` and `n` are projective, then `T (m, n)` is projective
(`TensorCat.IsDeligneTensorProduct.projective_obj_obj`).

In the model of finitely generated modules over finite-dimensional algebras `A` and `B`, a
projective module is a retract of a free module of finite rank, the tensor product is additive
in each variable, and the tensor product of the modules `A` and `B` is the module `A ⊗ B`
(`TensorCat.FiniteModules.projective_tensorFunctor_obj_obj`).

* `TensorCat.projective_of_sum_comp_eq_id`: in a preadditive category, an object whose identity
  is a finite sum of morphisms through projective objects is projective.
-/

open CategoryTheory CategoryTheory.Limits TensorProduct

universe v w

namespace TensorCat

/-- In a preadditive category, an object whose identity is a finite sum of morphisms that factor
through projective objects is projective. -/
theorem projective_of_sum_comp_eq_id {C : Type*} [Category C] [Preadditive C] {Z : C}
    {ι : Type*} [Fintype ι] (Q : ι → C) (a : ∀ i, Z ⟶ Q i) (b : ∀ i, Q i ⟶ Z)
    (hQ : ∀ i, Projective (Q i)) (h : ∑ i, a i ≫ b i = 𝟙 Z) : Projective Z := by
  refine ⟨fun {E X} f e _ => ?_⟩
  choose g hg using fun i => (hQ i).factors (b i ≫ f) e
  refine ⟨∑ i, a i ≫ g i, ?_⟩
  calc (∑ i, a i ≫ g i) ≫ e = ∑ i, a i ≫ b i ≫ f := by
        rw [Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, hg]
    _ = (∑ i, a i ≫ b i) ≫ f := by
        rw [Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun i _ => (Category.assoc _ _ _).symm
    _ = f := by rw [h, Category.id_comp]

namespace FiniteModules

section Retract

variable {R : Type v} [Ring R]

/-- A projective object of the category of finitely generated modules is a retract of a free
module of finite rank. -/
theorem exists_retract_freeObj (X : FGModuleCat.{v} R) (hX : Projective X) :
    ∃ (n : ℕ) (s : X ⟶ freeObj R n) (r : freeObj R n ⟶ X), s ≫ r = 𝟙 X := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R X
  have : Epi (FGModuleCat.ofHom f : freeObj R n ⟶ X) := epi_of_surjective _ hf
  exact ⟨n, Projective.factorThru (𝟙 X) (FGModuleCat.ofHom f : freeObj R n ⟶ X),
    FGModuleCat.ofHom f, Projective.factorThru_comp _ _⟩

end Retract

section Tensor

variable (k : Type w) [Field k] {A B : Type v} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
variable [Module.Finite k A] [Module.Finite k B]

/-- The tensor product of the module `A` with a projective module over `B` is a projective
module over `A ⊗ B`. -/
theorem projective_tensorFunctor_ring_obj (Y : FGModuleCat.{v} B) (hY : Projective Y) :
    Projective (((tensorFunctor k).obj (FGModuleCat.of A A)).obj Y) := by
  obtain ⟨n, s, r, hsr⟩ := exists_retract_freeObj Y hY
  have hadd : ((tensorFunctor k).obj (FGModuleCat.of A A) :
      FGModuleCat.{v} B ⥤ FGModuleCat.{v} (A ⊗[k] B)).Additive :=
    ((isRightExactBilinear_tensorFunctor k).1 (FGModuleCat.of A A)).1
  have hAB : Projective (((tensorFunctor k).obj (FGModuleCat.of A A)).obj
      (FGModuleCat.of B B)) :=
    Projective.of_iso (tensorRingIso k A B).symm (projective_of_module_projective _)
  refine projective_of_sum_comp_eq_id
    (fun _ : Fin n => ((tensorFunctor k).obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B))
    (fun j => ((tensorFunctor k).obj (FGModuleCat.of A A)).map (s ≫ freeπ B n j))
    (fun j => ((tensorFunctor k).obj (FGModuleCat.of A A)).map (freeι B n j ≫ r))
    (fun _ => hAB) ?_
  simp only [← CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← CategoryTheory.Functor.map_sum]
  have h : ∑ j, s ≫ freeπ B n j ≫ freeι B n j ≫ r = 𝟙 Y := by
    have h2 : ∀ j, s ≫ freeπ B n j ≫ freeι B n j ≫ r =
        s ≫ (freeπ B n j ≫ freeι B n j) ≫ r := fun j => by rw [Category.assoc]
    rw [Finset.sum_congr rfl fun j _ => h2 j, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      free_total, Category.id_comp, hsr]
  rw [h, CategoryTheory.Functor.map_id]

/-- The tensor product of a projective module over `A` and a projective module over `B` is a
projective module over `A ⊗ B`. -/
theorem projective_tensorFunctor_obj_obj (X : FGModuleCat.{v} A) (Y : FGModuleCat.{v} B)
    (hX : Projective X) (hY : Projective Y) :
    Projective (((tensorFunctor k).obj X).obj Y) := by
  obtain ⟨n, s, r, hsr⟩ := exists_retract_freeObj X hX
  have hadd : ((tensorFunctor k (A := A) (B := B)).flip.obj Y).Additive :=
    ((isRightExactBilinear_tensorFunctor k).2 Y).1
  refine projective_of_sum_comp_eq_id
    (fun _ : Fin n => ((tensorFunctor k).obj (FGModuleCat.of A A)).obj Y)
    (fun i => ((tensorFunctor k).flip.obj Y).map (s ≫ freeπ A n i))
    (fun i => ((tensorFunctor k).flip.obj Y).map (freeι A n i ≫ r))
    (fun _ => projective_tensorFunctor_ring_obj k Y hY) ?_
  simp only [← CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← CategoryTheory.Functor.map_sum]
  have h : ∑ i, s ≫ freeπ A n i ≫ freeι A n i ≫ r = 𝟙 X := by
    have h2 : ∀ i, s ≫ freeπ A n i ≫ freeι A n i ≫ r =
        s ≫ (freeπ A n i ≫ freeι A n i) ≫ r := fun i => by rw [Category.assoc]
    rw [Finset.sum_congr rfl fun i _ => h2 i, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      free_total, Category.id_comp, hsr]
  rw [h, CategoryTheory.Functor.map_id]
  rfl

end Tensor

end FiniteModules

section Deligne

variable {k : Type w} [Field k]
variable {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
variable {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]

/-- In a Deligne tensor product `T : M × N → P` of finite linear abelian categories, the pure
tensor `T (m, n)` of two projective objects is projective. -/
theorem IsDeligneTensorProduct.projective_obj_obj {T : M ⥤ N ⥤ P}
    (h : IsDeligneTensorProduct k T) {m : M} {n : N} (hm : Projective m) (hn : Projective n) :
    Projective ((T.obj m).obj n) := by
  obtain ⟨A, B, _, _, _, _, _, _, e₁, e₂, e, -, -, -, ⟨θ⟩⟩ := h.exists_equivalence_fgModuleCat
  have h₁ : Projective (e₁.functor.obj m) := (e₁.map_projective_iff m).2 hm
  have h₂ : Projective (e₂.functor.obj n) := (e₂.map_projective_iff n).2 hn
  have h₃ := FiniteModules.projective_tensorFunctor_obj_obj k _ _ h₁ h₂
  exact Projective.of_iso ((θ.app m).app n) ((e.map_projective_iff _).2 h₃)

end Deligne

end TensorCat
