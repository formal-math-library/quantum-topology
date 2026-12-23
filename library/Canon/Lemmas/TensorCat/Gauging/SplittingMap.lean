/-
The image of a Galois splitting under a braided functor.
-/
import Canon.Lemmas.TensorCat.Gauging.GradeProj
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Galois splittings under braided functors

An additive braided functor carries a splitting of `A ⊗ A` for a family of endomorphisms of a
commutative algebra `A` to a splitting for the images of these endomorphisms. It carries the
double braiding to the double braiding, so that the image of an algebra of a symmetric category
centralizes itself and is commutative.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped Obj

universe w v v' u u'

namespace TensorCat.Gauging

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.Braided] {A : C}

/-- The monodromy of the images of two objects is the image of the monodromy. -/
theorem monodromy_map (X Y : C) :
    Pivotal.monodromy (F.obj X) (F.obj Y) =
      Functor.LaxMonoidal.μ F X Y ≫ F.map (Pivotal.monodromy X Y) ≫ δ F X Y := by
  simp only [Pivotal.monodromy, F.map_braiding, Functor.map_comp, Category.assoc, μ_δ_assoc,
    μ_δ, Category.comp_id]

/-- An object with trivial monodromy has an image with trivial monodromy. -/
theorem monodromy_map_eq_id (h : Pivotal.monodromy A A = 𝟙 (A ⊗ A)) :
    Pivotal.monodromy (F.obj A) (F.obj A) = 𝟙 (F.obj A ⊗ F.obj A) := by
  rw [monodromy_map, h, CategoryTheory.Functor.map_id, Category.id_comp, μ_δ]

variable [MonObj A]

/-- The image of a commutative algebra is commutative. -/
theorem isCommMonObj_map [IsCommMonObj A] : IsCommMonObj (F.obj A) where
  mul_comm := by
    rw [Functor.obj.μ_def, ← Functor.LaxBraided.braided_assoc, ← Functor.map_comp,
      IsCommMonObj.mul_comm]

/-- The comparison of `F (A ⊗ A)` with `F A ⊗ F A` respects the products. -/
theorem δ_tensorHom_δ_mul :
    (δ F A A ⊗ₘ δ F A A) ≫ μ[F.obj A ⊗ F.obj A] =
      Functor.LaxMonoidal.μ F (A ⊗ A) (A ⊗ A) ≫ F.map μ[A ⊗ A] ≫ δ F A A := by
  rw [← cancel_epi (Functor.LaxMonoidal.μ F A A ⊗ₘ Functor.LaxMonoidal.μ F A A)]
  simp only [tensorHom_comp_tensorHom_assoc, μ_δ]
  rw [tensorHom_id, id_whiskerRight, Category.id_comp]
  change tensorμ _ _ _ _ ≫ ((Functor.LaxMonoidal.μ F A A ≫ F.map μ[A]) ⊗ₘ
    (Functor.LaxMonoidal.μ F A A ≫ F.map μ[A])) = _
  rw [← tensorHom_comp_tensorHom, show μ[A ⊗ A] = tensorμ A A A A ≫ (μ[A] ⊗ₘ μ[A]) from rfl,
    Functor.map_comp, Category.assoc, ← tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc,
    ← μ_natural_assoc, μ_δ, Category.comp_id]

/-- The inclusion of the second factor into `F A ⊗ F A` is the image of that into `A ⊗ A`. -/
theorem leftUnitor_inv_whiskerRight_one :
    (λ_ (F.obj A)).inv ≫ η[F.obj A] ▷ F.obj A = F.map ((λ_ A).inv ≫ η[A] ▷ A) ≫ δ F A A := by
  simp [Functor.obj.η_def]

/-- The image of a point multiplied into a morphism. -/
theorem mulPoint_map {X : C} (e : 𝟙_ C ⟶ A ⊗ A) (q : X ⟶ A ⊗ A) :
    mulPoint (ε F ≫ F.map e ≫ δ F A A) (F.map q ≫ δ F A A) =
      F.map (mulPoint e q) ≫ δ F A A := by
  have h : (ε F ≫ F.map e ≫ δ F A A) ⊗ₘ (F.map q ≫ δ F A A) =
      ε F ▷ F.obj X ≫ (F.map e ⊗ₘ F.map q) ≫ (δ F A A ⊗ₘ δ F A A) := by
    rw [tensorHom_comp_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [mulPoint, h, Category.assoc, Category.assoc, δ_tensorHom_δ_mul, mulPoint]
  simp only [Functor.map_comp, Category.assoc]
  rw [μ_natural_assoc]
  simp

variable [Preadditive C] [Preadditive D] [F.Additive] {ι : Type w} [Fintype ι] [DecidableEq ι]
  {σ : ι → (A ⟶ A)}

/-- The image of a Galois splitting under an additive braided functor. -/
def GaloisSplitting.map (S : GaloisSplitting σ) :
    GaloisSplitting fun i => F.map (σ i) where
  e i := ε F ≫ F.map (S.e i) ≫ δ F A A
  mul i j := by
    have h : mulPoint (ε F ≫ F.map (S.e i) ≫ δ F A A) (ε F ≫ F.map (S.e j) ≫ δ F A A) =
        ε F ≫ mulPoint (ε F ≫ F.map (S.e i) ≫ δ F A A) (F.map (S.e j) ≫ δ F A A) := by
      simp only [mulPoint]
      rw [leftUnitor_inv_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
        Category.id_comp]
    rw [h, mulPoint_map, S.mul]
    split_ifs with hij
    · rfl
    · simp
  sum := by
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← F.map_sum, S.sum]
    have hC : (η[A ⊗ A] : 𝟙_ C ⟶ A ⊗ A) = η[A] ≫ (λ_ A).inv ≫ η[A] ▷ A := by
      rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def']; rfl
    have hD : (η[F.obj A ⊗ F.obj A] : 𝟙_ D ⟶ F.obj A ⊗ F.obj A) =
        η[F.obj A] ≫ (λ_ (F.obj A)).inv ≫ η[F.obj A] ▷ F.obj A := by
      rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def']; rfl
    rw [hC, hD, leftUnitor_inv_whiskerRight_one]
    simp only [Functor.obj.η_def, Functor.map_comp, Category.assoc]
  twist i := by
    have hr : F.map (σ i) ≫ (ρ_ (F.obj A)).inv ≫ F.obj A ◁ η[F.obj A] =
        F.map (σ i ≫ (ρ_ A).inv ≫ A ◁ η[A]) ≫ δ F A A := by
      simp [Functor.obj.η_def]
    rw [leftUnitor_inv_whiskerRight_one, hr, mulPoint_map, mulPoint_map, S.twist]
  diag i j := by
    have h : (ε F ≫ F.map (S.e i) ≫ δ F A A) ≫ F.obj A ◁ F.map (σ j) ≫ μ[F.obj A] =
        ε F ≫ F.map (S.e i ≫ A ◁ σ j ≫ μ[A]) := by
      simp [Functor.obj.μ_def]
    rw [h, S.diag]
    split_ifs with hij
    · rfl
    · simp

end TensorCat.Gauging
