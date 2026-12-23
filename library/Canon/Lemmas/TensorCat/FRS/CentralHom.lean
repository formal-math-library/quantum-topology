/-
Central morphisms to a separable algebra and their averaging projection.
-/
import Canon.Lemmas.TensorCat.FRS.Frobenius
import Mathlib.LinearAlgebra.Trace

/-!
# Central morphisms and averaging

Let `A` be an algebra and `χ : A ⊗ Z ⟶ Z ⊗ A` a crossing compatible with the multiplication.  A
morphism `f : Z ⟶ A` is central when multiplying with it on the left is multiplying on the right
after the crossing.  A central copairing that splits the multiplication gives a projection onto
the central morphisms, so their dimension is the trace of that projection.

* `TensorCat.average χ b f`: the average of `f`.
* `TensorCat.centralHom k χ`: the central morphisms.
* `TensorCat.trace_averageMap`: the trace of the averaging is the dimension of `centralHom`.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A Z Z' : C} [MonObj A]

/-- The average of `f : Z ⟶ A` along a copairing `b`, with the crossing `χ`. -/
def average (χ : A ⊗ Z ⟶ Z ⊗ A) (b : 𝟙_ C ⟶ A ⊗ A) (f : Z ⟶ A) : Z ⟶ A :=
  (λ_ Z).inv ≫ b ▷ Z ≫ (α_ A A Z).hom ≫ A ◁ (χ ≫ f ▷ A ≫ μ[A]) ≫ μ[A]

/-- Averaging is natural in maps that commute with the crossings. -/
theorem average_comp {χ : A ⊗ Z ⟶ Z ⊗ A} {χ' : A ⊗ Z' ⟶ Z' ⊗ A} (b : 𝟙_ C ⟶ A ⊗ A) (g : Z' ⟶ Z)
    (hg : A ◁ g ≫ χ = χ' ≫ g ▷ A) (f : Z ⟶ A) : average χ' b (g ≫ f) = g ≫ average χ b f := by
  dsimp only [average]
  calc _ = 𝟙 _ ⊗≫ b ▷ Z' ⊗≫ A ◁ ((χ' ≫ g ▷ A) ≫ f ▷ A ≫ μ[A]) ⊗≫ μ[A] := by monoidal
    _ = 𝟙 _ ⊗≫ (b ▷ Z' ≫ (A ⊗ A) ◁ g) ⊗≫ A ◁ (χ ≫ f ▷ A ≫ μ[A]) ⊗≫ μ[A] := by
      rw [← hg]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ g ≫ b ▷ Z) ⊗≫ A ◁ (χ ≫ f ▷ A ≫ μ[A]) ⊗≫ μ[A] := by rw [whisker_exchange]
    _ = _ := by monoidal

variable {χ : A ⊗ Z ⟶ Z ⊗ A} {b : 𝟙_ C ⟶ A ⊗ A}

/-- A central morphism is its own average. -/
theorem average_eq_self (hb : b ≫ μ[A] = η[A]) {f : Z ⟶ A}
    (hf : A ◁ f ≫ μ[A] = χ ≫ f ▷ A ≫ μ[A]) : average χ b f = f := by
  dsimp only [average]
  rw [← hf]
  calc _ = 𝟙 _ ⊗≫ b ▷ Z ⊗≫ A ◁ A ◁ f ≫ (A ◁ μ[A] ≫ μ[A]) := by monoidal
    _ = 𝟙 _ ⊗≫ (b ▷ Z ≫ (A ⊗ A) ◁ f) ⊗≫ μ[A] ▷ A ≫ μ[A] := by
      rw [MonObj.mul_assoc_flip]; monoidal
    _ = 𝟙 _ ⊗≫ 𝟙_ C ◁ f ⊗≫ (b ≫ μ[A]) ▷ A ≫ μ[A] := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hb, MonObj.one_mul]; monoidal

/-- The average of a morphism is central. -/
theorem whiskerLeft_average_comp_mul
    (hc : copairingComul b = (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A)
    (hχ : μ[A] ▷ Z ≫ χ = (α_ A A Z).hom ≫ A ◁ χ ≫ (α_ A Z A).inv ≫ χ ▷ A ≫ (α_ Z A A).hom ≫
      Z ◁ μ[A]) (f : Z ⟶ A) :
    A ◁ average χ b f ≫ μ[A] = χ ≫ average χ b f ▷ A ≫ μ[A] := by
  have hact : μ[A] ▷ Z ≫ χ ≫ f ▷ A ≫ μ[A] =
      (α_ A A Z).hom ≫ A ◁ χ ≫ (α_ A Z A).inv ≫ (χ ≫ f ▷ A ≫ μ[A]) ▷ A ≫ μ[A] := by
    rw [reassoc_of% hχ, whisker_exchange_assoc, MonObj.mul_assoc_flip]
    simp
  dsimp only [average]
  calc _ = 𝟙 _ ⊗≫ A ◁ b ▷ Z ⊗≫ A ◁ A ◁ (χ ≫ f ▷ A ≫ μ[A]) ≫ (A ◁ μ[A] ≫ μ[A]) := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ b ▷ Z ⊗≫ ((A ⊗ A) ◁ (χ ≫ f ▷ A ≫ μ[A]) ≫ μ[A] ▷ A) ≫ μ[A] := by
      rw [MonObj.mul_assoc_flip]; monoidal
    _ = 𝟙 _ ⊗≫ ((ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ▷ Z ⊗≫
          A ◁ (χ ≫ f ▷ A ≫ μ[A]) ≫ μ[A] := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ b ▷ (A ⊗ Z) ⊗≫ A ◁ (μ[A] ▷ Z ≫ χ ≫ f ▷ A ≫ μ[A]) ≫ μ[A] := by
      rw [← hc, copairingComul]; monoidal
    _ = 𝟙 _ ⊗≫ (b ▷ (A ⊗ Z) ≫ (A ⊗ A) ◁ χ) ⊗≫ A ◁ (χ ≫ f ▷ A ≫ μ[A]) ▷ A ⊗≫
          (A ◁ μ[A] ≫ μ[A]) := by rw [hact]; monoidal
    _ = _ := by rw [← whisker_exchange, MonObj.mul_assoc_flip]; monoidal

section Linear

variable (k : Type w) [Field k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
  [MonoidalLinear k C]

/-- Averaging as a linear map. -/
def averageMap (χ : A ⊗ Z ⟶ Z ⊗ A) (b : 𝟙_ C ⟶ A ⊗ A) : (Z ⟶ A) →ₗ[k] (Z ⟶ A) where
  toFun := average χ b
  map_add' f g := by simp [average, MonoidalPreadditive.add_whiskerRight]
  map_smul' r f := by simp [average]

/-- The central morphisms. -/
def centralHom (χ : A ⊗ Z ⟶ Z ⊗ A) : Submodule k (Z ⟶ A) where
  carrier := {f | A ◁ f ≫ μ[A] = χ ≫ f ▷ A ≫ μ[A]}
  zero_mem' := by simp
  add_mem' hf hg := by
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    simp [hf, hg, MonoidalPreadditive.add_whiskerRight]
  smul_mem' r f hf := by
    simp only [Set.mem_ofPred_eq] at hf ⊢
    simp [hf]

/-- The trace of the averaging is the dimension of the space of central morphisms. -/
theorem trace_averageMap [Module.Finite k (Z ⟶ A)]
    (hb : b ≫ μ[A] = η[A])
    (hc : copairingComul b = (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A)
    (hχ : μ[A] ▷ Z ≫ χ = (α_ A A Z).hom ≫ A ◁ χ ≫ (α_ A Z A).inv ≫ χ ▷ A ≫ (α_ Z A A).hom ≫
      Z ◁ μ[A]) :
    LinearMap.trace k (Z ⟶ A) (averageMap k χ b) = (Module.finrank k (centralHom k χ) : k) :=
  LinearMap.IsProj.trace ⟨whiskerLeft_average_comp_mul hc hχ, fun _ hf => average_eq_self hb hf⟩

end Linear

end TensorCat
