import Canon.Lemmas.StringNet.PairingSymmetry
import Canon.Lemmas.TensorCat.PivotalTrace
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Pairings and the composition of vertices along a simple strand

Two pairs of vertices with dual legs, composed along a strand with simple colour `X`, pair to the
product of the two pairings divided by the dimension of `X`: the dual vertices contracted over all
legs but `X` leave a multiple of the identity of `X`.

## Main results

* `StringNet.dim_comp_nestCap_compose`: the multiplicativity of the pairing under composition.
-/

universe w v u

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The composite of a vertex with the last leg `X` and one with the first leg dual to it. -/
def composeAlong {A B X : C} (φ : 𝟙_ C ⟶ A ⊗ X) (ψ : 𝟙_ C ⟶ (Xᘁ : C) ⊗ B) : 𝟙_ C ⟶ A ⊗ B :=
  𝟙 _ ⊗≫ φ ⊗≫ (A ⊗ X) ◁ ψ ⊗≫ A ◁ (pivotalEvaluation X ▷ B) ⊗≫ 𝟙 _

variable [Preadditive C] {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- **Pairing is multiplicative under composition along a simple strand.** If the endomorphisms
of `X` are scalars, the pairing of two composites along `X`, times the dimension of `X`, is the
product of the pairings of the factors. -/
theorem dim_comp_nestCap_compose {A A' B B' X : C} [ExactPairing A A'] [ExactPairing B B']
    (hX : ∀ u : X ⟶ X, ∃ s : k, s • 𝟙 X = u) (φ : 𝟙_ C ⟶ A ⊗ X)
    (φ' : 𝟙_ C ⟶ (Xᘁ : C) ⊗ A') (ψ : 𝟙_ C ⟶ (Xᘁ : C) ⊗ B) (ψ' : 𝟙_ C ⟶ B' ⊗ X) :
    dim X ≫ (λ_ (𝟙_ C)).inv ≫ (composeAlong ψ' φ' ⊗ₘ composeAlong φ ψ) ≫
        nestCap (ε_ A A') (ε_ B B') =
      ((λ_ (𝟙_ C)).inv ≫ (φ' ⊗ₘ φ) ≫ nestCap (ε_ A A') (ε_ X (Xᘁ : C))) ≫
        ((λ_ (𝟙_ C)).inv ≫ (ψ' ⊗ₘ ψ) ≫ nestCap (pivotalEvaluation X) (ε_ B B')) := by
  let t : 𝟙_ C ⟶ (Xᘁ : C) ⊗ X :=
    𝟙 _ ⊗≫ φ' ⊗≫ ((Xᘁ : C) ⊗ A') ◁ φ ⊗≫ (Xᘁ : C) ◁ (ε_ A A' ▷ X) ⊗≫ 𝟙 _
  have h₁ : (λ_ (𝟙_ C)).inv ≫ (φ' ⊗ₘ φ) ≫ nestCap (ε_ A A') (ε_ X (Xᘁ : C)) =
      t ≫ ε_ X (Xᘁ : C) := by
    simp only [t, tensorHom_def, nestCap]
    monoidal
  obtain ⟨u, hu⟩ : ∃ u : X ⟶ X, pivotalCoevaluation X ≫ (Xᘁ : C) ◁ u = t := by
    obtain ⟨g, hg⟩ :=
      ExactPairing.exists_coevaluation_comp_whiskerLeft_eq (W' := ((Xᘁ : C)ᘁ : C)) t
    refine ⟨(pivotalIso X).hom ≫ g, ?_⟩
    rw [pivotalCoevaluation, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      Iso.inv_hom_id_assoc, hg]
  obtain ⟨s, rfl⟩ := hX u
  have ht : t = s • pivotalCoevaluation X := by
    rw [← hu, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
      Linear.comp_smul, Category.comp_id]
  have hd : t ≫ ε_ X (Xᘁ : C) = s • dim X := by
    rw [ht, Linear.smul_comp]
    simp [dim, leftTrace, pivotalCoevaluation]
  have h₂ : (λ_ (𝟙_ C)).inv ≫ (composeAlong ψ' φ' ⊗ₘ composeAlong φ ψ) ≫
      nestCap (ε_ A A') (ε_ B B') =
      𝟙 _ ⊗≫ ψ' ⊗≫ B' ◁ (X ◁ t ⊗≫ pivotalEvaluation X ▷ X ⊗≫ X ◁ ψ ⊗≫
        pivotalEvaluation X ▷ B) ⊗≫ ε_ B B' := by
    let Q : X ⟶ B := 𝟙 _ ⊗≫ X ◁ ψ ⊗≫ pivotalEvaluation X ▷ B ⊗≫ 𝟙 _
    simp only [composeAlong, tensorHom_def, nestCap, t]
    calc
      _ = 𝟙 _ ⊗≫ ψ' ⊗≫ B' ◁ (X ◁ φ' ⊗≫ pivotalEvaluation X ▷ A' ⊗≫ A' ◁ φ ⊗≫
          ((A' ⊗ A) ◁ Q ≫ ε_ A A' ▷ B)) ⊗≫ ε_ B B' := by
        monoidal
      _ = 𝟙 _ ⊗≫ ψ' ⊗≫ B' ◁ (X ◁ φ' ⊗≫
          (pivotalEvaluation X ▷ (A' ⊗ 𝟙_ C) ≫ 𝟙_ C ◁ (A' ◁ φ)) ⊗≫
            ε_ A A' ▷ X ⊗≫ Q) ⊗≫ ε_ B B' := by
        rw [whisker_exchange]
        monoidal
      _ = 𝟙 _ ⊗≫ ψ' ⊗≫ B' ◁ (X ◁ φ' ⊗≫ (X ⊗ (Xᘁ : C)) ◁ (A' ◁ φ) ⊗≫
          (pivotalEvaluation X ▷ ((A' ⊗ A) ⊗ X) ≫ 𝟙_ C ◁ (ε_ A A' ▷ X)) ⊗≫ Q) ⊗≫
            ε_ B B' := by
        rw [← whisker_exchange]
        monoidal
      _ = _ := by
        rw [← whisker_exchange]
        simp only [Q]
        monoidal
  let _ := leftDualPairing X
  have hz : X ◁ pivotalCoevaluation X ⊗≫ pivotalEvaluation X ▷ X = (ρ_ X).hom ≫ (λ_ X).inv :=
    (ExactPairing.coevaluation_evaluation'' (X := (Xᘁ : C)) (Y := X)).trans (by monoidal)
  have h₃ : 𝟙 _ ⊗≫ ψ' ⊗≫ B' ◁ (X ◁ pivotalCoevaluation X ⊗≫ pivotalEvaluation X ▷ X ⊗≫
        X ◁ ψ ⊗≫ pivotalEvaluation X ▷ B) ⊗≫ ε_ B B' =
      (λ_ (𝟙_ C)).inv ≫ (ψ' ⊗ₘ ψ) ≫ nestCap (pivotalEvaluation X) (ε_ B B') := by
    rw [tensorHom_def, nestCap]
    calc
      _ = 𝟙 _ ⊗≫ ψ' ⊗≫ B' ◁ ((X ◁ pivotalCoevaluation X ⊗≫ pivotalEvaluation X ▷ X) ⊗≫
            X ◁ ψ ⊗≫ pivotalEvaluation X ▷ B) ⊗≫ ε_ B B' := by
        monoidal
      _ = _ := by
        rw [hz]
        monoidal
  rw [h₁, hd, h₂, ht, ← h₃]
  simp only [monoidalComp, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

end StringNet
