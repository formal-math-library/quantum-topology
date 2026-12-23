/-
The symmetries of the value of a tetrahedral graph of caps.
-/
import Canon.Lemmas.TensorCat.Shadow.Blocks
import Canon.Lemmas.TensorCat.Shadow.Bending
import Canon.Lemmas.TensorCat.Shadow.Symmetry

/-!
# Two symmetries of the tetrahedral graph

The value of four vectors on the planar tetrahedral graph, for six caps, is unchanged when the
three outer nodes move on by one, and when the third and fourth node change places with the four
vectors crossed at the ends of their edge.  These two generate all symmetries of the tetrahedron.

## Main definitions

* `TensorCat.Shadow.tetValue`: the value of the graph.

## Main results

* `TensorCat.Shadow.tetValue_rotate`, `TensorCat.Shadow.tetValue_mirror`.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCat.Shadow

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The value of four vectors on the planar tetrahedral graph with six caps. -/
def tetValue {A A' B B' M M' D D' E E' N N' : C} (cA : A ⊗ A' ⟶ 𝟙_ C) (cB : B ⊗ B' ⟶ 𝟙_ C)
    (cM : M ⊗ M' ⟶ 𝟙_ C) (cD : D ⊗ D' ⟶ 𝟙_ C) (cE : E ⊗ E' ⟶ 𝟙_ C) (cN : N ⊗ N' ⟶ 𝟙_ C)
    (f₀ : 𝟙_ C ⟶ A ⊗ (B ⊗ M)) (f₁ : 𝟙_ C ⟶ M' ⊗ (D ⊗ E)) (f₂ : 𝟙_ C ⟶ E' ⊗ (N ⊗ A'))
    (f₃ : 𝟙_ C ⟶ N' ⊗ (D' ⊗ B')) : 𝟙_ C ⟶ 𝟙_ C :=
  pairVectors (quadCap cA cB cD cE) (mergeEdge cM f₀ f₁) (mergeInner cN f₂ f₃)

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [BraidedCategory C] in
/-- Four nested caps are two nested pairs. -/
theorem quadCap_eq_nestCap {X X' Y Y' Z Z' U U' : C} (cX : X ⊗ X' ⟶ 𝟙_ C) (cY : Y ⊗ Y' ⟶ 𝟙_ C)
    (cZ : Z ⊗ Z' ⟶ 𝟙_ C) (cU : U ⊗ U' ⟶ 𝟙_ C) :
    quadCap cX cY cZ cU = 𝟙 _ ⊗≫ nestCap (nestCap cX cY) (nestCap cZ cU) := by
  simp only [quadCap, nestCap]
  monoidal

/-- The node inside as a functional from below, the cap of its first leg turned. -/
theorem bend_innerNode (hθ : IsTwist θ) {B B' D D' N N' : C} {cB : B ⊗ B' ⟶ 𝟙_ C}
    (hB : IsBalancedCap θ cB) (cD : D ⊗ D' ⟶ 𝟙_ C) (cN : N ⊗ N' ⟶ 𝟙_ C)
    (g : 𝟙_ C ⟶ B' ⊗ (N' ⊗ D')) :
    (𝟙 (B ⊗ (D ⊗ N)) ⊗≫ B ◁ g ▷ (D ⊗ N) ⊗≫ cB ▷ ((N' ⊗ D') ⊗ (D ⊗ N)) ⊗≫
        N' ◁ turnCap θ cD ▷ N ⊗≫ turnCap θ cN :) =
      𝟙 (B ⊗ (D ⊗ N)) ⊗≫ B ◁ D ◁ N ◁ (turn θ g ⊗≫ 𝟙 (N' ⊗ (D' ⊗ B'))) ⊗≫
        B ◁ D ◁ cN ▷ (D' ⊗ B') ⊗≫ B ◁ cD ▷ B' ⊗≫ cB := by
  have hv := vectorLeft_eq_vectorRight hθ
    (nestCap (turnCap θ cN) (nestCap (turnCap θ cD) (turnCap θ cB)))
    (turn θ g ⊗≫ 𝟙 (N' ⊗ (D' ⊗ B')))
  rw [turnCap_nestCap hθ, turnCap_nestCap hθ, turnCap_turnCap hθ, turnCap_turnCap hθ,
    turnCap_turnCap hθ] at hv
  simp only [vectorLeft, vectorRight, nestCap] at hv
  have e := (bend_turn hθ hB g).symm
  refine Eq.trans ?_ ((congrArg (fun t => 𝟙 _ ⊗≫ t ▷ (D ⊗ N) ⊗≫ N' ◁ turnCap θ cD ▷ N ⊗≫
    turnCap θ cN) e).trans ?_)
  · monoidal
  refine Eq.trans ?_ ((congrArg (fun t => 𝟙 (B ⊗ (D ⊗ N)) ⊗≫ t) hv).trans ?_) <;> monoidal

/-- **The outer nodes moved on by one.** -/
theorem tetValue_rotate (hθ : IsTwist θ) {A A' B B' M M' D D' E E' N N' : C}
    {cA : A ⊗ A' ⟶ 𝟙_ C} {cB : B ⊗ B' ⟶ 𝟙_ C} (hB : IsBalancedCap θ cB)
    (cM : M ⊗ M' ⟶ 𝟙_ C) (cD : D ⊗ D' ⟶ 𝟙_ C) (cE : E ⊗ E' ⟶ 𝟙_ C) (cN : N ⊗ N' ⟶ 𝟙_ C)
    (f₀ : 𝟙_ C ⟶ A ⊗ (B ⊗ M)) (f₁ : 𝟙_ C ⟶ M' ⊗ (D ⊗ E)) (f₂ : 𝟙_ C ⟶ E' ⊗ (N ⊗ A'))
    (g : 𝟙_ C ⟶ B' ⊗ (N' ⊗ D')) :
    tetValue (turnCap θ cM) cD cE cN (turnCap θ cA) cB f₁ f₂ f₀ g =
      tetValue cA cB cM cD cE cN f₀ f₁ f₂ (turn θ g ⊗≫ 𝟙 (N' ⊗ (D' ⊗ B'))) := by
  have hq : ∀ (P : 𝟙_ C ⟶ M' ⊗ (D ⊗ (N ⊗ A'))) (Q : 𝟙_ C ⟶ A ⊗ (N' ⊗ (D' ⊗ M))),
      pairVectors (quadCap (turnCap θ cM) cD cN (turnCap θ cA)) P Q =
        pairVectors (quadCap cA (turnCap θ cN) (turnCap θ cD) cM) Q P := by
    intro P Q
    have h := pairVectors_turnCap hθ
      (nestCap (turnCap θ cM) (nestCap cD (nestCap cN (turnCap θ cA)))) P
      (Q ⊗≫ 𝟙 (((A ⊗ N') ⊗ D') ⊗ M))
    rw [turnCap_nestCap hθ, turnCap_nestCap hθ, turnCap_nestCap hθ, turnCap_turnCap hθ,
      turnCap_turnCap hθ] at h
    refine Eq.trans ?_ (h.symm.trans ?_) <;>
      simp only [pairVectors, quadCap, nestCap, tensorHom_def] <;> monoidal
  rw [tetValue, hq]
  have hb := bend_innerNode hθ hB cD cN g
  obtain ⟨bB, ebB⟩ : ∃ u : B ⟶ N' ⊗ D',
      (𝟙 B ⊗≫ B ◁ g ⊗≫ cB ▷ (N' ⊗ D') ⊗≫ 𝟙 (N' ⊗ D')) = u := ⟨_, rfl⟩
  obtain ⟨bM, ebM⟩ : ∃ u : M ⟶ D ⊗ E,
      (𝟙 M ⊗≫ M ◁ f₁ ⊗≫ cM ▷ (D ⊗ E) ⊗≫ 𝟙 (D ⊗ E)) = u := ⟨_, rfl⟩
  obtain ⟨bE, ebE⟩ : ∃ u : E ⟶ N ⊗ A',
      (𝟙 E ⊗≫ E ◁ f₂ ⊗≫ cE ▷ (N ⊗ A') ⊗≫ 𝟙 (N ⊗ A')) = u := ⟨_, rfl⟩
  refine Eq.trans ?_ ((congrArg (fun t => f₀ ⊗≫ A ◁ B ◁ bM ⊗≫ A ◁ B ◁ D ◁ bE ⊗≫
    A ◁ t ▷ A' ⊗≫ cA) hb).trans ?_)
  · calc
      _ = 𝟙 _ ⊗≫ f₀ ⊗≫ A ◁ (bB ▷ (M ⊗ 𝟙_ C) ≫ (N' ⊗ D') ◁ M ◁ mergeEdge cE f₁ f₂) ⊗≫
            A ◁ N' ◁ D' ◁ cM ▷ (D ⊗ (N ⊗ A')) ⊗≫ A ◁ N' ◁ turnCap θ cD ▷ (N ⊗ A') ⊗≫
              A ◁ turnCap θ cN ▷ A' ⊗≫ cA := by
        rw [← ebB]
        simp only [pairVectors, quadCap, nestCap, mergeInner, tensorHom_def]
        monoidal
      _ = 𝟙 _ ⊗≫ f₀ ⊗≫ A ◁ B ◁ M ◁ mergeEdge cE f₁ f₂ ⊗≫
            A ◁ (bB ▷ ((M ⊗ M') ⊗ (D ⊗ (N ⊗ A'))) ≫
              (N' ⊗ D') ◁ cM ▷ (D ⊗ (N ⊗ A'))) ⊗≫
              A ◁ N' ◁ turnCap θ cD ▷ (N ⊗ A') ⊗≫ A ◁ turnCap θ cN ▷ A' ⊗≫ cA := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ f₀ ⊗≫ A ◁ B ◁ (M ◁ f₁) ⊗≫
            A ◁ B ◁ (M ◁ M' ◁ D ◁ (bE) ≫ (𝟙 _ ⊗≫ cM ▷ (D ⊗ (N ⊗ A')))) ⊗≫
            A ◁ bB ▷ (D ⊗ (N ⊗ A')) ⊗≫
              A ◁ N' ◁ turnCap θ cD ▷ (N ⊗ A') ⊗≫ A ◁ turnCap θ cN ▷ A' ⊗≫ cA := by
        rw [← whisker_exchange, ← ebE]
        simp only [mergeEdge, tensorHom_def]
        monoidal
      _ = 𝟙 _ ⊗≫ f₀ ⊗≫ A ◁ B ◁ (M ◁ f₁) ⊗≫
            A ◁ B ◁ ((M ⊗ M') ◁ (D ◁ bE) ≫ cM ▷ (D ⊗ (N ⊗ A'))) ⊗≫
            A ◁ bB ▷ (D ⊗ (N ⊗ A')) ⊗≫
              A ◁ N' ◁ turnCap θ cD ▷ (N ⊗ A') ⊗≫ A ◁ turnCap θ cN ▷ A' ⊗≫ cA := by
        monoidal
      _ = _ := by
        rw [whisker_exchange, ← ebB, ← ebM]; monoidal
  · obtain ⟨bN, ebN⟩ : ∃ u : N ⟶ D' ⊗ B',
        (𝟙 N ⊗≫ N ◁ (turn θ g ⊗≫ 𝟙 (N' ⊗ (D' ⊗ B'))) ⊗≫ cN ▷ (D' ⊗ B') ⊗≫ 𝟙 (D' ⊗ B')) = u :=
      ⟨_, rfl⟩
    refine Eq.symm ?_
    calc
      _ = 𝟙 _ ⊗≫ f₀ ⊗≫ A ◁ B ◁ bM ⊗≫ A ◁ B ◁ D ◁ E ◁ f₂ ⊗≫
            A ◁ B ◁ D ◁ ((E ⊗ E') ◁ (bN ▷ A') ≫ cE ▷ ((D' ⊗ B') ⊗ A')) ⊗≫
            A ◁ B ◁ cD ▷ (B' ⊗ A') ⊗≫ A ◁ cB ▷ A' ⊗≫ cA := by
        rw [← ebN, ← ebM]
        simp only [tetValue, pairVectors, quadCap, nestCap, mergeEdge, mergeInner, tensorHom_def]
        monoidal
      _ = _ := by
        rw [whisker_exchange, ← ebN, ← ebE]; monoidal

/-- **The last two nodes exchanged**, the vectors crossed. -/
theorem tetValue_mirror (hθ : IsTwist θ) {A A' B B' M M' D D' E E' N N' : C}
    (cA : A ⊗ A' ⟶ 𝟙_ C) (cB : B ⊗ B' ⟶ 𝟙_ C)
    (cM : M ⊗ M' ⟶ 𝟙_ C) (cD : D ⊗ D' ⟶ 𝟙_ C) (cE : E ⊗ E' ⟶ 𝟙_ C) {cN : N ⊗ N' ⟶ 𝟙_ C}
    (hN : IsBalancedCap θ (turnCap θ cN))
    (f₀ : 𝟙_ C ⟶ A ⊗ (B ⊗ M)) (f₁ : 𝟙_ C ⟶ M' ⊗ (D ⊗ E)) (g : 𝟙_ C ⟶ N ⊗ (E' ⊗ A'))
    (f₃ : 𝟙_ C ⟶ N' ⊗ (D' ⊗ B')) :
    tetValue cB cA cM cE cD (turnCap θ cN) (f₀ ⊗≫ (β_ A B).hom ▷ M ⊗≫ 𝟙 (B ⊗ (A ⊗ M)))
        (f₁ ≫ M' ◁ (β_ E D).inv) (f₃ ⊗≫ (β_ N' D').hom ▷ B' ⊗≫ 𝟙 (D' ⊗ (N' ⊗ B'))) g =
      tetValue cA cB cM cD cE cN f₀ f₁
        ((turn θ g ⊗≫ 𝟙 (E' ⊗ (A' ⊗ N))) ≫ E' ◁ (β_ A' N).hom) f₃ := by
  have hP : mergeEdge cM (f₀ ⊗≫ (β_ A B).hom ▷ M ⊗≫ 𝟙 (B ⊗ (A ⊗ M)))
      (f₁ ≫ M' ◁ (β_ E D).inv) =
      (mergeEdge cM f₀ f₁ ⊗≫ ((β_ A B).hom ⊗ₘ (β_ E D).inv) ⊗≫ 𝟙 (B ⊗ (A ⊗ (E ⊗ D))) :) := by
    simp only [mergeEdge, tensorHom_def]
    calc
      _ = 𝟙 _ ⊗≫ f₀ ⊗≫ ((β_ A B).hom ▷ (M ⊗ 𝟙_ C) ≫ (B ⊗ A) ◁ (M ◁ (f₁ ≫ M' ◁ (β_ E D).inv))) ⊗≫
            B ◁ A ◁ cM ▷ (E ⊗ D) ⊗≫ 𝟙 (B ⊗ (A ⊗ (E ⊗ D))) := by monoidal
      _ = 𝟙 _ ⊗≫ f₀ ⊗≫ A ◁ B ◁ M ◁ f₁ ⊗≫ (A ⊗ B) ◁ (M ⊗ M') ◁ (β_ E D).inv ⊗≫
            ((β_ A B).hom ▷ ((M ⊗ M') ⊗ (E ⊗ D)) ≫ (B ⊗ A) ◁ cM ▷ (E ⊗ D)) ⊗≫
              𝟙 (B ⊗ (A ⊗ (E ⊗ D))) := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ f₀ ⊗≫ A ◁ B ◁ M ◁ f₁ ⊗≫
            (A ⊗ B) ◁ ((M ⊗ M') ◁ (β_ E D).inv ≫ cM ▷ (E ⊗ D)) ⊗≫
            (β_ A B).hom ▷ (E ⊗ D) ⊗≫ 𝟙 (B ⊗ (A ⊗ (E ⊗ D))) := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ f₀ ⊗≫ A ◁ B ◁ M ◁ f₁ ⊗≫ (A ⊗ B) ◁ cM ▷ (D ⊗ E) ⊗≫
            ((A ⊗ B) ◁ (β_ E D).inv ≫ (β_ A B).hom ▷ (E ⊗ D)) ⊗≫
              𝟙 (B ⊗ (A ⊗ (E ⊗ D))) := by
        rw [whisker_exchange]; monoidal
      _ = _ := by
        rw [whisker_exchange]; monoidal
  have hQ : ∀ (P : 𝟙_ C ⟶ A ⊗ (B ⊗ (D ⊗ E))) (Q : 𝟙_ C ⟶ D' ⊗ (E' ⊗ (A' ⊗ B'))),
      pairVectors (quadCap cB cA cE cD)
          (P ⊗≫ ((β_ A B).hom ⊗ₘ (β_ E D).inv) ⊗≫ 𝟙 (B ⊗ (A ⊗ (E ⊗ D)))) Q =
        pairVectors (quadCap cA cB cD cE) P
          (Q ⊗≫ ((β_ E' D').inv ⊗ₘ (β_ A' B').hom) ⊗≫ 𝟙 (E' ⊗ (D' ⊗ (B' ⊗ A')))) := by
    intro P Q
    have h₁ : ((β_ A B).hom ⊗ₘ 𝟙 (A' ⊗ B')) ≫ nestCap cB cA =
        (𝟙 (A ⊗ B) ⊗ₘ (β_ A' B').hom) ≫ nestCap cA cB := by
      rw [tensorHom_id, id_tensorHom, crossing_nestCap]
    have h₂ : ((β_ E D).inv ⊗ₘ 𝟙 (D' ⊗ E')) ≫ nestCap cE cD =
        (𝟙 (D ⊗ E) ⊗ₘ (β_ E' D').inv) ≫ nestCap cD cE := by
      have e := congrArg (fun t => (β_ E D).inv ▷ (D' ⊗ E') ≫ (E ⊗ D) ◁ (β_ E' D').inv ≫ t)
        (crossing_nestCap cE cD)
      simp only [whiskerLeft_inv_hom_assoc] at e
      rw [tensorHom_id, id_tensorHom, e, whisker_exchange_assoc,
        ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    have h₃ := congrArg₂ nestCap h₁ h₂
    rw [nestCap_comp, nestCap_comp] at h₃
    have h₄ := congrArg (fun c => pairVectors c (P ⊗≫ 𝟙 ((A ⊗ B) ⊗ (D ⊗ E)))
      (Q ⊗≫ 𝟙 ((D' ⊗ E') ⊗ (A' ⊗ B')))) h₃
    simp only [pairVectors_comp] at h₄
    refine Eq.trans ?_ (h₄.trans ?_) <;>
      simp only [pairVectors, quadCap_eq_nestCap, nestCap, tensorHom_def] <;> monoidal
  simp only [tetValue]
  rw [hP, hQ]
  refine congrArg (pairVectors _ _) ?_
  obtain ⟨bg, ebg⟩ : ∃ u : N' ⟶ E' ⊗ A',
      (𝟙 N' ⊗≫ N' ◁ g ⊗≫ turnCap θ cN ▷ (E' ⊗ A') ⊗≫ 𝟙 (E' ⊗ A')) = u := ⟨_, rfl⟩
  obtain ⟨bN, ebN⟩ : ∃ u : N ⟶ D' ⊗ B',
      (𝟙 N ⊗≫ N ◁ f₃ ⊗≫ cN ▷ (D' ⊗ B') ⊗≫ 𝟙 (D' ⊗ B')) = u := ⟨_, rfl⟩
  have hg : (𝟙 N' ⊗≫ turn θ g ▷ N' ⊗≫ (E' ⊗ A') ◁ cN ⊗≫ 𝟙 (E' ⊗ A')) = bg := by
    have e := bend_turn hθ hN g
    rw [turnCap_turnCap hθ] at e
    rw [← ebg]
    refine Eq.trans ?_ (e.trans ?_) <;> monoidal
  calc
    _ = 𝟙 _ ⊗≫ f₃ ⊗≫ ((β_ N' D').hom ≫ D' ◁ bg) ▷ B' ⊗≫
          ((β_ E' D').inv ▷ (A' ⊗ B') ≫ (E' ⊗ D') ◁ (β_ A' B').hom) ⊗≫
            𝟙 (E' ⊗ (D' ⊗ (B' ⊗ A'))) := by
      rw [← ebg]
      simp only [mergeInner, tensorHom_def]
      monoidal
    _ = 𝟙 _ ⊗≫ f₃ ⊗≫ bg ▷ (D' ⊗ B') ⊗≫ E' ◁ (β_ A' D').hom ▷ B' ⊗≫
          ((β_ E' D').hom ≫ (β_ E' D').inv) ▷ (A' ⊗ B') ⊗≫ (E' ⊗ D') ◁ (β_ A' B').hom ⊗≫
            𝟙 (E' ⊗ (D' ⊗ (B' ⊗ A'))) := by
      rw [← BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
      monoidal
    _ = 𝟙 _ ⊗≫ f₃ ⊗≫ (𝟙 N' ⊗≫ turn θ g ▷ N' ⊗≫ (E' ⊗ A') ◁ cN ⊗≫ 𝟙 (E' ⊗ A')) ▷ (D' ⊗ B') ⊗≫
          E' ◁ (β_ A' (D' ⊗ B')).hom ⊗≫ 𝟙 (E' ⊗ (D' ⊗ (B' ⊗ A'))) := by
      rw [Iso.hom_inv_id, BraidedCategory.braiding_tensor_right_hom, hg]
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ f₃ ≫ turn θ g ▷ (N' ⊗ (D' ⊗ B'))) ⊗≫
          (E' ⊗ A') ◁ cN ▷ (D' ⊗ B') ⊗≫
          E' ◁ (β_ A' (D' ⊗ B')).hom ⊗≫ 𝟙 (E' ⊗ (D' ⊗ (B' ⊗ A'))) := by monoidal
    _ = 𝟙 _ ⊗≫ turn θ g ⊗≫ E' ◁ (A' ◁ bN ≫ (β_ A' (D' ⊗ B')).hom) ⊗≫
          𝟙 (E' ⊗ (D' ⊗ (B' ⊗ A'))) := by
      rw [whisker_exchange, ← ebN]; monoidal
    _ = _ := by
      rw [BraidedCategory.braiding_naturality_right, ← ebN]
      simp only [mergeInner]
      monoidal

end TensorCat.Shadow

end
