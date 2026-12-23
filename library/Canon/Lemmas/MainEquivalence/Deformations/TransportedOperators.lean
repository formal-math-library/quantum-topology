import Canon.Lemmas.MainEquivalence.Deformations.FibreIntegrals

/-!
# Maps with coefficients along commutative squares

Let `e : P ⋙ G ≅ Q ⋙ R` be a commutative square of monoidal functors.  The image under `G` of a map
`P B ⟶ P B' ⊗ C` is a map `R (Q B) ⟶ R (Q B') ⊗ L`, for a map `G C ⟶ L`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.transportedOperator`: the map.
* `SatakeTheory.MainEquivalence.transportedOperator_comp`: naturality.
* `SatakeTheory.MainEquivalence.transportedOperator_leibniz`: the Leibniz rule.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {S S' D E : Type*} [Category* S] [Category* S'] [Category* D] [Category* E]
  [MonoidalCategory S] [MonoidalCategory S'] [MonoidalCategory D] [MonoidalCategory E]

section

variable {P : S ⥤ S'} {Q : S ⥤ D} {G : S' ⥤ E} {R : D ⥤ E} [G.Monoidal]
  (e : P ⋙ G ≅ Q ⋙ R) {C : S'} {L : E} (l : G.obj C ⟶ L)

omit [MonoidalCategory S] [MonoidalCategory D]

/-- A map with coefficients between inverse images, after a change of base. -/
def transportedOperator {B B' : S} (d : P.obj B ⟶ P.obj B' ⊗ C) :
    R.obj (Q.obj B) ⟶ R.obj (Q.obj B') ⊗ L :=
  e.inv.app B ≫ G.map d ≫ δ G _ _ ≫ (e.hom.app B' ⊗ₘ l)

/-- Transported maps are natural. -/
theorem transportedOperator_comp {B B' B₁ B₁' : S} (f : B₁ ⟶ B) (d : P.obj B ⟶ P.obj B' ⊗ C)
    (g : B' ⟶ B₁') : transportedOperator e l (P.map f ≫ d ≫ P.map g ▷ C) =
      R.map (Q.map f) ≫ transportedOperator e l d ≫ R.map (Q.map g) ▷ L := by
  have h₁ : e.inv.app B₁ ≫ G.map (P.map f) = R.map (Q.map f) ≫ e.inv.app B :=
    (e.inv.naturality f).symm
  have h₂ : G.map (P.map g) ▷ G.obj C ≫ (e.hom.app B₁' ⊗ₘ l) =
      (e.hom.app B' ⊗ₘ l) ≫ R.map (Q.map g) ▷ L := by
    refine (whiskerRight_comp_tensorHom _ _ _).trans (Eq.trans ?_
      (tensorHom_comp_whiskerRight _ _ _).symm)
    exact congrArg (· ⊗ₘ l) (e.hom.naturality g)
  simp only [transportedOperator, G.map_comp, assoc, ← δ_natural_left_assoc]
  rw [reassoc_of% h₁, h₂]

end

section

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- Isomorphisms of the first factor do not change a map with coefficients on the second one. -/
theorem tensorHom_comp_leibnizRight {M M₁ N N₁ N' N₁' L L₁ : C} (a : M₁ ≅ M) (b : N₁ ⟶ N)
    (y : N ⟶ N' ⊗ L) (c : N' ⟶ N₁') (l : L ⟶ L₁) :
    (a.hom ⊗ₘ b) ≫ leibnizRight (𝟙 M) y ≫ ((a.inv ⊗ₘ c) ⊗ₘ l) =
      leibnizRight (𝟙 M₁) (b ≫ y ≫ (c ⊗ₘ l)) := by
  rw [leibnizRight_id, leibnizRight_id]
  simp only [assoc, ← associator_inv_naturality]
  simp [← id_tensorHom]

end

variable [BraidedCategory S] [BraidedCategory S'] [BraidedCategory D] [BraidedCategory E]
  {P : S ⥤ S'} [P.Braided] {Q : S ⥤ D} [Q.Braided] {G : S' ⥤ E} [G.Braided] {R : D ⥤ E}
  [R.Braided] (e : P ⋙ G ≅ Q ⋙ R) [NatTrans.IsMonoidal e.hom] {C : S'} {L : E} (l : G.obj C ⟶ L)

/-- Transported maps on the second factor. -/
theorem transportedOperator_leibnizRight {B B₁ B₁' : S} (d : P.obj B₁ ⟶ P.obj B₁' ⊗ C) :
    transportedOperator e l (δ P B B₁ ≫ leibnizRight (𝟙 _) d ≫ μ P B B₁' ▷ C) =
      R.map (δ Q B B₁) ≫ (δ R _ _ ≫ leibnizRight (𝟙 _) (transportedOperator e l d) ≫ μ R _ _ ▷ L) ≫
        R.map (μ Q B B₁') ▷ L := by
  have h := map_leibnizRight G (𝟙 (P.obj B)) d
  have h₁ : (μ G _ _ ≫ G.map (μ P B B₁') ≫ e.hom.app (B ⊗ B₁') ⊗ₘ l) =
      ((e.hom.app B ⊗ₘ e.hom.app B₁') ⊗ₘ l) ≫ μ R _ _ ▷ L ≫ R.map (μ Q B B₁') ▷ L := by
    have h₁ := NatTrans.IsMonoidal.tensor (τ := e.hom) B B₁'
    simp only [Functor.comp_obj, comp_μ, assoc] at h₁
    rw [h₁, ← comp_whiskerRight, tensorHom_comp_whiskerRight]
  have h₂ : e.inv.app (B ⊗ B₁) ≫ G.map (δ P B B₁) ≫ δ G _ _ =
      R.map (δ Q B B₁) ≫ δ R _ _ ≫ (e.inv.app B ⊗ₘ e.inv.app B₁) := by
    have h₂ := NatTrans.IsMonoidal.tensor (τ := e.inv) B B₁
    simp only [Functor.comp_obj, comp_μ, assoc] at h₂
    rw [← cancel_epi (R.map (μ Q B B₁)), ← cancel_epi (μ R _ _), reassoc_of% h₂]
    simp
  have h₅ : G.map (leibnizRight (𝟙 _) d ≫ μ P B B₁' ▷ C) ≫ δ G _ C ≫ (e.hom.app (B ⊗ B₁') ⊗ₘ l) =
      δ G _ _ ≫ leibnizRight (𝟙 _) (G.map d ≫ δ G _ C) ≫
        (μ G _ _ ≫ G.map (μ P B B₁') ≫ e.hom.app (B ⊗ B₁') ⊗ₘ l) := by
    have h₇ : μ G _ _ ▷ G.obj C ≫ G.map (μ P B B₁') ▷ G.obj C ≫ (e.hom.app (B ⊗ B₁') ⊗ₘ l) =
        (μ G _ _ ≫ G.map (μ P B B₁') ≫ e.hom.app (B ⊗ B₁') ⊗ₘ l) :=
      (congrArg (_ ≫ ·) (whiskerRight_comp_tensorHom _ _ _)).trans
        (whiskerRight_comp_tensorHom _ _ _)
    rw [G.map_comp, assoc, ← δ_natural_left_assoc, reassoc_of% h, h₇, G.map_id]
  rw [transportedOperator, G.map_comp, assoc, h₅, reassoc_of% h₂, h₁]
  have h₆ := tensorHom_comp_leibnizRight (e.symm.app B) (e.inv.app B₁) (G.map d ≫ δ G _ C)
    (e.hom.app B₁') l
  simp only [Iso.app_hom, Iso.app_inv, Iso.symm_hom, Iso.symm_inv] at h₆
  rw [reassoc_of% h₆]
  simp only [assoc, transportedOperator]

/-- Braided functors preserve the inverse of the braiding. -/
theorem braided_map_braiding_inv (P : S ⥤ S') [P.Braided] (B B₁ : S) :
    P.map (β_ B B₁).inv = δ P B₁ B ≫ (β_ _ _).inv ≫ μ P B B₁ := by
  rw [← cancel_epi (P.map (β_ B B₁).hom), ← P.map_comp, Iso.hom_inv_id, Functor.map_braiding]
  simp

/-- Transported maps on the first factor. -/
theorem transportedOperator_leibnizLeft {B B₁ B₁' : S} (d : P.obj B₁ ⟶ P.obj B₁' ⊗ C) :
    transportedOperator e l (δ P B₁ B ≫ leibnizLeft d (𝟙 _) ≫ μ P B₁' B ▷ C) =
      R.map (δ Q B₁ B) ≫ (δ R _ _ ≫ leibnizLeft (transportedOperator e l d) (𝟙 _) ≫ μ R _ _ ▷ L) ≫
        R.map (μ Q B₁' B) ▷ L := by
  have h := transportedOperator_leibnizRight e l (B := B) d
  have h₁ : δ P B₁ B ≫ leibnizLeft d (𝟙 _) ≫ μ P B₁' B ▷ C = P.map (β_ B₁ B).hom ≫
      (δ P B B₁ ≫ leibnizRight (𝟙 _) d ≫ μ P B B₁' ▷ C) ≫ P.map (β_ B₁' B).inv ▷ C := by
    rw [leibnizLeft_id_eq, braided_map_braiding_inv, Functor.map_braiding]
    simp only [assoc, Functor.Monoidal.μ_δ_assoc, comp_whiskerRight,
      Functor.Monoidal.whiskerRight_μ_δ_assoc]
  rw [h₁, transportedOperator_comp, h, leibnizLeft_id_eq, braided_map_braiding_inv,
    Functor.map_braiding]
  simp only [Functor.map_comp, assoc, comp_whiskerRight, braided_map_braiding_inv,
    Functor.map_braiding]
  have h₂ : R.map (μ Q B B₁') ▷ L ≫ R.map (δ Q B B₁') ▷ L = 𝟙 _ := by
    rw [← comp_whiskerRight, Functor.Monoidal.map_μ_δ, id_whiskerRight]
  rw [reassoc_of% h₂, Functor.Monoidal.map_μ_δ_assoc, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.whiskerRight_μ_δ_assoc]

/-- **The Leibniz rule** for transported maps. -/
theorem transportedOperator_leibniz [Preadditive S'] [Preadditive E] [G.Additive] {B B₁ : S}
    (d : P.obj B ⟶ P.obj B ⊗ C) (d' : P.obj B₁ ⟶ P.obj B₁ ⊗ C) :
    transportedOperator e l (δ P B B₁ ≫ leibniz (𝟙 _) d (𝟙 _) d' ≫ μ P B B₁ ▷ C) =
      R.map (δ Q B B₁) ≫ (δ R _ _ ≫ leibniz (𝟙 _) (transportedOperator e l d) (𝟙 _)
        (transportedOperator e l d') ≫ μ R _ _ ▷ L) ≫ R.map (μ Q B B₁) ▷ L := by
  have h₁ := transportedOperator_leibnizLeft e l (B := B₁) d
  have h₂ := transportedOperator_leibnizRight e l (B := B) d'
  have h (x y : P.obj (B ⊗ B₁) ⟶ P.obj (B ⊗ B₁) ⊗ C) : transportedOperator e l (x + y) =
      transportedOperator e l x + transportedOperator e l y := by
    simp only [transportedOperator, G.map_add, Preadditive.add_comp, Preadditive.comp_add]
  rw [leibniz, leibniz, Preadditive.add_comp, Preadditive.comp_add, h, h₁, h₂]
  simp only [Preadditive.add_comp, Preadditive.comp_add]

end SatakeTheory.MainEquivalence
