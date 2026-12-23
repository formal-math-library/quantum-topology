import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Tensor
import Canon.Lemmas.MainEquivalence.Deformations.Leibniz

/-!
# Obstructions to lifting maps

Let `I ⊣ S` be the inverse and direct image along a closed immersion whose structure sheaf `S 1` is
the cofibre of a map to the unit, with connecting map `S 1 ⟶ S L`.  A map `I M ⟶ I N` lifts to a map
`M ⟶ N` up to a class `I M ⟶ I N ⊗ L`, its obstruction.  Obstructions are compatible with
compositions and follow the Leibniz rule if the connecting map is a derivation.

## Main definitions and results

* `SatakeTheory.MainEquivalence.descend`: the map `I M ⟶ I N ⊗ B` of a map `M ⟶ N ⊗ S B`.
* `SatakeTheory.MainEquivalence.IsObstruction`: the obstruction.
* `SatakeTheory.MainEquivalence.IsObstruction.homEquiv_comp_boundary`: the connecting map after a map
  to the direct image of the unit.
* `SatakeTheory.MainEquivalence.IsObstruction.tensor`: the Leibniz rule.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal LanglandsSpectral.RankOne

namespace SatakeTheory.MainEquivalence

section Descend

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {I : D ⥤ C} {S : C ⥤ D}

section

variable [I.Monoidal] (adj : I ⊣ S)

/-- The map `I M ⟶ I N ⊗ B` of a map `M ⟶ N ⊗ S B`. -/
def descend {M N : D} {B : C} (t : M ⟶ N ⊗ S.obj B) : I.obj M ⟶ I.obj N ⊗ B :=
  I.map t ≫ δ I N (S.obj B) ≫ I.obj N ◁ adj.counit.app B

/-- Precomposition. -/
theorem descend_comp_left {M M' N : D} {B : C} (g : M ⟶ M') (t : M' ⟶ N ⊗ S.obj B) :
    descend adj (g ≫ t) = I.map g ≫ descend adj t := by
  simp only [descend, I.map_comp, assoc]

/-- Composition with a map of the first factor. -/
theorem descend_comp_whiskerRight {M N N' : D} {B : C} (t : M ⟶ N ⊗ S.obj B) (g : N ⟶ N') :
    descend adj (t ≫ g ▷ S.obj B) = descend adj t ≫ I.map g ▷ B := by
  simp only [descend, I.map_comp, assoc]
  rw [← δ_natural_left_assoc, whisker_exchange]

/-- Composition with a map of the second factor. -/
theorem descend_comp_whiskerLeft {M N : D} {B B' : C} (t : M ⟶ N ⊗ S.obj B) (b : B ⟶ B') :
    descend adj (t ≫ N ◁ S.map b) = descend adj t ≫ I.obj N ◁ b := by
  simp only [descend, I.map_comp, assoc]
  rw [← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp, adj.counit_naturality,
    MonoidalCategory.whiskerLeft_comp]

/-- `descend` is additive. -/
theorem descend_add [Preadditive C] [Preadditive D] [I.Additive] {M N : D} {B : C}
    (t t' : M ⟶ N ⊗ S.obj B) : descend adj (t + t') = descend adj t + descend adj t' := by
  simp only [descend, I.map_add, Preadditive.add_comp]

/-- By the projection formula `descend` is a bijection. -/
theorem descend_bijective (M N : D) (B : C) [IsIso (adj.projectionMap N B)] :
    Function.Bijective (descend adj : (M ⟶ N ⊗ S.obj B) → _) := by
  have h : (descend adj : (M ⟶ N ⊗ S.obj B) → _) =
      (adj.homEquiv _ _).symm ∘ (asIso (adj.projectionMap N B)).homToEquiv := by
    funext t
    exact (adj.homEquiv_symm_comp_projectionMap t).symm
  rw [h]
  exact (Equiv.bijective _).comp (Equiv.bijective _)

/-- Maps to the image of an object. -/
theorem descend_unit {M : D} {B : C} (t : M ⟶ 𝟙_ D ⊗ S.obj B) :
    descend adj t ≫ η I ▷ B ≫ (λ_ B).hom = (adj.homEquiv _ _).symm (t ≫ (λ_ _).hom) := by
  simp only [descend, adj.homEquiv_counit, assoc, I.map_comp]
  rw [whisker_exchange_assoc, leftUnitor_naturality]
  simp

/-- The map of a map without coefficients. -/
theorem descend_rightUnitor_inv [S.LaxMonoidal] [adj.IsMonoidal] {M N : D} (g : M ⟶ N) :
    descend adj (g ≫ (ρ_ N).inv ≫ N ◁ ε S) = I.map g ≫ (ρ_ (I.obj N)).inv := by
  simp only [descend, I.map_comp, assoc]
  rw [← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
    adj.map_ε_comp_counit_app_unit, Functor.OplaxMonoidal.right_unitality]

end

variable [BraidedCategory C] [BraidedCategory D] [I.Braided] [S.LaxMonoidal] (adj : I ⊣ S)
  [adj.IsMonoidal]

/-- Tensor products. -/
theorem descend_tensorHom {M M' N N' : D} {B B' : C} (t : M ⟶ N ⊗ S.obj B)
    (t' : M' ⟶ N' ⊗ S.obj B') :
    μ I M M' ≫ descend adj ((t ⊗ₘ t') ≫ tensorμ N (S.obj B) N' (S.obj B') ≫ (N ⊗ N') ◁ μ S B B') =
      (descend adj t ⊗ₘ descend adj t') ≫ tensorμ (I.obj N) B (I.obj N') B' ≫
        μ I N N' ▷ (B ⊗ B') := by
  have h₁ : μ I (N ⊗ S.obj B) (N' ⊗ S.obj B') ≫ I.map (tensorμ N (S.obj B) N' (S.obj B')) =
      (δ I N (S.obj B) ⊗ₘ δ I N' (S.obj B')) ≫
        tensorμ (I.obj N) (I.obj (S.obj B)) (I.obj N') (I.obj (S.obj B')) ≫
          (μ I N N' ⊗ₘ μ I (S.obj B) (S.obj B')) ≫ μ I _ _ := by
    rw [tensorμ_comp_μ_tensorHom_μ_comp_μ, tensorHom_comp_tensorHom_assoc,
      Functor.Monoidal.δ_μ, Functor.Monoidal.δ_μ, id_tensorHom_id, id_comp]
  have h₂ : I.map ((N ⊗ N') ◁ μ S B B') ≫ δ I (N ⊗ N') (S.obj (B ⊗ B')) ≫
      I.obj (N ⊗ N') ◁ adj.counit.app (B ⊗ B') = δ I (N ⊗ N') (S.obj B ⊗ S.obj B') ≫
        I.obj (N ⊗ N') ◁ (δ I (S.obj B) (S.obj B') ≫ (adj.counit.app B ⊗ₘ adj.counit.app B')) := by
    rw [← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
      adj.map_μ_comp_counit_app_tensor]
  simp only [descend, I.map_comp, assoc]
  rw [h₂, ← μ_natural_assoc, reassoc_of% h₁, Functor.Monoidal.μ_δ_assoc]
  simp only [← tensorHom_comp_tensorHom, assoc]
  congr 2
  simp only [← id_tensorHom, ← tensorHom_id]
  rw [tensorμ_natural_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  simp

/-- Tensor products with a map of the coefficients. -/
theorem descend_tensorHom_map {M M' N N' : D} {B B' Z : C} (t : M ⟶ N ⊗ S.obj B)
    (t' : M' ⟶ N' ⊗ S.obj B') (m : B ⊗ B' ⟶ Z) :
    descend adj ((t ⊗ₘ t') ≫ tensorμ N (S.obj B) N' (S.obj B') ≫
        (N ⊗ N') ◁ (μ S B B' ≫ S.map m)) =
      δ I M M' ≫ (descend adj t ⊗ₘ descend adj t') ≫ tensorμ (I.obj N) B (I.obj N') B' ≫
        (I.obj N ⊗ I.obj N') ◁ m ≫ μ I N N' ▷ Z := by
  have h := descend_comp_whiskerLeft adj
    ((t ⊗ₘ t') ≫ tensorμ N (S.obj B) N' (S.obj B') ≫ (N ⊗ N') ◁ μ S B B') m
  rw [assoc, assoc, ← MonoidalCategory.whiskerLeft_comp] at h
  rw [h, ← cancel_epi (μ I M M'), reassoc_of% (descend_tensorHom adj t t'),
    Functor.Monoidal.μ_δ_assoc, whisker_exchange]

end Descend

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [HasShift D ℤ]
  [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {I : D ⥤ C} {S : C ⥤ D}

section

variable [I.Monoidal] {adj : I ⊣ S} (T : UnitTriangle adj)

/-- The **obstruction** to lifting a map `I M ⟶ I N` to a map `M ⟶ N`. -/
def IsObstruction {M N : D} (f : I.obj M ⟶ I.obj N) (x : I.obj M ⟶ I.obj N ⊗ T.degree) : Prop :=
  ∃ t : M ⟶ N ⊗ S.obj (𝟙_ C), descend adj t = f ≫ (ρ_ _).inv ∧
    descend adj (t ≫ N ◁ T.boundary) = x

variable {T} {M M' N N' : D} {f : I.obj M ⟶ I.obj N} {x : I.obj M ⟶ I.obj N ⊗ T.degree}

/-- The obstruction of a map after one that lifts. -/
theorem IsObstruction.comp_left (h : IsObstruction T f x) (g : M' ⟶ M) :
    IsObstruction T (I.map g ≫ f) (I.map g ≫ x) := by
  obtain ⟨t, h₁, h₂⟩ := h
  exact ⟨g ≫ t, by rw [descend_comp_left, h₁, assoc], by rw [assoc, descend_comp_left, h₂]⟩

/-- The obstruction of a map before one that lifts. -/
theorem IsObstruction.comp_right (h : IsObstruction T f x) (g : N ⟶ N') :
    IsObstruction T (f ≫ I.map g) (x ≫ I.map g ▷ T.degree) := by
  obtain ⟨t, h₁, h₂⟩ := h
  refine ⟨t ≫ g ▷ _, ?_, ?_⟩
  · rw [descend_comp_whiskerRight, h₁, assoc, assoc, rightUnitor_inv_naturality]
  · rw [assoc, ← whisker_exchange, ← assoc, descend_comp_whiskerRight, h₂]

/-- A map has one obstruction only. -/
theorem IsObstruction.unique [IsIso (adj.projectionMap N (𝟙_ C))]
    {x' : I.obj M ⟶ I.obj N ⊗ T.degree} (h : IsObstruction T f x) (h' : IsObstruction T f x') :
    x = x' := by
  obtain ⟨t, h₁, rfl⟩ := h
  obtain ⟨t', h₁', rfl⟩ := h'
  rw [(descend_bijective adj M N (𝟙_ C)).1 (h₁.trans h₁'.symm)]

variable (T f) in
/-- Each map has an obstruction. -/
theorem exists_isObstruction [IsIso (adj.projectionMap N (𝟙_ C))] : ∃ x, IsObstruction T f x :=
  let ⟨t, ht⟩ := (descend_bijective adj M N (𝟙_ C)).2 (f ≫ (ρ_ _).inv)
  ⟨_, t, ht, rfl⟩

/-- The obstruction of a map to the unit, in terms of the connecting map. -/
theorem IsObstruction.homEquiv_comp_boundary {f : I.obj M ⟶ I.obj (𝟙_ D)}
    {x : I.obj M ⟶ I.obj (𝟙_ D) ⊗ T.degree} (h : IsObstruction T f x) :
    adj.homEquiv _ _ (f ≫ η I) ≫ T.boundary =
      adj.homEquiv _ _ (x ≫ η I ▷ T.degree ≫ (λ_ _).hom) := by
  obtain ⟨t, ht, rfl⟩ := h
  have h₁ : f ≫ η I = (adj.homEquiv _ _).symm (t ≫ (λ_ _).hom) := by
    rw [← descend_unit adj t, ht, assoc, ← rightUnitor_inv_naturality_assoc,
      unitors_equal, Iso.inv_hom_id, comp_id]
  rw [descend_unit, Equiv.apply_symm_apply, h₁, Equiv.apply_symm_apply, assoc, assoc,
    leftUnitor_naturality]

/-- Maps that lift have no obstruction. -/
theorem isObstruction_map [S.LaxMonoidal] [adj.IsMonoidal] [Preadditive C] [I.Additive]
    [MonoidalPreadditive D] [MonoidalPreadditive C] (g : M ⟶ N) :
    IsObstruction T (I.map g) 0 := by
  refine ⟨g ≫ (ρ_ N).inv ≫ N ◁ ε S, descend_rightUnitor_inv adj g, ?_⟩
  rw [assoc, assoc, ← MonoidalCategory.whiskerLeft_comp, T.ε_boundary,
    MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero, Limits.comp_zero]
  simp [descend]

end

variable [BraidedCategory C] [BraidedCategory D] [I.Braided] [S.LaxMonoidal] {adj : I ⊣ S}
  [adj.IsMonoidal] {T : UnitTriangle adj} [Preadditive C] [I.Additive] [MonoidalPreadditive D]
  {M M' N N' : D} {f : I.obj M ⟶ I.obj N}
  {x : I.obj M ⟶ I.obj N ⊗ T.degree} {g : I.obj M' ⟶ I.obj N'}
  {y : I.obj M' ⟶ I.obj N' ⊗ T.degree}

/-- **The Leibniz rule for obstructions.** -/
theorem IsObstruction.tensor (hT : T.IsDerivation) (h : IsObstruction T f x)
    (h' : IsObstruction T g y) : IsObstruction T (δ I M M' ≫ (f ⊗ₘ g) ≫ μ I N N')
      (δ I M M' ≫ leibniz f x g y ≫ μ I N N' ▷ T.degree) := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨s, hs, rfl⟩ := h'
  refine ⟨(t ⊗ₘ s) ≫ tensorμ N _ N' _ ≫ (N ⊗ N') ◁ (μ S _ _ ≫ S.map (λ_ (𝟙_ C)).hom), ?_, ?_⟩
  · rw [descend_tensorHom_map, ht, hs, ← cancel_mono (ρ_ _).hom]
    have h := rightUnitor_monoidal (I.obj N) (I.obj N')
    rw [← tensorHom_comp_tensorHom]
    simp only [assoc, rightUnitor_naturality]
    rw [← reassoc_of% h]
    simp
  · have h₁ : tensorμ N _ N' _ ≫ (N ⊗ N') ◁ (T.boundary ▷ S.obj (𝟙_ C)) =
        ((N ◁ T.boundary) ⊗ₘ 𝟙 _) ≫ tensorμ N _ N' _ := by
      have h := tensorμ_natural (𝟙 N) T.boundary (𝟙 N') (𝟙 (S.obj (𝟙_ C)))
      simp only [id_tensorHom_id] at h
      simp only [id_tensorHom, tensorHom_id] at h ⊢
      exact h.symm
    have h₂ : tensorμ N _ N' _ ≫ (N ⊗ N') ◁ (S.obj (𝟙_ C) ◁ T.boundary) =
        (𝟙 _ ⊗ₘ (N' ◁ T.boundary)) ≫ tensorμ N _ N' _ := by
      have h := tensorμ_natural (𝟙 N) (𝟙 (S.obj (𝟙_ C))) (𝟙 N') T.boundary
      simp only [id_tensorHom_id] at h
      simp only [id_tensorHom] at h ⊢
      exact h.symm
    have h₃ : μ S (𝟙_ C) (𝟙_ C) ≫ S.map (λ_ (𝟙_ C)).hom ≫ T.boundary = _ := hT
    rw [assoc, assoc, ← MonoidalCategory.whiskerLeft_comp, assoc, h₃]
    simp only [MonoidalPreadditive.whiskerLeft_add, MonoidalCategory.whiskerLeft_comp,
      Preadditive.comp_add]
    rw [reassoc_of% h₁, reassoc_of% h₂, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, comp_id, comp_id, descend_add,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      descend_tensorHom_map, descend_tensorHom_map, ht, hs, leibniz, leibnizLeft, leibnizRight,
      Preadditive.add_comp, Preadditive.comp_add]
    simp only [assoc]

end SatakeTheory.MainEquivalence
