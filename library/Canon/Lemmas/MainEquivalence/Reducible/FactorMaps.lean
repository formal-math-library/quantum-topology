import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Maps from a product, with one factor more

A map `a ⊗ b ⟶ b'` gives a map `a ⊗ (b ⊗ t) ⟶ b' ⊗ t`.  It is natural, also over a monoidal functor
and if the factor `b` splits.

## Main definition and results

* `SatakeTheory.MainEquivalence.mapWithFactor`: the map.
* `SatakeTheory.MainEquivalence.mapWithFactor_functor`: it is natural over a monoidal functor.
* `SatakeTheory.MainEquivalence.mapWithFactor_functor_split`: the same if the factor splits.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {𝒜 𝒜' : Type*} [Category* 𝒜] [MonoidalCategory 𝒜] [Category* 𝒜'] [MonoidalCategory 𝒜']
  {a b b' : 𝒜}

/-- A map from a product, with one factor more. -/
def mapWithFactor (m : a ⊗ b ⟶ b') (t : 𝒜) : a ⊗ (b ⊗ t) ⟶ b' ⊗ t :=
  (α_ a b t).inv ≫ m ▷ t

instance (m : a ⊗ b ⟶ b') (t : 𝒜) [IsIso m] : IsIso (mapWithFactor m t) :=
  inferInstanceAs (IsIso ((α_ a b t).inv ≫ m ▷ t))

theorem mapWithFactor_comp (m : a ⊗ b ⟶ b') {c t M : 𝒜} (β : b' ⟶ c) {θ : t ⟶ t} (h : θ = 𝟙 t)
    (g : c ⊗ t ⟶ M) : mapWithFactor (m ≫ β) t ≫ g = mapWithFactor m t ≫ (β ⊗ₘ θ) ≫ g := by
  rw [h, tensorHom_id, mapWithFactor, mapWithFactor, comp_whiskerRight]
  simp only [Category.assoc]

/-- Maps with one factor more are natural. -/
theorem mapWithFactor_naturality {m : a ⊗ b ⟶ b'} {c c' : 𝒜} {n : a ⊗ c ⟶ c'} {β : b ⟶ c}
    {β' : b' ⟶ c'} (h : a ◁ β ≫ n = m ≫ β') {t s : 𝒜} (θ : t ⟶ s) :
    a ◁ (β ⊗ₘ θ) ≫ mapWithFactor n s = mapWithFactor m t ≫ (β' ⊗ₘ θ) := by
  rw [mapWithFactor, mapWithFactor, Category.assoc, ← tensorHom_id, ← tensorHom_id,
    tensorHom_comp_tensorHom, ← h, ← id_tensorHom, ← id_tensorHom, associator_inv_naturality_assoc,
    tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]

/-- Products of the values of a monoidal functor are associative. -/
theorem map_associator_comp_δ (G : 𝒜' ⥤ 𝒜) [G.Monoidal] {L : 𝒜'} (j : a ⟶ G.obj L) (U W : 𝒜') :
    ((j ▷ _ ≫ μ G L (U ⊗ W)) ≫ G.map (α_ L U W).inv) ≫ δ G (L ⊗ U) W =
      a ◁ δ G U W ≫ mapWithFactor (j ▷ _ ≫ μ G L U) (G.obj W) := by
  have h : G.obj L ◁ δ G U W ≫ (α_ _ _ _).inv ≫ μ G L U ▷ G.obj W =
      μ G L (U ⊗ W) ≫ G.map (α_ L U W).inv ≫ δ G (L ⊗ U) W := by
    rw [← cancel_mono (μ G (L ⊗ U) W), Category.assoc, Category.assoc,
      ← Functor.LaxMonoidal.associativity_inv, ← whiskerLeft_comp_assoc, Functor.Monoidal.δ_μ]
    simp
  rw [mapWithFactor, comp_whiskerRight, ← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc, h]
  simp only [Category.assoc]

section Functor

variable (F : 𝒜' ⥤ 𝒜) [F.LaxMonoidal] {a₁ b₁ b₁' : 𝒜'} {j : a ⟶ F.obj a₁} {φ : b ⟶ F.obj b₁}
  {φ' : b' ⟶ F.obj b₁'} {m : a ⊗ b ⟶ b'} {m₁ : a₁ ⊗ b₁ ⟶ b₁'}
  (h : (j ⊗ₘ φ) ≫ μ F a₁ b₁ ≫ F.map m₁ = m ≫ φ')

include h

/-- **Maps with one factor more** are natural over a monoidal functor. -/
theorem mapWithFactor_functor {t : 𝒜} {t₁ : 𝒜'} (ψ : t ⟶ F.obj t₁) :
    (j ⊗ₘ (φ ⊗ₘ ψ) ≫ μ F b₁ t₁) ≫ μ F a₁ (b₁ ⊗ t₁) ≫ F.map (mapWithFactor m₁ t₁) =
      mapWithFactor m t ≫ (φ' ⊗ₘ ψ) ≫ μ F b₁' t₁ := by
  have h₁ : (j ⊗ₘ (φ ⊗ₘ ψ) ≫ μ F b₁ t₁) = (j ⊗ₘ (φ ⊗ₘ ψ)) ≫ F.obj a₁ ◁ μ F b₁ t₁ := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have h₂ : F.obj a₁ ◁ μ F b₁ t₁ ≫ μ F a₁ (b₁ ⊗ t₁) ≫ F.map (α_ a₁ b₁ t₁).inv =
      (α_ _ _ _).inv ≫ μ F a₁ b₁ ▷ F.obj t₁ ≫ μ F (a₁ ⊗ b₁) t₁ := by
    rw [Functor.LaxMonoidal.associativity_inv]
  rw [h₁, mapWithFactor, mapWithFactor, Functor.map_comp, Category.assoc, Category.assoc,
    reassoc_of% h₂, ← μ_natural_left, associator_inv_naturality_assoc, ← tensorHom_id,
    ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc]
  simp [h]

/-- Maps with one factor more are natural over a monoidal functor, also **if a factor splits**. -/
theorem mapWithFactor_functor_split {b₂ b₂' w : 𝒜} {m₂ : a ⊗ b₂ ⟶ b₂'} {d : b₂ ⟶ b ⊗ w}
    {d' : b₂' ⟶ b' ⊗ w} (h' : m₂ ≫ d' = a ◁ d ≫ mapWithFactor m w) {t : 𝒜} {t₁ : 𝒜'}
    (ψ : w ⊗ t ⟶ F.obj t₁) : (j ⊗ₘ d ▷ t ≫ (α_ b w t).hom ≫ (φ ⊗ₘ ψ) ≫ μ F b₁ t₁) ≫
      μ F a₁ (b₁ ⊗ t₁) ≫ F.map (mapWithFactor m₁ t₁) =
        mapWithFactor m₂ t ≫ d' ▷ t ≫ (α_ b' w t).hom ≫ (φ' ⊗ₘ ψ) ≫ μ F b₁' t₁ := by
  have h₁ : a ◁ (d ▷ t ≫ (α_ b w t).hom) ≫ mapWithFactor m (w ⊗ t) =
      mapWithFactor m₂ t ≫ d' ▷ t ≫ (α_ b' w t).hom := by
    rw [mapWithFactor, mapWithFactor, Category.assoc, ← comp_whiskerRight_assoc, h', mapWithFactor]
    simp
  have e := congrArg (· ≫ (φ' ⊗ₘ ψ) ≫ μ F b₁' t₁) h₁
  simp only [Category.assoc] at e
  rw [← mapWithFactor_functor F h ψ, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.assoc] at e
  exact e

end Functor

end SatakeTheory.MainEquivalence

end
