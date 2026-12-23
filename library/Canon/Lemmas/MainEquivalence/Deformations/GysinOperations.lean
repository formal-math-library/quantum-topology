import Canon.Lemmas.MainEquivalence.Deformations.GysinMaps

/-!
# Operations with Gysin maps

Gysin maps are natural, and sums of Gysin maps are Gysin maps.  A Gysin map on one factor of a
tensor product is a Gysin map, too.

## Main results

* `SatakeTheory.MainEquivalence.IsGysinMap.comp`: Gysin maps are natural.
* `SatakeTheory.MainEquivalence.IsGysinMap.unique`: they are determined by the maps on the diagonal.
* `SatakeTheory.MainEquivalence.IsGysinMap.leibnizRight`,
  `SatakeTheory.MainEquivalence.IsGysinMap.leibnizLeft`: Gysin maps on one factor.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence.IsGysinMap

variable {S S' : Type*} [Category* S] [Category* S'] [MonoidalCategory S] [MonoidalCategory S']

section

variable {P : S ⥤ S'} {Δ : S' ⥤ S} [Δ.Monoidal] {s : ∀ M, Δ.obj (P.obj M) ⟶ M} {G B : S'} {ℓ N : S}
  {τ : 𝟙_ S' ⟶ G} {i : Δ.obj G ⟶ ℓ} {l : Δ.obj B ⟶ N ⊗ ℓ} {M M' : S} {ω : M ⟶ M' ⊗ N}
  {d : P.obj M ⟶ P.obj M' ⊗ B}

/-- **Gysin maps are natural.** -/
theorem comp (hs : ∀ {M M' : S} (f : M ⟶ M'), Δ.map (P.map f) ≫ s M' = s M ≫ f)
    (h : IsGysinMap s τ i l ω d) {M₁ M₁' : S} (f : M₁ ⟶ M) (g : M' ⟶ M₁') :
    IsGysinMap s τ i l (f ≫ ω ≫ g ▷ N) (P.map f ≫ d ≫ P.map g ▷ B) := by
  obtain ⟨x, rfl, hx⟩ := h
  refine ⟨P.map f ▷ G ≫ x ≫ P.map g ▷ B, ?_, ?_⟩
  · rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
    simp only [assoc]
  · have h₁ : Δ.map (P.map g) ▷ Δ.obj B ≫ (s M₁' ⊗ₘ l) = (s M' ⊗ₘ l) ≫ g ▷ (N ⊗ ℓ) := by
      rw [whiskerRight_comp_tensorHom, hs, tensorHom_comp_whiskerRight]
    have h₂ : Δ.map (P.map f) ▷ Δ.obj G ≫ (s M ⊗ₘ i) = (s M₁ ⊗ₘ i) ≫ f ▷ ℓ := by
      rw [whiskerRight_comp_tensorHom, hs, tensorHom_comp_whiskerRight]
    simp only [Functor.map_comp, assoc, comp_whiskerRight]
    rw [← μ_natural_left_assoc, ← δ_natural_left_assoc, h₁, reassoc_of% hx, reassoc_of% h₂,
      associator_naturality_left]

/-- Change of the coefficients. -/
theorem comp_whiskerLeft (h : IsGysinMap s τ i l ω d) {B₁ : S'} {N₁ : S} {l₁ : Δ.obj B₁ ⟶ N₁ ⊗ ℓ}
    (b : B ⟶ B₁) (n : N ⟶ N₁) (hb : Δ.map b ≫ l₁ = l ≫ n ▷ ℓ) :
    IsGysinMap s τ i l₁ (ω ≫ M' ◁ n) (d ≫ P.obj M' ◁ b) := by
  obtain ⟨x, rfl, hx⟩ := h
  refine ⟨x ≫ P.obj M' ◁ b, by simp only [assoc], ?_⟩
  have h₁ : Δ.obj (P.obj M') ◁ Δ.map b ≫ (s M' ⊗ₘ l₁) = (s M' ⊗ₘ l) ≫ M' ◁ n ▷ ℓ := by
    rw [whiskerLeft_comp_tensorHom, hb, tensorHom_comp_whiskerLeft]
  rw [Functor.map_comp, assoc, ← δ_natural_right_assoc, h₁, reassoc_of% hx, comp_whiskerRight,
    assoc, associator_naturality_middle]

/-- A Gysin map is known from the map on the diagonal, if maps from the source are seen there. -/
theorem unique [∀ M, IsIso (s M)] [IsIso l]
    (hΔ : Function.Injective (Δ.map : (P.obj M ⊗ G ⟶ P.obj M' ⊗ B) → _))
    (h : IsGysinMap s τ i l ω d) {d' : P.obj M ⟶ P.obj M' ⊗ B} (h' : IsGysinMap s τ i l ω d') :
    d = d' := by
  obtain ⟨x, rfl, hx⟩ := h
  obtain ⟨y, rfl, hy⟩ := h'
  have : x = y := hΔ ((cancel_epi (μ Δ _ _)).1 ((cancel_mono (δ Δ _ _ ≫ (s M' ⊗ₘ l))).1
    (by simpa only [assoc] using hx.trans hy.symm)))
  rw [this]

variable [Preadditive S] [Preadditive S'] [MonoidalPreadditive S] [Δ.Additive]

theorem zero : IsGysinMap s τ i l (0 : M ⟶ M' ⊗ N) (0 : P.obj M ⟶ P.obj M' ⊗ B) :=
  ⟨0, by simp, by simp⟩

theorem add (h : IsGysinMap s τ i l ω d) {ω' : M ⟶ M' ⊗ N} {d' : P.obj M ⟶ P.obj M' ⊗ B}
    (h' : IsGysinMap s τ i l ω' d') : IsGysinMap s τ i l (ω + ω') (d + d') := by
  obtain ⟨x, rfl, hx⟩ := h
  obtain ⟨y, rfl, hy⟩ := h'
  refine ⟨x + y, by simp, ?_⟩
  simp only [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add,
    MonoidalPreadditive.add_whiskerRight, hx, hy]

theorem neg (h : IsGysinMap s τ i l ω d) : IsGysinMap s τ i l (-ω) (-d) := by
  obtain ⟨x, rfl, hx⟩ := h
  refine ⟨-x, by simp, ?_⟩
  have : (-ω) ▷ ℓ = -(ω ▷ ℓ) := (tensorRight ℓ).map_neg
  simp only [Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, hx, this]

end

variable [BraidedCategory S] [BraidedCategory S'] {P : S ⥤ S'} [P.Braided] {Δ : S' ⥤ S}
  [Δ.Braided] {s : P ⋙ Δ ⟶ 𝟭 S} [NatTrans.IsMonoidal s] {G B : S'} {ℓ N : S} {τ : 𝟙_ S' ⟶ G}
  {i : Δ.obj G ⟶ ℓ} {l : Δ.obj B ⟶ N ⊗ ℓ} {M M' : S} {ω : M ⟶ M' ⊗ N}
  {d : P.obj M ⟶ P.obj M' ⊗ B}

/-- **Gysin maps on the second of two factors.** -/
theorem leibnizRight (h : IsGysinMap (fun M => s.app M) τ i l ω d) (V : S) :
    IsGysinMap (fun M => s.app M) τ i l (MainEquivalence.leibnizRight (𝟙 V) ω)
      (δ P V M ≫ MainEquivalence.leibnizRight (𝟙 _) d ≫ μ P V M' ▷ B) := by
  obtain ⟨x, rfl, hx⟩ := h
  refine ⟨δ P V M ▷ G ≫ (α_ _ _ _).hom ≫ P.obj V ◁ x ≫ (α_ _ _ _).inv ≫ μ P V M' ▷ B, ?_, ?_⟩
  · rw [leibnizRight_id, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc,
      rightUnitor_tensor_inv]
    simp only [tensor_whiskerLeft, MonoidalCategory.whiskerLeft_comp, assoc, Iso.inv_hom_id_assoc]
  · have h₁ : Δ.map (δ P V M) ≫ δ Δ _ _ ≫ (s.app V ⊗ₘ s.app M) = s.app (V ⊗ M) := by
      have h := NatTrans.IsMonoidal.tensor (τ := s) V M
      simp only [Functor.comp_obj, comp_μ, Functor.id_obj, assoc, id_μ, comp_id] at h
      rw [← h, Functor.Monoidal.δ_μ_assoc, ← Δ.map_comp_assoc, Functor.Monoidal.δ_μ]
      simp
    have h₂ := NatTrans.IsMonoidal.tensor (τ := s) V M'
    simp only [Functor.comp_obj, comp_μ, Functor.id_obj, assoc, id_μ, comp_id] at h₂
    have h₃ : μ Δ (P.obj V ⊗ P.obj M) G ≫ Δ.map ((α_ _ _ _).hom ≫ P.obj V ◁ x ≫ (α_ _ _ _).inv) ≫
        δ Δ (P.obj V ⊗ P.obj M') B = δ Δ _ _ ▷ _ ≫ (α_ _ _ _).hom ≫
          _ ◁ (μ Δ _ _ ≫ Δ.map x ≫ δ Δ _ _) ≫ (α_ _ _ _).inv ≫ μ Δ _ _ ▷ _ := by
      rw [← cancel_epi (μ Δ _ _ ▷ _), ← cancel_mono (δ Δ _ _ ▷ _)]
      simp only [Functor.map_comp, assoc, MonoidalCategory.whiskerLeft_comp,
        Functor.LaxMonoidal.associativity_assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc,
        Functor.Monoidal.whiskerRight_μ_δ]
      rw [← Functor.OplaxMonoidal.associativity_inv, ← δ_natural_right_assoc,
        Functor.Monoidal.μ_δ_assoc]
      simp
    have h₄ : Δ.map (δ P V M) ▷ Δ.obj G ≫ δ Δ _ _ ▷ _ ≫ ((s.app V ⊗ₘ s.app M) ⊗ₘ i) =
        s.app (V ⊗ M) ⊗ₘ i := by
      rw [whiskerRight_comp_tensorHom, whiskerRight_comp_tensorHom, h₁]
    rw [leibnizRight_id]
    simp only [Functor.map_comp, assoc] at h₃ hx ⊢
    rw [← μ_natural_left_assoc, ← δ_natural_left_assoc, reassoc_of% h₃,
      whiskerRight_comp_tensorHom, whiskerRight_comp_tensorHom, h₂, ← associator_inv_naturality,
      whiskerLeft_comp_tensorHom_assoc]
    simp only [assoc]
    rw [hx, ← tensorHom_comp_whiskerLeft_assoc, ← associator_naturality_assoc, reassoc_of% h₄]
    simp

/-- **Gysin maps on the first of two factors.** -/
theorem leibnizLeft (h : IsGysinMap (fun M => s.app M) τ i l ω d) (V : S) :
    IsGysinMap (fun M => s.app M) τ i l (MainEquivalence.leibnizLeft ω (𝟙 V))
      (δ P M V ≫ MainEquivalence.leibnizLeft d (𝟙 _) ≫ μ P M' V ▷ B) := by
  have := (h.leibnizRight V).comp (fun f => s.naturality f) (β_ M V).hom (β_ M' V).inv
  rw [leibnizLeft_id_eq, leibnizLeft_id_eq]
  have e : P.map (β_ M' V).inv = δ P V M' ≫ (β_ _ _).inv ≫ μ P M' V := by
    rw [← cancel_epi (P.map (β_ M' V).hom), ← P.map_comp, Iso.hom_inv_id, Functor.map_braiding]
    simp
  convert this using 1
  rw [e, Functor.map_braiding]
  simp only [assoc, Functor.Monoidal.μ_δ_assoc, comp_whiskerRight,
    Functor.Monoidal.whiskerRight_μ_δ_assoc]

end SatakeTheory.MainEquivalence.IsGysinMap
