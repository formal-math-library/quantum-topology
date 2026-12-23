import Canon.Lemmas.MainEquivalence.Deformations.IntegralFactors

/-!
# Operators on tensor products with an integral

Let `N` be the integral over the base of an object `M` with an operator `b₁`, which gives an
operator `g` on `N`.  Let `b` be an operator on an object `Y` of the base.  By the Leibniz rule they
give an operator on `N ⊗ Y`.  If `b₁` and `b` are integrals over the fibres of maps `x₁` and `x₂`
with coefficients, then this operator factors through the integral of the map that the Leibniz rule
gives for `x₁` and `x₂`.

## Main results

* `SatakeTheory.MainEquivalence.exists_integratesTo`: integrals over the fibres exist.
* `SatakeTheory.MainEquivalence.exists_comp_leibniz`
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

section Existence

variable {D E : Type*} [Category* D] [Category* E] [MonoidalCategory D] [MonoidalCategory E]
  {R : D ⥤ E} [R.Monoidal] {H ℓ : D} {h : 𝟙_ E ⟶ R.obj H} {c : ℓ ⟶ H} {L : E} {T : D}
  {u : L ⟶ R.obj (T ⊗ ℓ)}

/-- **Integrals over the fibres exist** if `h` is the map to the homology of the fibres. -/
theorem exists_integratesTo [(tensorRight ℓ).Full]
    (hR : ∀ M, R.IsUniversalArrowTo ((ρ_ (R.obj M)).inv ≫ R.obj M ◁ h ≫ μ R M H)) {M M' : D}
    (a : R.obj M ⟶ R.obj M' ⊗ L) : ∃ b : M ⟶ M' ⊗ T, IntegratesTo R h c u a b := by
  obtain ⟨x, hx⟩ := (hR M (M' ⊗ T ⊗ ℓ)).2 (a ≫ R.obj M' ◁ u ≫ μ R M' (T ⊗ ℓ))
  obtain ⟨b, hb⟩ := (tensorRight ℓ).map_surjective (M ◁ c ≫ x ≫ (α_ M' T ℓ).inv)
  replace hb : b ▷ ℓ = M ◁ c ≫ x ≫ (α_ M' T ℓ).inv := hb
  exact ⟨b, x, by simpa using hx, by simp [hb]⟩

end Existence

section Transport

variable {S S' D E : Type*} [Category* S] [Category* S'] [Category* D] [Category* E]
  [MonoidalCategory S'] [MonoidalCategory D] [MonoidalCategory E] {P : S ⥤ S'} {Q : S ⥤ D}
  {K : S' ⥤ E} [K.Monoidal] {R : D ⥤ E} [R.Monoidal] {e : P ⋙ K ≅ Q ⋙ R} {H ℓ T : D}
  {h : 𝟙_ E ⟶ R.obj H} {c : ℓ ⟶ H} {C : S'} {u : K.obj C ⟶ R.obj (T ⊗ ℓ)}

/-- The integral of a transported map is an integral of the map. -/
theorem IntegratesTo.of_transportedOperator {B : S} {d : P.obj B ⟶ P.obj B ⊗ C} {M : D}
    {b : M ⟶ M ⊗ T} (j : Q.obj B ≅ M)
    (hb : IntegratesTo R h c u (transportedOperator e (𝟙 _) d) (j.hom ≫ b ≫ j.inv ▷ _)) :
    IntegratesTo R h c u ((e.app B ≪≫ R.mapIso j).inv ≫ (K.map d ≫ δ K _ _) ≫
      (e.app B ≪≫ R.mapIso j).hom ▷ _) b := by
  have h₁ := hb.comp j.inv j.hom
  have h₂ : j.inv ≫ (j.hom ≫ b ≫ j.inv ▷ _) ≫ j.hom ▷ T = b := by
    simp only [assoc, Iso.inv_hom_id_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
      comp_id]
  rw [h₂] at h₁
  convert h₁ using 1
  simp [transportedOperator]

end Transport

section Arrows

variable {A D : Type*} [Category* A] [Category* D] [MonoidalCategory A] [MonoidalCategory D]
  {Q : A ⥤ D} [Q.Monoidal]

/-- Universal arrows, tensored with two inverse images. -/
theorem isUniversalArrowTo_whiskerRight_whiskerRight {M : D} {N : A} {η : M ⟶ Q.obj N}
    (hη : ∀ K, Q.IsUniversalArrowTo (η ▷ Q.obj K ≫ μ Q N K)) (Y K : A) :
    Q.IsUniversalArrowTo ((η ▷ Q.obj Y ≫ μ Q N Y) ▷ Q.obj K ≫ μ Q (N ⊗ Y) K) := by
  have h : (η ▷ Q.obj Y ≫ μ Q N Y) ▷ Q.obj K ≫ μ Q (N ⊗ Y) K =
      ((α_ _ _ _).hom ≫ M ◁ μ Q Y K) ≫ (η ▷ Q.obj (Y ⊗ K) ≫ μ Q N (Y ⊗ K)) ≫
        Q.map (α_ _ _ _).inv := by
    rw [← cancel_mono (Q.map (α_ N Y K).hom)]
    simp only [comp_whiskerRight, assoc, ← Q.map_comp, Iso.inv_hom_id, Q.map_id, comp_id]
    rw [Functor.LaxMonoidal.associativity, whisker_exchange_assoc, associator_naturality_left_assoc]
  rw [h]
  exact (Functor.IsUniversalArrowTo.precomp_iff _ _).2
    ((Functor.IsUniversalArrowTo.postcomp_iff _ _).2 (hη _))

end Arrows

variable {A D E : Type*} [Category* A] [Category* D] [Category* E] [MonoidalCategory A]
  [MonoidalCategory D] [MonoidalCategory E] [BraidedCategory A] [BraidedCategory D]
  [BraidedCategory E] [Preadditive A] [Preadditive D] {Q : A ⥤ D} [Q.Braided] [Q.Additive]

/-- The operators on an integral `N` and on `Y` give one on `N ⊗ Y`. -/
theorem comp_withCoefficients_leibniz {M : D} {N Y T : A} {η : M ⟶ Q.obj N} {g : N ⟶ N ⊗ T}
    {b₁ : M ⟶ M ⊗ Q.obj T} (hg : η ≫ withCoefficients Q g (𝟙 _) = b₁ ≫ η ▷ _) (b : Y ⟶ Y ⊗ T) :
    (η ▷ Q.obj Y ≫ μ Q N Y) ≫ withCoefficients Q (leibniz (𝟙 _) g (𝟙 _) b) (𝟙 _) =
      leibniz (𝟙 _) b₁ (𝟙 _) (Q.map b ≫ δ Q Y T) ≫ (η ▷ Q.obj Y ≫ μ Q N Y) ▷ _ := by
  have h₁ : withCoefficients Q (leibniz (𝟙 N) g (𝟙 Y) b) (𝟙 _) = δ Q N Y ≫
      leibniz (𝟙 _) (withCoefficients Q g (𝟙 _)) (𝟙 _) (withCoefficients Q b (𝟙 _)) ≫
        μ Q N Y ▷ _ := by
    have h₂ := withCoefficients_leibnizLeft Q g (𝟙 Y) (𝟙 (Q.obj T))
    have h₃ := withCoefficients_leibnizRight Q (𝟙 N) b (𝟙 (Q.obj T))
    rw [Q.map_id] at h₂ h₃
    rw [leibniz, leibniz, Preadditive.add_comp, Preadditive.comp_add, ← h₂, ← h₃, withCoefficients,
      Q.map_add, Preadditive.add_comp]
    rfl
  have h₂ := leibniz_comp_tensorHom (𝟙 M) b₁ (𝟙 (Q.obj Y)) (Q.map b ≫ δ Q Y T) η (𝟙 _)
  rw [← hg, id_comp, id_comp, id_whiskerRight, comp_id, tensorHom_id] at h₂
  rw [h₁, assoc, Functor.Monoidal.μ_δ_assoc, comp_whiskerRight, reassoc_of% h₂, ← assoc]
  congr 1
  rw [leibniz, leibniz, Preadditive.comp_add]
  simp only [leibnizLeft, leibnizRight, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, id_comp,
    withCoefficients, comp_id, MonoidalCategory.whiskerLeft_id]

variable [Preadditive E] [MonoidalPreadditive D] {R : D ⥤ E} [R.Braided] [R.Additive] {H : D}
  {ℓ T : A} {h : 𝟙_ E ⟶ R.obj H} {c : Q.obj ℓ ⟶ H} {L : E} {u : L ⟶ R.obj (Q.obj T ⊗ Q.obj ℓ)}

/-- **Operators on tensor products with an integral** factor through integrals of the maps that the
Leibniz rule gives. -/
theorem exists_comp_leibniz
    (hR : ∀ M, R.IsUniversalArrowTo ((ρ_ (R.obj M)).inv ≫ R.obj M ◁ h ≫ μ R M H)) {M : D}
    {N Y F Z : A} {B₁ B₂ : E} (i₁ : B₁ ≅ R.obj M) (i₂ : B₂ ≅ R.obj (Q.obj Y)) {x₁ : B₁ ⟶ B₁ ⊗ L}
    {x₂ : B₂ ⟶ B₂ ⊗ L} {b₁ : M ⟶ M ⊗ Q.obj T} {b : Y ⟶ Y ⊗ T}
    (h₁ : IntegratesTo R h c u (i₁.inv ≫ x₁ ≫ i₁.hom ▷ L) b₁)
    (h₂ : IntegratesTo R h c u (i₂.inv ≫ x₂ ≫ i₂.hom ▷ L) (Q.map b ≫ δ Q Y T)) {η : M ⟶ Q.obj N}
    (hη : ∀ K, Q.IsUniversalArrowTo (η ▷ Q.obj K ≫ μ Q N K)) {g : N ⟶ N ⊗ T}
    (hg : η ≫ withCoefficients Q g (𝟙 _) = b₁ ≫ η ▷ _) {G : A ⥤ E} (f : Q ⋙ R ≅ G)
    {ζ : B₁ ⊗ B₂ ⟶ G.obj F} {ζ' : (B₁ ⊗ B₂) ⊗ L ⟶ G.obj Z} (hζ' : G.IsUniversalArrowTo ζ')
    {φ : F ⟶ Z} (hφ : ζ ≫ G.map φ = leibniz (𝟙 _) x₁ (𝟙 _) x₂ ≫ ζ') :
    ∃ (p : (N ⊗ Y) ⊗ ℓ ⟶ F) (p' : Z ⟶ (N ⊗ Y) ⊗ T ⊗ ℓ),
      p ≫ φ ≫ p' = leibniz (𝟙 N) g (𝟙 Y) b ▷ ℓ ≫ (α_ _ _ _).hom := by
  have h₃ := h₁.leibniz h₂
  have h₄ := leibniz_conj x₁ x₂ i₁.symm i₂.symm
  simp only [Iso.symm_hom, Iso.symm_inv] at h₄
  rw [h₄] at h₃
  refine h₃.exists_comp hR (isUniversalArrowTo_whiskerRight_whiskerRight hη Y ℓ)
    (comp_withCoefficients_leibniz hg b)
    (ζ := δ R _ _ ≫ (i₁.inv ⊗ₘ i₂.inv) ≫ ζ ≫ f.inv.app F)
    (ζ' := (δ R _ _ ≫ (i₁.inv ⊗ₘ i₂.inv)) ▷ L ≫ ζ' ≫ f.inv.app Z) ?_ (φ := φ) ?_
  · exact (Functor.IsUniversalArrowTo.precomp_iff _ _).2
      ((Functor.IsUniversalArrowTo.comp_iso_iff f.symm ζ').2 hζ')
  · have h₅ := f.inv.naturality φ
    simp only [Functor.comp_map] at h₅
    have h₆ : (i₁.hom ⊗ₘ i₂.hom) ▷ L ≫ μ R _ _ ▷ L ≫ (δ R _ _ ≫ (i₁.inv ⊗ₘ i₂.inv)) ▷ L = 𝟙 _ := by
      rw [← comp_whiskerRight, ← comp_whiskerRight, Functor.Monoidal.μ_δ_assoc,
        tensorHom_comp_tensorHom, i₁.hom_inv_id, i₂.hom_inv_id, id_tensorHom_id, id_whiskerRight]
    simp only [assoc, ← h₅]
    rw [reassoc_of% hφ, reassoc_of% h₆]

end SatakeTheory.MainEquivalence
