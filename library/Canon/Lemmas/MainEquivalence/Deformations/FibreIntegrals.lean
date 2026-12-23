import Canon.Lemmas.MainEquivalence.Deformations.LeibnizIdentity
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Integrals over the fibres of operators with coefficients

Let `R` be a monoidal functor as inverse image along a projection with compact fibres, and
`h : 𝟙 ⟶ R H` the universal map to an inverse image, so that `H` is the homology of the fibres. For
a class `c : ℓ ⟶ H` each map `R M ⟶ R Z` has an integral `M ⊗ ℓ ⟶ Z`. So a map `R M ⟶ R M' ⊗ L` has
an operator `M ⟶ M' ⊗ T` as its integral, for the coefficients `L` and `T` related by a map
`u : L ⟶ R (T ⊗ ℓ)`. Integrals obey the Leibniz rule and change base.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsFibreIntegral`: integrals of maps.
* `SatakeTheory.MainEquivalence.IntegratesTo`: integrals of maps with coefficients.
* `SatakeTheory.MainEquivalence.IntegratesTo.leibniz`: the Leibniz rule.
* `SatakeTheory.MainEquivalence.IntegratesTo.baseChange`
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

section Identity

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] {L M M' N : C}

/-- A map with coefficients on the first factor, next to an identity. -/
theorem leibnizLeft_id_eq (x : M ⟶ M' ⊗ L) : leibnizLeft x (𝟙 N) =
    (β_ M N).hom ≫ leibnizRight (𝟙 N) x ≫ (β_ M' N).inv ▷ L := by
  have : tensorμ M' L N (𝟙_ C) ≫ (M' ⊗ N) ◁ (ρ_ L).hom = (M' ⊗ L) ◁ (ρ_ N).hom ≫
      (β_ _ _).hom ≫ (α_ _ _ _).inv ≫ (β_ M' N).inv ▷ L := by
    rw [BraidedCategory.braiding_tensor_left_hom, tensorμ]
    simp
  rw [leibnizRight_id, leibnizLeft, this, id_comp, tensorHom_def, assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    id_comp, ← assoc (x ▷ N), BraidedCategory.braiding_naturality_left]
  simp

end Identity

variable {D E : Type*} [Category* D] [Category* E] [MonoidalCategory D] [MonoidalCategory E]

section Definitions

variable (R : D ⥤ E) [R.Monoidal] {H ℓ : D} (h : 𝟙_ E ⟶ R.obj H) (c : ℓ ⟶ H)

/-- **The integral over the fibres** of a map between inverse images. -/
def IsFibreIntegral {M Z : D} (a : R.obj M ⟶ R.obj Z) (b : M ⊗ ℓ ⟶ Z) : Prop :=
  ∃ x : M ⊗ H ⟶ Z, (ρ_ _).inv ≫ R.obj M ◁ h ≫ μ R M H ≫ R.map x = a ∧ M ◁ c ≫ x = b

/-- The operator `b` is **the integral over the fibres** of the map `a` with coefficients. -/
def IntegratesTo {L : E} {T : D} (u : L ⟶ R.obj (T ⊗ ℓ)) {M M' : D} (a : R.obj M ⟶ R.obj M' ⊗ L)
    (b : M ⟶ M' ⊗ T) : Prop :=
  IsFibreIntegral R h c (a ≫ R.obj M' ◁ u ≫ μ R M' (T ⊗ ℓ)) (b ▷ ℓ ≫ (α_ M' T ℓ).hom)

end Definitions

variable {R : D ⥤ E} [R.Monoidal] {H ℓ : D} {h : 𝟙_ E ⟶ R.obj H} {c : ℓ ⟶ H}

/-- Integrals are natural. -/
theorem IsFibreIntegral.comp {M M' Z Z' : D} {a : R.obj M ⟶ R.obj Z} {b : M ⊗ ℓ ⟶ Z}
    (hab : IsFibreIntegral R h c a b) (m : M' ⟶ M) (z : Z ⟶ Z') :
    IsFibreIntegral R h c (R.map m ≫ a ≫ R.map z) (m ▷ ℓ ≫ b ≫ z) := by
  obtain ⟨x, rfl, rfl⟩ := hab
  refine ⟨m ▷ H ≫ x ≫ z, ?_, ?_⟩
  · simp only [Functor.map_comp, assoc]
    rw [← μ_natural_left_assoc, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
  · rw [whisker_exchange_assoc, assoc]

/-- Integrals are linear. -/
theorem IsFibreIntegral.whiskerLeft {M Z : D} {a : R.obj M ⟶ R.obj Z} {b : M ⊗ ℓ ⟶ Z}
    (hab : IsFibreIntegral R h c a b) (K : D) :
    IsFibreIntegral R h c (δ R K M ≫ R.obj K ◁ a ≫ μ R K Z) ((α_ K M ℓ).hom ≫ K ◁ b) := by
  obtain ⟨x, rfl, rfl⟩ := hab
  refine ⟨(α_ K M H).hom ≫ K ◁ x, ?_, ?_⟩
  · rw [← cancel_epi (μ R K M), Functor.Monoidal.μ_δ_assoc, Functor.map_comp,
      rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      Functor.LaxMonoidal.associativity_assoc, ← μ_natural_right, rightUnitor_tensor_inv]
    simp only [tensor_whiskerLeft, MonoidalCategory.whiskerLeft_comp, assoc, Iso.inv_hom_id_assoc]
  · simp

variable {L : E} {T : D} {u : L ⟶ R.obj (T ⊗ ℓ)}

/-- Integrals of maps with coefficients are natural. -/
theorem IntegratesTo.comp {M M' M₁ M₁' : D} {a : R.obj M ⟶ R.obj M' ⊗ L} {b : M ⟶ M' ⊗ T}
    (hab : IntegratesTo R h c u a b) (m : M₁ ⟶ M) (m' : M' ⟶ M₁') :
    IntegratesTo R h c u (R.map m ≫ a ≫ R.map m' ▷ L) (m ≫ b ≫ m' ▷ T) := by
  have := IsFibreIntegral.comp hab m (m' ▷ (T ⊗ ℓ))
  unfold IntegratesTo
  convert this using 1
  · simp only [assoc]
    rw [← μ_natural_left, whisker_exchange_assoc]
  · simp

section Preadditive

variable [Preadditive D] [Preadditive E] [MonoidalPreadditive D] [R.Additive]

/-- The integral of zero. -/
theorem integratesTo_zero (M M' : D) :
    IntegratesTo R h c u (0 : R.obj M ⟶ R.obj M' ⊗ L) (0 : M ⟶ M' ⊗ T) :=
  ⟨0, by simp, by simp⟩

/-- The integral of a sum. -/
theorem IntegratesTo.add {M M' : D} {a a' : R.obj M ⟶ R.obj M' ⊗ L} {b b' : M ⟶ M' ⊗ T}
    (hab : IntegratesTo R h c u a b) (hab' : IntegratesTo R h c u a' b') :
    IntegratesTo R h c u (a + a') (b + b') := by
  obtain ⟨x, h₁, h₂⟩ := hab
  obtain ⟨x', h₁', h₂'⟩ := hab'
  refine ⟨x + x', ?_, ?_⟩
  · simp only [R.map_add, Preadditive.comp_add, Preadditive.add_comp, h₁, h₁']
  · rw [Preadditive.comp_add, h₂, h₂', MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]

end Preadditive

section Leibniz

variable [BraidedCategory D] [BraidedCategory E]

/-- The integral of a map on the second factor. -/
theorem IntegratesTo.leibnizRight {N N' : D} {a : R.obj N ⟶ R.obj N' ⊗ L} {b : N ⟶ N' ⊗ T}
    (hab : IntegratesTo R h c u a b) (K : D) : IntegratesTo R h c u
      (δ R K N ≫ leibnizRight (𝟙 _) a ≫ μ R K N' ▷ L) (leibnizRight (𝟙 K) b) := by
  have := IsFibreIntegral.comp (IsFibreIntegral.whiskerLeft hab K) (𝟙 _) (α_ K N' (T ⊗ ℓ)).inv
  unfold IntegratesTo
  convert this using 1
  · rw [leibnizRight_id]
    simp only [assoc]
    rw [← whisker_exchange_assoc]
    simp
  · simp [leibnizRight_id]

end Leibniz

section Leibniz

variable [BraidedCategory D] [BraidedCategory E] {R : D ⥤ E} [R.Braided] {h : 𝟙_ E ⟶ R.obj H}
  {u : L ⟶ R.obj (T ⊗ ℓ)}

/-- The integral of a map on the first factor. -/
theorem IntegratesTo.leibnizLeft {M M' : D} {a : R.obj M ⟶ R.obj M' ⊗ L} {b : M ⟶ M' ⊗ T}
    (hab : IntegratesTo R h c u a b) (K : D) : IntegratesTo R h c u
      (δ R M K ≫ leibnizLeft a (𝟙 _) ≫ μ R M' K ▷ L) (leibnizLeft b (𝟙 K)) := by
  have := (hab.leibnizRight K).comp (β_ M K).hom (β_ M' K).inv
  rw [leibnizLeft_id_eq, leibnizLeft_id_eq]
  have e : R.map (β_ M' K).inv = δ R K M' ≫ (β_ _ _).inv ≫ μ R M' K := by
    rw [← cancel_epi (R.map (β_ M' K).hom), ← R.map_comp, Iso.hom_inv_id, Functor.map_braiding]
    simp
  convert this using 1
  rw [e, Functor.map_braiding]
  simp only [assoc, Functor.Monoidal.μ_δ_assoc, comp_whiskerRight,
    Functor.Monoidal.whiskerRight_μ_δ_assoc]

/-- **The Leibniz rule** for integrals over the fibres. -/
theorem IntegratesTo.leibniz [Preadditive D] [Preadditive E] [MonoidalPreadditive D] [R.Additive]
    {M N : D} {a : R.obj M ⟶ R.obj M ⊗ L} {b : M ⟶ M ⊗ T} {a' : R.obj N ⟶ R.obj N ⊗ L}
    {b' : N ⟶ N ⊗ T} (hab : IntegratesTo R h c u a b) (hab' : IntegratesTo R h c u a' b') :
    IntegratesTo R h c u (δ R M N ≫ leibniz (𝟙 _) a (𝟙 _) a' ≫ μ R M N ▷ L)
      (leibniz (𝟙 M) b (𝟙 N) b') := by
  have := (hab.leibnizLeft N).add (hab'.leibnizRight M)
  rwa [← Preadditive.comp_add, ← Preadditive.add_comp] at this

end Leibniz

section BaseChange

variable {D' E' : Type*} [Category* D'] [Category* E'] [MonoidalCategory D'] [MonoidalCategory E']
  {R' : D' ⥤ E'} [R'.Monoidal] {U : D ⥤ D'} [U.Monoidal] {U' : E ⥤ E'} [U'.Monoidal]
  (e : U ⋙ R' ≅ R ⋙ U') [NatTrans.IsMonoidal e.hom] {h' : 𝟙_ E' ⟶ R'.obj (U.obj H)}
  (hh : h' ≫ e.hom.app H = ε U' ≫ U'.map h)

include hh

/-- **Integrals change base.** -/
theorem IsFibreIntegral.baseChange {M Z : D} {a : R.obj M ⟶ R.obj Z} {b : M ⊗ ℓ ⟶ Z}
    (hab : IsFibreIntegral R h c a b) : IsFibreIntegral R' h' (U.map c)
      (e.hom.app M ≫ U'.map a ≫ e.inv.app Z) (μ U M ℓ ≫ U.map b) := by
  obtain ⟨x, rfl, rfl⟩ := hab
  refine ⟨μ U M H ≫ U.map x, ?_, ?_⟩
  · rw [← cancel_mono (e.hom.app Z)]
    have h₁ := e.hom.naturality x
    have h₂ := NatTrans.IsMonoidal.tensor (τ := e.hom) M H
    simp only [Functor.comp_obj, Functor.comp_map, comp_μ, assoc] at h₁ h₂
    simp only [assoc, Iso.inv_hom_id_app, R'.map_comp, U'.map_comp]
    rw [h₁, reassoc_of% h₂, whiskerLeft_comp_tensorHom_assoc, hh, tensorHom_def_assoc,
      ← rightUnitor_inv_naturality_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      μ_natural_right_assoc, Functor.Monoidal.map_rightUnitor_inv]
    simp
  · simp

/-- **Integrals of maps with coefficients change base.** -/
theorem IntegratesTo.baseChange {M M' : D} {a : R.obj M ⟶ R.obj M' ⊗ L} {b : M ⟶ M' ⊗ T}
    (hab : IntegratesTo R h c u a b) {L' : E'} {l : U'.obj L ⟶ L'}
    {u' : L' ⟶ R'.obj (U.obj T ⊗ U.obj ℓ)}
    (hu : l ≫ u' = U'.map u ≫ e.inv.app (T ⊗ ℓ) ≫ R'.map (δ U T ℓ)) :
    IntegratesTo R' h' (U.map c) u' (e.hom.app M ≫ U'.map a ≫ δ U' _ L ≫ (e.inv.app M' ⊗ₘ l))
      (U.map b ≫ δ U M' T) := by
  have h₁ := (IsFibreIntegral.baseChange e hh hab).comp (𝟙 _)
    (δ U M' (T ⊗ ℓ) ≫ U.obj M' ◁ δ U T ℓ)
  unfold IntegratesTo
  convert h₁ using 1
  · have h₂ := NatTrans.IsMonoidal.tensor (τ := e.inv) M' (T ⊗ ℓ)
    simp only [comp_μ, assoc] at h₂
    have h₃ : δ U' (R.obj M') L ≫ (e.inv.app M' ⊗ₘ l) ≫ R'.obj (U.obj M') ◁ u' ≫ μ R' _ _ =
        U'.map (R.obj M' ◁ u) ≫ U'.map (μ R M' (T ⊗ ℓ)) ≫ e.inv.app (M' ⊗ T ⊗ ℓ) ≫
          R'.map (δ U M' (T ⊗ ℓ)) ≫ R'.map (U.obj M' ◁ δ U T ℓ) := by
      have h₄ : (e.inv.app M' ⊗ₘ l) ≫ R'.obj (U.obj M') ◁ u' = e.inv.app M' ⊗ₘ (l ≫ u') :=
        tensorHom_comp_whiskerLeft _ _ _
      have h₅ : U'.obj (R.obj M') ◁ U'.map u ≫ (e.inv.app M' ⊗ₘ e.inv.app (T ⊗ ℓ)) =
        e.inv.app M' ⊗ₘ (U'.map u ≫ e.inv.app (T ⊗ ℓ)) := whiskerLeft_comp_tensorHom _ _ _
      have h₆ : (e.inv.app M' ⊗ₘ (U'.map u ≫ e.inv.app (T ⊗ ℓ))) ≫
          R'.obj (U.obj M') ◁ R'.map (δ U T ℓ) =
            e.inv.app M' ⊗ₘ (U'.map u ≫ e.inv.app (T ⊗ ℓ)) ≫ R'.map (δ U T ℓ) :=
        tensorHom_comp_whiskerLeft _ _ _
      have h₇ : R'.map (μ U M' (T ⊗ ℓ)) ≫ R'.map (δ U M' (T ⊗ ℓ)) = 𝟙 _ := by
        rw [← R'.map_comp, Functor.Monoidal.μ_δ, R'.map_id]
      rw [← cancel_epi (μ U' (R.obj M') L), Functor.Monoidal.μ_δ_assoc, reassoc_of% h₄, hu,
        ← μ_natural_right_assoc, reassoc_of% h₂, reassoc_of% h₇, ← μ_natural_right,
        reassoc_of% h₅, reassoc_of% h₆]
    simp [h₃]
  · simp only [id_whiskerRight, id_comp, assoc, U.map_comp, comp_whiskerRight]
    rw [← μ_natural_left_assoc, ← Functor.OplaxMonoidal.associativity,
      Functor.Monoidal.μ_δ_assoc]

end BaseChange

end SatakeTheory.MainEquivalence
