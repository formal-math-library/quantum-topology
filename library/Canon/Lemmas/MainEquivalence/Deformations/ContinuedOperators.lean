import Canon.Lemmas.MainEquivalence.Deformations.NaturalDerivation
import Canon.Lemmas.MainEquivalence.Deformations.LeibnizIdentity

/-!
# Operators that continue other ones

Let `𝒩` be a class of operators `N ⟶ N ⊗ T`.  An operator `b : M ⟶ M ⊗ T` continues them if the
Leibniz rule gives zero on the maps from some objects `U`, as shifts of the unit, to the tensor
products `N ⊗ M`.  Let `W` be a monoidal functor such that maps from `W M` are seen on the vectors
that come from these maps.  Then everything that a map from `W T` does to the operators of `𝒩` it
does to `b`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ContinuesOperators`, `SatakeTheory.MainEquivalence.HasVectorsFrom`
* `SatakeTheory.MainEquivalence.ContinuesOperators.eq_zero`: maps that kill the operators.
* `SatakeTheory.MainEquivalence.ContinuesOperators.eq_app`: natural derivations.
* `SatakeTheory.MainEquivalence.ContinuesOperators.commute`: operators commute.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

section Strands

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- A map with coefficients on the first factor, next to an identity. -/
theorem leibnizLeft_id_comp_associator {L M M' N : C} (x : M ⟶ M' ⊗ L) :
    leibnizLeft x (𝟙 N) ≫ (α_ M' N L).hom = x ▷ N ≫ (α_ M' L N).hom ≫ M' ◁ (β_ L N).hom := by
  rw [leibnizLeft, tensorμ]
  simp [tensorHom_def]

/-- Two strands `L` that exchange before or after they pass `M`. -/
theorem exchange_strands (N L M : C) :
    ((α_ N L L).hom ≫ N ◁ (β_ L L).hom ≫ (α_ N L L).inv) ▷ M ≫ (α_ (N ⊗ L) L M).hom ≫
      (α_ N L (L ⊗ M)).hom ≫ N ◁ (L ◁ (β_ L M).hom ≫ (β_ L (M ⊗ L)).hom) =
    (α_ (N ⊗ L) L M).hom ≫ (α_ N L (L ⊗ M)).hom ≫ N ◁ (L ◁ (β_ L M).hom ≫ (β_ L (M ⊗ L)).hom ≫
      (α_ M L L).hom ≫ M ◁ (β_ L L).hom ≫ (α_ M L L).inv) := by
  have h := congrArg (N ◁ ·) (BraidedCategory.yang_baxter L L M)
  simp only [MonoidalCategory.whiskerLeft_comp] at h
  simp [← reassoc_of% h]

end Strands

section Braided

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D] [Preadditive C] [Preadditive D] {T : C}
  (𝒰 : Set C) (𝒩 : ∀ N : C, (N ⟶ N ⊗ T) → Prop)

/-- An operator **continues** those of a class if it cancels them on the maps from the objects of
`𝒰`. -/
def ContinuesOperators {M : C} (b : M ⟶ M ⊗ T) : Prop :=
  ∀ {N : C} {g : N ⟶ N ⊗ T}, 𝒩 N g → ∀ {U : C}, U ∈ 𝒰 → ∀ x : U ⟶ N ⊗ M,
    x ≫ leibniz (𝟙 N) g (𝟙 M) b = 0

/-- Maps from the image of `M` are seen on the vectors that come from tensor products. -/
def HasVectorsFrom (W : C ⥤ D) [W.Monoidal] (M : C) : Prop :=
  ∀ {Z : D} (f : W.obj M ⟶ Z), (∀ {N : C} {g : N ⟶ N ⊗ T}, 𝒩 N g → ∀ {U : C}, U ∈ 𝒰 →
    ∀ (x : U ⟶ N ⊗ M) (n : W.obj N ⟶ 𝟙_ D),
      W.map x ≫ δ W N M ≫ n ▷ W.obj M ≫ (λ_ _).hom ≫ f = 0) → f = 0

variable {𝒰 𝒩} {W : C ⥤ D} {M : C}

omit [BraidedCategory C] [BraidedCategory D] [Preadditive C] in
/-- It is enough that a map is zero next to the first factors of the tensor products. -/
theorem HasVectorsFrom.eq_zero [W.Monoidal] (hM : HasVectorsFrom 𝒰 𝒩 W M) {Z : D}
    {f : W.obj M ⟶ Z} (h : ∀ {N : C} {g : N ⟶ N ⊗ T}, 𝒩 N g → ∀ {U : C}, U ∈ 𝒰 →
      ∀ x : U ⟶ N ⊗ M, W.map x ≫ δ W N M ≫ W.obj N ◁ f = 0) : f = 0 :=
  hM f fun hg _ hU x n => by
    rw [← leftUnitor_naturality, ← whisker_exchange_assoc, reassoc_of% (h hg hU x),
      Limits.zero_comp]

variable [W.Braided] [W.Additive] {b : M ⟶ M ⊗ T} (hb : ContinuesOperators 𝒰 𝒩 b) {L : D}

include hb

/-- The contraction of the Leibniz rule with a map from `W T`. -/
theorem ContinuesOperators.comp_eq (κ : W.obj T ⟶ L) {N : C} {g : N ⟶ N ⊗ T} (hg : 𝒩 N g) {U : C}
    (hU : U ∈ 𝒰) (x : U ⟶ N ⊗ M) : W.map x ≫ δ W N M ≫ W.obj N ◁ withCoefficients W b κ =
      -(W.map x ≫ δ W N M ≫ leibnizLeft (withCoefficients W g κ) (𝟙 _) ≫ (α_ _ _ _).hom) := by
  have h : W.map x ≫ (withCoefficients W (leibnizLeft g (𝟙 M)) κ +
      withCoefficients W (leibnizRight (𝟙 N) b) κ) = 0 := by
    rw [withCoefficients, withCoefficients, ← Preadditive.add_comp, ← W.map_add, ← assoc,
      ← W.map_comp]
    exact (congrArg (fun f => W.map f ≫ _) (hb hg hU x)).trans (by simp)
  rw [withCoefficients_leibnizLeft, withCoefficients_leibnizRight, W.map_id, W.map_id,
    leibnizRight_id] at h
  rw [eq_neg_iff_add_eq_zero, ← cancel_mono (α_ _ _ _).inv, ← cancel_mono (μ W N M ▷ L), add_comm]
  simpa using h

/-- Two contractions of the operators, one after the other. -/
theorem ContinuesOperators.comp_comp_eq (κ κ' : W.obj T ⟶ L) {N : C} {g : N ⟶ N ⊗ T} (hg : 𝒩 N g)
    {U : C} (hU : U ∈ 𝒰) (x : U ⟶ N ⊗ M) :
    W.map x ≫ δ W N M ≫ W.obj N ◁ (withCoefficients W b κ ≫ withCoefficients W b κ' ▷ L) =
      W.map x ≫ δ W N M ≫ (withCoefficients W g κ' ≫ withCoefficients W g κ ▷ L) ▷ W.obj M ≫
        (α_ _ _ _).hom ≫ (α_ _ _ _).hom ≫
          W.obj N ◁ (L ◁ (β_ L (W.obj M)).hom ≫ (β_ L (W.obj M ⊗ L)).hom) := by
  have h₁ := hb.comp_eq κ hg hU x
  have h₂ := hb.comp_eq κ' hg hU x
  rw [leibnizLeft_id_comp_associator] at h₁ h₂
  set B := withCoefficients W b κ
  set B' := withCoefficients W b κ'
  set G := withCoefficients W g κ
  set G' := withCoefficients W g κ'
  have h₃ : G ▷ W.obj M ≫ (α_ _ _ _).hom ≫ W.obj N ◁ (β_ L _).hom ≫ W.obj N ◁ (B' ▷ L) =
      W.obj N ◁ B' ≫ G ▷ (W.obj M ⊗ L) ≫ (α_ _ _ _).hom ≫ W.obj N ◁ (β_ L _).hom := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← BraidedCategory.braiding_naturality_right,
      MonoidalCategory.whiskerLeft_comp, ← associator_naturality_right_assoc,
      whisker_exchange_assoc]
  rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% h₁, Preadditive.neg_comp]
  simp only [assoc]
  rw [h₃, reassoc_of% h₂, Preadditive.neg_comp, neg_neg]
  simp only [assoc]
  rw [whisker_exchange_assoc, ← associator_naturality_left_assoc,
    associator_naturality_right_assoc, comp_whiskerRight_assoc, MonoidalCategory.whiskerLeft_comp]

variable [MonoidalPreadditive D] (hM : HasVectorsFrom 𝒰 𝒩 W M)

include hM

/-- A map that kills the operators of the class kills `b`. -/
theorem ContinuesOperators.eq_zero (κ : W.obj T ⟶ L)
    (h : ∀ {N : C} {g : N ⟶ N ⊗ T}, 𝒩 N g → withCoefficients W g κ = 0) :
    withCoefficients W b κ = 0 :=
  hM.eq_zero fun hg _ hU x => by
    rw [hb.comp_eq κ hg hU x, h hg, leibnizLeft]
    simp

/-- **Natural derivations** that are given by the operators of the class, and vanish on `𝒰`, are
given by `b`. -/
theorem ContinuesOperators.eq_app (κ : W.obj T ⟶ L) (E : NaturalDerivation W L)
    (hE : ∀ {N : C} {g : N ⟶ N ⊗ T}, 𝒩 N g → E.app N = withCoefficients W g κ)
    (hE' : ∀ U ∈ 𝒰, E.app U = 0) : withCoefficients W b κ = E.app M := by
  refine sub_eq_zero.1 (hM.eq_zero fun {N g} hg U hU x => ?_)
  have h : W.map x ≫ δ W N M ≫ leibniz (𝟙 _) (E.app N) (𝟙 _) (E.app M) = 0 := by
    rw [← cancel_mono (μ W N M ▷ L), assoc, assoc, ← E.tensor, Functor.Monoidal.δ_μ_assoc,
      E.naturality, hE' U hU]
    simp
  have h' := congrArg (· ≫ (α_ _ _ _).hom) h
  rw [leibniz, hE hg, leibnizRight_id] at h'
  have hs : W.obj N ◁ (withCoefficients W b κ - E.app M) = _ - _ := (tensorLeft (W.obj N)).map_sub
  rw [hs, Preadditive.comp_sub, Preadditive.comp_sub]
  change _ ≫ _ ≫ W.obj N ◁ _ - _ ≫ _ ≫ W.obj N ◁ _ = _
  rw [hb.comp_eq κ hg hU x, ← neg_add', neg_eq_zero]
  simpa using h'

end Braided

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [SymmetricCategory D] [Preadditive C] [Preadditive D] {T : C}
  {𝒰 : Set C} {𝒩 : ∀ N : C, (N ⟶ N ⊗ T) → Prop} {W : C ⥤ D} [W.Braided] [W.Additive]
  [MonoidalPreadditive D] {M : C} {b : M ⟶ M ⊗ T}

/-- Operators commute with coefficients in `L` if those of the class do. -/
theorem ContinuesOperators.commute (hb : ContinuesOperators 𝒰 𝒩 b) (hM : HasVectorsFrom 𝒰 𝒩 W M)
    {L : D} (κ κ' : W.obj T ⟶ L)
    (h : ∀ {N : C} {g : N ⟶ N ⊗ T}, 𝒩 N g →
      withCoefficients W g κ ≫ withCoefficients W g κ' ▷ L =
        withCoefficients W g κ' ≫ withCoefficients W g κ ▷ L ≫ (α_ _ _ _).hom ≫
          W.obj N ◁ (β_ L L).hom ≫ (α_ _ _ _).inv) :
    withCoefficients W b κ ≫ withCoefficients W b κ' ▷ L =
      withCoefficients W b κ' ≫ withCoefficients W b κ ▷ L ≫ (α_ _ _ _).hom ≫
        W.obj M ◁ (β_ L L).hom ≫ (α_ _ _ _).inv := by
  refine sub_eq_zero.1 (hM.eq_zero fun {N g} hg U hU x => ?_)
  have hs (f f' : W.obj M ⟶ (W.obj M ⊗ L) ⊗ L) : W.obj N ◁ (f - f') = W.obj N ◁ f - W.obj N ◁ f' :=
    (tensorLeft (W.obj N)).map_sub
  have h₁ := hb.comp_comp_eq κ κ' hg hU x
  have h₂ := hb.comp_comp_eq κ' κ hg hU x
  have h₃ : withCoefficients W g κ' ≫ withCoefficients W g κ ▷ L =
      (withCoefficients W g κ ≫ withCoefficients W g κ' ▷ L) ≫
        (α_ _ _ _).hom ≫ W.obj N ◁ (β_ L L).hom ≫ (α_ _ _ _).inv := by
    rw [h hg]
    simp [← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [hs, Preadditive.comp_sub, Preadditive.comp_sub, h₁, sub_eq_zero, h₃, comp_whiskerRight,
    assoc, exchange_strands]
  simp only [MonoidalCategory.whiskerLeft_comp] at h₂ ⊢
  rw [reassoc_of% h₂]

end SatakeTheory.MainEquivalence
