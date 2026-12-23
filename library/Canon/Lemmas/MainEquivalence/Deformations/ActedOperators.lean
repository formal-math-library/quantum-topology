import Canon.Lemmas.MainEquivalence.Deformations.CoefficientPowers
import Canon.Lemmas.MainEquivalence.Deformations.FiltrationTraces

/-!
# Operators after an action

Let `b : M ⟶ M ⊗ E ⊗ ℓ` be a map with coefficients, and let `t : E ⊗ V ⟶ V` be a map.  They give a
map `V ⊗ M ⟶ (V ⊗ M) ⊗ ℓ` with coefficients in `ℓ`.  If it is nilpotent, then some sections of `E`
act on `V` by nilpotent maps.

## Main definitions and results

* `SatakeTheory.MainEquivalence.actedOperator`: the map with coefficients in `ℓ`.
* `SatakeTheory.MainEquivalence.comp_actedOperator_comp`: its entries.
* `SatakeTheory.MainEquivalence.isNilpotent_sectionMap_of_coefficientPow`: the sections are nilpotent.
-/

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.MainEquivalence

section

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] {E V M ℓ : C}

/-- An operator on `M` with coefficients in `E ⊗ ℓ`, and a map `E ⊗ V ⟶ V`, give an operator on
`V ⊗ M` with coefficients in `ℓ`. -/
def actedOperator (t : E ⊗ V ⟶ V) (b : M ⟶ M ⊗ E ⊗ ℓ) : V ⊗ M ⟶ (V ⊗ M) ⊗ ℓ :=
  V ◁ b ≫ (α_ V M _).inv ≫ tensorμ V M E ℓ ≫ ((β_ V E).hom ≫ t) ▷ _ ≫ (α_ V M ℓ).inv

/-- The entries of the operator. -/
theorem comp_actedOperator_comp_whiskerRight (t : E ⊗ V ⟶ V) (b : M ⟶ M ⊗ E ⊗ ℓ) (i : 𝟙_ C ⟶ V)
    (p : V ⟶ 𝟙_ C) : (λ_ M).inv ≫ i ▷ M ≫ actedOperator t b ≫ (p ▷ M ≫ (λ_ M).hom) ▷ ℓ =
      b ≫ M ◁ (((ρ_ E).inv ≫ E ◁ i ≫ t ≫ p) ▷ ℓ ≫ (λ_ ℓ).hom) := by
  have h₁ : i ▷ M ≫ V ◁ b ≫ (α_ V M (E ⊗ ℓ)).inv ≫ tensorμ V M E ℓ =
      𝟙_ C ◁ b ≫ (α_ (𝟙_ C) M (E ⊗ ℓ)).inv ≫ tensorμ (𝟙_ C) M E ℓ ≫ i ▷ E ▷ (M ⊗ ℓ) := by
    have h := tensorμ_natural_left i (𝟙 M) E ℓ
    simp only [tensorHom_id, id_whiskerRight] at h
    rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, h]
  have h₂ : i ▷ E ≫ (β_ V E).hom ≫ t ≫ p = (λ_ E).hom ≫ (ρ_ E).inv ≫ E ◁ i ≫ t ≫ p := by
    rw [BraidedCategory.braiding_naturality_left_assoc, braiding_tensorUnit_left, assoc]
  generalize (ρ_ E).inv ≫ E ◁ i ≫ t ≫ p = f at h₂
  have h₃ : (β_ M E).hom ≫ f ▷ M = M ◁ f ≫ (ρ_ M).hom ≫ (λ_ M).inv := by
    rw [← BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
  calc
    _ = (λ_ M).inv ≫ (i ▷ M ≫ V ◁ b ≫ (α_ V M (E ⊗ ℓ)).inv ≫ tensorμ V M E ℓ) ≫
          ((β_ V E).hom ≫ t ≫ p) ▷ (M ⊗ ℓ) ≫ (λ_ _).hom := by
      simp [actedOperator]
    _ = b ≫ (α_ _ _ _).inv ≫ ((β_ M E).hom ≫ f ▷ M) ▷ ℓ ≫ (α_ _ _ _).hom ≫ (λ_ _).hom := by
      rw [h₁]
      simp only [assoc, ← comp_whiskerRight_assoc, h₂]
      simp [tensorμ]
    _ = _ := by
      rw [h₃]
      simp

end

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D] {W : C ⥤ D} [W.Braided] {E V M ℓ : C} {L : D}

/-- Braided functors keep the operator. -/
theorem map_actedOperator (t : E ⊗ V ⟶ V) (b : M ⟶ M ⊗ E ⊗ ℓ) :
    μ W V M ≫ W.map (actedOperator t b) ≫ δ W (V ⊗ M) ℓ ≫ δ W V M ▷ W.obj ℓ =
      actedOperator (μ W E V ≫ W.map t) (W.map b ≫ δ W M (E ⊗ ℓ) ≫ W.obj M ◁ δ W E ℓ) := by
  have h : W.obj V ◁ W.obj E ◁ μ W M ℓ ≫ (α_ (W.obj V) (W.obj E) (W.obj (M ⊗ ℓ))).inv ≫
      (β_ (W.obj V) (W.obj E)).hom ▷ W.obj (M ⊗ ℓ) ≫ μ W E V ▷ W.obj (M ⊗ ℓ) ≫
        W.map t ▷ W.obj (M ⊗ ℓ) ≫ W.obj V ◁ δ W M ℓ = (α_ _ _ _).inv ≫ (β_ _ _).hom ▷ _ ≫
          μ W E V ▷ _ ≫ W.map t ▷ _ := by
    rw [← whisker_exchange, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      ← associator_inv_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Functor.Monoidal.whiskerLeft_μ_δ, MonoidalCategory.whiskerLeft_id, id_comp]
  have h' (X Y : C) : W.obj V ◁ μ W X Y ▷ W.obj ℓ ≫ W.obj V ◁ δ W X Y ▷ W.obj ℓ = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.whiskerRight_μ_δ,
      MonoidalCategory.whiskerLeft_id]
  simp only [actedOperator, tensorμ, Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_associator_inv, Functor.map_braiding, assoc, Functor.Monoidal.μ_δ_assoc,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Functor.Monoidal.whiskerRight_μ_δ_assoc,
    Functor.Monoidal.whiskerRight_μ_δ, Functor.Monoidal.whiskerLeft_μ_δ_assoc,
    Iso.inv_hom_id_assoc, comp_id, reassoc_of% h', reassoc_of% h]

/-- The coefficient of a matrix of the action. -/
def actionEntry (t : E ⊗ V ⟶ V) (κ : W.obj ℓ ⟶ L) (i : 𝟙_ D ⟶ W.obj V) (p : W.obj V ⟶ 𝟙_ D) :
    W.obj (E ⊗ ℓ) ⟶ L :=
  δ W E ℓ ≫ ((ρ_ _).inv ≫ W.obj E ◁ i ≫ μ W E V ≫ W.map t ≫ p) ▷ W.obj ℓ ≫ (λ_ _).hom ≫ κ

/-- **The entries of the operator** after a braided functor. -/
theorem comp_actedOperator_comp (t : E ⊗ V ⟶ V) (b : M ⟶ M ⊗ E ⊗ ℓ) (κ : W.obj ℓ ⟶ L)
    (i : 𝟙_ D ⟶ W.obj V) (p : W.obj V ⟶ 𝟙_ D) :
    ((λ_ _).inv ≫ i ▷ W.obj M ≫ μ W V M) ≫ withCoefficients W (actedOperator t b) κ ≫
      (δ W V M ≫ p ▷ W.obj M ≫ (λ_ _).hom) ▷ L = withCoefficients W b (actionEntry t κ i p) := by
  have h := comp_actedOperator_comp_whiskerRight (μ W E V ≫ W.map t)
    (W.map b ≫ δ W M (E ⊗ ℓ) ≫ W.obj M ◁ δ W E ℓ) i p =≫ W.obj M ◁ κ
  rw [← map_actedOperator] at h
  simp only [assoc, ← MonoidalCategory.whiskerLeft_comp] at h
  rw [withCoefficients, withCoefficients, actionEntry, ← h]
  simp only [assoc]
  rw [whisker_exchange]
  simp only [comp_whiskerRight, assoc]

variable {k : Type*} [Field k] [Preadditive D] [Linear k D]

omit [MonoidalCategory D] [BraidedCategory D] in
/-- A map is nilpotent if its matrix is. -/
theorem isNilpotent_of_matrix {X Y : D} {N : ℕ} {i : Fin N → (X ⟶ Y)} {p : Fin N → (Y ⟶ X)}
    (hi : ∑ a, p a ≫ i a = 𝟙 Y) {x : Matrix (Fin N) (Fin N) k} (hx : IsNilpotent x) {f : End Y}
    (hf : ∀ a b, i a ≫ f ≫ p b = x a b • 𝟙 X) : IsNilpotent f := by
  have h (b : Fin N) : f ≫ p b = ∑ a, x a b • p a := by
    rw [← id_comp (f ≫ p b), ← hi, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun a _ => by rw [assoc, hf, Linear.comp_smul, comp_id]
  have h' (m : ℕ) (b : Fin N) : (f ^ m) ≫ p b = ∑ a, (x ^ m) a b • p a := by
    induction m with
    | zero => simp [Matrix.one_apply, End.one_def]
    | succ m ih =>
      rw [pow_succ, End.mul_def, assoc, ih, pow_succ', Preadditive.comp_sum]
      simp only [Linear.comp_smul, h, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [mul_comm]
  obtain ⟨m, hm⟩ := hx
  refine ⟨m, ?_⟩
  rw [← comp_id (f ^ m), ← hi, Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun a _ => by simp [reassoc_of% h', hm]

variable [Preadditive C] [MonoidalPreadditive D] [MonoidalLinear k D] [W.Additive]

/-- **A section acts nilpotently** if the operator with coefficients is nilpotent, for a functional
that keeps nilpotent matrices and is given by the section. -/
theorem isNilpotent_sectionMap_of_coefficientPow
    (hk : Function.Bijective (algebraMap k (End (𝟙_ D)))) (t : E ⊗ V ⟶ V) (b : M ⟶ M ⊗ E ⊗ ℓ)
    {κ : W.obj ℓ ⟶ L} (hκ : κ ≠ 0) {A : Module.Dual k (W.obj (E ⊗ ℓ) ⟶ L)}
    (hA : ∀ {N n : ℕ} {B : D} {i : Fin N → (W.obj M ⟶ B)} {p : Fin N → (B ⟶ W.obj M)}
      (_ : ∑ a, p a ≫ i a = 𝟙 B) {φ : B ⟶ B ⊗ L} (_ : coefficientPow φ n = 0)
      {e : Fin N → Fin N → (W.obj (E ⊗ ℓ) ⟶ L)}
      (_ : ∀ a b', i a ≫ φ ≫ p b' ▷ L = withCoefficients W b (e a b')),
        IsNilpotent (Matrix.of fun a b' => A (e a b')))
    {s : 𝟙_ D ⟶ W.obj E} {a : Module.Dual k (𝟙_ D ⊗ W.obj ℓ ⟶ L)} (ha : Function.Injective a)
    (hs : ∀ e, A e = a (s ▷ W.obj ℓ ≫ μ W E ℓ ≫ e))
    {N : ℕ} {i : Fin N → (𝟙_ D ⟶ W.obj V)} {p : Fin N → (W.obj V ⟶ 𝟙_ D)}
    (hi : ∑ a, p a ≫ i a = 𝟙 _) {n : ℕ} (h : coefficientPow (actedOperator t b) n = 0) :
    IsNilpotent (End.of (sectionMap (W := W) s t)) := by
  choose x hx using fun c d => hk.surjective (i c ≫ sectionMap s t ≫ p d)
  have hx' (c d : Fin N) : i c ≫ sectionMap s t ≫ p d = x c d • 𝟙 _ := by
    rw [← hx, Algebra.algebraMap_eq_smul_one]; rfl
  have h₀ (c : Fin N) : s ≫ (ρ_ _).inv ≫ W.obj E ◁ i c = i c ≫ (λ_ _).inv ≫ s ▷ W.obj V := by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc,
      unitors_inv_equal]
  obtain ⟨z, hz, hxA⟩ : ∃ z ≠ 0, ∀ c d, A (actionEntry t κ (i c) (p d)) = z * x c d := by
    refine ⟨a ((λ_ _).hom ≫ κ), fun h => hκ ?_, fun c d => ?_⟩
    · rwa [map_eq_zero_iff a ha, ← Limits.comp_zero (f := (λ_ (W.obj ℓ)).hom), cancel_epi] at h
    · have h := hx' c d
      simp only [sectionMap, assoc] at h
      rw [hs, actionEntry, Functor.Monoidal.μ_δ_assoc, ← comp_whiskerRight_assoc,
        reassoc_of% h₀, h]
      simp [mul_comm]
  obtain ⟨m, hm⟩ := hA (i := fun c => (λ_ _).inv ≫ i c ▷ W.obj M ≫ μ W V M)
    (p := fun c => δ W V M ≫ p c ▷ W.obj M ≫ (λ_ _).hom) (by
      have h (c : Fin N) : (δ W V M ≫ p c ▷ W.obj M ≫ (λ_ _).hom) ≫ (λ_ _).inv ≫
          i c ▷ W.obj M ≫ μ W V M = δ W V M ≫ (p c ≫ i c) ▷ W.obj M ≫ μ W V M := by simp
      simp only [h, ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← sum_whiskerRight, hi]
      simp) (coefficientPow_withCoefficients W κ h)
    fun c d => comp_actedOperator_comp t b κ (i c) (p d)
  refine isNilpotent_of_matrix (x := Matrix.of x) hi ⟨m, ?_⟩ hx'
  have h₁ : Matrix.of x = z⁻¹ • Matrix.of fun c d => A (actionEntry t κ (i c) (p d)) :=
    Matrix.ext fun c d => by simp [hxA, hz]
  rw [h₁, smul_pow, hm, smul_zero]

end SatakeTheory.MainEquivalence
