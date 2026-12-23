import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.NoZeroSMulDivisors.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Ratios between levels

Let `C` be a monoidal category and let `u t t'` be endomorphisms of all products `A ⊗ B`, for
triples `t`, `t'` of levels, that are natural, satisfy `u t t' ≫ u t' t'' = u t t''` and are
compatible with associativity: the four triples in a quadruple of levels satisfy the equation of the
two ways to bracket a product of three objects. This holds as soon as the gaps between the levels
are large, where large depends on the objects. Such endomorphisms measure how much a family of
products depends on its levels.

The values at `X ⊗ 𝟙` and `𝟙 ⊗ X` determine all others: `u` at `A ⊗ B` is a quotient of natural
endomorphisms of `A`, of `B` and of `A ⊗ B`.

## Main definitions

* `SatakeTheory.wideTriples`, `SatakeTheory.widePairs`: levels with large gaps
* `SatakeTheory.rightRatio`, `SatakeTheory.leftRatio`: the values at products with the unit

## Main results

* `SatakeTheory.exists_ratio`: `u` as a quotient
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace SatakeTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Triples of levels with gaps of length at least `n`. -/
def wideTriples (n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | t.1 + n ≤ t.2.1 ∧ t.2.1 + n ≤ t.2.2}

theorem mem_wideTriples {n a b c : ℕ} : (a, b, c) ∈ wideTriples n ↔ a + n ≤ b ∧ b + n ≤ c :=
  Iff.rfl

theorem antitone_wideTriples : Antitone wideTriples := fun _ _ h _ ht =>
  ⟨(Nat.add_le_add_left h _).trans ht.1, (Nat.add_le_add_left h _).trans ht.2⟩

/-- Pairs of levels that are at least `n` and have a gap of length at least `n`. -/
def widePairs (n : ℕ) : Set (ℕ × ℕ) :=
  {p | n ≤ p.1 ∧ p.1 + n ≤ p.2}

theorem mem_widePairs {n a b : ℕ} : (a, b) ∈ widePairs n ↔ n ≤ a ∧ a + n ≤ b :=
  Iff.rfl

theorem antitone_widePairs : Antitone widePairs := fun _ _ h _ hp =>
  ⟨h.trans hp.1, (Nat.add_le_add_left h _).trans hp.2⟩

variable (u : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → ∀ A B : C, A ⊗ B ⟶ A ⊗ B)

/-- The endomorphism of `X` which is `u` at `X ⊗ 𝟙`. -/
def rightRatio (t t' : ℕ × ℕ × ℕ) (X : C) : X ⟶ X :=
  (ρ_ X).inv ≫ u t t' X (𝟙_ C) ≫ (ρ_ X).hom

/-- The endomorphism of `X` which is `u` at `𝟙 ⊗ X`. -/
def leftRatio (t t' : ℕ × ℕ × ℕ) (X : C) : X ⟶ X :=
  (λ_ X).inv ≫ u t t' (𝟙_ C) X ≫ (λ_ X).hom

variable {u}
  (hcomp : ∀ A B, ∃ n, ∀ t ∈ wideTriples n, u t t A B = 𝟙 _ ∧ ∀ t' ∈ wideTriples n,
    ∀ t'' ∈ wideTriples n, u t t' A B ≫ u t' t'' A B = u t t'' A B)
  (hnat : ∀ A A' B B' : C, ∃ n, ∀ (f : A ⟶ A') (g : B ⟶ B'), ∀ t ∈ wideTriples n,
    ∀ t' ∈ wideTriples n, (f ⊗ₘ g) ≫ u t t' A' B' = u t t' A B ≫ (f ⊗ₘ g))
  (hassoc : ∀ A B D : C, ∃ n, ∀ a b c e a' b' c' e' : ℕ,
    a + n ≤ b ∧ b + n ≤ c ∧ c + n ≤ e → a' + n ≤ b' ∧ b' + n ≤ c' ∧ c' + n ≤ e' →
    u (b, c, e) (b', c', e') A B ▷ D ≫ u (a, b, e) (a', b', e') (A ⊗ B) D ≫ (α_ A B D).hom =
      (α_ A B D).hom ≫ A ◁ u (a, b, c) (a', b', c') B D ≫ u (a, c, e) (a', c', e') A (B ⊗ D))

include hcomp in
theorem exists_rightRatio_comp (X : C) : ∃ n, ∀ t ∈ wideTriples n, rightRatio u t t X = 𝟙 _ ∧
    ∀ t' ∈ wideTriples n, ∀ t'' ∈ wideTriples n,
      rightRatio u t t' X ≫ rightRatio u t' t'' X = rightRatio u t t'' X := by
  obtain ⟨n, h⟩ := hcomp X (𝟙_ C)
  refine ⟨n, fun t ht => ⟨by simp [rightRatio, (h t ht).1], fun t' ht' t'' ht'' => ?_⟩⟩
  simp [rightRatio, ← (h t ht).2 t' ht' t'' ht'']

include hcomp in
theorem exists_leftRatio_comp (X : C) : ∃ n, ∀ t ∈ wideTriples n, leftRatio u t t X = 𝟙 _ ∧
    ∀ t' ∈ wideTriples n, ∀ t'' ∈ wideTriples n,
      leftRatio u t t' X ≫ leftRatio u t' t'' X = leftRatio u t t'' X := by
  obtain ⟨n, h⟩ := hcomp (𝟙_ C) X
  refine ⟨n, fun t ht => ⟨by simp [leftRatio, (h t ht).1], fun t' ht' t'' ht'' => ?_⟩⟩
  simp [leftRatio, ← (h t ht).2 t' ht' t'' ht'']

include hnat in
theorem exists_rightRatio_natural (X Y : C) : ∃ n, ∀ (f : X ⟶ Y), ∀ t ∈ wideTriples n,
    ∀ t' ∈ wideTriples n, f ≫ rightRatio u t t' Y = rightRatio u t t' X ≫ f := by
  obtain ⟨n, h⟩ := hnat X Y (𝟙_ C) (𝟙_ C)
  refine ⟨n, fun f t ht t' ht' => ?_⟩
  have := h f (𝟙 _) t ht t' ht'
  rw [tensorHom_id] at this
  rw [rightRatio, rightRatio, Category.assoc, Category.assoc, ← rightUnitor_naturality,
    ← reassoc_of% this, rightUnitor_inv_naturality_assoc]

include hnat in
theorem exists_leftRatio_natural (X Y : C) : ∃ n, ∀ (f : X ⟶ Y), ∀ t ∈ wideTriples n,
    ∀ t' ∈ wideTriples n, f ≫ leftRatio u t t' Y = leftRatio u t t' X ≫ f := by
  obtain ⟨n, h⟩ := hnat (𝟙_ C) (𝟙_ C) X Y
  refine ⟨n, fun f t ht t' ht' => ?_⟩
  have := h (𝟙 _) f t ht t' ht'
  rw [id_tensorHom] at this
  rw [leftRatio, leftRatio, Category.assoc, Category.assoc, ← leftUnitor_naturality,
    ← reassoc_of% this, leftUnitor_inv_naturality_assoc]

include hnat hassoc in
theorem exists_assoc_right (A B : C) : ∃ n, ∀ a b c e a' b' c' e' : ℕ,
    a + n ≤ b ∧ b + n ≤ c ∧ c + n ≤ e → a' + n ≤ b' ∧ b' + n ≤ c' ∧ c' + n ≤ e' →
    u (b, c, e) (b', c', e') A B ≫ rightRatio u (a, b, e) (a', b', e') (A ⊗ B) =
      A ◁ rightRatio u (a, b, c) (a', b', c') B ≫ u (a, c, e) (a', c', e') A B := by
  obtain ⟨n, h⟩ := hassoc A B (𝟙_ C)
  obtain ⟨m, h'⟩ := hnat A A (B ⊗ 𝟙_ C) B
  refine ⟨n + m, fun a b c e a' b' c' e' hq hq' => ?_⟩
  have h₁ := h a b c e a' b' c' e' (by omega) (by omega)
  have h₂ := h' (𝟙 _) (ρ_ B).hom (a, c, e) (mem_wideTriples.2 (by omega)) (a', c', e')
    (mem_wideTriples.2 (by omega))
  rw [id_tensorHom] at h₂
  calc _ = (ρ_ (A ⊗ B)).inv ≫ (u (b, c, e) (b', c', e') A B ▷ 𝟙_ C ≫
        u (a, b, e) (a', b', e') (A ⊗ B) (𝟙_ C) ≫ (α_ A B (𝟙_ C)).hom) ≫ A ◁ (ρ_ B).hom := by
        simp only [Category.assoc, ← rightUnitor_tensor_hom]
        simp [rightRatio]
    _ = _ := by
        rw [h₁, Category.assoc, Category.assoc, ← h₂]
        simp [rightRatio]

include hnat hassoc in
theorem exists_assoc_middle (A D : C) : ∃ n, ∀ a b c e a' b' c' e' : ℕ,
    a + n ≤ b ∧ b + n ≤ c ∧ c + n ≤ e → a' + n ≤ b' ∧ b' + n ≤ c' ∧ c' + n ≤ e' →
    rightRatio u (b, c, e) (b', c', e') A ▷ D ≫ u (a, b, e) (a', b', e') A D =
      A ◁ leftRatio u (a, b, c) (a', b', c') D ≫ u (a, c, e) (a', c', e') A D := by
  obtain ⟨n, h⟩ := hassoc A (𝟙_ C) D
  obtain ⟨m, h'⟩ := hnat A A (𝟙_ C ⊗ D) D
  obtain ⟨l, h''⟩ := hnat (A ⊗ 𝟙_ C) A D D
  refine ⟨n + m + l, fun a b c e a' b' c' e' hq hq' => ?_⟩
  have h₁ := h a b c e a' b' c' e' (by omega) (by omega)
  have h₂ := h' (𝟙 _) (λ_ D).hom (a, c, e) (mem_wideTriples.2 (by omega)) (a', c', e')
    (mem_wideTriples.2 (by omega))
  have h₃ := h'' (ρ_ A).hom (𝟙 _) (a, b, e) (mem_wideTriples.2 (by omega)) (a', b', e')
    (mem_wideTriples.2 (by omega))
  rw [id_tensorHom] at h₂
  rw [tensorHom_id] at h₃
  calc _ = (ρ_ A).inv ▷ D ≫ (u (b, c, e) (b', c', e') A (𝟙_ C) ▷ D ≫
        u (a, b, e) (a', b', e') (A ⊗ 𝟙_ C) D ≫ (α_ A (𝟙_ C) D).hom) ≫ A ◁ (λ_ D).hom := by
        simp only [Category.assoc, triangle, ← h₃]
        simp [rightRatio]
    _ = _ := by
        rw [h₁, Category.assoc, Category.assoc, ← h₂]
        simp [leftRatio]

include hnat hassoc in
theorem exists_assoc_left (B D : C) : ∃ n, ∀ a b c e a' b' c' e' : ℕ,
    a + n ≤ b ∧ b + n ≤ c ∧ c + n ≤ e → a' + n ≤ b' ∧ b' + n ≤ c' ∧ c' + n ≤ e' →
    leftRatio u (b, c, e) (b', c', e') B ▷ D ≫ u (a, b, e) (a', b', e') B D =
      u (a, b, c) (a', b', c') B D ≫ leftRatio u (a, c, e) (a', c', e') (B ⊗ D) := by
  obtain ⟨n, h⟩ := hassoc (𝟙_ C) B D
  obtain ⟨m, h'⟩ := hnat (𝟙_ C ⊗ B) B D D
  refine ⟨n + m, fun a b c e a' b' c' e' hq hq' => ?_⟩
  have h₁ := h a b c e a' b' c' e' (by omega) (by omega)
  have h₂ := h' (λ_ B).hom (𝟙 _) (a, b, e) (mem_wideTriples.2 (by omega)) (a', b', e')
    (mem_wideTriples.2 (by omega))
  rw [tensorHom_id] at h₂
  calc _ = (λ_ B).inv ▷ D ≫ (u (b, c, e) (b', c', e') (𝟙_ C) B ▷ D ≫
        u (a, b, e) (a', b', e') (𝟙_ C ⊗ B) D ≫ (α_ (𝟙_ C) B D).hom) ≫ (λ_ (B ⊗ D)).hom := by
        simp only [Category.assoc, leftUnitor_tensor_hom, Iso.hom_inv_id_assoc, ← h₂]
        simp [leftRatio]
    _ = _ := by
        rw [h₁]
        simp [leftRatio]

include hcomp hnat hassoc in
theorem exists_mul_formula (A B : C) : ∃ n, ∀ c e c' e' K M : ℕ,
    n ≤ c ∧ c + n ≤ e ∧ c + n ≤ K ∧ e + n ≤ M ∧ K + n ≤ M →
    n ≤ c' ∧ c' + n ≤ e' ∧ c' + n ≤ K ∧ e' + n ≤ M →
    rightRatio u (c, K, M) (c', K, M) A ▷ B ≫ u (0, c, e) (0, c', e') A B ≫
        leftRatio u (0, e, M) (0, e', M) (A ⊗ B) =
      leftRatio u (c, e, M) (c', e', M) A ▷ B ≫ A ◁ leftRatio u (0, c, K) (0, c', K) B := by
  obtain ⟨n₁, h₁⟩ := exists_assoc_left hnat hassoc A B
  obtain ⟨n₂, h₂⟩ := exists_assoc_middle hnat hassoc A B
  obtain ⟨n₃, h₃⟩ := hcomp A B
  obtain ⟨n₄, h₄⟩ := exists_leftRatio_natural hnat A A
  refine ⟨n₁ + n₂ + n₃ + n₄, fun c e c' e' K M hc hc' => ?_⟩
  have e₂ := h₂ 0 c K M 0 c' K M (by omega) (by omega)
  rw [(h₃ (0, K, M) (mem_wideTriples.2 (by omega))).1, Category.comp_id] at e₂
  rw [← h₁ 0 c e M 0 c' e' M (by omega) (by omega), ← e₂, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, h₄ _ (c, e, M) (mem_wideTriples.2 (by omega)) (c', e', M)
      (mem_wideTriples.2 (by omega))]

section Linear

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] {σ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → k}
  (hσ : ∀ t t', leftRatio u t t' (𝟙_ C) = σ t t' • 𝟙 _) (h₁ : 𝟙 (𝟙_ C) ≠ 0)

include hcomp hσ h₁ in
theorem exists_scalar_ne_zero : ∃ n, ∀ t ∈ wideTriples n, ∀ t' ∈ wideTriples n, σ t t' ≠ 0 := by
  obtain ⟨n, h⟩ := exists_leftRatio_comp hcomp (𝟙_ C)
  refine ⟨n, fun t ht t' ht' h0 => h₁ ?_⟩
  rw [← (h t ht).1, ← (h t ht).2 t' ht' t ht, hσ, h0, zero_smul, Limits.zero_comp]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

include hcomp hnat hassoc hσ in
/-- The left ratios at two tops differ by a scalar. -/
theorem exists_leftRatio_eq_smul (D : C) : ∃ n, ∀ c c' K M : ℕ,
    n ≤ c ∧ n ≤ c' ∧ c + n ≤ K ∧ c' + n ≤ K ∧ K + n ≤ M → leftRatio u (0, c, K) (0, c', K) D =
      σ (c, K, M) (c', K, M) • leftRatio u (0, c, M) (0, c', M) D := by
  obtain ⟨n, h⟩ := exists_assoc_middle hnat hassoc (𝟙_ C) D
  obtain ⟨m, h'⟩ := hcomp (𝟙_ C) D
  refine ⟨n + m, fun c c' K M hc => ?_⟩
  have h₂ := h 0 c K M 0 c' K M (by omega) (by omega)
  rw [(h' (0, K, M) (mem_wideTriples.2 (by omega))).1, Category.comp_id,
    show rightRatio u (c, K, M) (c', K, M) (𝟙_ C) = σ (c, K, M) (c', K, M) • 𝟙 _ by
      rw [← hσ, rightRatio, leftRatio, unitors_equal, unitors_inv_equal]] at h₂
  have h₃ := congrArg (fun f => (λ_ D).inv ≫ f ≫ (λ_ D).hom) h₂
  simpa [leftRatio] using h₃.symm

include hcomp hnat hassoc hσ h₁ in
/-- The normalised left ratios do not depend on the top. -/
theorem exists_normalised_eq (D : C) : ∃ n, ∀ c c' K M : ℕ,
    n ≤ c ∧ n ≤ c' ∧ c + n ≤ K ∧ c' + n ≤ K ∧ K + n ≤ M →
    (σ (0, c, K) (0, c', K))⁻¹ • leftRatio u (0, c, K) (0, c', K) D =
      (σ (0, c, M) (0, c', M))⁻¹ • leftRatio u (0, c, M) (0, c', M) D := by
  obtain ⟨n, h⟩ := exists_leftRatio_eq_smul hcomp hnat hassoc hσ D
  obtain ⟨m, h'⟩ := exists_leftRatio_eq_smul hcomp hnat hassoc hσ (𝟙_ C)
  obtain ⟨l, hl⟩ := exists_scalar_ne_zero hcomp hσ h₁
  refine ⟨n + m + l, fun c c' K M hc => ?_⟩
  have h₂ := h' c c' K M (by omega)
  rw [hσ, hσ, smul_smul] at h₂
  have h₃ : σ (0, c, K) (0, c', K) = σ (c, K, M) (c', K, M) * σ (0, c, M) (0, c', M) :=
    smul_left_injective k h₁ h₂
  have h₄ := hl (c, K, M) (mem_wideTriples.2 (by omega)) (c', K, M) (mem_wideTriples.2 (by omega))
  rw [h c c' K M (by omega), h₃, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ h₄, one_mul]

include hcomp hnat hassoc hσ h₁ in
/-- **The ratios at the bottom level** are products of endomorphisms of the factors and of the
product. -/
theorem exists_ratio_formula (A B : C) : ∃ n, ∀ c e c' e' K M : ℕ,
    n ≤ c ∧ c + n ≤ e ∧ c + n ≤ K ∧ e + n ≤ M ∧ K + n ≤ M →
    n ≤ c' ∧ c' + n ≤ e' ∧ c' + n ≤ K ∧ e' + n ≤ M →
    u (0, c, e) (0, c', e') A B ≫ leftRatio u (0, e, M) (0, e', M) (A ⊗ B) =
      (rightRatio u (0, c, e) (0, c', e') A ≫ leftRatio u (0, e, M) (0, e', M) A) ⊗ₘ
        ((σ (0, c, K) (0, c', K))⁻¹ • leftRatio u (0, c, K) (0, c', K) B) := by
  obtain ⟨n₁, e₁⟩ := exists_mul_formula hcomp hnat hassoc A B
  obtain ⟨n₂, e₂⟩ := exists_mul_formula hcomp hnat hassoc A (𝟙_ C)
  obtain ⟨n₃, e₃⟩ := exists_scalar_ne_zero hcomp hσ h₁
  obtain ⟨n₄, e₄⟩ := exists_leftRatio_natural hnat (A ⊗ 𝟙_ C) A
  obtain ⟨n₅, e₅⟩ := exists_rightRatio_comp hcomp A
  refine ⟨n₁ + n₂ + n₃ + n₄ + n₅, fun c e c' e' K M hc hc' => ?_⟩
  have h₅ := e₅ (c, K, M) (mem_wideTriples.2 (by omega))
  have h₅' := e₅ (c', K, M) (mem_wideTriples.2 (by omega))
  have hq : rightRatio u (c', K, M) (c, K, M) A ▷ B ≫ rightRatio u (c, K, M) (c', K, M) A ▷ B =
      𝟙 _ := by
    rw [← comp_whiskerRight, h₅'.2 _ (mem_wideTriples.2 (by omega)) _
      (mem_wideTriples.2 (by omega)), h₅'.1, id_whiskerRight]
  have h₂ := congrArg (fun f => (ρ_ A).inv ≫ f ≫ (ρ_ A).hom) (e₂ c e c' e' K M (by omega)
    (by omega))
  have h₂' : rightRatio u (c, K, M) (c', K, M) A ≫ rightRatio u (0, c, e) (0, c', e') A ≫
      leftRatio u (0, e, M) (0, e', M) A =
        σ (0, c, K) (0, c', K) • leftRatio u (c, e, M) (c', e', M) A := by
    simpa [hσ, ← e₄ (ρ_ A).hom (0, e, M) (mem_wideTriples.2 (by omega)) (0, e', M)
      (mem_wideTriples.2 (by omega)), rightRatio] using h₂
  have h₃ := e₃ (0, c, K) (mem_wideTriples.2 (by omega)) (0, c', K) (mem_wideTriples.2 (by omega))
  rw [← inv_smul_eq_iff₀ h₃] at h₂'
  have h₄ := congrArg (rightRatio u (c', K, M) (c, K, M) A ▷ B ≫ ·) (e₁ c e c' e' K M (by omega)
    (by omega))
  simp only [reassoc_of% hq, ← h₂'] at h₄
  rw [h₄, tensorHom_def]
  simp [reassoc_of% hq]

include hcomp hnat hassoc hσ h₁ in
/-- The normalised left ratio from a level to another, at any top that is high enough. -/
theorem exists_normalised : ∃ l : ℕ → ℕ → ∀ X : C, X ⟶ X, ∀ X, ∃ n, ∀ c c' M : ℕ,
    n ≤ c ∧ c + n ≤ M → n ≤ c' ∧ c' + n ≤ M →
      l c c' X = (σ (0, c, M) (0, c', M))⁻¹ • leftRatio u (0, c, M) (0, c', M) X := by
  choose n h using exists_normalised_eq hcomp hnat hassoc hσ h₁
  refine ⟨fun c c' X => (σ (0, c, c + c' + n X) (0, c', c + c' + n X))⁻¹ •
    leftRatio u (0, c, c + c' + n X) (0, c', c + c' + n X) X, fun X => ⟨n X, ?_⟩⟩
  intro c c' M hc hc'
  dsimp only
  rw [h X c c' (c + c' + n X) (c + c' + n X + M + n X) (by omega),
    h X c c' M (c + c' + n X + M + n X) (by omega)]

include hcomp hnat hassoc hσ h₁ in
theorem exists_ratio : ∃ w : ℕ × ℕ → ℕ × ℕ → ∀ X : C, X ⟶ X,
    (∀ X, ∃ n, ∀ p ∈ widePairs n, w p p X = 𝟙 X ∧
      ∀ p' ∈ widePairs n, ∀ p'' ∈ widePairs n, w p p' X ≫ w p' p'' X = w p p'' X) ∧
    (∀ X Y : C, ∃ n, ∀ (f : X ⟶ Y), ∀ p ∈ widePairs n, ∀ p' ∈ widePairs n,
      f ≫ w p p' Y = w p p' X ≫ f) ∧
    ∀ A B, ∃ n, ∀ b c e b' c' e' : ℕ, n ≤ b ∧ b + n ≤ c ∧ c + n ≤ e →
      n ≤ b' ∧ b' + n ≤ c' ∧ c' + n ≤ e' →
        u (b, c, e) (b', c', e') A B ≫ w (b, e) (b', e') (A ⊗ B) =
          w (c, e) (c', e') A ⊗ₘ w (b, c) (b', c') B := by
  obtain ⟨l, hl⟩ := exists_normalised hcomp hnat hassoc hσ h₁
  refine ⟨fun p p' X => rightRatio u (0, p) (0, p') X ≫ l p.2 p'.2 X, ?_, ?_, ?_⟩
  · intro X
    obtain ⟨n₁, e₁⟩ := hl X
    obtain ⟨n₂, e₂⟩ := exists_rightRatio_comp hcomp X
    obtain ⟨n₃, e₃⟩ := exists_leftRatio_comp hcomp X
    obtain ⟨n₄, e₄⟩ := exists_leftRatio_comp hcomp (𝟙_ C)
    obtain ⟨n₅, e₅⟩ := exists_rightRatio_natural hnat X X
    let n := n₁ + n₂ + n₃ + n₄ + n₅
    have hs : ∀ t ∈ wideTriples n, ∀ t' ∈ wideTriples n, ∀ t'' ∈ wideTriples n,
        σ t t' * σ t' t'' = σ t t'' := fun t ht t' ht' t'' ht'' => by
      have h := (e₄ t (antitone_wideTriples (by omega) ht)).2 t'
        (antitone_wideTriples (by omega) ht') t'' (antitone_wideTriples (by omega) ht'')
      rw [hσ, hσ, hσ, Linear.smul_comp, Category.id_comp, smul_smul] at h
      exact smul_left_injective k h₁ h
    have hs' : ∀ t ∈ wideTriples n, σ t t = 1 := fun t ht => by
      have h := (e₄ t (antitone_wideTriples (by omega) ht)).1
      rw [hσ] at h
      exact smul_left_injective k h₁ (h.trans (one_smul _ _).symm)
    refine ⟨n, fun ⟨b, c⟩ hp => ⟨?_, fun ⟨b', c'⟩ hp' ⟨b'', c''⟩ hp'' => ?_⟩⟩
    · obtain ⟨hb, hc⟩ := mem_widePairs.1 hp
      dsimp only
      rw [e₁ c c (c + n) (by omega) (by omega), (e₂ _ (mem_wideTriples.2 (by omega))).1,
        (e₃ _ (mem_wideTriples.2 (by omega))).1, hs' _ (mem_wideTriples.2 (by omega))]
      simp
    · obtain ⟨hb, hc⟩ := mem_widePairs.1 hp
      obtain ⟨hb', hc'⟩ := mem_widePairs.1 hp'
      obtain ⟨hb'', hc''⟩ := mem_widePairs.1 hp''
      dsimp only
      rw [e₁ c c' (c + c' + c'' + n) (by omega) (by omega),
        e₁ c' c'' (c + c' + c'' + n) (by omega) (by omega),
        e₁ c c'' (c + c' + c'' + n) (by omega) (by omega),
        ← (e₂ (0, b, c) (mem_wideTriples.2 (by omega))).2 (0, b', c') (mem_wideTriples.2 (by omega))
          (0, b'', c'') (mem_wideTriples.2 (by omega)),
        ← (e₃ (0, c, c + c' + c'' + n) (mem_wideTriples.2 (by omega))).2 (0, c', c + c' + c'' + n)
          (mem_wideTriples.2 (by omega)) (0, c'', c + c' + c'' + n) (mem_wideTriples.2 (by omega)),
        ← hs (0, c, c + c' + c'' + n) (mem_wideTriples.2 (by omega)) (0, c', c + c' + c'' + n)
          (mem_wideTriples.2 (by omega)) (0, c'', c + c' + c'' + n) (mem_wideTriples.2 (by omega)),
        Category.assoc, reassoc_of% e₅ ((σ (0, c, c + c' + c'' + n) (0, c', c + c' + c'' + n))⁻¹ •
          leftRatio u (0, c, c + c' + c'' + n) (0, c', c + c' + c'' + n) X) (0, b', c')
          (mem_wideTriples.2 (by omega)) (0, b'', c'') (mem_wideTriples.2 (by omega))]
      simp [smul_smul, mul_comm]
  · intro X Y
    obtain ⟨n₁, e₁⟩ := hl X
    obtain ⟨n₂, e₂⟩ := hl Y
    obtain ⟨n₃, e₃⟩ := exists_leftRatio_natural hnat X Y
    obtain ⟨n₄, e₄⟩ := exists_rightRatio_natural hnat X Y
    let n := n₁ + n₂ + n₃ + n₄
    refine ⟨n, fun f ⟨b, c⟩ hp ⟨b', c'⟩ hp' => ?_⟩
    obtain ⟨hb, hc⟩ := mem_widePairs.1 hp
    obtain ⟨hb', hc'⟩ := mem_widePairs.1 hp'
    dsimp only
    rw [e₁ c c' (c + c' + n) (by omega) (by omega), e₂ c c' (c + c' + n) (by omega) (by omega),
      reassoc_of% e₄ f (0, b, c) (mem_wideTriples.2 (by omega)) (0, b', c')
        (mem_wideTriples.2 (by omega)), Linear.comp_smul, e₃ f (0, c, c + c' + n)
        (mem_wideTriples.2 (by omega)) (0, c', c + c' + n) (mem_wideTriples.2 (by omega))]
    simp
  · intro A B
    obtain ⟨n₁, e₁⟩ := hl A
    obtain ⟨n₂, e₂⟩ := hl B
    obtain ⟨n₃, e₃⟩ := hl (A ⊗ B)
    obtain ⟨n₄, e₄⟩ := exists_assoc_right hnat hassoc A B
    obtain ⟨n₅, e₅⟩ := exists_ratio_formula hcomp hnat hassoc hσ h₁ A B
    refine ⟨n₁ + n₂ + n₃ + n₄ + n₅, fun b c e b' c' e' hb hb' => ?_⟩
    let n := n₁ + n₂ + n₃ + n₄ + n₅
    dsimp only
    rw [reassoc_of% e₄ 0 b c e 0 b' c' e' (by omega) (by omega),
      e₃ e e' (e + e' + n + n) (by omega) (by omega),
      e₁ e e' (e + e' + n + n) (by omega) (by omega),
      e₂ c c' (e + e' + n) (by omega) (by omega), Linear.comp_smul, Linear.comp_smul,
      e₅ c e c' e' (e + e' + n) (e + e' + n + n) (by omega) (by omega)]
    simp only [tensorHom_def, Linear.comp_smul, comp_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      MonoidalLinear.smul_whiskerRight, whiskerLeft_comp, Category.assoc, Linear.smul_comp,
      whisker_exchange_assoc]
    rw [smul_comm]

end Linear

end SatakeTheory
