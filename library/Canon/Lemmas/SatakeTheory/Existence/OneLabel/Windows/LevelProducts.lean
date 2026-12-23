import Canon.Lemmas.SatakeTheory.Existence.Eigen.DiagonalSystem
import Canon.Lemmas.SatakeTheory.Existence.Levels.Products

/-!
# Products of the values of a functor at all levels

Let `F` be a fully faithful functor from a semisimple monoidal category to a category with an
associative product.  For triples of levels with large gaps let there be natural isomorphisms from
the product of `F A` and `F B` to `F (A ⊗ B)`, associative up to constants that depend on levels
alone.  If a product of `F 𝟙` with itself cannot be associative up to a constant other than one,
then the constants are removed by factors for each triple of levels, which are read off at the unit,
and `F` is monoidal.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main definition and result

* `SatakeTheory.AssocProduct.IsStrictAt x`: products of `x` with itself that are associative up to an
  automorphism are associative.
* `SatakeTheory.exists_product_of_levels`: the monoidal structure.
-/

universe w v u v' u'

open CategoryTheory MonoidalCategory Opposite TensorCat

noncomputable section

namespace SatakeTheory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {D : Type u'} [Category.{v'} D] (t : AssocProduct D) (F : C ⥤ D)

/-- Every product of an object with itself that is associative up to an automorphism, with which it
commutes, is associative. -/
def AssocProduct.IsStrictAt (x : D) : Prop :=
  ∀ (e : t.obj x x ⟶ x) (s : x ⟶ x), IsIso e → IsIso s → t.map s (𝟙 x) ≫ e = e ≫ s →
    t.map (𝟙 x) s ≫ e = e ≫ s →
      t.map e (𝟙 x) ≫ e ≫ s = (t.assoc x x x).hom ≫ t.map (𝟙 x) e ≫ e → s = 𝟙 x

variable [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsLocallyFinite k C]
  [IsSemisimple C] [Simple (𝟙_ C)] [F.Full] [F.Faithful]
  {μ : ℕ × ℕ × ℕ → ∀ A B : C, t.obj (F.obj A) (F.obj B) ⟶ F.obj (A ⊗ B)}
  (hμ : ∀ A B, ∃ n, ∀ l ∈ wideTriples n, IsIso (μ l A B))
  (hnat : ∀ A A' B B' : C, ∃ n, ∀ l ∈ wideTriples n, ∀ (f : A ⟶ A') (g : B ⟶ B'),
    t.map (F.map f) (F.map g) ≫ μ l A' B' = μ l A B ≫ F.map (f ⊗ₘ g))

include hμ hnat

variable (k) in
include k in
/-- The levels are removed from products that are associative. -/
theorem exists_product_of_assoc_levels
    (hassoc : ∀ A B E : C, ∃ n, ∀ a b c e : ℕ, a + n ≤ b ∧ b + n ≤ c ∧ c + n ≤ e →
      t.map (μ (b, c, e) A B) (𝟙 _) ≫ μ (a, b, e) (A ⊗ B) E ≫ F.map (α_ A B E).hom =
        (t.assoc _ _ _).hom ≫ t.map (𝟙 _) (μ (a, b, c) B E) ≫ μ (a, c, e) A (B ⊗ E)) :
    ∃ m : ∀ A B : C, t.obj (F.obj A) (F.obj B) ⟶ F.obj (A ⊗ B),
      (∀ A B, IsIso (m A B)) ∧
      (∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'),
        t.map (F.map f) (F.map g) ≫ m A' B' = m A B ≫ F.map (f ⊗ₘ g)) ∧
      ∀ A B E : C, t.map (m A B) (𝟙 _) ≫ m (A ⊗ B) E ≫ F.map (α_ A B E).hom =
        (t.assoc _ _ _).hom ≫ t.map (𝟙 _) (m B E) ≫ m A (B ⊗ E) := by
  have huniv : ∀ A B X : C, ∃ n, ∀ l ∈ wideTriples n,
      Function.Bijective fun f : A ⊗ B ⟶ X => μ l A B ≫ F.map f := fun A B X =>
    (hμ A B).imp fun n h l hl => by
      have := h l hl
      exact ⟨fun f g e => F.map_injective ((cancel_epi _).1 e), fun g =>
        ⟨F.preimage (inv (μ l A B) ≫ g), by simp⟩⟩
  have hinj : ∀ A B E X : C, ∃ n, ∀ a b c e : ℕ, a + n ≤ b ∧ b + n ≤ c ∧ c + n ≤ e →
      Function.Injective fun f : (A ⊗ B) ⊗ E ⟶ X =>
        (t.map (μ (b, c, e) A B) (𝟙 (F.obj E)) ≫ μ (a, b, e) (A ⊗ B) E) ≫ F.map f :=
    fun A B E X => by
    obtain ⟨n, h⟩ := hμ A B
    obtain ⟨n', h'⟩ := hμ (A ⊗ B) E
    refine ⟨max n n', fun a b c e hl f g he => ?_⟩
    have := h (b, c, e) (mem_wideTriples.2 (by omega))
    have := h' (a, b, e) (mem_wideTriples.2 (by omega))
    exact F.map_injective ((cancel_epi _).1 he)
  obtain ⟨m, h₁, h₂, h₃⟩ := exists_levelFree_product
    (M₂ := fun A B => F ⋙ coyoneda.obj (op (t.obj (F.obj A) (F.obj B))))
    (M₃ := fun A B E => F ⋙ coyoneda.obj (op (t.obj (t.obj (F.obj A) (F.obj B)) (F.obj E))))
    (fun f g => Functor.whiskerLeft F (coyoneda.map (t.map (F.map f) (F.map g)).op))
    (fun {A B E Y X} x y => t.map x (𝟙 (F.obj E)) ≫ y)
    (fun {A B E Y X} x y => (t.assoc (F.obj A) (F.obj B) (F.obj E)).hom ≫ t.map (𝟙 _) x ≫ y)
    (fun x y f => (Category.assoc _ _ _).symm)
    (fun {A B E Y Y' X} x f y => by
      change t.map (x ≫ F.map f) (𝟙 (F.obj E)) ≫ y =
        t.map x (𝟙 _) ≫ t.map (F.map f) (F.map (𝟙 E)) ≫ y
      simp)
    (fun {A B E Y X X'} x y f => by
      change (t.assoc _ _ _).hom ≫ t.map (𝟙 (F.obj A)) x ≫ y ≫ F.map f =
        ((t.assoc _ _ _).hom ≫ t.map (𝟙 (F.obj A)) x ≫ y) ≫ F.map f
      simp)
    (fun {A B E Y Y' X} x f y => by
      change (t.assoc _ _ _).hom ≫ t.map (𝟙 (F.obj A)) (x ≫ F.map f) ≫ y =
        (t.assoc _ _ _).hom ≫ t.map (𝟙 _) x ≫ t.map (F.map (𝟙 A)) (F.map f) ≫ y
      simp)
    μ (fun A A' B B' => (hnat A A' B B').imp fun n h f g l hl => h l hl f g) huniv
    (fun A B E => (hassoc A B E).imp fun n h a b c e hl =>
      (Category.assoc _ _ _).trans (h a b c e hl)) hinj k
  refine ⟨m, fun A B => ?_, h₁, fun A B E => ?_⟩
  · obtain ⟨n, h⟩ := hμ A B
    obtain ⟨n', h'⟩ := h₃ A B
    let l := max n n'
    obtain ⟨e, he⟩ := h' l (l + l) (l + l + l) (by omega)
    have := h (l, l + l, l + l + l) (mem_wideTriples.2 (by omega))
    rw [he]
    exact inferInstanceAs (IsIso (μ (l, l + l, l + l + l) A B ≫ F.map e.hom))
  · simpa using h₂ A B E

variable (ht : t.IsStrictAt (F.obj (𝟙_ C))) {r : ℕ → ℕ → ℕ → ℕ → k}
  (hassoc : ∀ A B E : C, ∃ n, ∀ a b c e : ℕ, a + n ≤ b ∧ b + n ≤ c ∧ c + n ≤ e →
    t.map (μ (b, c, e) A B) (𝟙 _) ≫ μ (a, b, e) (A ⊗ B) E ≫ F.map (r a b c e • (α_ A B E).hom) =
      (t.assoc _ _ _).hom ≫ t.map (𝟙 _) (μ (a, b, c) B E) ≫ μ (a, c, e) A (B ⊗ E))

include ht hassoc

/-- **The constants of associativity** are quotients of constants for triples of levels. -/
theorem exists_level_scalars :
    ∃ κ : ℕ × ℕ × ℕ → k, ∃ n, (∀ l ∈ wideTriples n, κ l ≠ 0) ∧
      ∀ a b c e : ℕ, a + n ≤ b ∧ b + n ≤ c ∧ c + n ≤ e →
        κ (b, c, e) * κ (a, b, e) * r a b c e = κ (a, b, c) * κ (a, c, e) := by
  have hfin := IsLocallyFinite.finite_hom (k := k) (C := C)
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  obtain ⟨n₁, h₁⟩ := hμ (𝟙_ C) (𝟙_ C)
  obtain ⟨n₂, h₂⟩ := hnat (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C)
  obtain ⟨n₃, h₃⟩ := hnat (𝟙_ C ⊗ 𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C)
  obtain ⟨n₄, h₄⟩ := hnat (𝟙_ C) (𝟙_ C) (𝟙_ C ⊗ 𝟙_ C) (𝟙_ C)
  obtain ⟨n₅, h₅⟩ := hassoc (𝟙_ C) (𝟙_ C) (𝟙_ C)
  let n := max (max n₁ n₂) (max n₃ (max n₄ n₅))
  let σ : k → (F.obj (𝟙_ C) ⟶ F.obj (𝟙_ C)) := fun x => F.map (x • 𝟙 _)
  have hσ : ∀ x y, σ x ≫ σ y = σ (x * y) := fun x y => by
    simp only [σ, ← F.map_comp, Linear.smul_comp, Category.id_comp, smul_smul]
  have hσ' : Function.Injective σ := fun x y h =>
    smul_left_injective k (id_nonzero (𝟙_ C)) (F.map_injective h)
  have hσ₀ : ∀ x, IsIso (σ x) → x ≠ 0 := fun x h hx => by
    subst hx
    have := isIso_of_reflects_iso ((0 : k) • 𝟙 (𝟙_ C)) F
    exact id_nonzero (𝟙_ C) ((cancel_epi ((0 : k) • 𝟙 (𝟙_ C))).1 (by simp))
  have hσ₁ : σ 1 = 𝟙 _ := by simp [σ]
  let ε : ℕ × ℕ × ℕ → (t.obj (F.obj (𝟙_ C)) (F.obj (𝟙_ C)) ⟶ F.obj (𝟙_ C)) := fun l =>
    μ l (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom
  let l₀ := (n, n + n, n + n + n)
  have hl₀ : l₀ ∈ wideTriples n := mem_wideTriples.2 (by omega)
  have hε : ∀ l ∈ wideTriples n, IsIso (ε l) := fun l hl => by
    have := h₁ l (antitone_wideTriples (by omega) hl)
    infer_instance
  have hε₀ := hε l₀ hl₀
  have hκ : ∀ l, ∃ κ : k, ε l = ε l₀ ≫ σ κ := fun l => by
    obtain ⟨κ, hκ⟩ := endomorphism_simple_eq_smul_id k (F.preimage (inv (ε l₀) ≫ ε l))
    exact ⟨κ, by simp only [σ, hκ, F.map_preimage, IsIso.hom_inv_id_assoc]⟩
  choose κ hκ using hκ
  have hκ₀ : ∀ l ∈ wideTriples n, κ l ≠ 0 := fun l hl => hσ₀ _ (by
    have := hε l hl
    rw [hκ] at this
    exact IsIso.of_isIso_comp_left (ε l₀) _)
  have hl : ∀ x, t.map (σ x) (𝟙 _) ≫ ε l₀ = ε l₀ ≫ σ x := fun x => by
    have := h₂ l₀ (antitone_wideTriples (by omega) hl₀) (x • 𝟙 _) (𝟙 _)
    rw [F.map_id] at this
    simp only [σ, ε, reassoc_of% this, Category.assoc, ← F.map_comp]
    simp
  have hr : ∀ x, t.map (𝟙 _) (σ x) ≫ ε l₀ = ε l₀ ≫ σ x := fun x => by
    have := h₂ l₀ (antitone_wideTriples (by omega) hl₀) (𝟙 _) (x • 𝟙 _)
    rw [F.map_id] at this
    simp only [σ, ε, reassoc_of% this, Category.assoc, ← F.map_comp]
    simp
  refine ⟨κ, n, hκ₀, fun a b c e hq => ?_⟩
  have key : t.map (ε (b, c, e)) (𝟙 _) ≫ ε (a, b, e) ≫ σ (r a b c e) =
      (t.assoc _ _ _).hom ≫ t.map (𝟙 _) (ε (a, b, c)) ≫ ε (a, c, e) := by
    have e₁ : t.map (ε (b, c, e)) (𝟙 (F.obj (𝟙_ C))) = t.map (μ (b, c, e) _ _) (𝟙 _) ≫
        t.map (F.map (λ_ (𝟙_ C)).hom) (F.map (𝟙 _)) := by simp [ε]
    have e₂ : t.map (𝟙 (F.obj (𝟙_ C))) (ε (a, b, c)) = t.map (𝟙 _) (μ (a, b, c) _ _) ≫
        t.map (F.map (𝟙 _)) (F.map (λ_ (𝟙_ C)).hom) := by simp [ε]
    have e₃ : ((λ_ (𝟙_ C)).hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom ≫ (r a b c e • 𝟙 _) =
        (r a b c e • (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom) ≫ (𝟙 _ ⊗ₘ (λ_ (𝟙_ C)).hom) ≫ (λ_ _).hom := by
      simp [unitors_equal]
    have h₃ := h₃ (a, b, e) (mem_wideTriples.2 (by omega)) (λ_ (𝟙_ C)).hom (𝟙 _)
    have h₄ := h₄ (a, c, e) (mem_wideTriples.2 (by omega)) (𝟙 _) (λ_ (𝟙_ C)).hom
    rw [e₁, e₂]
    simp only [ε, σ, Category.assoc, reassoc_of% h₃, reassoc_of% h₄, ← F.map_comp]
    rw [e₃, ← reassoc_of% h₅ a b c e (by omega)]
    simp only [F.map_comp]
  clear_value σ ε
  have e₁ : ∀ x, t.map (ε l₀ ≫ σ x) (𝟙 (F.obj (𝟙_ C))) ≫ ε l₀ =
      t.map (ε l₀) (𝟙 _) ≫ ε l₀ ≫ σ x := fun x => by
    have := t.map_comp (ε l₀) (σ x) (𝟙 (F.obj (𝟙_ C))) (𝟙 _)
    rw [Category.comp_id] at this
    rw [← this, Category.assoc, hl]
  have e₂ : ∀ x, t.map (𝟙 (F.obj (𝟙_ C))) (ε l₀ ≫ σ x) ≫ ε l₀ =
      t.map (𝟙 _) (ε l₀) ≫ ε l₀ ≫ σ x := fun x => by
    have := t.map_comp (𝟙 (F.obj (𝟙_ C))) (𝟙 _) (ε l₀) (σ x)
    rw [Category.comp_id] at this
    rw [← this, Category.assoc, hr]
  have hne : κ (a, b, c) * κ (a, c, e) ≠ 0 := mul_ne_zero (hκ₀ _ (mem_wideTriples.2 (by omega)))
    (hκ₀ _ (mem_wideTriples.2 (by omega)))
  rw [hκ (b, c, e), hκ (a, b, e), hκ (a, b, c), hκ (a, c, e), Category.assoc, reassoc_of% e₁,
    reassoc_of% e₂, hσ, hσ, hσ] at key
  have key' := congrArg (· ≫ σ (κ (a, b, c) * κ (a, c, e))⁻¹) key
  simp only [Category.assoc, hσ, mul_inv_cancel₀ hne, hσ₁, Category.comp_id] at key'
  have hi : IsIso ((t.map (ε l₀) (𝟙 (F.obj (𝟙_ C))) ≫ ε l₀) ≫ σ (κ (b, c, e) *
      (κ (a, b, e) * r a b c e) * (κ (a, b, c) * κ (a, c, e))⁻¹)) := by
    rw [Category.assoc, key']
    infer_instance
  rw [mul_assoc, ← mul_inv_eq_one₀ hne]
  exact hσ' ((ht _ _ hε₀ ((isIso_comp_left_iff _ _).1 hi) (hl _) (hr _) key').trans hσ₁.symm)

/-- **Products at all levels make a functor monoidal** when they are natural and associative up to
constants that depend on levels alone. -/
theorem exists_product_of_levels :
    ∃ m : ∀ A B : C, t.obj (F.obj A) (F.obj B) ⟶ F.obj (A ⊗ B),
      (∀ A B, IsIso (m A B)) ∧
      (∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'),
        t.map (F.map f) (F.map g) ≫ m A' B' = m A B ≫ F.map (f ⊗ₘ g)) ∧
      ∀ A B E : C, t.map (m A B) (𝟙 _) ≫ m (A ⊗ B) E ≫ F.map (α_ A B E).hom =
        (t.assoc _ _ _).hom ≫ t.map (𝟙 _) (m B E) ≫ m A (B ⊗ E) := by
  obtain ⟨κ, N, hκ, h⟩ := exists_level_scalars t F hμ hnat ht hassoc
  refine exists_product_of_assoc_levels k t F (μ := fun l A B => μ l A B ≫ F.map ((κ l)⁻¹ • 𝟙 _))
    (fun A B => ?_) (fun A A' B B' => ?_) fun A B E => ?_
  · obtain ⟨n, h⟩ := hμ A B
    refine ⟨max n N, fun l hl => ?_⟩
    have := h l (antitone_wideTriples (by omega) hl)
    have hl' := hκ l (antitone_wideTriples (by omega) hl)
    have : IsIso ((κ l)⁻¹ • 𝟙 (A ⊗ B)) :=
      ⟨κ l • 𝟙 _, by simp [smul_smul, hl'], by simp [smul_smul, hl']⟩
    infer_instance
  · obtain ⟨n, h⟩ := hnat A A' B B'
    refine ⟨n, fun l hl f g => ?_⟩
    rw [reassoc_of% h l hl, Category.assoc, ← F.map_comp, ← F.map_comp]
    simp
  · obtain ⟨n₁, h₁⟩ := hassoc A B E
    obtain ⟨n₂, h₂⟩ := hnat (A ⊗ B) (A ⊗ B) E E
    obtain ⟨n₃, h₃⟩ := hnat A A (B ⊗ E) (B ⊗ E)
    refine ⟨max (max n₁ n₂) (max n₃ N), fun a b c e hl => ?_⟩
    have e₁ := t.map_comp (μ (b, c, e) A B) (F.map ((κ (b, c, e))⁻¹ • 𝟙 _)) (𝟙 (F.obj E))
      (F.map (𝟙 _))
    have e₂ := t.map_comp (𝟙 (F.obj A)) (F.map (𝟙 _)) (μ (a, b, c) B E)
      (F.map ((κ (a, b, c))⁻¹ • 𝟙 _))
    rw [F.map_id, Category.comp_id] at e₁ e₂
    rw [← e₁, ← e₂, Category.assoc, ← F.map_id, ← F.map_id]
    simp only [Category.assoc]
    rw [reassoc_of% h₂ (a, b, e) (mem_wideTriples.2 (by omega)),
      reassoc_of% h₃ (a, c, e) (mem_wideTriples.2 (by omega)), F.map_id, F.map_id,
      ← reassoc_of% h₁ a b c e (by omega)]
    have key : (κ (a, b, e))⁻¹ * (κ (b, c, e))⁻¹ =
        (κ (a, c, e))⁻¹ * (κ (a, b, c))⁻¹ * r a b c e := by
      have := hκ (a, b, c) (mem_wideTriples.2 (by omega))
      have := hκ (a, c, e) (mem_wideTriples.2 (by omega))
      have := hκ (b, c, e) (mem_wideTriples.2 (by omega))
      have := hκ (a, b, e) (mem_wideTriples.2 (by omega))
      field_simp
      linear_combination -h a b c e (by omega)
    have e₃ : ((κ (b, c, e))⁻¹ • 𝟙 (A ⊗ B) ⊗ₘ 𝟙 E) ≫ ((κ (a, b, e))⁻¹ • 𝟙 _) ≫ (α_ A B E).hom =
        (r a b c e • (α_ A B E).hom) ≫ (𝟙 A ⊗ₘ (κ (a, b, c))⁻¹ • 𝟙 _) ≫
          ((κ (a, c, e))⁻¹ • 𝟙 _) := by
      simp [smul_smul, key]
    simp only [← F.map_comp, e₃]

end SatakeTheory
