import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.PowerLetters
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.PowerProducts

/-!
# Alternating maps that die

In a closed symmetric monoidal triangulated category over the rational numbers let `q : A ⟶ B` be
the cofibre of a map from the unit, and let there be no maps of negative degree between the objects
built from products of `A`, `B` and other objects.  If the maps from an exterior power of `B` to a
class of objects die on `T ⟶ A`, then so do those from the exterior power of `A` of twice the order.

## Main results

* `SatakeTheory.CoarseFunctor.exists_charPowMap_comp_eq`: maps from a power of `A` that come from `B`.
* `SatakeTheory.CoarseFunctor.DiesOnPower.of_cofibre`: twice the order.
-/

universe v u

open CategoryTheory Limits MonoidalCategory BraidRep Pretriangulated

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Split

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

instance isSplitEpi_tensorHom {A B A' B' : D} (f : A ⟶ B) (g : A' ⟶ B') [IsSplitEpi f]
    [IsSplitEpi g] : IsSplitEpi (f ⊗ₘ g) :=
  ⟨⟨section_ f ⊗ₘ section_ g, by simp [tensorHom_comp_tensorHom]⟩⟩

instance isSplitEpi_whiskerLeft {A B : D} (C : D) (f : A ⟶ B) [IsSplitEpi f] :
    IsSplitEpi (C ◁ f) :=
  inferInstanceAs (IsSplitEpi ((tensorLeft C).map f))

instance isSplitEpi_whiskerRight {A B : D} (C : D) (f : A ⟶ B) [IsSplitEpi f] :
    IsSplitEpi (f ▷ C) :=
  inferInstanceAs (IsSplitEpi ((tensorRight C).map f))

theorem insertFirst_whiskerRight {A : D} (φ : 𝟙_ D ⟶ A) (Y Z : D) :
    insertFirst φ Y ▷ Z ≫ (α_ A Y Z).hom = insertFirst φ (Y ⊗ Z) := by
  simp [insertFirst]

end Split

section Letters

variable {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D] [SymmetricCategory D]
  [Linear ℚ D] [IsIdempotentComplete D] [MonoidalPreadditive D] (χ : ℤˣ →* ℤˣ) {A : D}

/-- Multiplying a product by a letter. -/
@[reassoc]
theorem letterMul_mul (a b : ℕ) : letterMul χ A a ▷ charPow χ A b ≫ charPow.mul χ A (a + 1) b =
    (α_ _ _ _).hom ≫ A ◁ charPow.mul χ A a b ≫ letterMul χ A (b + a) := by
  have h₁ : (charPow.πSucc χ A a ⊗ₘ charPow.π χ A b) ≫ charPow.mul χ A (a + 1) b =
      (α_ _ _ _).hom ≫ A ◁ (tensorPowMul A a b).hom ≫ charPow.πSucc χ A (b + a) :=
    (charPow.π_mul χ A (a + 1) b).trans (Category.assoc _ _ _)
  have h₂ : A ◁ (charPow.π χ A a ⊗ₘ charPow.π χ A b) ≫ A ◁ charPow.mul χ A a b ≫
      letterMul χ A (b + a) = A ◁ (tensorPowMul A a b).hom ≫ charPow.πSucc χ A (b + a) := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, charPow.π_mul,
      MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_π_letterMul]
  rw [← cancel_epi (A ◁ charPow.π χ A a ⊗ₘ charPow.π χ A b), ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, whiskerLeft_π_letterMul, Category.comp_id, h₁, ← h₂]
  simp only [← id_tensorHom, associator_naturality_assoc]

variable (A) in
omit [MonoidalPreadditive D] in
/-- The power of order `0` is the unit. -/
def powUnit : 𝟙_ D ≅ charPow χ A 0 :=
  (charPowIso χ A 0).symm

@[reassoc]
theorem powUnit_mul (b : ℕ) : (powUnit χ A).hom ▷ charPow χ A b ≫ charPow.mul χ A 0 b =
    (λ_ (charPow χ A b)).hom := by
  rw [← cancel_epi (𝟙_ D ◁ charPow.π χ A b), ← tensorHom_def'_assoc]
  exact (charPow.π_mul χ A 0 b).trans (leftUnitor_naturality _).symm

variable (φ : 𝟙_ D ⟶ A)

/-- Multiplying a product with a map from the unit. -/
@[reassoc]
theorem powInsert_mul (a b : ℕ) : powInsert χ φ a ▷ charPow χ A b ≫ charPow.mul χ A (a + 1) b =
    charPow.mul χ A a b ≫ powInsert χ φ (b + a) := by
  rw [powInsert, comp_whiskerRight, Category.assoc, letterMul_mul, ← Category.assoc,
    insertFirst_whiskerRight, insertFirst_naturality_assoc, powInsert]

/-- The multiplication with a map from the unit kills a product if it kills the second factor. -/
theorem mul_powInsert_eq_zero {K : D} {b : ℕ} {k : K ⟶ charPow χ A b}
    (hk : k ≫ powInsert χ φ b = 0) (a : ℕ) :
    charPow χ A a ◁ k ≫ charPow.mul χ A a b ≫ powInsert χ φ (b + a) = 0 := by
  induction a with
  | zero =>
    rw [← cancel_epi ((powUnit χ A).hom ▷ K), ← whisker_exchange_assoc, powUnit_mul_assoc,
      leftUnitor_naturality_assoc]
    exact (congrArg _ hk).trans (comp_zero.trans comp_zero.symm)
  | succ a ih =>
    have h : A ◁ charPow χ A a ◁ k ≫ A ◁ charPow.mul χ A a b ≫ A ◁ powInsert χ φ (b + a) = 0 := by
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, ih,
        MonoidalPreadditive.whiskerLeft_zero]
    rw [← cancel_epi (letterMul χ A a ▷ K), ← whisker_exchange_assoc, letterMul_mul_assoc]
    change _ ≫ _ ≫ _ ≫ letterMul χ A (b + a) ≫ powInsert χ φ (b + a + 1) = _
    rw [letterMul_powInsert]
    simp [reassoc_of% h]

end Letters

section Internal

variable {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D] [MonoidalClosed D]

theorem curry_eq_zero_iff {K Y N : D} {f : K ⊗ Y ⟶ N} : MonoidalClosed.curry f = 0 ↔ f = 0 := by
  have h : (0 : Y ⟶ (ihom K).obj N) = MonoidalClosed.curry 0 := by
    rw [MonoidalClosed.curry_eq, Functor.map_zero, comp_zero]
  rw [h, MonoidalClosed.curry_injective.eq_iff]

variable [SymmetricCategory D]

/-- If maps from a power to internal homomorphisms die, so do maps with parameters. -/
theorem DiesOnPower.whiskerRight_comp [Linear ℚ D] [IsIdempotentComplete D] {P : ObjectProperty D}
    {χ : ℤˣ →* ℤˣ} {T B K N : D} {τ : T ⟶ B} {n : ℕ} (h : DiesOnPower P χ τ n)
    (hN : P ((ihom K).obj N)) (f : charPow χ B n ⊗ K ⟶ N) :
    (tensorPowMap τ n ≫ charPow.π χ B n) ▷ K ≫ f = 0 := by
  have h₁ := h _ hN (MonoidalClosed.curry ((β_ K _).hom ≫ f))
  rw [← Category.assoc, ← MonoidalClosed.curry_natural_left, curry_eq_zero_iff,
    BraidedCategory.braiding_naturality_right_assoc] at h₁
  rwa [← cancel_epi (β_ K _).hom, comp_zero]

theorem NoNegativeMaps.ihom_obj [HasShift D ℤ] [∀ M : D, (tensorRight M).CommShift ℤ] {V W Y : D}
    (h : NoNegativeMaps (W ⊗ V) Y) : NoNegativeMaps W ((ihom V).obj Y) := fun n hn f => by
  rw [← MonoidalClosed.curry_uncurry f, curry_eq_zero_iff, ← cancel_epi (β_ (W⟦n⟧) V).hom,
    ← cancel_epi (((tensorRight V).commShiftIso n).inv.app W)]
  exact (h n hn _).trans (h n hn _).symm

end Internal

variable {D : Type u} [Category.{v} D] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
  [SymmetricCategory D] [Linear ℚ D] [IsIdempotentComplete D] [MonoidalPreadditive D]
  [MonoidalClosed D] [∀ M : D, (tensorRight M).CommShift ℤ]
  [∀ M : D, (tensorRight M).IsTriangulated] {κ : Type*} {X : κ → D}
  {a b : κ} {φ : 𝟙_ D ⟶ X a} {q : X a ⟶ X b} {δ : X b ⟶ (𝟙_ D)⟦(1 : ℤ)⟧}
  (hT : Triangle.mk φ q δ ∈ distTriang D) {m : ℕ}
include hT

/-- **Maps from a power of `A`** that vanish after the multiplication with `φ` come from the power
of the cofibre. -/
theorem exists_charPowMap_comp_eq {Y : D} (hY : ∀ W, BuiltFrom X W → NoNegativeMaps W Y)
    (χ : ℤˣ →* ℤˣ) {f : charPow χ (X a) (m + 1) ⟶ Y} (hf : powInsert χ φ m ≫ f = 0) :
    ∃ g, charPowMap χ q (m + 1) ≫ g = f := by
  have hX (c : κ) : BuiltFrom X (X c) := .retract (.ofIso (ρ_ _).symm) (.tensor c .unit)
  obtain ⟨g, hg⟩ := exists_tensorPowMap_comp_eq hT
    (S := fun Y => ∀ W, BuiltFrom X W → NoNegativeMaps W Y)
    (fun Y hY W hW => (hY _ (hW.tensor_built (hX a))).ihom_obj)
    (fun Y hY W hW => (hY _ (hW.tensor_built (hX b))).ihom_obj) (fun Y hY n f hf => by
      obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₃ _ ((tensorRight _).map_distinguished _ hT) f hf
      exact (congrArg _ (hY _ (.tensor_built .unit (.tensorPow_built a n)) 1 one_pos g)).trans
        comp_zero) m hY (f := charPow.π χ (X a) (m + 1) ≫ f) fun σ => by
      rw [← Category.assoc (permPow _ _ σ).hom, permPow_comp_π, Preadditive.zsmul_comp,
        Preadditive.comp_zsmul, ← Category.assoc, ← π_powInsert, Category.assoc, hf, comp_zero,
        smul_zero]
  exact ⟨charPow.ι χ (X b) (m + 1) ≫ g, by
    rw [charPowMap_ι_assoc, hg, ← Category.assoc, charPow.ι_π, Category.id_comp]⟩

variable (hX : ∀ Y Z, BuiltFrom X Y → BuiltFrom X Z → NoNegativeMaps Y Z) {K : D}
  {k : K ⟶ altPow (X a) (m + 1)} {ε : altPow (X b) (m + 1) ⟶ K⟦(1 : ℤ)⟧}
  (hK : Triangle.mk k (charPowMap (MonoidHom.id _) q (m + 1)) ε ∈ distTriang D)
  (hKX : BuiltFrom X K)
include hX hK hKX

/-- On the fibre of the exterior powers the product comes from the cofibre. -/
theorem exists_whiskerRight_charPowMap_comp_eq : ∃ g : altPow (X b) (m + 1) ⊗ K ⟶ _,
    charPowMap (MonoidHom.id _) q (m + 1) ▷ K ≫ g =
      altPow (X a) (m + 1) ◁ k ≫ charPow.mul (MonoidHom.id _) (X a) (m + 1) (m + 1) := by
  have hk : k ≫ powInsert (MonoidHom.id _) φ (m + 1) = 0 := by
    obtain ⟨g, hg⟩ := exists_charPowMap_comp_eq hT
      (fun W hW => hX _ _ hW (.charPow_built (MonoidHom.id _) a (m + 2))) (MonoidHom.id _)
      (powInsert_powInsert m φ)
    rw [← hg, ← Category.assoc]
    exact (congrArg (· ≫ g) (comp_distTriang_mor_zero₁₂ _ hK)).trans zero_comp
  obtain ⟨g, hg⟩ := exists_charPowMap_comp_eq hT (m := m)
    (Y := (ihom K).obj (altPow (X a) (m + 1 + (m + 1))))
    (fun W hW => (hX _ _ (hW.tensor_built hKX) (.charPow_built _ a _)).ihom_obj) (MonoidHom.id _)
    (f := MonoidalClosed.curry ((β_ K _).hom ≫ altPow (X a) (m + 1) ◁ k ≫
      charPow.mul (MonoidHom.id _) (X a) (m + 1) (m + 1))) (by
    rw [← MonoidalClosed.curry_natural_left, curry_eq_zero_iff,
      BraidedCategory.braiding_naturality_right_assoc, ← whisker_exchange_assoc, powInsert_mul]
    exact (congrArg _ (mul_powInsert_eq_zero _ φ hk m)).trans comp_zero)
  refine ⟨(β_ _ K).hom ≫ MonoidalClosed.uncurry g, ?_⟩
  rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left, hg,
    MonoidalClosed.uncurry_curry, SymmetricCategory.symmetry_assoc]

/-- **Alternating maps** that die on `T` for the cofibre die for twice as many factors. -/
theorem DiesOnPower.of_cofibre {P P' : ObjectProperty D} {T : D} {τ : T ⟶ X a}
    (hP : ∀ N, P N → P' ((ihom K).obj N))
    (hP' : ∀ N, P N → P' ((ihom (tensorPow T (m + 1))).obj N))
    (h : DiesOnPower P' (MonoidHom.id _) (τ ≫ q) (m + 1)) :
    DiesOnPower P (MonoidHom.id _) τ (m + 1 + (m + 1)) := by
  intro N hN f
  obtain ⟨g, hg⟩ := exists_whiskerRight_charPowMap_comp_eq hT hX hK hKX
  let u : tensorPow T (m + 1) ⟶ altPow (X a) (m + 1) :=
    tensorPowMap τ (m + 1) ≫ charPow.π _ (X a) (m + 1)
  let v : altPow (X a) (m + 1) ⊗ altPow (X a) (m + 1) ⟶ N :=
    charPow.mul (MonoidHom.id _) (X a) (m + 1) (m + 1) ≫ f
  have hu : u ≫ charPowMap (MonoidHom.id _) q (m + 1) =
      tensorPowMap (τ ≫ q) (m + 1) ≫ charPow.π (MonoidHom.id _) (X b) (m + 1) := by
    rw [Category.assoc, π_charPowMap, tensorPowMap_comp, Category.assoc]
  have h₁ : u ▷ K ≫ altPow (X a) (m + 1) ◁ k ≫ v = 0 := by
    have h₂ := h.whiskerRight_comp (hP N hN) (g ≫ f)
    rwa [← hu, comp_whiskerRight, Category.assoc, ← Category.assoc _ g, hg, Category.assoc] at h₂
  have h₂ : k ▷ _ ≫ (β_ _ (tensorPow T (m + 1))).hom ≫ u ▷ _ ≫ v = 0 := by
    rw [BraidedCategory.braiding_naturality_left_assoc, whisker_exchange_assoc, h₁, comp_zero]
  obtain ⟨g', hg'⟩ : ∃ g' : altPow (X b) (m + 1) ⊗ tensorPow T (m + 1) ⟶ N,
      charPowMap (MonoidHom.id _) q (m + 1) ▷ _ ≫ g' = (β_ _ _).hom ≫ u ▷ _ ≫ v := by
    obtain ⟨g', hg'⟩ := Triangle.yoneda_exact₂ _ ((tensorRight _).map_distinguished _ hK) _ h₂
    exact ⟨g', hg'.symm⟩
  have h₃ : (u ⊗ₘ u) ≫ v = 0 := by
    have h₄ := h.whiskerRight_comp (hP' N hN) g'
    rw [← hu, comp_whiskerRight, Category.assoc, hg',
      BraidedCategory.braiding_naturality_left_assoc] at h₄
    rwa [← cancel_epi (β_ _ _).hom, comp_zero, tensorHom_def'_assoc]
  rw [← cancel_epi (tensorPowMul T (m + 1) (m + 1)).hom, comp_zero,
    ← tensorPowMap_tensorPowMul_assoc, ← charPow.π_mul_assoc, tensorHom_comp_tensorHom_assoc]
  exact h₃

end SatakeTheory.CoarseFunctor

end
