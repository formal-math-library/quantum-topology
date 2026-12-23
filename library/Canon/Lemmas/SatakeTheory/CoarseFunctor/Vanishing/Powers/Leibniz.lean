import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.PowerLetters
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.PowerProducts

/-!
# The Leibniz rule for symmetric powers

In a symmetric monoidal category over the rational numbers let `φ` be a map from the unit to `X`.
The multiplication with `φ` from a symmetric or exterior power of `X` to the next one and the
splitting off of a letter satisfy the relation of the multiplication by a variable and the
derivation in its direction.  So the coproducts of symmetric powers turn the multiplication with `φ`
into a sum of the multiplications in the two factors.  Here this is proved after a map from the
second factor that kills the multiples of `φ`.

## Main results

* `SatakeTheory.CoarseFunctor.powInsert_letterComul`: multiplying with `φ` and splitting off a letter.
* `SatakeTheory.CoarseFunctor.comul_succ`: coproducts letter by letter.
* `SatakeTheory.CoarseFunctor.powInsert_comul`: the rule for coproducts.
-/

universe v u

open CategoryTheory Limits MonoidalCategory BraidRep Equiv

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D] [SymmetricCategory D]
  [Linear ℚ D] [IsIdempotentComplete D] (χ : ℤˣ →* ℤˣ) {X : D} (n : ℕ)

theorem π_mem_invariants : charPow.π χ X n ∈ (letterRep X _ χ n).invariants :=
  mem_invariants_letterRep_iff.2 (permPow_comp_π χ X n)

theorem ι_average_comp {Y : D} (f : tensorPow X n ⟶ Y) :
    charPow.ι χ X n ≫ average χ X n ≫ f = charPow.ι χ X n ≫ f := by
  rw [← charPow.π_ι, Category.assoc, ← Category.assoc, charPow.ι_π, Category.id_comp]

variable [MonoidalPreadditive D] (φ : 𝟙_ D ⟶ X)

/-- **The derivation** in the direction of a letter. -/
theorem powInsert_letterComul :
    (n + 2 : ℚ) • (powInsert χ φ (n + 1) ≫ letterComul χ X (n + 1)) =
      insertFirst φ (charPow χ X (n + 1)) +
        (((χ (-1) : ℤˣ) : ℤ) : ℚ) • (n + 1 : ℚ) • (letterComul χ X n ≫ X ◁ powInsert χ φ n) := by
  have hc := removeLetter_letterRep (Y := charPow χ X (n + 1)) χ φ
  have h := contract_insertions_add (V := fun m => tensorPow X m ⟶ charPow χ X (n + 1))
    (W := fun m => tensorPow X m ⟶ X ⊗ charPow χ X (n + 1))
    (insertLetter_letterRep χ (𝟙 (X ⊗ charPow χ X (n + 1)))) (removeLetter_letterRep χ φ)
    (removeLetter_swap_insertLetter χ) (π_mem_invariants χ (n + 1))
  rw [insertions_letterRep χ _ (π_mem_invariants χ (n + 1)), insertions_letterRep χ _
    (contract_mem_invariants (V := fun m => tensorPow X m ⟶ charPow χ X (n + 1)) hc
      (π_mem_invariants χ (n + 1))), map_smul] at h
  have h₁ : charPow.ι χ X (n + 1) ≫ removeLetter φ (n + 1) (average χ X (n + 1 + 1) ≫
      insertLetter (𝟙 _) (n + 1) (charPow.π χ X (n + 1))) =
        powInsert χ φ (n + 1) ≫ letterComul χ X (n + 1) := by
    rw [← Category.id_comp (powInsert χ φ (n + 1)), ← charPow.ι_π, Category.assoc, Category.assoc,
      π_powInsert_assoc, ← charPow.π_ι, Category.assoc]
    exact congrArg (fun f => _ ≫ _ ≫ _ ≫ charPow.ι χ X (n + 1 + 1) ≫ f) (Category.comp_id _)
  have h₂ : charPow.ι χ X (n + 1) ≫ removeLetter φ (n + 1)
      (insertLetter (𝟙 (X ⊗ charPow χ X (n + 1))) (n + 1) (charPow.π χ X (n + 1))) =
        insertFirst φ (charPow χ X (n + 1)) := by
    refine (congrArg _ (insertFirst_naturality_assoc φ _ _)).trans ?_
    rw [Category.comp_id, ← Category.assoc, charPow.ι_π, Category.id_comp]
  have h₃ : charPow.ι χ X (n + 1) ≫ average χ X (n + 1) ≫ insertLetter (𝟙 _) n
      (removeLetter φ n (charPow.π χ X (n + 1))) = letterComul χ X n ≫ X ◁ powInsert χ φ n := by
    have h : removeLetter φ n (charPow.π χ X (n + 1)) = charPow.π χ X n ≫ powInsert χ φ n :=
      (π_powInsert χ n φ).symm
    rw [ι_average_comp, h, letterComul, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    exact congrArg (charPow.ι χ X (n + 1) ≫ ·) (Category.comp_id _)
  have h₄ := congrArg (charPow.ι χ X (n + 1) ≫ ·) h
  simp only [Linear.comp_smul, Preadditive.comp_add, h₁, h₂, h₃] at h₄
  rw [← h₄]
  push_cast
  ring_nf

omit [MonoidalPreadditive D] in
theorem ι_comp_permPow (σ : Perm (Fin n)) :
    charPow.ι χ X n ≫ (permPow X n σ).hom = ((χ (Perm.sign σ) : ℤˣ) : ℤ) • charPow.ι χ X n := by
  have h : average χ X n ≫ (permPow X n σ).hom = ((χ (Perm.sign σ) : ℤˣ) : ℤ) • average χ X n := by
    rw [average, Linear.smul_comp, Preadditive.sum_comp, smul_comm]
    refine congrArg _ ?_
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
    have h : (permPow X n (σ * τ)).hom = (permPow X n τ).hom ≫ (permPow X n σ).hom := by
      rw [map_mul]
      rfl
    rw [Equiv.coe_mulLeft, h, Preadditive.zsmul_comp, smul_smul, map_mul, map_mul, Units.val_mul,
      ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  have h' := ι_average_comp χ n (𝟙 (tensorPow X n))
  rw [Category.comp_id, Category.comp_id] at h'
  rw [← h', Category.assoc, h, Preadditive.comp_zsmul]

theorem ιSucc_average : charPow.ιSucc χ X n ≫ X ◁ average χ X n = charPow.ιSucc χ X n := by
  have h (τ : Perm (Fin n)) : charPow.ιSucc χ X n ≫ X ◁ (permPow X n τ).hom =
      ((χ (Perm.sign τ) : ℤˣ) : ℤ) • charPow.ιSucc χ X n := by
    have h₁ := ι_comp_permPow χ (X := X) (n + 1) (Perm.decomposeFin.symm (0, τ))
    rwa [permPow_decomposeFin, Perm.decomposeFin.symm_sign, if_pos rfl, one_mul] at h₁
  change _ ≫ (tensorLeft X).map (average χ X n) = _
  rw [average, Functor.map_smul, Functor.map_sum, Linear.comp_smul, Preadditive.comp_sum]
  have h₁ (τ : Perm (Fin n)) : charPow.ιSucc χ X n ≫
      (tensorLeft X).map (((χ (Perm.sign τ) : ℤˣ) : ℤ) • (permPow X n τ).hom) =
        charPow.ιSucc χ X n := by
    rw [Functor.map_zsmul, Preadditive.comp_zsmul]
    refine (congrArg _ (h τ)).trans ?_
    rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  rw [Finset.sum_congr rfl fun τ _ => h₁ τ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero), one_smul]

omit [MonoidalPreadditive D] in
/-- Splitting off no letters. -/
theorem exists_comul_zero_eq (b : ℕ) :
    ∃ e : 𝟙_ D ⟶ charPow χ X 0, charPow.comul χ X 0 b = insertFirst e (charPow χ X b) := by
  have h {E A B : D} (e : 𝟙_ D ⟶ E) (p : A ⟶ B) :
      (λ_ A).inv ≫ (e ⊗ₘ p) = p ≫ insertFirst e B := by
    rw [insertFirst, tensorHom_def', leftUnitor_inv_naturality_assoc]
  refine ⟨charPow.π χ X 0, (congrArg (charPow.ι χ X b ≫ ·) (h _ _)).trans ?_⟩
  rw [← Category.assoc, charPow.ι_π, Category.id_comp]

/-- Splitting off one letter more. -/
theorem comul_succ (a b : ℕ) : charPow.comul χ X (a + 1) b = letterComul χ X (b + a) ≫
    X ◁ charPow.comul χ X a b ≫ (α_ _ _ _).inv ≫ letterMul χ X a ▷ charPow χ X b := by
  refine (?_ : charPow.ιSucc χ X (b + a) ≫ (X ◁ (tensorPowMul X a b).inv ≫ (α_ _ _ _).inv) ≫
    (charPow.πSucc χ X a ⊗ₘ charPow.π χ X b) = _)
  have h : letterComul χ X (b + a) ≫ X ◁ charPow.ι χ X (b + a) = charPow.ιSucc χ X (b + a) := by
    rw [letterComul, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, charPow.π_ι,
      ιSucc_average]
  rw [charPow.comul, MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% h,
    MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc]
  refine congrArg (_ ≫ _ ≫ ·) ?_
  rw [← whiskerLeft_π_letterMul, tensorHom_def (X ◁ charPow.π χ X a ≫ letterMul χ X a),
    comp_whiskerRight, Category.assoc, ← whisker_exchange]
  simp [tensorHom_def]

section Next

variable {A W : D} {a : ℕ} (p : A ⟶ charPow χ X a ⊗ W)

/-- Multiplying the first factor by a letter. -/
def mulFirst : X ⊗ A ⟶ charPow χ X (a + 1) ⊗ W :=
  X ◁ p ≫ (α_ _ _ _).inv ≫ letterMul χ X a ▷ W

omit [MonoidalPreadditive D]

theorem comp_mulFirst {B : D} (f : B ⟶ A) : mulFirst χ (f ≫ p) = X ◁ f ≫ mulFirst χ p := by
  simp [mulFirst]

theorem insertFirst_mulFirst : insertFirst φ A ≫ mulFirst χ p = p ≫ powInsert χ φ a ▷ W := by
  have h : insertFirst φ (charPow χ X a ⊗ W) ≫ (α_ _ _ _).inv = insertFirst φ _ ▷ W := by
    simp [insertFirst]
  rw [mulFirst, insertFirst_naturality_assoc, reassoc_of% h, powInsert, comp_whiskerRight]

end Next

theorem mulFirst_smul {A W : D} {a : ℕ} (p : A ⟶ charPow χ X a ⊗ W) (c : ℚ) :
    mulFirst χ (c • p) = c • mulFirst χ p := by
  change (tensorLeft X).map (c • p) ≫ _ = c • ((tensorLeft X).map p ≫ _)
  rw [Functor.map_smul, Linear.smul_comp]

theorem mulFirst_comp_symInsert {A W : D} {a : ℕ} (p : A ⟶ symPow X a ⊗ W) :
    mulFirst 1 (p ≫ powInsert 1 φ a ▷ W) = mulFirst 1 p ≫ powInsert 1 φ (a + 1) ▷ W := by
  have h : X ◁ powInsert 1 φ a ≫ letterMul 1 X (a + 1) =
      letterMul 1 X a ≫ powInsert 1 φ (a + 1) := by
    rw [letterMul_powInsert, MonoidHom.one_apply, Units.val_one, one_smul]
  rw [mulFirst, MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight, h, mulFirst, comp_whiskerRight, Category.assoc, Category.assoc]

theorem comul_succ_comp (a : ℕ) {b : ℕ} {W : D} (g : charPow χ X b ⟶ W) :
    charPow.comul χ X (a + 1) b ≫ _ ◁ g = letterComul χ X (b + a) ≫
      mulFirst χ (charPow.comul χ X a b ≫ _ ◁ g) := by
  rw [comul_succ]
  simp [mulFirst, ← whisker_exchange]

/-- **The Leibniz rule** for the coproducts of symmetric powers, if the second factor forgets the
multiples of the letter. -/
theorem powInsert_comul {W : D} {k : ℕ} {g : symPow X (k + 1) ⟶ W} (hg : powInsert 1 φ k ≫ g = 0)
    (a : ℕ) : (k + a + 2 : ℚ) • (powInsert 1 φ (k + 1 + a) ≫ charPow.comul 1 X (a + 1) (k + 1) ≫
      _ ◁ g) = (a + 1 : ℚ) • (charPow.comul 1 X a (k + 1) ≫ _ ◁ g) ≫ powInsert 1 φ a ▷ W := by
  have key (N : ℕ) {a : ℕ} (p : symPow X (N + 1) ⟶ symPow X a ⊗ W) : (N + 2 : ℚ) •
      (powInsert 1 φ (N + 1) ≫ letterComul 1 X (N + 1) ≫ mulFirst 1 p) =
        p ≫ powInsert 1 φ a ▷ W +
          (N + 1 : ℚ) • (letterComul 1 X N ≫ mulFirst 1 (powInsert 1 φ N ≫ p)) := by
    have h := congrArg (· ≫ mulFirst 1 p) (powInsert_letterComul 1 N φ)
    rw [← insertFirst_mulFirst, comp_mulFirst]
    simpa [Preadditive.add_comp, Linear.smul_comp] using h
  induction a with
  | zero =>
    have h := key k (charPow.comul 1 X 0 (k + 1) ≫ _ ◁ g)
    have h₀ : powInsert 1 φ k ≫ charPow.comul 1 X 0 (k + 1) ≫ _ ◁ g = 0 := by
      obtain ⟨e, he⟩ := exists_comul_zero_eq 1 (X := X) (k + 1)
      rw [he, insertFirst_naturality, reassoc_of% hg, zero_comp]
    have h₁ : mulFirst 1 (0 : symPow X k ⟶ symPow X 0 ⊗ W) = 0 := by
      simpa using mulFirst_smul 1 (0 : symPow X k ⟶ symPow X 0 ⊗ W) 0
    rw [h₀, h₁, comp_zero, smul_zero, add_zero] at h
    rw [comul_succ_comp]
    simpa using h
  | succ a ih =>
    have h₁ : ((k + 1 + a : ℕ) + 1 : ℚ) • (letterComul 1 X (k + 1 + a) ≫
        mulFirst 1 (powInsert 1 φ (k + 1 + a) ≫ charPow.comul 1 X (a + 1) (k + 1) ≫ _ ◁ g)) =
        (a + 1 : ℚ) • (charPow.comul 1 X (a + 1) (k + 1) ≫ _ ◁ g) ≫ powInsert 1 φ (a + 1) ▷ W := by
      rw [← Linear.comp_smul, ← mulFirst_smul, show ((k + 1 + a : ℕ) + 1 : ℚ) = k + a + 2 by
        push_cast; ring, ih, mulFirst_smul, mulFirst_comp_symInsert, comul_succ_comp,
        Linear.comp_smul, Category.assoc]
    have h := key (k + 1 + a) (charPow.comul 1 X (a + 1) (k + 1) ≫ _ ◁ g)
    rw [h₁] at h
    rw [comul_succ_comp, show (k + (a + 1 : ℕ) + 2 : ℚ) = (k + 1 + a : ℕ) + 2 by push_cast; ring]
    refine h.trans ?_
    push_cast
    module

end SatakeTheory.CoarseFunctor

end
