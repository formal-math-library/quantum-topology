import Canon.Lemmas.BraidRep.CableGen
import Canon.Lemmas.QuiverSeries.RibbonSkein.BlockCrossing
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Tensor powers split in two blocks

In a braided monoidal category the generators `strandUnit X n i` of the braid action on
`X^{⊗n}` satisfy the braid relations. An isomorphism `powSplit X h : X^{⊗a} ⊗ X^{⊗b} ≅ X^{⊗n}`
for `a + b = n` carries the generators of either factor to those of `X^{⊗n}`, is associative, and
carries the braiding of the two factors to the crossing `blockCross` of the two blocks.
-/

open CategoryTheory MonoidalCategory BraidRep

namespace QuiverSeries.RibbonSkein

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The isomorphism `X^{⊗a} ⊗ X^{⊗b} ≅ X^{⊗n}` for `a + b = n`. -/
def powSplit (X : C) {a b n : ℕ} (h : a + b = n) :
    tensorPow X a ⊗ tensorPow X b ≅ tensorPow X n :=
  tensorPowMul X a b ≪≫ eqToIso (congrArg (tensorPow X) ((add_comm b a).trans h))

/-- For the first block with one more strand the isomorphism is associated to the left. -/
theorem powSplit_succ_hom (X : C) {a b n : ℕ} (h : a + b = n) (h' : a + 1 + b = n + 1) :
    (powSplit X h').hom = (α_ X (tensorPow X a) (tensorPow X b)).hom ≫ X ◁ (powSplit X h).hom := by
  obtain rfl : n = b + a := h.symm.trans (add_comm a b)
  show ((α_ _ _ _).hom ≫ X ◁ (tensorPowMul X a b).hom) ≫ 𝟙 _ = _
  simp [powSplit]

/-- For an empty first block the isomorphism is the unitor. -/
theorem powSplit_zero_hom (X : C) (b : ℕ) :
    (powSplit X (Nat.zero_add b)).hom = (λ_ (tensorPow X b)).hom :=
  Category.comp_id _

/-- Splitting in two ways into three blocks agrees. -/
theorem powSplit_assoc (X : C) {a b c ab bc n : ℕ} (h₁ : a + b = ab) (h₂ : ab + c = n)
    (h₃ : b + c = bc) (h₄ : a + bc = n) :
    (powSplit X h₁).hom ▷ tensorPow X c ≫ (powSplit X h₂).hom =
      (α_ (tensorPow X a) (tensorPow X b) (tensorPow X c)).hom ≫
        tensorPow X a ◁ (powSplit X h₃).hom ≫ (powSplit X h₄).hom := by
  induction a generalizing ab n with
  | zero =>
    obtain rfl : ab = b := by omega
    obtain rfl : n = bc := by omega
    rw [powSplit_zero_hom, powSplit_zero_hom]
    show (λ_ (tensorPow X ab)).hom ▷ tensorPow X c ≫ (powSplit X h₂).hom =
      (α_ (𝟙_ C) (tensorPow X ab) (tensorPow X c)).hom ≫
        𝟙_ C ◁ (powSplit X h₃).hom ≫ (λ_ (tensorPow X n)).hom
    simp
  | succ a ih =>
    obtain ⟨m, rfl⟩ : ∃ m, ab = m + 1 := ⟨a + b, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨a + bc, by omega⟩
    rw [powSplit_succ_hom X (show a + b = m by omega),
      powSplit_succ_hom X (show m + c = l by omega),
      powSplit_succ_hom X (show a + bc = l by omega)]
    have := congrArg (fun f => X ◁ f) (ih (ab := m) (n := l) (by omega) (by omega) (by omega))
    simp only [MonoidalCategory.whiskerLeft_comp] at this
    simp only [tensorPow, comp_whiskerRight, Category.assoc, whisker_assoc, tensor_whiskerLeft,
      Iso.inv_hom_id_assoc]
    rw [this]
    monoidal

variable [BraidedCategory C] (X : C)

/-- The braiding of the strands `i` and `i + 1`, as an automorphism. -/
def strandIso : (n : ℕ) → ℕ → (tensorPow X n ≅ tensorPow X n)
  | 0, _ => Iso.refl _
  | 1, _ => Iso.refl _
  | n + 2, 0 => braidFirst X (tensorPow X n)
  | n + 2, i + 1 => whiskerLeftIso X (strandIso (n + 1) i)

/-- The morphism of the braiding of two strands. -/
theorem strandIso_hom : ∀ n i : ℕ, (strandIso X n i).hom = genNat X n i
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, 0 => rfl
  | n + 2, i + 1 => by
    show X ◁ (strandIso X (n + 1) i).hom = X ◁ genNat X (n + 1) i
    rw [strandIso_hom (n + 1) i]

/-- The inverse of the braiding of two strands. -/
theorem strandIso_inv : ∀ n i : ℕ, (strandIso X n i).inv = placeNat X (β_ X X).inv n i
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, 0 => by simp [strandIso, placeNat, onFirstTwo, braidFirst]
  | n + 2, i + 1 => by
    show X ◁ (strandIso X (n + 1) i).inv = X ◁ placeNat X (β_ X X).inv (n + 1) i
    rw [strandIso_inv (n + 1) i]

/-- The generators of the braid action on `X^{⊗n}`, as units of the endomorphisms. -/
def strandUnit (n i : ℕ) : (End (tensorPow X n))ˣ :=
  ⟨(strandIso X n i).hom, (strandIso X n i).inv, (strandIso X n i).inv_hom_id,
    (strandIso X n i).hom_inv_id⟩

/-- The generator is the braiding of the two strands. -/
theorem val_strandUnit (n i : ℕ) : (strandUnit X n i : End (tensorPow X n)) = genNat X n i :=
  strandIso_hom X n i

/-- The inverse generator is the inverse braiding of the two strands. -/
theorem val_strandUnit_inv (n i : ℕ) :
    (((strandUnit X n i)⁻¹ : (End (tensorPow X n))ˣ) : End (tensorPow X n)) =
      placeNat X (β_ X X).inv n i :=
  strandIso_inv X n i

/-- The generators satisfy the braid relations. -/
theorem isBraidSeq_strandUnit (n : ℕ) : IsBraidSeq (strandUnit X n) n where
  comm i j hij hj := Units.ext (by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := gen_hom_comm X m ⟨i, by omega⟩ ⟨j, by omega⟩ hij
    simp only [← genNat_eq_gen] at h
    simp only [Units.val_mul, val_strandUnit, End.mul_def]
    exact h.symm)
  braid i hi := Units.ext (by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := gen_hom_braid X m ⟨i, by omega⟩ ⟨i + 1, by omega⟩ rfl
    simp only [← genNat_eq_gen] at h
    simp only [Units.val_mul, val_strandUnit, End.mul_def]
    exact h)

omit [BraidedCategory C] in
/-- A morphism placed in the first block is the morphism placed in the whole. -/
theorem whiskerRight_placeNat_powSplit {a b n : ℕ} (h : a + b = n) (f : X ⊗ X ⟶ X ⊗ X) {i : ℕ}
    (hi : i + 1 < a) :
    placeNat X f a i ▷ tensorPow X b ≫ (powSplit X h).hom =
      (powSplit X h).hom ≫ placeNat X f n i := by
  obtain rfl : n = b + a := h.symm.trans (add_comm a b)
  have := tensorPowMul_conj_whiskerRight_placeNat X f b a i hi
  rw [Iso.inv_comp_eq] at this
  simp only [powSplit, eqToIso_refl, Iso.trans_refl]
  exact this

omit [BraidedCategory C] in
/-- A morphism placed in the second block is the morphism placed at the shifted position. -/
theorem whiskerLeft_placeNat_powSplit {a b n : ℕ} (h : a + b = n) (f : X ⊗ X ⟶ X ⊗ X) (i : ℕ) :
    tensorPow X a ◁ placeNat X f b i ≫ (powSplit X h).hom =
      (powSplit X h).hom ≫ placeNat X f n (a + i) := by
  obtain rfl : n = b + a := h.symm.trans (add_comm a b)
  have := tensorPowMul_conj_whiskerLeft_placeNat X f b i a
  rw [Iso.inv_comp_eq, add_comm i a] at this
  simp only [powSplit, eqToIso_refl, Iso.trans_refl]
  exact this

/-- A crossing of blocks inside the first block is that crossing in the whole. -/
theorem whiskerRight_blockCross_powSplit {a b n : ℕ} (h : a + b = n) {s c d : ℕ}
    (hs : s + c + d ≤ a) :
    (blockCross (strandUnit X a) s c d : End (tensorPow X a)) ▷ tensorPow X b ≫
        (powSplit X h).hom =
      (powSplit X h).hom ≫ (blockCross (strandUnit X n) s c d : End (tensorPow X n)) := by
  induction d with
  | zero => simp [blockCross, End.one_def]
  | succ d ih =>
    have hasc : ∀ k, k ≤ c → (asc (strandUnit X a) (s + d) k : End (tensorPow X a)) ▷
        tensorPow X b ≫ (powSplit X h).hom =
        (powSplit X h).hom ≫ (asc (strandUnit X n) (s + d) k : End (tensorPow X n)) := by
      intro k hk
      induction k with
      | zero => simp [asc, End.one_def]
      | succ k ihk =>
        simp only [asc, Units.val_mul, End.mul_def, val_strandUnit, comp_whiskerRight,
          Category.assoc, genNat_eq_placeNat]
        rw [ihk (by omega), ← Category.assoc, whiskerRight_placeNat_powSplit X h _ (by omega),
          Category.assoc]
    simp only [blockCross, Units.val_mul, End.mul_def, comp_whiskerRight, Category.assoc]
    rw [hasc c le_rfl, ← Category.assoc, ih (by omega), Category.assoc]

/-- A crossing of blocks inside the second block is the shifted crossing in the whole. -/
theorem whiskerLeft_blockCross_powSplit {a b n : ℕ} (h : a + b = n) {s c d : ℕ} :
    tensorPow X a ◁ (blockCross (strandUnit X b) s c d : End (tensorPow X b)) ≫
        (powSplit X h).hom =
      (powSplit X h).hom ≫ (blockCross (strandUnit X n) (a + s) c d : End (tensorPow X n)) := by
  induction d with
  | zero => simp [blockCross, End.one_def]
  | succ d ih =>
    have hasc : ∀ k, tensorPow X a ◁ (asc (strandUnit X b) (s + d) k : End (tensorPow X b)) ≫
        (powSplit X h).hom =
        (powSplit X h).hom ≫ (asc (strandUnit X n) (a + s + d) k : End (tensorPow X n)) := by
      intro k
      induction k with
      | zero => simp [asc, End.one_def]
      | succ k ihk =>
        simp only [asc, Units.val_mul, End.mul_def, val_strandUnit,
          MonoidalCategory.whiskerLeft_comp, Category.assoc, genNat_eq_placeNat]
        rw [ihk, ← Category.assoc, whiskerLeft_placeNat_powSplit X h,
          show a + (s + d + k) = a + s + d + k by omega, Category.assoc]
    simp only [blockCross, Units.val_mul, End.mul_def, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [hasc c, ← Category.assoc, ih, Category.assoc]

omit [BraidedCategory C] in
/-- For an empty second block the isomorphism is the unitor. -/
theorem powSplit_zero_right_hom : ∀ n : ℕ,
    (powSplit X (Nat.add_zero n)).hom = (ρ_ (tensorPow X n)).hom
  | 0 => (powSplit_zero_hom X 0).trans (unitors_equal (C := C))
  | n + 1 => by
    rw [powSplit_succ_hom X (Nat.add_zero n), powSplit_zero_right_hom n]
    exact (rightUnitor_tensor_hom X (tensorPow X n)).symm

/-- The braiding of two blocks is their crossing. -/
def IsBlockBraiding (a b : ℕ) : Prop :=
  ∀ (n : ℕ) (h : a + b = n) (h' : b + a = n),
    (β_ (tensorPow X a) (tensorPow X b)).hom ≫ (powSplit X h').hom =
      (powSplit X h).hom ≫ (blockCross (strandUnit X n) 0 a b : End (tensorPow X n))

/-- An empty block crosses by the unitors. -/
theorem isBlockBraiding_zero_left (b : ℕ) : IsBlockBraiding X 0 b := by
  intro n h h'
  obtain rfl : n = b := by omega
  rw [blockCross_zero_left, Units.val_one, End.one_def, Category.comp_id, powSplit_zero_hom,
    powSplit_zero_right_hom]
  exact braiding_rightUnitor (tensorPow X n)

/-- An empty block is crossed by the unitors. -/
theorem isBlockBraiding_zero_right (a : ℕ) : IsBlockBraiding X a 0 := by
  intro n h h'
  obtain rfl : n = a := by omega
  rw [blockCross, Units.val_one, End.one_def, Category.comp_id, powSplit_zero_hom,
    powSplit_zero_right_hom]
  exact braiding_leftUnitor (tensorPow X n)

/-- Two single strands cross by the generator. -/
theorem isBlockBraiding_one_one : IsBlockBraiding X 1 1 := by
  intro n h h'
  obtain rfl : n = 2 := h.symm
  have hone : (blockCross (strandUnit X 2) 0 1 1 : End (tensorPow X 2)) =
      (braidFirst X (𝟙_ C)).hom := by
    simp only [blockCross, asc, one_mul, mul_one]
    rfl
  rw [hone, powSplit_succ_hom X (Nat.zero_add 1), powSplit_zero_hom, braidFirst_hom]
  show (β_ (X ⊗ 𝟙_ C) (X ⊗ 𝟙_ C)).hom ≫ _ = _
  have hnat : (β_ (X ⊗ 𝟙_ C) (X ⊗ 𝟙_ C)).hom =
      ((ρ_ X).hom ⊗ₘ (ρ_ X).hom) ≫ (β_ X X).hom ≫ ((ρ_ X).inv ⊗ₘ (ρ_ X).inv) := by
    rw [BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id,
      id_tensorHom_id, Category.comp_id]
  rw [hnat]
  dsimp only [tensorPow]
  monoidal

/-- Crossings of two unions of left blocks compose. -/
theorem IsBlockBraiding.add_left {X : C} {a₁ a₂ b : ℕ} (h₁ : IsBlockBraiding X a₁ b)
    (h₂ : IsBlockBraiding X a₂ b) : IsBlockBraiding X (a₁ + a₂) b := by
  intro n h h'
  rw [← cancel_epi ((powSplit X (rfl : a₁ + a₂ = a₁ + a₂)).hom ▷ tensorPow X b),
    BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_tensor_left_hom]
  have e1 := powSplit_assoc X (rfl : b + a₁ = b + a₁) (show b + a₁ + a₂ = n by omega)
    (rfl : a₁ + a₂ = a₁ + a₂) h'
  have e2 := powSplit_assoc X (show a₁ + b = b + a₁ by omega) (show b + a₁ + a₂ = n by omega)
    (show b + a₂ = a₂ + b by omega) (show a₁ + (a₂ + b) = n by omega)
  have e3 := powSplit_assoc X (rfl : a₁ + a₂ = a₁ + a₂) h (rfl : a₂ + b = a₂ + b)
    (show a₁ + (a₂ + b) = n by omega)
  simp only [Category.assoc]
  rw [← e1, ← comp_whiskerRight_assoc, h₁ (b + a₁) (by omega) rfl, comp_whiskerRight_assoc,
    whiskerRight_blockCross_powSplit X _ (by omega), reassoc_of% e2, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h₂ (a₂ + b) rfl (by omega),
    MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% whiskerLeft_blockCross_powSplit X _,
    reassoc_of% e3, Nat.add_zero,
    blockCross_add_left (isBraidSeq_strandUnit X n) 0 a₁ a₂ b (by omega), Nat.zero_add]
  rfl

/-- Crossings of two unions of right blocks compose. -/
theorem IsBlockBraiding.add_right {X : C} {a b₁ b₂ : ℕ} (h₁ : IsBlockBraiding X a b₁)
    (h₂ : IsBlockBraiding X a b₂) : IsBlockBraiding X a (b₁ + b₂) := by
  intro n h h'
  rw [← cancel_epi (tensorPow X a ◁ (powSplit X (rfl : b₁ + b₂ = b₁ + b₂)).hom),
    BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_tensor_right_hom]
  have e1 := powSplit_assoc X (rfl : b₁ + b₂ = b₁ + b₂) h' (show b₂ + a = a + b₂ by omega)
    (show b₁ + (a + b₂) = n by omega)
  have e2 := powSplit_assoc X (show b₁ + a = a + b₁ by omega) (show a + b₁ + b₂ = n by omega)
    (rfl : a + b₂ = a + b₂) (show b₁ + (a + b₂) = n by omega)
  have e3 := powSplit_assoc X (rfl : a + b₁ = a + b₁) (show a + b₁ + b₂ = n by omega)
    (rfl : b₁ + b₂ = b₁ + b₂) h
  simp only [Category.assoc]
  rw [e1, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    h₂ (a + b₂) rfl (by omega), MonoidalCategory.whiskerLeft_comp_assoc,
    whiskerLeft_blockCross_powSplit X _, ← reassoc_of% e2, ← comp_whiskerRight_assoc,
    h₁ (a + b₁) rfl (by omega), comp_whiskerRight_assoc,
    reassoc_of% whiskerRight_blockCross_powSplit X _ (show 0 + a + b₁ ≤ a + b₁ by omega),
    reassoc_of% e3, Iso.inv_hom_id_assoc, Nat.add_zero, blockCross_add_right, Nat.zero_add]
  rfl

/-- The braiding of any two blocks is their crossing. -/
theorem isBlockBraiding : ∀ a b : ℕ, IsBlockBraiding X a b := by
  have h1 : ∀ b, IsBlockBraiding X 1 b := fun b => by
    induction b with
    | zero => exact isBlockBraiding_zero_right X 1
    | succ b ih => exact ih.add_right (isBlockBraiding_one_one X)
  intro a b
  induction a with
  | zero => exact isBlockBraiding_zero_left X b
  | succ a ih => exact ih.add_left (h1 b)

end QuiverSeries.RibbonSkein
