import Canon.Lemmas.QuantumGroup.ExteriorWebs.Basic
import Mathlib.Order.Cover

/-!
# The root operators commute with merge and split

On the free module on subsets, a root operator replaces one letter by a neighbouring one and a
torus element scales by a power of `v`.  With the comultiplication
`E ↦ E ⊗ K + 1 ⊗ E`, `F ↦ F ⊗ 1 + K⁻¹ ⊗ F`, `K ↦ K ⊗ K`, merge and split commute with them.

## Main results

* `QuantumGroup.ExteriorWebs.mul_comp_comulE`, `mul_comp_comulF`, `mul_comp_torus`;
* `QuantumGroup.ExteriorWebs.comulE_comp_split`, `comulF_comp_split`, `torus_comp_split`.
-/

open Finset TensorProduct

namespace QuantumGroup.ExteriorWebs

variable {I : Type*} [LinearOrder I] {R : Type*} [CommRing R]

/-- The wedge with the letter `y` replaced by `x`, zero unless `y` occurs and `x` does not. -/
noncomputable def moveBas (x y : I) (S : Finset I) : Finset I →₀ R :=
  if y ∈ S ∧ x ∉ S then bas (insert x (S.erase y)) else 0

/-- The operator replacing the letter `y` by `x`: for `a ⋖ b` the root operators are
`E = move a b` and `F = move b a`. -/
noncomputable def move (x y : I) : (Finset I →₀ R) →ₗ[R] (Finset I →₀ R) :=
  Finsupp.linearCombination R (moveBas x y)

/-- A root operator on a wedge. -/
@[simp] theorem move_bas (x y : I) (S : Finset I) :
    move x y (bas S : Finset I →₀ R) = moveBas x y S := by
  simp [move, bas]

/-- The coordinates of a moved vector. -/
theorem move_apply (x y : I) (w : Finset I →₀ R) (A : Finset I) :
    move x y w A = if x ∈ A ∧ y ∉ A then w (insert y (A.erase x)) else 0 := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]; split_ifs <;> simp
  | single S c =>
    simp only [move, Finsupp.linearCombination_single, moveBas, Finsupp.smul_apply]
    by_cases h : y ∈ S ∧ x ∉ S
    · rw [if_pos h, bas_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finsupp.single_apply]
      by_cases hA : insert x (S.erase y) = A
      · subst hA
        have hxy : x ≠ y := fun e => h.2 (e ▸ h.1)
        rw [if_pos rfl, if_pos ⟨mem_insert_self _ _, by simp [hxy.symm]⟩,
          erase_insert (by simp [h.2]), insert_erase h.1, if_pos rfl]
      · rw [if_neg hA]
        split_ifs with h' hS
        · subst hS
          refine absurd ?_ hA
          have hxy : x ≠ y := fun e => h'.2 (e ▸ h'.1)
          rw [erase_insert (by simp [h'.2]), insert_erase h'.1]
        · rfl
        · rfl
    · rw [if_neg h, Finsupp.zero_apply, smul_zero, Finsupp.single_apply]
      split_ifs with h' hS
      · subst hS
        have hxy : x ≠ y := fun e => h'.2 (e ▸ h'.1)
        exact absurd ⟨mem_insert_self _ _, by simp [hxy]⟩ h
      · rfl
      · rfl

variable (v : Rˣ)

/-- The torus weight `v ^ ([a ∈ S] - [b ∈ S])` of a subset. -/
noncomputable def torusWeight (a b : I) (S : Finset I) : R :=
  (v ^ ((if a ∈ S then 1 else 0) - (if b ∈ S then 1 else 0) : ℤ) : Rˣ)

/-- The torus element `K`, scaling each wedge by its weight; its inverse has `a`, `b`
exchanged. -/
noncomputable def torus (a b : I) : (Finset I →₀ R) →ₗ[R] (Finset I →₀ R) :=
  Finsupp.linearCombination R fun S => torusWeight v a b S • bas S

/-- The torus element on a wedge. -/
@[simp] theorem torus_bas (a b : I) (S : Finset I) :
    torus v a b (bas S) = torusWeight v a b S • bas S := by
  simp [torus, bas]

/-- The coordinates of a scaled vector. -/
theorem torus_apply (a b : I) (w : Finset I →₀ R) (A : Finset I) :
    torus v a b w A = torusWeight v a b A * w A := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, mul_add]
  | single S c =>
    by_cases h : S = A <;> simp [torus, bas_apply, h, mul_comm]

/-- Weights of disjoint subsets multiply. -/
theorem torusWeight_union (a b : I) {S T : Finset I} (h : Disjoint S T) :
    torusWeight v a b (S ∪ T) = torusWeight v a b S * torusWeight v a b T := by
  rw [torusWeight, torusWeight, torusWeight, ← Units.val_mul, ← zpow_add]
  congr 2
  have hc : ∀ c, (if c ∈ S ∪ T then 1 else 0 : ℤ) =
      (if c ∈ S then 1 else 0) + (if c ∈ T then 1 else 0) := by
    intro c
    by_cases hS : c ∈ S
    · simp [hS, disjoint_left.1 h hS]
    · simp [hS]
  rw [hc, hc]
  ring

/-- The weight of a subset containing neither letter. -/
theorem torusWeight_of_notMem {a b : I} {S : Finset I} (ha : a ∉ S) (hb : b ∉ S) :
    torusWeight v a b S = 1 := by simp [torusWeight, ha, hb]

/-- Letters with no third letter between them cross other letters alike on the left. -/
theorem cross_singleton_left_congr {x y : I} (hadj : ∀ c, c ≠ x → c ≠ y → (c < x ↔ c < y))
    {T : Finset I} (hx : x ∉ T) (hy : y ∉ T) : cross {x} T = cross {y} T := by
  rw [cross_singleton_left, cross_singleton_left]
  congr 1
  refine filter_congr fun c hc => ?_
  have h1 : c ≠ x := fun e => hx (e ▸ hc)
  have h2 : c ≠ y := fun e => hy (e ▸ hc)
  have := hadj c h1 h2
  grind

/-- Letters with no third letter between them cross other letters alike on the right. -/
theorem cross_singleton_right_congr {x y : I} (hadj : ∀ c, c ≠ x → c ≠ y → (c < x ↔ c < y))
    {S : Finset I} (hx : x ∉ S) (hy : y ∉ S) : cross S {x} = cross S {y} := by
  rw [cross_singleton_right, cross_singleton_right]
  congr 1
  exact filter_congr fun c hc => hadj c (fun e => hx (e ▸ hc)) (fun e => hy (e ▸ hc))

/-- The derivation rule behind all intertwining statements: for neighbouring letters `x`, `y`
and scalars `α`, `β` which are `1` away from them and balance the exchange of `x` and `y`. -/
theorem mul_move {x y : I} (hxy : x ≠ y) (hadj : ∀ c, c ≠ x → c ≠ y → (c < x ↔ c < y))
    {α β : Finset I → R} (hα : ∀ T, x ∉ T → y ∉ T → α T = 1)
    (hβ : ∀ S, x ∉ S → y ∉ S → β S = 1)
    (hkey : ∀ S T, y ∈ S → x ∉ S → y ∈ T → x ∉ T →
      α T * signPow v (cross {x} {y}) + β S * signPow v (cross {y} {x}) = 0)
    (S T : Finset I) :
    α T • mul v (moveBas x y S ⊗ₜ[R] bas T) + β S • mul v (bas S ⊗ₜ[R] moveBas x y T) =
      move x y (mulBas v S T) := by
  have L : ∀ S' T', mul v ((moveBas x y S' : Finset I →₀ R) ⊗ₜ[R] bas T') =
      if y ∈ S' ∧ x ∉ S' then mulBas v (insert x (S'.erase y)) T' else 0 := by
    intro S' T'; unfold moveBas; split_ifs <;> simp
  have M : ∀ S' T', mul v (bas S' ⊗ₜ[R] (moveBas x y T' : Finset I →₀ R)) =
      if y ∈ T' ∧ x ∉ T' then mulBas v S' (insert x (T'.erase y)) else 0 := by
    intro S' T'; unfold moveBas; split_ifs <;> simp
  rw [L, M]
  by_cases hd : Disjoint S T
  · rw [show mulBas v S T = signPow v (cross S T) • bas (S ∪ T) from if_pos hd, map_smul,
      move_bas]
    by_cases hS : y ∈ S ∧ x ∉ S
    · obtain ⟨hyS, hxS⟩ := hS
      have hyT : y ∉ T := disjoint_left.1 hd hyS
      rw [if_pos ⟨hyS, hxS⟩, if_neg (fun h => hyT h.1), smul_zero, add_zero]
      by_cases hxT : x ∈ T
      · rw [moveBas, if_neg (by simp [hxT]), smul_zero, mulBas,
          if_neg (fun h => disjoint_left.1 h (mem_insert_self x _) hxT), smul_zero]
      · have hd' : Disjoint (insert x (S.erase y)) T :=
          disjoint_insert_left.2 ⟨hxT, hd.mono_left (erase_subset _ _)⟩
        have hc : cross (insert x (S.erase y)) T = cross S T := by
          conv_rhs => rw [← insert_erase hyS]
          rw [cross_insert_left (by simp [hxS]), cross_insert_left (notMem_erase y S),
            cross_singleton_left_congr hadj hxT hyT]
        have hu : insert x ((S ∪ T).erase y) = insert x (S.erase y) ∪ T := by
          rw [insert_union, erase_union_distrib, erase_eq_of_notMem hyT]
        rw [mulBas, if_pos hd', hα T hxT hyT, one_smul, moveBas,
          if_pos ⟨mem_union_left _ hyS, by simp [hxS, hxT]⟩, hu, hc]
    · rw [if_neg hS, smul_zero, zero_add]
      by_cases hT : y ∈ T ∧ x ∉ T
      · obtain ⟨hyT, hxT⟩ := hT
        have hyS : y ∉ S := disjoint_right.1 hd hyT
        rw [if_pos ⟨hyT, hxT⟩]
        by_cases hxS : x ∈ S
        · rw [moveBas, if_neg (by simp [hxS]), smul_zero, mulBas,
            if_neg (fun h => disjoint_left.1 h hxS (mem_insert_self x _)), smul_zero]
        · have hd' : Disjoint S (insert x (T.erase y)) :=
            disjoint_insert_right.2 ⟨hxS, hd.mono_right (erase_subset _ _)⟩
          have hc : cross S (insert x (T.erase y)) = cross S T := by
            conv_rhs => rw [← insert_erase hyT]
            rw [cross_insert_right S (by simp [hxT]), cross_insert_right S (notMem_erase y T),
              cross_singleton_right_congr hadj hxS hyS]
          have hu : insert x ((S ∪ T).erase y) = S ∪ insert x (T.erase y) := by
            rw [union_insert, erase_union_distrib, erase_eq_of_notMem hyS]
          rw [mulBas, if_pos hd', hβ S hxS hyS, one_smul, moveBas,
            if_pos ⟨mem_union_right _ hyT, by simp [hxS, hxT]⟩, hu, hc]
      · rw [if_neg hT, smul_zero, moveBas, if_neg, smul_zero]
        rintro ⟨hy', hx'⟩
        simp only [mem_union, not_or] at hy' hx'
        exact hy'.elim (fun h => hS ⟨h, hx'.1⟩) (fun h => hT ⟨h, hx'.2⟩)
  · rw [show mulBas v S T = 0 from if_neg hd, map_zero]
    by_cases hk : (y ∈ S ∧ x ∉ S) ∧ (y ∈ T ∧ x ∉ T)
    · obtain ⟨⟨hyS, hxS⟩, hyT, hxT⟩ := hk
      rw [if_pos ⟨hyS, hxS⟩, if_pos ⟨hyT, hxT⟩]
      set S₀ := S.erase y with hS₀
      set T₀ := T.erase y with hT₀
      have hyS₀ : y ∉ S₀ := notMem_erase y S
      have hyT₀ : y ∉ T₀ := notMem_erase y T
      have hxS₀ : x ∉ S₀ := by simp [hS₀, hxS]
      have hxT₀ : x ∉ T₀ := by simp [hT₀, hxT]
      have hT' : insert y T₀ = T := insert_erase hyT
      have hS' : insert y S₀ = S := insert_erase hyS
      have d₁ : Disjoint (insert x S₀) T ↔ Disjoint S₀ T₀ := by
        rw [← hT', disjoint_insert_left, disjoint_insert_right]
        simp [hxy, hxT₀, hyS₀]
      have d₂ : Disjoint S (insert x T₀) ↔ Disjoint S₀ T₀ := by
        rw [← hS', disjoint_insert_left, disjoint_insert_right]
        simp [hxy.symm, hyT₀, hxS₀]
      by_cases hd₀ : Disjoint S₀ T₀
      · have hu : insert x S₀ ∪ T = S ∪ insert x T₀ := by
          rw [← hS', ← hT']; ext c; simp; tauto
        have c₁ : cross (insert x S₀) T =
            cross {x} {y} + (cross {x} T₀ + cross S₀ {y} + cross S₀ T₀) := by
          rw [← hT', cross_insert_left hxS₀, cross_insert_right _ hyT₀,
            cross_insert_right _ hyT₀]
          ring
        have c₂ : cross S (insert x T₀) =
            cross {y} {x} + (cross {x} T₀ + cross S₀ {y} + cross S₀ T₀) := by
          rw [← hS', cross_insert_left hyS₀, cross_insert_right _ hxT₀,
            cross_insert_right _ hxT₀, cross_singleton_left_congr hadj hxT₀ hyT₀,
            cross_singleton_right_congr hadj hxS₀ hyS₀]
          ring
        rw [mulBas, if_pos (d₁.2 hd₀), mulBas, if_pos (d₂.2 hd₀), hu, c₁, c₂, smul_smul,
          smul_smul, ← add_smul, Nat.cast_add, Nat.cast_add (cross {y} {x}), signPow_add,
          signPow_add, ← mul_assoc, ← mul_assoc, ← add_mul,
          hkey S T hyS hxS hyT hxT, zero_mul, zero_smul]
      · rw [mulBas, if_neg (mt d₁.1 hd₀), mulBas, if_neg (mt d₂.1 hd₀), smul_zero, smul_zero,
          add_zero]
    · obtain ⟨c, hcS, hcT⟩ := not_disjoint_iff.1 hd
      have h₁ : (y ∈ S ∧ x ∉ S) → ¬Disjoint (insert x (S.erase y)) T := by
        intro hS h
        by_cases hc : c = y
        · subst hc
          have hxT : x ∉ T := disjoint_left.1 h (mem_insert_self x _)
          exact hk ⟨hS, hcT, hxT⟩
        · exact disjoint_left.1 h (mem_insert_of_mem (mem_erase.2 ⟨hc, hcS⟩)) hcT
      have h₂ : (y ∈ T ∧ x ∉ T) → ¬Disjoint S (insert x (T.erase y)) := by
        intro hT h
        by_cases hc : c = y
        · subst hc
          exact hk ⟨⟨hcS, disjoint_right.1 h (mem_insert_self x _)⟩, hT⟩
        · exact disjoint_left.1 h hcS (mem_insert_of_mem (mem_erase.2 ⟨hc, hcT⟩))
      unfold mulBas
      split_ifs <;> simp_all

/-- A covering pair has no third letter between. -/
theorem lt_iff_lt_of_covBy {a b : I} (h : a ⋖ b) (c : I) (ha : c ≠ a) : c < a ↔ c < b :=
  ⟨fun hc => hc.trans h.1, fun hc => (not_lt.1 fun h' => h.2 h' hc).lt_of_ne ha⟩

/-- A covering pair, read in the other order. -/
theorem lt_iff_lt_of_covBy' {a b : I} (h : a ⋖ b) (c : I) (_ : c ≠ b) (ha : c ≠ a) :
    c < b ↔ c < a := (lt_iff_lt_of_covBy h c ha).symm

/-- The scalar balance of the merge for `E`. -/
theorem key_E {a b : I} (h : a < b) {T : Finset I} (hb : b ∈ T) (ha : a ∉ T) :
    torusWeight v a b T * signPow v (cross {a} {b}) + signPow v (cross {b} {a}) = 0 := by
  simp [torusWeight, cross_singleton, h, h.not_gt, hb, ha]

/-- The scalar balance of the merge for `F`. -/
theorem key_F {a b : I} (h : a < b) {S : Finset I} (ha : a ∈ S) (hb : b ∉ S) :
    signPow v (cross {b} {a}) + torusWeight v b a S * signPow v (cross {a} {b}) = 0 := by
  simp [torusWeight, cross_singleton, h, h.not_gt, hb, ha]

/-- The merge commutes with `E`, acting on a product by `E ⊗ K + 1 ⊗ E`. -/
theorem mul_comp_comulE {a b : I} (h : a ⋖ b) :
    mul v ∘ₗ (TensorProduct.map (move a b) (torus v a b) +
        TensorProduct.map LinearMap.id (move a b)) = move a b ∘ₗ mul v := by
  refine tensor_hom_ext fun S T => ?_
  have := mul_move v h.1.ne (fun c hc _ => lt_iff_lt_of_covBy h c hc)
    (α := torusWeight v a b) (β := fun _ => 1)
    (fun T ha hb => torusWeight_of_notMem v ha hb) (fun _ _ _ => rfl)
    (fun S T _ _ hb ha => by rw [one_mul]; exact key_E v h.1 hb ha) S T
  simpa [TensorProduct.tmul_smul] using this

/-- The merge commutes with `F`, acting on a product by `F ⊗ 1 + K⁻¹ ⊗ F`. -/
theorem mul_comp_comulF {a b : I} (h : a ⋖ b) :
    mul v ∘ₗ (TensorProduct.map (move b a) LinearMap.id +
        TensorProduct.map (torus v b a) (move b a)) = move b a ∘ₗ mul v := by
  refine tensor_hom_ext fun S T => ?_
  have := mul_move v h.1.ne' (lt_iff_lt_of_covBy' h)
    (α := fun _ => (1 : R)) (β := torusWeight v b a) (fun _ _ _ => rfl)
    (fun S hb ha => torusWeight_of_notMem v hb ha)
    (fun S T ha hb _ _ => by rw [one_mul]; exact key_F v h.1 ha hb) S T
  simpa [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul'] using this

/-- The merge commutes with the torus. -/
theorem mul_comp_torus (a b : I) :
    mul v ∘ₗ TensorProduct.map (torus v a b) (torus v a b) = torus v a b ∘ₗ mul v := by
  refine tensor_hom_ext fun S T => ?_
  by_cases h : Disjoint S T <;>
    simp [mulBas, h, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul,
      torusWeight_union, mul_comm]

/-- Coefficients after moving the first factor and scaling the second. -/
theorem coord_map_move_left (x y : I) (t : Finset I → R)
    {g : (Finset I →₀ R) →ₗ[R] (Finset I →₀ R)} (hg : ∀ w B, g w B = t B * w B)
    (A B : Finset I) (z : (Finset I →₀ R) ⊗[R] (Finset I →₀ R)) :
    coord A B (TensorProduct.map (move x y) g z) =
      if x ∈ A ∧ y ∉ A then t B * coord (insert y (A.erase x)) B z else 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [move_apply, hg, ite_mul, mul_left_comm]
  | add a b ha hb => simp only [map_add, ha, hb]; split_ifs <;> simp [mul_add]

/-- Coefficients after moving the second factor and scaling the first. -/
theorem coord_map_move_right (x y : I) (t : Finset I → R)
    {f : (Finset I →₀ R) →ₗ[R] (Finset I →₀ R)} (hf : ∀ w A, f w A = t A * w A)
    (A B : Finset I) (z : (Finset I →₀ R) ⊗[R] (Finset I →₀ R)) :
    coord A B (TensorProduct.map f (move x y) z) =
      if x ∈ B ∧ y ∉ B then t A * coord A (insert y (B.erase x)) z else 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [move_apply, hf, mul_ite, mul_assoc]
  | add a b ha hb => simp only [map_add, ha, hb]; split_ifs <;> simp [mul_add]

/-- Moving a letter keeps the number of letters. -/
theorem card_moved {x y : I} {A : Finset I} (hx : x ∈ A) (hy : y ∉ A) :
    (insert y (A.erase x)).card = A.card := by
  rw [card_insert_of_notMem (by simp [hy]), card_erase_of_mem hx]
  have := card_pos.2 ⟨x, hx⟩
  omega

/-- The derivation rule for the split, transposed from the merge of the inverse parameter. -/
theorem split_move (k : ℕ) {x y : I} (hxy : x ≠ y)
    (hadj : ∀ c, c ≠ x → c ≠ y → (c < x ↔ c < y)) {t u : Finset I → R}
    {f g : (Finset I →₀ R) →ₗ[R] (Finset I →₀ R)} (hf : ∀ w A, f w A = t A * w A)
    (hg : ∀ w B, g w B = u B * w B) (ht : ∀ T, x ∉ T → y ∉ T → t T = 1)
    (hu : ∀ S, x ∉ S → y ∉ S → u S = 1)
    (hkey : ∀ S T, x ∈ S → y ∉ S → x ∈ T → y ∉ T →
      t T * signPow v⁻¹ (cross {y} {x}) + u S * signPow v⁻¹ (cross {x} {y}) = 0) :
    (TensorProduct.map (move x y) g + TensorProduct.map f (move x y)) ∘ₗ split v k =
      split v k ∘ₗ move x y := by
  apply hom_ext
  intro S
  refine coord_ext fun A B => ?_
  rw [LinearMap.comp_apply, LinearMap.add_apply, map_add,
    coord_map_move_left x y u hg, coord_map_move_right x y t hf, LinearMap.comp_apply, move_bas]
  have hmaster := mul_move v⁻¹ hxy.symm (fun c h₁ h₂ => (hadj c h₂ h₁).symm)
    (α := t) (β := u) (fun T h₁ h₂ => ht T h₂ h₁) (fun T h₁ h₂ => hu T h₂ h₁) hkey B A
  have hR : coord A B (split v k (moveBas x y S : Finset I →₀ R)) =
      if A.card = k then (-1 : R) ^ (A.card * B.card) * move y x (mulBas v⁻¹ B A) S else 0 := by
    rw [move_apply]
    by_cases h : y ∈ S ∧ x ∉ S
    · rw [moveBas, if_pos h, coord_split, if_pos h]
    · rw [moveBas, if_neg h, map_zero, map_zero, if_neg h, mul_zero, ite_self]
  rw [hR, ← hmaster]
  simp only [coord_split, moveBas, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases h₁ : x ∈ A ∧ y ∉ A <;> by_cases h₂ : x ∈ B ∧ y ∉ B <;>
    by_cases hk : A.card = k <;>
    simp (disch := tauto) only [if_pos, if_neg, card_moved] <;>
    simp [hk, mul_add, mul_left_comm, add_comm]

/-- The split commutes with `E`. -/
theorem comulE_comp_split (k : ℕ) {a b : I} (h : a ⋖ b) :
    (TensorProduct.map (move a b) (torus v a b) +
        TensorProduct.map LinearMap.id (move a b)) ∘ₗ split v k = split v k ∘ₗ move a b :=
  split_move v k h.1.ne (fun c hc _ => lt_iff_lt_of_covBy h c hc)
    (t := fun _ => (1 : R)) (u := torusWeight v a b)
    (fun _ _ => (one_mul _).symm) (torus_apply v a b) (fun _ _ _ => rfl)
    (fun S ha hb => torusWeight_of_notMem v ha hb)
    (fun S T ha hb _ _ => by
      simp [torusWeight, cross_singleton, h.1, h.1.not_gt, hb, ha])

/-- The split commutes with `F`. -/
theorem comulF_comp_split (k : ℕ) {a b : I} (h : a ⋖ b) :
    (TensorProduct.map (move b a) LinearMap.id +
        TensorProduct.map (torus v b a) (move b a)) ∘ₗ split v k = split v k ∘ₗ move b a :=
  split_move v k h.1.ne' (lt_iff_lt_of_covBy' h)
    (t := torusWeight v b a) (u := fun _ => (1 : R))
    (torus_apply v b a) (fun _ _ => (one_mul _).symm)
    (fun T hb ha => torusWeight_of_notMem v hb ha) (fun _ _ _ => rfl)
    (fun S T _ _ hb ha => by
      simp [torusWeight, cross_singleton, h.1, h.1.not_gt, hb, ha])

/-- The split commutes with the torus. -/
theorem torus_comp_split (k : ℕ) (a b : I) :
    TensorProduct.map (torus v a b) (torus v a b) ∘ₗ split v k = split v k ∘ₗ torus v a b := by
  apply hom_ext
  intro S
  simp only [LinearMap.comp_apply, torus_bas, split_bas, map_smul, splitBas, map_sum,
    TensorProduct.map_tmul, smul_sum, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
    smul_smul]
  refine sum_congr rfl fun T hT => ?_
  congr 1
  rw [show torusWeight v a b S = torusWeight v a b T * torusWeight v a b (S \ T) by
    rw [← torusWeight_union v a b disjoint_sdiff,
      union_sdiff_of_subset (mem_powersetCard.1 hT).1]]
  ring

end QuantumGroup.ExteriorWebs
