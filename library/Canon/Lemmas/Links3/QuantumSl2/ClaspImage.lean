/-
The image of the Jones–Wenzl idempotents in the tilting modules of quantum `sl₂`.
-/
import Canon.Lemmas.TemperleyLieb.JonesWenzl
import Canon.Lemmas.TemperleyLieb.NegligibleGenerated
import Canon.Published3.QuantumSl2.DiagramFunctor
import Canon.Published3.QuantumSl2.WeylSummand

/-!
# The Jones–Wenzl idempotent and the highest summand

The functor from the Temperley–Lieb category to the tilting modules of quantum `sl₂` takes the
Jones–Wenzl idempotent on `n` strands to the projection of `V^{⊗n}` onto its highest summand `V_n`.

* `Published3.QuantumSl2.highestSummand_r_comp_i`: the complement of `V_{n+2}` in `V ⊗ V_{n+1}`.
* `Published3.QuantumSl2.weylSummand_add_two_r_comp_i`: Wenzl's recursion for the projections.
* `Published3.QuantumSl2.diagramHom_comp_r`: diagrams on the highest summand.
* `Published3.QuantumSl2.diagramHom_jonesWenzl`: the image of the Jones–Wenzl idempotent.
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory WeightModuleB QuantumGroup

open scoped Kronecker

universe u

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ}

/-- The entries of the product of a matrix with a two-element factor in the rows and a matrix with a
two-element factor in the columns. -/
theorem leftStack_mul_leftCstack {r s c : Type*} [Fintype c] (A B : Matrix r c k)
    (C D : Matrix c s k) (x y : Fin 2) (a : r) (b : s) :
    (leftStack A B * leftCstack C D) (x, a) (y, b) =
      ((if x = 0 then A else B) * if y = 0 then C else D) a b := by
  fin_cases x <;> fin_cases y <;> rfl

/-- The idempotent of the summand `V_{n+2}` of `V ⊗ V_{n+1}`, from `w₀ ⊗ vₐ` to `w₀ ⊗ v_b`. -/
theorem highestI0_mul_highestP0 : highestI0 q (n + 1) * highestP0 q (n + 1) =
    qInt q ((n : ℤ) + 2) • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) k) -
      (q : k) • (highestP1 q n * highestI1 q n) := by
  rw [highestI0, highestP0, highestI1, highestP1, one_eq_shiftMat,
    shiftMat_mul 0 0 0 _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by exfalso; omega),
    shiftMat_mul 1 (-1) 0 _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by
      obtain rfl : b = 0 := by omega
      simp),
    shiftMat_smul, shiftMat_smul, shiftMat_sub]
  refine shiftMat_congr fun b _ _ _ _ => ?_
  have h := qInt_add q b ((n : ℤ) + 2 - b)
  have e0 : b + ((n : ℤ) + 2 - b) = (n : ℤ) + 2 := by ring
  have e1 : (q : k) * ((q ^ ((n : ℤ) - (b + -1)) : kˣ) : k) =
      ((q ^ ((n : ℤ) + 2 - b) : kˣ) : k) := by
    rw [val_mul_val_zpow]
    exact val_zpow_congr q (by ring)
  have e2 : ((n + 1 : ℕ) : ℤ) + 1 - b = (n : ℤ) + 2 - b := by push_cast; ring
  have e3 : b + -1 + 1 = b := by ring
  rw [e0] at h
  rw [add_zero, e2, e3]
  linear_combination -h + qInt q b * e1

/-- The idempotent of the summand `V_{n+2}` of `V ⊗ V_{n+1}`, from `w₁ ⊗ vₐ` to `w₀ ⊗ v_b`. -/
theorem highestI0_mul_highestP1 : highestI0 q (n + 1) * highestP1 q (n + 1) =
    highestP1 q n * highestI0 q n := by
  rw [highestI0, highestP1, highestI0, highestP1,
    shiftMat_mul 0 1 1 _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by exfalso; omega),
    shiftMat_mul 1 0 1 _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by exfalso; omega)]
  refine shiftMat_congr fun b _ _ _ _ => ?_
  have e1 : ((q ^ (-(b + 1)) : kˣ) : k) * ((q ^ (((n + 1 : ℕ) : ℤ) - b) : kˣ) : k) =
      ((q ^ ((n : ℤ) - 2 * b) : kˣ) : k) := val_zpow_mul_val_zpow q (by push_cast; ring)
  have e2 : ((q ^ ((n : ℤ) - b) : kˣ) : k) * ((q ^ (-b) : kˣ) : k) =
      ((q ^ ((n : ℤ) - 2 * b) : kˣ) : k) := val_zpow_mul_val_zpow q (by ring)
  rw [add_zero]
  linear_combination qInt q (b + 1) * e1 - qInt q (b + 1) * e2

/-- The idempotent of the summand `V_{n+2}` of `V ⊗ V_{n+1}`, from `w₀ ⊗ vₐ` to `w₁ ⊗ v_b`. -/
theorem highestI1_mul_highestP0 : highestI1 q (n + 1) * highestP0 q (n + 1) =
    highestP0 q n * highestI1 q n := by
  rw [highestI1, highestP0, highestI1, highestP0,
    shiftMat_mul (-1) 0 (-1) _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by exfalso; omega),
    shiftMat_mul 0 (-1) (-1) _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by exfalso; omega)]
  refine shiftMat_congr fun b _ _ _ _ => ?_
  have e0 : ((n + 1 : ℕ) : ℤ) + 1 - b = (n : ℤ) + 1 - (b + -1) := by push_cast; ring
  rw [e0, mul_comm]

/-- The idempotent of the summand `V_{n+2}` of `V ⊗ V_{n+1}`, from `w₁ ⊗ vₐ` to `w₁ ⊗ v_b`. -/
theorem highestI1_mul_highestP1 : highestI1 q (n + 1) * highestP1 q (n + 1) =
    qInt q ((n : ℤ) + 2) • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) k) -
      ((q⁻¹ : kˣ) : k) • (highestP0 q n * highestI0 q n) := by
  rw [highestI1, highestP1, highestI0, highestP0, one_eq_shiftMat,
    shiftMat_mul (-1) 1 0 _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by exfalso; omega),
    shiftMat_mul 0 0 0 _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by
      obtain rfl : b = n + 1 := by omega
      simp),
    shiftMat_smul, shiftMat_smul, shiftMat_sub]
  refine shiftMat_congr fun b _ _ _ _ => ?_
  have h := qInt_add q (b + 1) ((n : ℤ) + 1 - b)
  have e0 : b + 1 + ((n : ℤ) + 1 - b) = (n : ℤ) + 2 := by ring
  have e1 : ((q⁻¹ : kˣ) : k) * ((q ^ (-b) : kˣ) : k) = ((q ^ (-(b + 1)) : kˣ) : k) := by
    rw [val_inv_mul_val_zpow]
    exact val_zpow_congr q (by ring)
  have e2 : ((q ^ (((n + 1 : ℕ) : ℤ) - b) : kˣ) : k) = ((q ^ ((n : ℤ) + 1 - b) : kˣ) : k) :=
    val_zpow_congr q (by push_cast; ring)
  rw [e0] at h
  rw [add_zero, e2]
  linear_combination -h + qInt q ((n : ℤ) + 1 - b) * e1

end QuantumSl2

namespace Published3.QuantumSl2

open CategoryTheory MonoidalCategory TemperleyLiebB TemperleyLieb
open _root_.QuantumSl2 WeightModuleB QuantumGroup

open scoped Kronecker

universe u

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ}

/-- A cap on the first two of three factors, applied to a matrix on the last two. -/
theorem sum_capFirst {m : ℕ} (C : Fin 2 × Fin 2 × Fin n → k) (c : Fin n)
    (hC : ∀ x z c', C (x, z, c') = fundamentalForm q x z * (1 : Matrix (Fin n) (Fin n) k) c c')
    (M : Matrix (Fin 2 × Fin n) (Fin m) k) (y : Fin 2) (b : Fin m) :
    ∑ p, C p * ((1 : Matrix (Fin 2) (Fin 2) k) p.1 y * M p.2 b) =
      fundamentalForm q y 0 * M (0, c) b + fundamentalForm q y 1 * M (1, c) b := by
  simp only [Fintype.sum_prod_type, hC]
  fin_cases y <;> simp [Matrix.one_apply]

/-- The map `V ⊗ V_{n+1} → V_n` that splits a factor `V` off `V_{n+1}` and closes it with the other
one by a cap. -/
theorem whisker_i_comp_capFirst (h : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 → qInt q (j : ℤ) ≠ 0) :
    (TiltingCat.fundamental q ◁ (highestSummand q n h).i ≫ capFirst q _).hom.1.1 =
      leftCstack (-highestI1 q n) (((q⁻¹ : kˣ) : k) • highestI0 q n) := by
  ext c ⟨y, b⟩
  refine (sum_capFirst (q := q) (fun p => (capFirst q (tiltingWeyl q n _)).hom.1.1 c p) c
    (fun x z c' => capFirst_apply q _ x z c c') (highestI q n) y b).trans ?_
  change Fin 2 at y
  fin_cases y <;> simp [fundamentalForm, highestI, leftStack, leftCstack] <;> rfl

/-- A matrix on the last two of three factors, applied to a cup on the first two. -/
theorem sum_cupFirst {m : ℕ} (C : Fin 2 × Fin 2 × Fin n → k) (c : Fin n)
    (hC : ∀ x z c', C (x, z, c') =
      (fundamentalForm q)⁻¹ x z * (1 : Matrix (Fin n) (Fin n) k) c' c)
    (M : Matrix (Fin m) (Fin 2 × Fin n) k) (x : Fin 2) (a : Fin m) :
    ∑ p, (1 : Matrix (Fin 2) (Fin 2) k) x p.1 * M a p.2 * C p =
      (fundamentalForm q)⁻¹ x 0 * M a (0, c) + (fundamentalForm q)⁻¹ x 1 * M a (1, c) := by
  simp only [Fintype.sum_prod_type, hC]
  fin_cases x <;> simp [Matrix.one_apply, mul_comm]

/-- The map `V_n → V ⊗ V_{n+1}` that adds a cup and joins its second end to `V_n`. -/
theorem cupFirst_comp_whisker_r (h : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 → qInt q (j : ℤ) ≠ 0) :
    (cupFirst q _ ≫ TiltingCat.fundamental q ◁ (highestSummand q n h).r).hom.1.1 =
      (qInt q ((n : ℤ) + 1))⁻¹ • leftStack ((q : k) • highestP1 q n) (-highestP0 q n) := by
  ext ⟨x, a⟩ c
  refine (sum_cupFirst (q := q) (fun p => (cupFirst q (tiltingWeyl q n _)).hom.1.1 p c) c
    (fun x z c' => cupFirst_apply q _ x z c c') (highestP q n) x a).trans ?_
  have h1 : (fundamentalForm q)⁻¹ = !![0, (q : k); -1, 0] := rfl
  change Fin 2 at x
  rw [h1]
  fin_cases x <;> simp [highestP, leftStack, leftCstack]
  · exact mul_left_comm _ _ _
  · exact (mul_neg _ _).symm

/-- The idempotent of the highest summand of `V ⊗ V_{n+1}`, by a cap and a cup. -/
theorem highestSummand_r_comp_i (h : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 + 1 → qInt q (j : ℤ) ≠ 0) :
    (highestSummand q (n + 1) h).r ≫ (highestSummand q (n + 1) h).i =
      𝟙 _ + (qInt q ((n : ℤ) + 1) / qInt q ((n : ℤ) + 2)) •
        ((TiltingCat.fundamental q ◁ (highestSummand q n fun j h1 hj => h j h1 (by omega)).i ≫
          capFirst q _) ≫ cupFirst q _ ≫ TiltingCat.fundamental q ◁
            (highestSummand q n fun j h1 hj => h j h1 (by omega)).r) := by
  have h1 : qInt q ((n : ℤ) + 1) ≠ 0 := by exact_mod_cast h (n + 1) (by omega) (by omega)
  have h2 : qInt q ((n : ℤ) + 2) ≠ 0 := by exact_mod_cast h (n + 2) (by omega) (by omega)
  have h3 : qInt q (((n + 1 : ℕ) : ℤ) + 1) = qInt q ((n : ℤ) + 2) :=
    congrArg (qInt q) (by push_cast; ring)
  refine ObjectProperty.hom_ext _ (LusztigModule.hom_ext (WeightModuleB.hom_ext ?_))
  have h4 : highestI q (n + 1) * highestP q (n + 1) =
      (1 : Matrix (Fin 2 × Fin (n + 2)) (Fin 2 × Fin (n + 2)) k) +
        (qInt q ((n : ℤ) + 1) / qInt q ((n : ℤ) + 2)) •
          (((qInt q ((n : ℤ) + 1))⁻¹ • leftStack ((q : k) • highestP1 q n) (-highestP0 q n)) *
            leftCstack (-highestI1 q n) (((q⁻¹ : kˣ) : k) • highestI0 q n)) := by
    rw [highestI, highestP, h3, Matrix.mul_smul, Matrix.smul_mul, smul_smul, div_mul_eq_mul_div,
      mul_inv_cancel₀ h1, one_div, inv_smul_eq_iff₀ h2, smul_add, smul_inv_smul₀ h2]
    ext ⟨x, a⟩ ⟨y, b⟩
    rw [leftStack_mul_leftCstack, Matrix.add_apply, leftStack_mul_leftCstack]
    fin_cases x <;> fin_cases y
    · simp [highestI0_mul_highestP0, Matrix.one_apply, sub_eq_add_neg]
    · simp [highestI0_mul_highestP1]
    · simp [highestI1_mul_highestP0]
    · simp [highestI1_mul_highestP1, Matrix.one_apply, sub_eq_add_neg]
  refine (show _ = highestI q (n + 1) * highestP q (n + 1) from rfl).trans (h4.trans ?_)
  rw [← cupFirst_comp_whisker_r, ← whisker_i_comp_capFirst]
  rfl

/-- The cap on the first two factors of a tensor power is the morphism of a diagram. -/
theorem hom_capAt_zero (n : ℕ) :
    diagramHom q (Finsupp.single (Diagram.capAt 0 n.zero_le) 1) =
      capFirst q (BraidRep.tensorPow (TiltingCat.fundamental q) n) := by
  rw [diagramHom_single, one_smul]
  exact IsHomMatrix.hom_eq q _ _ (capFirst_val q n)

/-- The cup on the first two factors of a tensor power is the morphism of a diagram. -/
theorem hom_cupAt_zero (n : ℕ) :
    diagramHom q (Finsupp.single (Diagram.cupAt 0 n.zero_le) 1) =
      cupFirst q (BraidRep.tensorPow (TiltingCat.fundamental q) n) := by
  rw [diagramHom_single, one_smul]
  exact IsHomMatrix.hom_eq q _ _ (cupFirst_val q n)

/-- A strand added on the left of a crossingless diagram. -/
theorem exists_hom_eq_whiskerLeft {m n : ℕ} (d : Diagram m n) :
    ∃ d' : Diagram (m + 1) (n + 1), (isHomMatrix_tensorMatrix q d').hom =
      TiltingCat.fundamental q ◁ (isHomMatrix_tensorMatrix q d).hom := by
  induction d using diagram_induction with
  | id n =>
    refine ⟨Diagram.id (n + 1), ?_⟩
    have h := fun n => diagramHom_id q n
    simp only [diagramHom_single, one_smul] at h
    rw [h, h]
    exact (whiskerLeft_id _ _).symm
  | cap j n p hj b ih =>
    obtain ⟨b', hb⟩ := ih
    refine ⟨(Diagram.capAt (j + 1) (Nat.succ_le_succ hj)).comp b', ?_⟩
    have h1 := hom_tensorMatrix_comp q (Diagram.capAt j hj) b
    have h2 := hom_tensorMatrix_comp q (Diagram.capAt (j + 1) (Nat.succ_le_succ hj)) b'
    rw [loops_capAt, pow_zero, one_smul] at h1 h2
    rw [← h1, ← h2, hb, whiskerLeft_comp]
    exact congrArg (· ≫ _) (IsHomMatrix.hom_eq q _ _ (whiskerLeft_capAt q hj rfl))
  | cup j m n hj a ih =>
    obtain ⟨a', ha⟩ := ih
    refine ⟨a'.comp (Diagram.cupAt (j + 1) (Nat.succ_le_succ hj)), ?_⟩
    have h1 := hom_tensorMatrix_comp q a (Diagram.cupAt j hj)
    have h2 := hom_tensorMatrix_comp q a' (Diagram.cupAt (j + 1) (Nat.succ_le_succ hj))
    rw [loops_cupAt, pow_zero, one_smul] at h1 h2
    rw [← h1, ← h2, ha, whiskerLeft_comp]
    exact congrArg (_ ≫ ·) (IsHomMatrix.hom_eq q _ _ (whiskerLeft_cupAt q hj rfl))

/-- A strand added on the left of a combination of diagrams. -/
theorem exists_diagramHom_eq_whiskerLeft {m n : ℕ} (f : Diagram m n →₀ k) :
    ∃ g : Diagram (m + 1) (n + 1) →₀ k,
      diagramHom q g = TiltingCat.fundamental q ◁ diagramHom q f := by
  induction f using Finsupp.induction_linear with
  | zero =>
    refine ⟨0, ?_⟩
    rw [map_zero, map_zero, MonoidalPreadditive.whiskerLeft_zero]
    rfl
  | add f₁ f₂ h₁ h₂ =>
    obtain ⟨g₁, h₁⟩ := h₁
    obtain ⟨g₂, h₂⟩ := h₂
    refine ⟨g₁ + g₂, ?_⟩
    rw [map_add, map_add, h₁, h₂, MonoidalPreadditive.whiskerLeft_add]
    rfl
  | single d r =>
    obtain ⟨d', h⟩ := exists_hom_eq_whiskerLeft (q := q) d
    refine ⟨Finsupp.single d' r, ?_⟩
    rw [diagramHom_single, diagramHom_single, h, MonoidalLinear.whiskerLeft_smul]
    rfl

/-- The composite `V^{⊗(n + 1)} → V_{n+1} → V^{⊗(n + 1)}` in terms of that of `V^{⊗n}`. -/
theorem weylSummand_succ_r_comp_i (h : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 → qInt q (j : ℤ) ≠ 0) :
    (weylSummand q (n + 1) h).r ≫ (weylSummand q (n + 1) h).i =
      (TiltingCat.fundamental q ◁ (weylSummand q n fun j h1 hj => h j h1 (by omega)).r ≫
        (highestSummand q n h).r) ≫ (highestSummand q n h).i ≫
          TiltingCat.fundamental q ◁ (weylSummand q n fun j h1 hj => h j h1 (by omega)).i :=
  rfl

/-- `V_1` is `V ⊗ V_0`. -/
theorem highestSummand_zero_r_comp_i (h : ∀ j : ℕ, 1 ≤ j → j ≤ 0 + 1 → qInt q (j : ℤ) ≠ 0) :
    (highestSummand q 0 h).r ≫ (highestSummand q 0 h).i = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ (LusztigModule.hom_ext (WeightModuleB.hom_ext ?_))
  change highestI q 0 * highestP q 0 = (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) k)
  rw [highestI, highestP, Matrix.mul_smul]
  ext ⟨x, a⟩ ⟨y, b⟩
  rw [Matrix.smul_apply, leftStack_mul_leftCstack]
  fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, highestI0, highestI1, highestP0, highestP1, shiftMat_apply]

/-- A cap on the first two factors is natural in the third. -/
theorem whisker_whisker_comp_capFirst {X Y : TiltingCat q} (f : X ⟶ Y) :
    TiltingCat.fundamental q ◁ TiltingCat.fundamental q ◁ f ≫ capFirst q Y =
      capFirst q X ≫ f := by
  rw [capFirst, capFirst, Category.assoc, Category.assoc, ← leftUnitor_naturality,
    ← whisker_exchange_assoc, associator_inv_naturality_right_assoc]

/-- A cup on the first two factors is natural in the third. -/
theorem cupFirst_comp_whisker_whisker {X Y : TiltingCat q} (f : X ⟶ Y) :
    cupFirst q X ≫ TiltingCat.fundamental q ◁ TiltingCat.fundamental q ◁ f =
      f ≫ cupFirst q Y := by
  rw [cupFirst, cupFirst, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    associator_naturality_right, Category.assoc, Category.assoc]

/-- The step of Wenzl's recursion: `X₀` is a summand of `Y`, `X₁` of `V ⊗ X₀`, and `X₂` of
`V ⊗ X₁`, where the complement of `X₂` is given by a cap and a cup. -/
theorem wenzl_step {X₀ X₁ X₂ Y : TiltingCat q} (R : Retract X₀ Y)
    (R₁ : Retract X₁ (TiltingCat.fundamental q ⊗ X₀))
    (R₂ : Retract X₂ (TiltingCat.fundamental q ⊗ X₁)) (c : k)
    (h : R₂.r ≫ R₂.i = 𝟙 _ + c • ((TiltingCat.fundamental q ◁ R₁.i ≫ capFirst q _) ≫
      cupFirst q _ ≫ TiltingCat.fundamental q ◁ R₁.r))
    {e : TiltingCat.fundamental q ⊗ Y ⟶ TiltingCat.fundamental q ⊗ Y}
    (he : (TiltingCat.fundamental q ◁ R.r ≫ R₁.r) ≫ R₁.i ≫ TiltingCat.fundamental q ◁ R.i = e) :
    (TiltingCat.fundamental q ◁ (TiltingCat.fundamental q ◁ R.r ≫ R₁.r) ≫ R₂.r) ≫
      R₂.i ≫ TiltingCat.fundamental q ◁ (R₁.i ≫ TiltingCat.fundamental q ◁ R.i) =
      TiltingCat.fundamental q ◁ e + c • ((TiltingCat.fundamental q ◁ e ≫ capFirst q _) ≫
        cupFirst q _ ≫ TiltingCat.fundamental q ◁ e) := by
  have h1 : (TiltingCat.fundamental q ◁ (TiltingCat.fundamental q ◁ R.r ≫ R₁.r) ≫
      TiltingCat.fundamental q ◁ R₁.i ≫ capFirst q _) ≫ R.i =
        TiltingCat.fundamental q ◁ e ≫ capFirst q _ := by
    simp only [← he, whiskerLeft_comp, Category.assoc, whisker_whisker_comp_capFirst]
  have h2 : R.r ≫ cupFirst q _ ≫ TiltingCat.fundamental q ◁ R₁.r ≫
      TiltingCat.fundamental q ◁ (R₁.i ≫ TiltingCat.fundamental q ◁ R.i) =
        cupFirst q _ ≫ TiltingCat.fundamental q ◁ e := by
    rw [← Category.assoc, ← cupFirst_comp_whisker_whisker]
    simp only [← he, whiskerLeft_comp, Category.assoc]
  have h3 : ∀ {A B : TiltingCat q} (f : A ⟶ X₀) (g : X₀ ⟶ B), f ≫ g = (f ≫ R.i) ≫ R.r ≫ g :=
    fun f g => by rw [Category.assoc, R.retract_assoc]
  calc _ = TiltingCat.fundamental q ◁ (TiltingCat.fundamental q ◁ R.r ≫ R₁.r) ≫ (R₂.r ≫ R₂.i) ≫
        TiltingCat.fundamental q ◁ (R₁.i ≫ TiltingCat.fundamental q ◁ R.i) := by
        simp only [Category.assoc]
    _ = _ := by
      rw [h, Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, ← whiskerLeft_comp, he,
        Linear.smul_comp, Linear.comp_smul, ← h1, ← h2, ← h3]
      simp only [Category.assoc]

/-- Wenzl's recursion for the projections onto the highest summands. -/
theorem weylSummand_add_two_r_comp_i (h : ∀ j : ℕ, 1 ≤ j → j ≤ n + 2 → qInt q (j : ℤ) ≠ 0)
    {e : BraidRep.tensorPow (TiltingCat.fundamental q) (n + 1) ⟶
      BraidRep.tensorPow (TiltingCat.fundamental q) (n + 1)}
    (he : (weylSummand q (n + 1) fun j h1 hj => h j h1 (by omega)).r ≫
      (weylSummand q (n + 1) fun j h1 hj => h j h1 (by omega)).i = e) :
    (weylSummand q (n + 2) h).r ≫ (weylSummand q (n + 2) h).i =
      TiltingCat.fundamental q ◁ e + (qInt q ((n : ℤ) + 1) / qInt q ((n : ℤ) + 2)) •
        ((TiltingCat.fundamental q ◁ e ≫ capFirst q _) ≫
          cupFirst q _ ≫ TiltingCat.fundamental q ◁ e) :=
  wenzl_step (weylSummand q n _) (highestSummand q n _) (highestSummand q (n + 1) h) _
    (highestSummand_r_comp_i h) he

/-- The projection onto the highest summand is the morphism of a combination of diagrams. -/
theorem exists_diagramHom_eq_weylSummand : ∀ (n : ℕ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → qInt q (j : ℤ) ≠ 0),
    ∃ f : Diagram n n →₀ k, diagramHom q f = (weylSummand q n h).r ≫ (weylSummand q n h).i
  | 0, h => ⟨Finsupp.single (Diagram.id 0) 1, (diagramHom_id q 0).trans
      (tiltingWeylZeroIso q h).inv_hom_id.symm⟩
  | 1, h => by
    refine ⟨Finsupp.single (Diagram.id 1) 1, (diagramHom_id q 1).trans ?_⟩
    rw [weylSummand_succ_r_comp_i, Category.assoc, ← Category.assoc (highestSummand q 0 h).r,
      highestSummand_zero_r_comp_i, Category.id_comp, ← whiskerLeft_comp]
    exact ((congrArg _ (tiltingWeylZeroIso q _).inv_hom_id).trans (whiskerLeft_id _ _)).symm
  | n + 2, h => by
    obtain ⟨f, hf⟩ := exists_diagramHom_eq_weylSummand (n + 1) fun j h1 hj => h j h1 (by omega)
    obtain ⟨g, hg⟩ := exists_diagramHom_eq_whiskerLeft (q := q) f
    refine ⟨g + (qInt q ((n : ℤ) + 1) / qInt q ((n : ℤ) + 2)) •
      compose (-(q : k) - (q : k)⁻¹)
        (compose (-(q : k) - (q : k)⁻¹) g (Finsupp.single (Diagram.capAt 0 n.zero_le) 1))
        (compose (-(q : k) - (q : k)⁻¹) (Finsupp.single (Diagram.cupAt 0 n.zero_le) 1) g), ?_⟩
    rw [map_add, map_smul, diagramHom_compose, diagramHom_compose, diagramHom_compose,
      hom_capAt_zero, hom_cupAt_zero, hg, weylSummand_add_two_r_comp_i h hf.symm]
    rfl

/-- The weights of `V^{⊗n}` are at most `n`. -/
theorem tensorPow_wt_le : ∀ (n : ℕ)
    (x : (BraidRep.tensorPow (TiltingCat.fundamental q) n).obj.obj.ι),
    (BraidRep.tensorPow (TiltingCat.fundamental q) n).obj.obj.wt x ≤ n
  | 0, _ => le_rfl
  | n + 1, x => by
    obtain ⟨b, y⟩ : Fin 2 × (BraidRep.tensorPow (TiltingCat.fundamental q) n).obj.obj.ι := x
    change (![1, -1] : Fin 2 → ℤ) b +
      (BraidRep.tensorPow (TiltingCat.fundamental q) n).obj.obj.wt y ≤ ((n + 1 : ℕ) : ℤ)
    have := tensorPow_wt_le n y
    fin_cases b <;> simp <;> omega

variable {h : ∀ j : ℕ, 1 ≤ j → j ≤ n → qInt q (j : ℤ) ≠ 0}

/-- A morphism from a smaller tensor power to `V_n` is zero. -/
theorem eq_zero_of_tensorPow_lt {m : ℕ} (hm : m < n)
    (g : BraidRep.tensorPow (TiltingCat.fundamental q) m ⟶ tiltingWeyl q n h) : g = 0 := by
  refine ObjectProperty.hom_ext _ (LusztigModule.hom_ext (eq_zero_of_row_zero h g.hom.1 ?_))
  intro i
  by_contra h0
  have h1 := WeightModuleB.hom_wt g.hom.1 h0
  have h2 := tensorPow_wt_le m i
  have h3 : (weylModule q n).wt (0 : Fin (n + 1)) = n := by simp [weylModule]
  exact absurd (h3.symm.trans h1) (by omega)

/-- A combination of diagrams acts on the summand `V_n` by its coefficient at the identity. -/
theorem diagramHom_comp_r (f : Diagram n n →₀ k) :
    diagramHom q f ≫ (weylSummand q n h).r = f (Diagram.id n) • (weylSummand q n h).r := by
  induction f using Finsupp.induction_linear with
  | zero => rw [map_zero, Limits.zero_comp, Finsupp.zero_apply, zero_smul]
  | add f₁ f₂ h₁ h₂ => rw [map_add, Preadditive.add_comp, h₁, h₂, Finsupp.add_apply, add_smul]
  | single d r =>
    by_cases hd : d = Diagram.id n
    · rw [hd, Finsupp.single_eq_same, ← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
        diagramHom_id, Linear.smul_comp, Category.id_comp, smul_eq_mul, mul_one]
    · obtain ⟨i, hi, hd'⟩ := Diagram.exists_inr_succ_of_ne_id hd
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      obtain ⟨b, hb⟩ := exists_comp_cupAt (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hi)) d hd'
      have h1 := hom_tensorMatrix_comp q b (Diagram.cupAt i (Nat.le_of_lt_succ (by omega)))
      rw [loops_cupAt, pow_zero, one_smul] at h1
      rw [Finsupp.single_eq_of_ne (Ne.symm hd), zero_smul, diagramHom_single, hb, ← h1,
        Linear.smul_comp, Category.assoc,
        eq_zero_of_tensorPow_lt (by omega) (_ ≫ (weylSummand q (m + 2) h).r), Limits.comp_zero,
        smul_zero]

/-- The values of the Chebyshev polynomials at the loop value are the quantum integers, up to
signs. -/
theorem eval_S_loopValue (q : kˣ) (j : ℕ) :
    (Polynomial.Chebyshev.S k j).eval (-(q : k) - (q : k)⁻¹) =
      (-1) ^ j * qInt q ((j : ℤ) + 1) := by
  have h1 : -(q : k) - (q : k)⁻¹ = -((q : k) + ((q⁻¹ : kˣ) : k)) := by
    rw [Units.val_inv_eq_inv_val]
    ring
  rw [h1, QuantumInteger.eval_S_neg, eval_S_eq_qInt]

/-- The denominators of Wenzl's recursion are units. -/
theorem isUnit_eval_S (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → qInt q (j : ℤ) ≠ 0) (j : ℕ) (hj : j < n) :
    IsUnit ((Polynomial.Chebyshev.S k j).eval (-(q : k) - (q : k)⁻¹)) := by
  rw [eval_S_loopValue]
  exact (isUnit_one.neg.pow j).mul
    (isUnit_iff_ne_zero.2 (by exact_mod_cast h (j + 1) (by omega) hj))

/-- A combination of diagrams that absorbs all others is sent to the projection onto the highest
summand. -/
theorem diagramHom_eq_of_absorbs {f : Diagram n n →₀ k} (h1 : f (Diagram.id n) = 1)
    (h2 : ∀ g : Diagram n n →₀ k,
      compose (-(q : k) - (q : k)⁻¹) f g = g (Diagram.id n) • f) :
    diagramHom q f = (weylSummand q n h).r ≫ (weylSummand q n h).i := by
  obtain ⟨g, hg⟩ := exists_diagramHom_eq_weylSummand n h
  have h3 : g (Diagram.id n) = 1 := by
    have h4 := congrArg ((weylSummand q n h).i ≫ ·) (diagramHom_comp_r (h := h) g)
    simp only [hg, Category.assoc, Retract.retract, Category.comp_id, Linear.comp_smul] at h4
    have h5 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) 0 0 =
        g (Diagram.id n) * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) 0 0 :=
      congrArg (fun M : tiltingWeyl q n h ⟶ tiltingWeyl q n h =>
        M.hom.1.1 (0 : Fin (n + 1)) (0 : Fin (n + 1))) h4
    rw [Matrix.one_apply_eq, mul_one] at h5
    exact h5.symm
  rw [← one_smul k f, ← h3, ← h2, diagramHom_compose, hg, ← Category.assoc, diagramHom_comp_r, h1,
    one_smul]

/-- The image of the Jones–Wenzl element is the projection onto the highest summand. -/
theorem diagramHom_jonesWenzl :
    diagramHom q (m := n) (n := n) (jonesWenzl k (-(q : k) - (q : k)⁻¹) n) =
      (weylSummand q n h).r ≫ (weylSummand q n h).i :=
  diagramHom_eq_of_absorbs (eps_jonesWenzl (-(q : k) - (q : k)⁻¹) n)
    (mul_jonesWenzl (isUnit_eval_S h))

end Published3.QuantumSl2
