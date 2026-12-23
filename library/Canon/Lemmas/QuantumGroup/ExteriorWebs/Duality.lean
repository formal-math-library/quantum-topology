import Canon.Lemmas.QuantumGroup.ExteriorWebs.Action
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Powerset

/-!
# Tags and the pivot on the quantum exterior algebra

For a finite set of letters the tag `tag v` sends a wedge to the functional "coefficient of the
top wedge in the merge", and the pivot scales a wedge by the weight of `K_{2ρ}`.

## Main results

* `QuantumGroup.ExteriorWebs.tag_moveE`, `tag_moveF`, `tag_torus`: the tag intertwines the
  action with the contragredient one;
* `QuantumGroup.ExteriorWebs.pivot_comp_moveE`, `pivot_comp_moveF`: the pivot implements the
  square of the antipode;
* `QuantumGroup.ExteriorWebs.tag_pivot`, `tag_mul`, `tag_migration`: tag switch and both tag
  migrations.
-/

open Finset TensorProduct

namespace QuantumGroup.ExteriorWebs

variable {I : Type*} [LinearOrder I] [Fintype I] {R : Type*} [CommRing R] (v : Rˣ)

/-- The tag: pair two wedges by the coefficient of the top wedge in their merge. -/
noncomputable def tag : (Finset I →₀ R) →ₗ[R] (Finset I →₀ R) →ₗ[R] R :=
  TensorProduct.curry (Finsupp.lapply univ ∘ₗ mul v)

/-- The tag is the top coefficient of the merge. -/
theorem tag_apply (x y : Finset I →₀ R) : tag v x y = mul v (x ⊗ₜ[R] y) univ := by
  simp [tag]

/-- The tag of a pair of wedges. -/
theorem tag_bas_bas (S T : Finset I) :
    tag v (bas S) (bas T) = if T = Sᶜ then signPow v (cross S Sᶜ) else 0 := by
  rw [tag_apply, mul_bas, mulBas_apply]
  have h : (Disjoint S T ∧ S ∪ T = univ) ↔ T = Sᶜ := by
    constructor
    · rintro ⟨hd, hu⟩
      exact (IsCompl.compl_eq ⟨hd, codisjoint_iff.2 hu⟩).symm
    · rintro rfl
      exact ⟨disjoint_compl_right, union_compl S⟩
  by_cases hT : T = Sᶜ
  · rw [if_pos (h.2 hT), if_pos hT, hT]
  · rw [if_neg (mt h.1 hT), if_neg hT]

/-- The tag of a wedge is a multiple of the coordinate at the complement. -/
theorem tag_bas (S : Finset I) :
    tag v (bas S) = signPow v (cross S Sᶜ) • Finsupp.lapply Sᶜ := by
  refine hom_ext fun T => ?_
  simp [tag_bas_bas, bas_apply]

/-- The tag against a fixed wedge is a multiple of the coordinate at the complement. -/
theorem tag_flip_bas (T : Finset I) :
    (tag v).flip (bas T) = signPow v (cross Tᶜ T) • Finsupp.lapply Tᶜ := by
  refine hom_ext fun S => ?_
  rw [LinearMap.flip_apply, tag_bas_bas, LinearMap.smul_apply, Finsupp.lapply_apply, bas_apply]
  by_cases h : S = Tᶜ
  · subst h; simp
  · rw [if_neg h, smul_zero, if_neg (fun h' => h (by simp [h']))]

/-- The tag of a merge is the tag against a merge (first tag migration). -/
theorem tag_mul (x y z : Finset I →₀ R) :
    tag v (mul v (x ⊗ₜ[R] y)) z = tag v x (mul v (y ⊗ₜ[R] z)) := by
  rw [tag_apply, tag_apply]
  exact congrArg (fun f : Finset I →₀ R => f univ)
    (LinearMap.congr_fun (mul_comp_rTensor v) ((x ⊗ₜ[R] y) ⊗ₜ[R] z))

/-- The top coefficient of a moved vector vanishes. -/
theorem move_apply_univ (x y : I) (w : Finset I →₀ R) : move x y w univ = 0 := by
  simp [move_apply]

/-- The torus fixes the top coefficient. -/
theorem torus_apply_univ (a b : I) (w : Finset I →₀ R) : torus v a b w univ = w univ := by
  simp [torus_apply, torusWeight]

omit [Fintype I] in
/-- Opposite torus elements cancel. -/
theorem torus_torus (a b : I) (w : Finset I →₀ R) : torus v a b (torus v b a w) = w := by
  ext A
  rw [torus_apply, torus_apply, ← mul_assoc, torusWeight, torusWeight, ← Units.val_mul,
    ← zpow_add]
  simp

/-- The tag is invariant under the torus. -/
theorem tag_torus (a b : I) (x y : Finset I →₀ R) :
    tag v (torus v a b x) y = tag v x (torus v b a y) := by
  conv_lhs => rw [← torus_torus v a b y]
  rw [tag_apply, tag_apply, ← torus_apply_univ v a b (mul v (x ⊗ₜ[R] torus v b a y))]
  exact congrArg (fun f : Finset I →₀ R => f univ)
    (LinearMap.congr_fun (mul_comp_torus v a b) (x ⊗ₜ[R] torus v b a y))

/-- The tag intertwines `E` with its contragredient `φ ↦ φ ∘ (-E K⁻¹)`. -/
theorem tag_moveE {a b : I} (h : a ⋖ b) (x y : Finset I →₀ R) :
    tag v (move a b x) y = -tag v x (move a b (torus v b a y)) := by
  have h₁ := congrArg (fun f : Finset I →₀ R => f univ)
    (LinearMap.congr_fun (mul_comp_comulE v h) (x ⊗ₜ[R] torus v b a y))
  simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul, map_add,
    LinearMap.id_apply, torus_torus, Finsupp.add_apply, move_apply_univ] at h₁
  rw [tag_apply, tag_apply]
  exact eq_neg_of_add_eq_zero_left h₁

/-- The tag intertwines `F` with its contragredient `φ ↦ φ ∘ (-K F)`. -/
theorem tag_moveF {a b : I} (h : a ⋖ b) (x y : Finset I →₀ R) :
    tag v (move b a x) y = -tag v x (torus v a b (move b a y)) := by
  have h₁ := congrArg (fun f : Finset I →₀ R => f univ)
    (LinearMap.congr_fun (mul_comp_comulF v h) (x ⊗ₜ[R] y))
  simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul, map_add,
    LinearMap.id_apply, Finsupp.add_apply, move_apply_univ] at h₁
  rw [← tag_torus, tag_apply, tag_apply]
  exact eq_neg_of_add_eq_zero_left h₁

/-- The exponent of the weight of `K_{2ρ}` on a wedge. -/
def pivotExp (S : Finset I) : ℤ := (cross S Sᶜ : ℤ) - cross Sᶜ S

/-- The exponent of the pivot of a wedge is additive on disjoint sets. -/
theorem pivotExp_union {S T : Finset I} (h : Disjoint S T) :
    pivotExp (S ∪ T) = pivotExp S + pivotExp T := by
  set C := (S ∪ T)ᶜ with hC
  have hS : Sᶜ = T ∪ C := by
    ext c
    have := fun (hc : c ∈ T) => disjoint_right.1 h hc
    simp [hC]; tauto
  have hT : Tᶜ = S ∪ C := by
    ext c
    have := fun (hc : c ∈ S) => disjoint_left.1 h hc
    simp [hC]; tauto
  have hTC : Disjoint T C := disjoint_compl_right.mono_left subset_union_right
  have hSC : Disjoint S C := disjoint_compl_right.mono_left subset_union_left
  rw [pivotExp, pivotExp, pivotExp, ← hC, hS, hT, cross_union_left h, cross_union_right _ h,
    cross_union_right _ hTC, cross_union_left hTC, cross_union_right _ hSC,
    cross_union_left hSC]
  push_cast
  ring

/-- The exponent of the pivot of the top wedge vanishes. -/
@[simp] theorem pivotExp_univ : pivotExp (univ : Finset I) = 0 := by simp [pivotExp]

/-- The pivot, scaling each wedge by its weight for `K_{2ρ}`. -/
noncomputable def pivot : (Finset I →₀ R) →ₗ[R] (Finset I →₀ R) :=
  Finsupp.linearCombination R fun S => ((v ^ pivotExp S : Rˣ) : R) • bas S

/-- The pivot on a wedge. -/
@[simp] theorem pivot_bas (S : Finset I) :
    pivot v (bas S) = ((v ^ pivotExp S : Rˣ) : R) • bas S := by
  simp [pivot, bas]

/-- The coordinates of a pivoted vector. -/
theorem pivot_apply (w : Finset I →₀ R) (A : Finset I) :
    pivot v w A = ((v ^ pivotExp A : Rˣ) : R) * w A := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, mul_add]
  | single S c =>
    by_cases h : S = A <;> simp [pivot, bas_apply, h, mul_comm]

/-- The sign in the weight of the pivot, read through signed powers. -/
theorem val_zpow_pivotExp (S : Finset I) :
    ((v ^ pivotExp S : Rˣ) : R) = (-1) ^ (S.card * Sᶜ.card) * signPow v (pivotExp S) := by
  rw [← cross_add_cross (disjoint_compl_right (a := S)), signPow, pivotExp,
    show (-v : Rˣ) = -1 * v from (neg_one_mul v).symm, mul_zpow, Units.val_mul, ← mul_assoc]
  have h : ((-1 : R) ^ (cross S Sᶜ + cross Sᶜ S)) *
      (((-1 : Rˣ) ^ ((cross S Sᶜ : ℤ) - cross Sᶜ S) : Rˣ) : R) = 1 := by
    rw [show ((cross S Sᶜ : ℤ) - cross Sᶜ S) = ((cross S Sᶜ + cross Sᶜ S : ℕ) : ℤ) +
      (-2) * cross Sᶜ S by push_cast; ring, zpow_add, zpow_natCast, zpow_mul]
    simp [← mul_pow]
  rw [h, one_mul]

/-- Replacing `b` by its lower neighbour `a` raises the exponent of the pivot by two. -/
theorem pivotExp_moved {a b : I} (h : a ⋖ b) {S : Finset I} (hb : b ∈ S) (ha : a ∉ S) :
    pivotExp (insert a (S.erase b)) = pivotExp S + 2 := by
  set S₀ := S.erase b with hS₀
  have hab := h.1.ne
  have hadj := fun c hc (_ : c ≠ b) => lt_iff_lt_of_covBy h c hc
  have hS : insert b S₀ = S := insert_erase hb
  have haS : a ∉ S₀ := by simp [hS₀, ha]
  have hbS : b ∉ S₀ := notMem_erase b S
  set C := (insert a (insert b S₀))ᶜ with hC
  have haC : a ∉ C := by simp [hC]
  have hbC : b ∉ C := by simp [hC]
  have h₁ : Sᶜ = insert a C := by rw [← hS, hC]; ext c; simp; grind
  have h₂ : (insert a S₀)ᶜ = insert b C := by rw [hC]; ext c; simp; grind
  rw [pivotExp, pivotExp, h₁, h₂, ← hS, cross_insert_left haS, cross_insert_left hbC,
    cross_insert_left hbS, cross_insert_left haC, cross_insert_right _ hbC,
    cross_insert_right _ haS, cross_insert_right _ hbC, cross_insert_right _ haS,
    cross_insert_right _ haC, cross_insert_right _ hbS, cross_insert_right _ haC,
    cross_insert_right _ hbS, cross_singleton_left_congr hadj haC hbC,
    cross_singleton_left_congr hadj haS hbS, cross_singleton_right_congr hadj haC hbC,
    cross_singleton_right_congr hadj haS hbS]
  simp [cross_singleton, h.1, h.1.not_gt]
  ring

/-- The pivot raises `E` by `v ^ 2`: it implements the square of the antipode. -/
theorem pivot_comp_moveE {a b : I} (h : a ⋖ b) :
    pivot v ∘ₗ move a b = ((v ^ (2 : ℤ) : Rˣ) : R) • (move a b ∘ₗ pivot v) := by
  refine hom_ext fun S => ?_
  by_cases hS : b ∈ S ∧ a ∉ S
  · simp [moveBas, hS, pivotExp_moved h hS.1 hS.2, zpow_add, smul_smul, mul_comm]
  · simp [moveBas, hS]

/-- The pivot lowers `F` by `v ^ 2`. -/
theorem pivot_comp_moveF {a b : I} (h : a ⋖ b) :
    pivot v ∘ₗ move b a = ((v ^ (-2 : ℤ) : Rˣ) : R) • (move b a ∘ₗ pivot v) := by
  refine hom_ext fun S => ?_
  by_cases hS : a ∈ S ∧ b ∉ S
  · have hT : pivotExp (insert b (S.erase a)) = pivotExp S + (-2) := by
      have := pivotExp_moved h (S := insert b (S.erase a)) (mem_insert_self _ _)
        (by simp [h.1.ne])
      rw [erase_insert (by simp [hS.2]), insert_erase hS.1] at this
      omega
    simp [moveBas, hS, hT, zpow_add, smul_smul, mul_comm]
  · simp [moveBas, hS]

/-- The pivot commutes with the torus. -/
theorem pivot_comp_torus (a b : I) : pivot v ∘ₗ torus v a b = torus v a b ∘ₗ pivot v := by
  refine hom_ext fun S => ?_
  simp [smul_smul, mul_comm]

/-- Switching a tag: the transposed tag after the pivot is the tag up to a sign. -/
theorem tag_pivot (S T : Finset I) :
    tag v (bas T) (pivot v (bas S)) = (-1) ^ (S.card * Sᶜ.card) * tag v (bas S) (bas T) := by
  rw [pivot_bas, map_smul, tag_bas_bas, tag_bas_bas, smul_eq_mul, val_zpow_pivotExp]
  by_cases h : T = Sᶜ
  · subst h
    rw [if_pos (compl_compl S).symm, if_pos rfl, compl_compl, mul_assoc, ← signPow_add,
      pivotExp, sub_add_cancel]
  · rw [if_neg (fun h' => h (by rw [h', compl_compl])), if_neg h, mul_zero, mul_zero]

omit [LinearOrder I] [Fintype I] in
/-- Contracting the first factor with a coordinate reads off coefficients. -/
theorem lid_map_lapply (U A : Finset I) (z : (Finset I →₀ R) ⊗[R] (Finset I →₀ R)) :
    TensorProduct.lid R (Finset I →₀ R)
        (TensorProduct.map (Finsupp.lapply U) LinearMap.id z) A = coord U A z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp [ha, hb]

omit [LinearOrder I] [Fintype I] in
/-- Contracting the second factor with a coordinate reads off coefficients. -/
theorem rid_map_lapply (A U : Finset I) (z : (Finset I →₀ R) ⊗[R] (Finset I →₀ R)) :
    TensorProduct.rid R (Finset I →₀ R)
        (TensorProduct.map LinearMap.id (Finsupp.lapply U) z) A = coord A U z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add a b ha hb => simp [ha, hb]

/-- Second tag migration: tagging one output of a split and closing the other one with the
pivot agrees with the transpose of a split applied after the tag. -/
theorem tag_migration (k l : ℕ) {W : Finset I} (hW : W.card = k + l) (y : Finset I →₀ R) :
    pivot v (TensorProduct.lid R (Finset I →₀ R)
        (TensorProduct.map ((tag v).flip y) LinearMap.id (split v l (bas W)))) =
      TensorProduct.rid R (Finset I →₀ R)
        (TensorProduct.map LinearMap.id (tag v (bas W)) (split v k y)) := by
  induction y using Finsupp.induction_linear with
  | zero => simp [TensorProduct.map_zero_left]
  | add f g hf hg => simp only [map_add, TensorProduct.map_add_left, LinearMap.add_apply, hf, hg]
  | single Y c =>
    rw [show (Finsupp.single Y c : Finset I →₀ R) = c • bas Y by simp [bas]]
    simp only [map_smul, TensorProduct.map_smul_left, LinearMap.smul_apply, tag_flip_bas, tag_bas,
      TensorProduct.map_smul_right, smul_smul]
    ext A
    rw [Finsupp.smul_apply, Finsupp.smul_apply, pivot_apply, lid_map_lapply, rid_map_lapply,
      smul_eq_mul, smul_eq_mul, coord_split, coord_split, mulBas_apply, mulBas_apply]
    by_cases h : Disjoint A Yᶜ ∧ A ∪ Yᶜ = W
    · obtain ⟨hd, rfl⟩ := h
      have hAY : A ⊆ Y := fun c hc => by_contra fun h => disjoint_left.1 hd hc (mem_compl.2 h)
      have hc : (A ∪ Yᶜ)ᶜ = Y \ A := by ext c; simp; tauto
      have hd₁ : Disjoint (Y \ A) A := sdiff_disjoint
      have hd₂ : Disjoint Yᶜ (Y \ A) := disjoint_compl_left.mono_right sdiff_subset
      have hu : Y \ A ∪ A = Y := sdiff_union_of_subset hAY
      have hAc : Aᶜ = Yᶜ ∪ Y \ A := by ext c; simp; grind
      rw [card_union_of_disjoint hd] at hW
      have hk : A.card = k ↔ Yᶜ.card = l := by omega
      rw [hc, if_pos (show Disjoint A Yᶜ ∧ A ∪ Yᶜ = A ∪ Yᶜ from ⟨hd, rfl⟩),
        if_pos (show Disjoint (Y \ A) A ∧ Y \ A ∪ A = Y from ⟨hd₁, hu⟩)]
      by_cases hA : A.card = k
      · rw [if_pos (hk.1 hA), if_pos hA, val_zpow_pivotExp, pivotExp, hAc,
          card_union_of_disjoint hd₂, cross_union_right A hd₂, cross_union_left hd₂ A,
          cross_union_left hd (Y \ A), signPow_inv, signPow_inv,
          show cross Yᶜ Y = cross Yᶜ (Y \ A) + cross Yᶜ A by
            rw [← cross_union_right _ hd₁, hu]]
        have hsq : ((-1 : R) ^ (A.card * Yᶜ.card)) * (-1) ^ (A.card * Yᶜ.card) = 1 := by
          rw [← mul_pow]; simp
        have h₁ := signPow_neg_mul v (cross A Yᶜ : ℤ)
        have h₂ := signPow_neg_mul v (cross Yᶜ A : ℤ)
        push_cast
        simp only [sub_eq_add_neg, signPow_add, neg_add, mul_add, pow_add]
        linear_combination (c * signPow v (cross Yᶜ (Y \ A)) * signPow v (cross A (Y \ A)) *
          signPow v (-(cross (Y \ A) A : ℤ)) * (-1 : R) ^ (A.card * (Y \ A).card)) *
          ((signPow v (-(cross A Yᶜ : ℤ)) * signPow v (cross A Yᶜ : ℤ)) *
            (signPow v (-(cross Yᶜ A : ℤ)) * signPow v (cross Yᶜ A : ℤ)) * hsq +
            (signPow v (-(cross Yᶜ A : ℤ)) * signPow v (cross Yᶜ A : ℤ)) * h₁ + h₂)
      · rw [if_neg (mt hk.2 hA), if_neg hA]; simp
    · rw [if_neg h]
      by_cases h' : Disjoint Wᶜ A ∧ Wᶜ ∪ A = Y
      · exfalso
        obtain ⟨h₁, rfl⟩ := h'
        refine h ⟨disjoint_compl_right.mono_left subset_union_right, ?_⟩
        ext c
        have hc : c ∈ Wᶜ → c ∉ A := fun hc => disjoint_left.1 h₁ hc
        simp at *
        tauto
      · rw [if_neg h']; simp

end QuantumGroup.ExteriorWebs
