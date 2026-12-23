import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.DisjointPairs
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Phi

/-!
# Collapsing three neighbouring points

Three neighbouring points can be collapsed by bringing the left pair together first or the right
one. When the three are shrunk at a fixed shape the solutions of either kind tend to the base
solution of the KZ equation of the middle point, so they differ by the associator of the two
chords.
-/

noncomputable section

open Set Filter Topology

namespace Canon.NilpotentODE

open IsInfinitesimalBraidFamily (merge merge_merge merge_mem merge_isInfinitesimalBraidFamily)

variable {n : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {T : Fin (n + 2) → Fin (n + 2) → 𝔸}

/-- The shape of the three points when the inner pair is collapsed: `(0, 1)` on two points. -/
def tripleBase (i : Fin n) : Fin (n + 1) → ℝ := Pi.single i.succ 1

/-- The shape `(0, v, 1)` of the three points as the pair at `i₁` opens with centre velocity
`β`. -/
def tripleShape (i : Fin n) (i₁ : Fin (n + 1)) (β : Fin (n + 1) → ℝ) (u : ℝ) : Fin (n + 2) → ℝ :=
  (tripleBase i + u • β) ∘ i₁.predAbove + u • splitDir i₁

/-- The velocity of the shape. -/
def tripleVelocity (i₁ : Fin (n + 1)) (β : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ :=
  β ∘ i₁.predAbove + splitDir i₁

/-- The two ways of collapsing three points give one map. -/
theorem predAbove_triple (i : Fin n) :
    i.predAbove ∘ i.castSucc.predAbove = i.predAbove ∘ i.succ.predAbove := by
  funext a
  simp only [Function.comp_apply, Fin.ext_iff, predAbove_val, Fin.val_castSucc, Fin.val_succ]
  repeat' split_ifs
  all_goals omega

/-- The cluster map of the three points by positions. -/
theorem predAbove_triple_val (i : Fin n) (a : Fin (n + 2)) :
    ((i.predAbove ∘ i.castSucc.predAbove) a : ℕ) =
      if (a : ℕ) ≤ i then (a : ℕ) else if (a : ℕ) ≤ i + 2 then (i : ℕ) else (a : ℕ) - 2 := by
  simp only [Function.comp_apply, predAbove_val, Fin.val_castSucc]
  repeat' split_ifs
  all_goals omega

/-- The shape with the left pair opening is `(0, u, 1)`. -/
theorem tripleShape_left (i : Fin n) (u : ℝ) (a : Fin (n + 2)) :
    tripleShape i i.castSucc (Pi.single i.castSucc (2 : ℝ)⁻¹) u a =
      if (a : ℕ) = i + 1 then u else if (a : ℕ) = i + 2 then 1 else 0 := by
  simp only [tripleShape, tripleBase, Pi.add_apply, Function.comp_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply, Fin.ext_iff, splitDir_val, predAbove_val, Fin.val_castSucc,
    Fin.val_succ]
  repeat' split_ifs
  all_goals first | (exfalso; omega) | ring

/-- The shape with the right pair opening is `(0, 1 - u, 1)`. -/
theorem tripleShape_right (i : Fin n) (u : ℝ) (a : Fin (n + 2)) :
    tripleShape i i.succ (Pi.single i.succ (-(2 : ℝ)⁻¹)) u a =
      if (a : ℕ) = i + 1 then 1 - u else if (a : ℕ) = i + 2 then 1 else 0 := by
  simp only [tripleShape, tripleBase, Pi.add_apply, Function.comp_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply, Fin.ext_iff, splitDir_val, predAbove_val, Fin.val_succ]
  repeat' split_ifs
  all_goals first | (exfalso; omega) | ring

/-- The shape is increasing inside each cluster while the pair is open. -/
theorem tripleShape_lt_of_left (i : Fin n) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (a b : Fin (n + 2))
    (hab : a < b) (h : (i.predAbove ∘ i.castSucc.predAbove) a =
      (i.predAbove ∘ i.castSucc.predAbove) b) :
    tripleShape i i.castSucc (Pi.single i.castSucc (2 : ℝ)⁻¹) u a <
      tripleShape i i.castSucc (Pi.single i.castSucc (2 : ℝ)⁻¹) u b := by
  rw [Fin.ext_iff, predAbove_triple_val, predAbove_triple_val] at h
  simp only [Fin.lt_def] at hab
  simp only [tripleShape_left]
  split_ifs <;> first | linarith [hu.1, hu.2] | (exfalso; split_ifs at h <;> omega)

/-- The shape is increasing inside each cluster while the pair is open. -/
theorem tripleShape_lt_of_right (i : Fin n) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (a b : Fin (n + 2))
    (hab : a < b) (h : (i.predAbove ∘ i.succ.predAbove) a = (i.predAbove ∘ i.succ.predAbove) b) :
    tripleShape i i.succ (Pi.single i.succ (-(2 : ℝ)⁻¹)) u a <
      tripleShape i i.succ (Pi.single i.succ (-(2 : ℝ)⁻¹)) u b := by
  rw [← predAbove_triple, Fin.ext_iff, predAbove_triple_val, predAbove_triple_val] at h
  simp only [Fin.lt_def] at hab
  simp only [tripleShape_right]
  split_ifs <;> first | linarith [hu.1, hu.2] | (exfalso; split_ifs at h <;> omega)

/-- At the midpoint both shapes are `(0, 1/2, 1)`. -/
theorem tripleShape_half (i : Fin n) :
    tripleShape i i.castSucc (Pi.single i.castSucc (2 : ℝ)⁻¹) (1 / 2) =
      tripleShape i i.succ (Pi.single i.succ (-(2 : ℝ)⁻¹)) (1 / 2) := by
  funext a
  rw [tripleShape_left, tripleShape_right]
  norm_num

/-- Inside a cluster of three the velocity of the middle point sees the two chords at it. -/
theorem innerForm_middle {k : ℕ} {T : Fin (n + 2) → Fin (n + 2) → 𝔸}
    (hT : IsInfinitesimalBraidFamily T) {f : Fin (n + 2) → Fin k} {a₀ m a₂ : Fin (n + 2)}
    (h₀ : m ≠ a₀) (h₂ : m ≠ a₂) (h₀₂ : a₀ ≠ a₂)
    (hfm : ∀ b, f b = f m ↔ b = a₀ ∨ b = m ∨ b = a₂) {η : Fin (n + 2) → ℝ} {v σ ε : ℝ}
    (hε : ε ≠ 0) (e₀ : η a₀ = 0) (e₁ : η m = v) (e₂ : η a₂ = 1) (q : Fin k → ℝ) :
    innerForm f T (q ∘ f + ε • η) (ε • Pi.single m σ) =
      (σ / v) • T a₀ m + (σ / (v - 1)) • T m a₂ := by
  set x := q ∘ f + ε • η
  set F : Fin (n + 2) → 𝔸 := fun b =>
    if f b = f m then dlogSub x m b (ε • Pi.single m σ) • T m b else 0
  have key : ∀ a b, (if f a = f b then dlogSub x a b (ε • Pi.single m σ) • T a b else 0) =
      (if a = m then F b else 0) + (if b = m then F a else 0) := by
    intro a b
    by_cases ha : a = m
    · subst ha
      by_cases hb : b = a
      · subst hb
        simp [F, hT.diag]
      · simp [F, hb, eq_comm (a := f a)]
    by_cases hb : b = m
    · subst hb
      simp [F, ha, dlogSub_comm x b a, hT.symm b a]
    · simp [ha, hb, dlogSub]
  simp only [innerForm, key, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  have hsupp : ∀ b ∈ (Finset.univ : Finset (Fin (n + 2))), b ∉ ({a₀, a₂} : Finset _) → F b = 0 := by
    intro b _ hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    by_cases h : f b = f m
    · rcases (hfm b).1 h with h' | h' | h'
      · exact absurd h' hb.1
      · simp [F, h', hT.diag]
      · exact absurd h' hb.2
    · simp [F, h]
  rw [← Finset.sum_subset (Finset.subset_univ _) hsupp, Finset.sum_pair h₀₂]
  have f₀ : f a₀ = f m := (hfm _).2 (Or.inl rfl)
  have f₂ : f a₂ = f m := (hfm _).2 (Or.inr (Or.inr rfl))
  simp only [F, if_pos f₀, if_pos f₂, hT.symm m a₀]
  simp only [dlogSub, x, Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, f₀, f₂,
    add_sub_add_left_eq_sub, Pi.single_eq_same, Pi.single_eq_of_ne h₀.symm,
    Pi.single_eq_of_ne h₂.symm, ← mul_sub, sub_zero, e₀, e₁, e₂, mul_div_mul_left _ _ hε]

/-- With the left pair opening, the middle point sees the KZ coefficient of the two chords. -/
theorem innerForm_tripleVelocity_left (hT : IsInfinitesimalBraidFamily T) (i : Fin n)
    (q : Fin n → ℝ) {ε u : ℝ} (hε : ε ≠ 0) :
    innerForm (i.predAbove ∘ i.castSucc.predAbove) T
        (q ∘ (i.predAbove ∘ i.castSucc.predAbove) +
          ε • tripleShape i i.castSucc (Pi.single i.castSucc (2 : ℝ)⁻¹) u)
        (ε • tripleVelocity i.castSucc (Pi.single i.castSucc (2 : ℝ)⁻¹)) =
      poleCoeff (pairChord i.castSucc T) (kzRegular (pairChord i.succ T)) u := by
  set m : Fin (n + 2) := i.castSucc.succ with hm
  have hpt : tripleVelocity i.castSucc (Pi.single i.castSucc (2 : ℝ)⁻¹) = Pi.single m 1 := by
    funext a
    simp only [tripleVelocity, Pi.add_apply, Function.comp_apply, Pi.single_apply, Fin.ext_iff,
      splitDir_val, predAbove_val, Fin.val_castSucc, Fin.val_succ, hm]
    repeat' split_ifs
    all_goals first | (exfalso; omega) | norm_num
  have hshape := tripleShape_left i u
  rw [hpt, innerForm_middle hT (a₀ := i.castSucc.castSucc) (a₂ := i.succ.succ) (v := u)
    (by simp [hm, Fin.ext_iff]) (by simp [hm, Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)
    (fun b => by
      simp only [Function.comp_apply, Fin.ext_iff, predAbove_val, Fin.val_castSucc,
        Fin.val_succ, hm]
      repeat' split_ifs
      all_goals omega)
    hε (by simp [hshape]) (by simp [hshape, hm]) (by simp [hshape])]
  simp only [poleCoeff, kzRegular, pairChord, hm, Fin.succ_castSucc, one_div,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.coe_smul]

/-- With the right pair opening, the middle point sees the exchanged KZ coefficient. -/
theorem innerForm_tripleVelocity_right (hT : IsInfinitesimalBraidFamily T) (i : Fin n)
    (q : Fin n → ℝ) {ε u : ℝ} (hε : ε ≠ 0) :
    innerForm (i.predAbove ∘ i.succ.predAbove) T
        (q ∘ (i.predAbove ∘ i.succ.predAbove) +
          ε • tripleShape i i.succ (Pi.single i.succ (-(2 : ℝ)⁻¹)) u)
        (ε • tripleVelocity i.succ (Pi.single i.succ (-(2 : ℝ)⁻¹))) =
      poleCoeff (pairChord i.succ T) (kzRegular (pairChord i.castSucc T)) u := by
  set m : Fin (n + 2) := i.castSucc.succ with hm
  have hpt : tripleVelocity i.succ (Pi.single i.succ (-(2 : ℝ)⁻¹)) = Pi.single m (-1) := by
    funext a
    simp only [tripleVelocity, Pi.add_apply, Function.comp_apply, Pi.single_apply, Fin.ext_iff,
      splitDir_val, predAbove_val, Fin.val_castSucc, Fin.val_succ, hm]
    repeat' split_ifs
    all_goals first | (exfalso; omega) | norm_num
  have hshape := tripleShape_right i u
  rw [hpt, innerForm_middle hT (a₀ := i.castSucc.castSucc) (a₂ := i.succ.succ) (v := 1 - u)
    (by simp [hm, Fin.ext_iff]) (by simp [hm, Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)
    (fun b => by
      simp only [Function.comp_apply, Fin.ext_iff, predAbove_val, Fin.val_castSucc,
        Fin.val_succ, hm]
      repeat' split_ifs
      all_goals omega)
    hε (by simp [hshape]) (by simp [hshape, hm]) (by simp [hshape])]
  simp only [poleCoeff, kzRegular, pairChord, hm, Fin.succ_castSucc,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.coe_smul]
  rw [show (-1 : ℝ) / (1 - u - 1) = u⁻¹ by rw [neg_div, sub_sub_cancel_left, div_neg, neg_neg,
      one_div],
    show (-1 : ℝ) / (1 - u) = (u - 1)⁻¹ by rw [neg_div, ← div_neg, neg_sub, one_div], add_comm]

end Canon.NilpotentODE
