import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detection.NegativeTwist
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Endomorphisms of a bundle with a flag of lines

A bundle on a curve is glued on two charts by the product of a unipotent upper triangular and a
diagonal matrix. Let the neighbours in its flag of lines not split, and let each line map to the
next one. Then the endomorphisms of the bundle are constants up to strictly upper triangular ones.

## Main results

* `MainEquivalence.exists_algebraMap_eq_of_global`: functions on both charts are constants
* `MainEquivalence.exists_eq_smul_one_of_flag`: the endomorphisms
-/

universe u

open Matrix
open ClassicalLanglands.Picard (TwoChartCurve)

namespace MainEquivalence


variable {k : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k} {m : ℕ}

/-- Functions on both charts are constants. -/
theorem exists_algebraMap_eq_of_global {a : C.A₀} {b : C.A₁} (h : C.i₀ a = C.i₁ b) :
    ∃ c : k, algebraMap k _ c = a ∧ algebraMap k _ c = b := by
  let B : Subalgebra k C.A₀ := C.i₁.range.comap C.i₀
  have : Module.Finite k B := C.finite_globalFunctions
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := B)).2
    ⟨a, b, h.symm⟩
  have hc' : algebraMap k _ c = a := congrArg Subtype.val hc
  refine ⟨c, hc', C.injective₁ ?_⟩
  rw [← h, ← hc', AlgHom.commutes, AlgHom.commutes]

variable {n : Matrix (Fin (m + 1)) (Fin (m + 1)) C.A} {t : Fin (m + 1) → C.Aˣ}
  (hn : ∀ i j, j ≤ i → n i j = (1 : Matrix _ _ C.A) i j)
  (hne : ∀ (i : Fin m) (a : C.A₀) (b : C.A₁),
    C.i₀ a + (t i.castSucc / t i.succ : C.Aˣ) * C.i₁ b ≠ n i.castSucc i.succ)
  (hs : ∀ i : Fin m, ∃ (a : C.A₀) (b : C.A₁), a ≠ 0 ∧
    C.i₀ a = (t i.castSucc / t i.succ : C.Aˣ) * C.i₁ b)
  {P : Matrix (Fin (m + 1)) (Fin (m + 1)) C.A₀} {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) C.A₁}
  (h : P.map C.i₀ * (n * diagonal fun i => (t i : C.A)) =
    n * diagonal (fun i => (t i : C.A)) * Q.map C.i₁)

include hs in
omit [IsAlgClosed k] in
private theorem exists_section_of_le {i j : Fin (m + 1)} (h : j ≤ i) :
    ∃ (a : C.A₀) (b : C.A₁), a ≠ 0 ∧ C.i₀ a = (t j / t i : C.Aˣ) * C.i₁ b := by
  induction i using Fin.induction with
  | zero =>
    obtain rfl := Fin.le_zero_iff.1 h
    exact ⟨1, 1, one_ne_zero, by simp⟩
  | succ i ih =>
    obtain rfl | h := h.eq_or_lt
    · exact ⟨1, 1, one_ne_zero, by simp⟩
    · obtain ⟨a, b, ha, hab⟩ := ih (Fin.le_castSucc_iff.2 h)
      obtain ⟨a', b', ha', hab'⟩ := hs i
      refine ⟨a * a', b * b', mul_ne_zero ha ha', ?_⟩
      rw [map_mul, map_mul, hab, hab', ← div_mul_div_cancel (t j) (t i.castSucc) (t i.succ),
        Units.val_mul]
      ring

include h

omit [IsAlgClosed k] in
private theorem sum_mul_eq_sum (i j : Fin (m + 1)) :
    (∑ l, C.i₀ (P i l) * n l j) * t j = ∑ l, n i l * t l * C.i₁ (Q l j) := by
  have := congr_fun₂ h i j
  rw [← Matrix.mul_assoc, mul_diagonal, mul_apply, mul_apply] at this
  simpa only [mul_diagonal, map_apply] using this

include hn

omit [IsAlgClosed k] in
private theorem mul_eq_mul_of_forall {i j : Fin (m + 1)}
    (h₁ : ∀ i' j' : Fin (m + 1), (i : ℕ) + j' < i' + j → P i' j' = 0 ∧ Q i' j' = 0) :
    C.i₀ (P i j) * t j = t i * C.i₁ (Q i j) := by
  have e := sum_mul_eq_sum h i j
  rwa [Fintype.sum_eq_single j fun l hl => ?_, Fintype.sum_eq_single i fun l hl => ?_,
    hn j j le_rfl, hn i i le_rfl, one_apply_eq, one_apply_eq, one_mul, mul_one] at e
  · obtain hl | hl := lt_or_gt_of_ne hl
    · rw [hn i l hl.le, one_apply_ne hl.ne', zero_mul, zero_mul]
    · rw [(h₁ l j (by lia)).2, map_zero, mul_zero]
  · obtain hl | hl := lt_or_gt_of_ne hl
    · rw [(h₁ i l (by lia)).1, map_zero, zero_mul]
    · rw [hn l j hl.le, one_apply_ne hl.ne', mul_zero]

include hne hs

/-- An entry vanishes if those on the further diagonals and those before it on its diagonal do. -/
private theorem eq_zero_of_forall {r : Fin m} {j : Fin (m + 1)} (hj : j ≤ r.succ)
    (h₁ : ∀ i' j' : Fin (m + 1), (r.succ : ℕ) + j' < i' + j → P i' j' = 0 ∧ Q i' j' = 0)
    (h₂ : ∀ i' j' : Fin (m + 1), (r.succ : ℕ) + j' = i' + j → j' < j → P i' j' = 0) :
    P r.succ j = 0 ∧ Q r.succ j = 0 := by
  have e := mul_eq_mul_of_forall hn h h₁
  suffices P r.succ j = 0 from ⟨this, C.injective₁ ((t r.succ).isUnit.mul_left_cancel (by
    rw [← e, this, map_zero, zero_mul, map_zero, mul_zero]))⟩
  by_contra hP
  -- the entry is invertible
  obtain ⟨a, b, ha, hab⟩ := exists_section_of_le hs hj
  replace hab : C.i₀ a * t r.succ = t j * C.i₁ b := by
    rw [hab, mul_right_comm, ← Units.val_mul, div_mul_cancel]
  obtain ⟨c, hc, hc'⟩ := exists_algebraMap_eq_of_global (C := C) (a := a * P r.succ j)
    (b := b * Q r.succ j) <| (t r.succ).isUnit.mul_left_cancel <| by
      rw [map_mul, map_mul]
      linear_combination C.i₀ (P r.succ j) * hab + C.i₁ b * e
  have hc₀ : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact mul_ne_zero ha hP hc.symm
  -- the entry before it
  have e' := sum_mul_eq_sum h r.castSucc j
  rw [Fintype.sum_eq_single j fun l hl => ?_, Fintype.sum_eq_add r.castSucc r.succ
    r.castSucc_lt_succ.ne fun l hl => ?_, hn j j le_rfl, hn r.castSucc r.castSucc le_rfl,
    one_apply_eq, one_apply_eq, one_mul, mul_one] at e'
  · refine hne r (c⁻¹ • (P r.castSucc j * a)) (-(c⁻¹ • (Q r.castSucc j * b)))
      ((t r.succ).isUnit.mul_left_cancel ?_)
    have hc₁ : C.i₁ b * C.i₁ (Q r.succ j) = algebraMap k _ c := by
      rw [← map_mul, ← hc', AlgHom.commutes]
    have ht : ((t r.succ : C.Aˣ) : C.A) * (t r.castSucc / t r.succ : C.Aˣ) = t r.castSucc := by
      rw [← Units.val_mul, mul_div_cancel]
    have hc₂ : algebraMap k C.A c⁻¹ * algebraMap k C.A c = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hc₀, map_one]
    rw [map_neg, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul]
    linear_combination algebraMap k C.A c⁻¹ * C.i₀ (P r.castSucc j) * hab +
      algebraMap k C.A c⁻¹ * C.i₁ b * e' + algebraMap k C.A c⁻¹ * n r.castSucc r.succ * t r.succ *
        hc₁ + n r.castSucc r.succ * t r.succ * hc₂ -
          algebraMap k C.A c⁻¹ * C.i₁ (Q r.castSucc j) * C.i₁ b * ht
  · obtain hl' | hl' := lt_or_gt_of_ne hl.1
    · rw [hn _ l hl'.le, one_apply_ne hl'.ne', zero_mul, zero_mul]
    · have := Fin.castSucc_lt_iff_succ_le.1 hl'
      rw [(h₁ l j (by have := lt_of_le_of_ne this hl.2.symm; lia)).2, map_zero, mul_zero]
  · obtain hl | hl := lt_or_gt_of_ne hl
    · have : P r.castSucc l = 0 := by
        obtain h | h := (Nat.succ_le_of_lt (Fin.lt_def.1 hl)).lt_or_eq
        · exact (h₁ _ l (by rw [Fin.val_succ, Fin.val_castSucc]; lia)).1
        · exact h₂ _ l (by rw [Fin.val_succ, Fin.val_castSucc]; lia) hl
      rw [this, map_zero, zero_mul]
    · rw [hn l j hl.le, one_apply_ne hl.ne', mul_zero]

/-- The entries below the diagonal vanish. -/
private theorem eq_zero_of_lt (i j : Fin (m + 1)) (hij : j < i) : P i j = 0 ∧ Q i j = 0 := by
  obtain ⟨r, hr⟩ := Fin.exists_succ_eq_of_ne_zero (Fin.ne_zero_of_lt hij)
  rw [← hr]
  exact eq_zero_of_forall hn hne hs h (hr ▸ hij.le) (fun i' j' h' => eq_zero_of_lt i' j' (by lia))
    fun i' j' h' hj => (eq_zero_of_lt i' j' (by lia)).1
termination_by ((m + j - i : ℕ), (j : ℕ))
decreasing_by
  · exact .left _ _ (by lia)
  · rw [show m + (j' : ℕ) - i' = m + j - i by lia]
    exact .right _ hj

/-- **Endomorphisms of a bundle with a flag of lines that does not split are constants** on and
below the diagonal. -/
theorem exists_eq_smul_one_of_flag : ∃ c : k, ∀ i j, j ≤ i →
    P i j = (c • (1 : Matrix _ _ C.A₀)) i j ∧ Q i j = (c • (1 : Matrix _ _ C.A₁)) i j := by
  have h₀ := eq_zero_of_lt hn hne hs h
  obtain ⟨c, hc, hc'⟩ := exists_algebraMap_eq_of_global (C := C) (a := P 0 0) (b := Q 0 0) <|
    (t 0).isUnit.mul_right_cancel <| (mul_eq_mul_of_forall hn h fun i j h => h₀ i j (by
      simpa using h)).trans (mul_comm _ _)
  refine ⟨c, ?_⟩
  have h' : (P - c • 1).map C.i₀ * (n * diagonal fun i => (t i : C.A)) =
      n * diagonal (fun i => (t i : C.A)) * (Q - c • 1).map C.i₁ := by
    rw [Matrix.map_sub _ (map_sub C.i₀), Matrix.map_sub _ (map_sub C.i₁), Matrix.sub_mul, h,
      Matrix.mul_sub, Matrix.map_smul _ _ (map_smul C.i₀ c), Matrix.map_smul _ _ (map_smul C.i₁ c),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _),
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have h₁ (i : Fin (m + 1)) : (P - c • 1 : Matrix _ _ C.A₀) i i = 0 ∧
      (Q - c • 1 : Matrix _ _ C.A₁) i i = 0 := by
    have h₁ (i j : Fin (m + 1)) (hij : j < i) := eq_zero_of_lt hn hne hs h' i j hij
    induction hi : (i : ℕ) using Nat.strong_induction_on generalizing i with
    | _ N ih =>
      subst hi
      obtain rfl | hi := eq_or_ne i 0
      · simp [← hc, ← hc', Algebra.algebraMap_eq_smul_one]
      · obtain ⟨r, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
        refine eq_zero_of_forall hn hne hs h' le_rfl (fun i' j' h => h₁ i' j' (by lia))
          fun i' j' h hj => ?_
        obtain rfl : i' = j' := by lia
        exact (ih _ (by lia) _ rfl).1
  intro i j hij
  obtain rfl | hij := hij.eq_or_lt
  · exact ⟨sub_eq_zero.1 (h₁ _).1, sub_eq_zero.1 (h₁ _).2⟩
  · rw [(h₀ i j hij).1, (h₀ i j hij).2]
    simp [one_apply_ne hij.ne']

end MainEquivalence
