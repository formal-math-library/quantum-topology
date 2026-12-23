/-
The value of the power sums at the unknot.
-/
import Canon.Homfly.FramedAnnulus
import Canon.Lemmas.Hecke.IsOcneanuTrace
import Canon.Lemmas.Hecke.Tower
import Canon.Lemmas.Homfly.SkeinHeckeValue
import Canon.Lemmas.SkeinStructure.SlopeRelations.CrossingSum

/-!
# The value of the power sums at the unknot

If a linear form takes every closed braid to its skein trace, it takes the closed curve with `i`
positive and `k - 1 - i` negative crossings to `δ v^(k-1-2i)`, by the Markov property, and so the
power sum `P_k` to `(v^(-k) - v^k) / (s^k - s^(-k))`.

## Main results

* `SkeinStructure.UnknotEvaluation.skeinTrace_ofFn`: the value of a closed product of all the
  generators and their inverses.
* `SkeinStructure.UnknotEvaluation.apply_powerSum_of_skeinTrace`: the value of `P_k`.
-/

noncomputable section

namespace SkeinStructure.UnknotEvaluation

open Homfly Homfly.FramedAnnulus HeckeAlgebraB Braid Finset EllipticHall

variable {K : Type*} [Field K] {a b z : K}
  {tr : ∀ n : ℕ, HeckeAlgebraB K a b n →ₗ[K] K}

/-- The image of one letter. -/
private theorem braidHom_letter [Invertible b] {n : ℕ} (p : Fin (n - 1) × Bool) :
    braidHom a b n (BraidGroup.mk n (FreeGroup.mk [p])) =
      if p.2 then T a b p.1 else ⅟b • (T a b p.1 - a • 1) := by
  obtain ⟨i, c⟩ := p
  have hσ : braidUnitHom a b n (BraidGroup.σ i) = unitT a b n i := BraidGroup.lift_σ _ _ _ i
  have h : FreeGroup.mk [(i, c)] = if c then FreeGroup.of i else (FreeGroup.of i)⁻¹ := by
    cases c <;> simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
  rw [h]
  cases c <;> simp [braidHom, BraidGroup.mk_of, map_inv, hσ, unitT]

/-- The trace of a product of all the generators once, each as it is or inverse. -/
theorem trace_braidHom_ofFn [Invertible b] (htr : IsOcneanuTrace a b z tr) :
    ∀ (m : ℕ) (f : Fin m → Bool),
      tr (m + 1) (braidHom a b (m + 1) (BraidGroup.mk (m + 1)
          (FreeGroup.mk (List.ofFn fun l => (l, f l))))) =
        ∏ l, if f l then z else ⅟b * (z - a)
  | 0, f => by
    simp only [List.ofFn_zero, univ_eq_empty, prod_empty]
    rw [show FreeGroup.mk ([] : List (Fin 0 × Bool)) = 1 from rfl, map_one, map_one, htr.map_one]
  | m + 1, f => by
    have hcast : ∀ w : List (Fin m × Bool),
        braidHom a b (m + 2) (BraidGroup.mk (m + 2)
          (FreeGroup.mk (w.map fun p => (p.1.castSucc, p.2)))) =
        incl a b (Nat.le_succ (m + 1)) (braidHom a b (m + 1) (BraidGroup.mk (m + 1)
          (FreeGroup.mk w))) := fun w => by
      induction w with
      | nil => simp [← FreeGroup.one_eq_mk]
      | cons p w ih =>
        obtain ⟨l, c⟩ := p
        rw [List.map_cons, ← List.singleton_append, ← FreeGroup.mul_mk, map_mul, map_mul, ih,
          ← List.singleton_append (x := (l, c)), ← FreeGroup.mul_mk, map_mul, map_mul, map_mul]
        congr 1
        rw [braidHom_letter, braidHom_letter]
        cases c <;> simp [incl_T] <;> rfl
    rw [List.ofFn_succ', List.concat_eq_append, ← FreeGroup.mul_mk, map_mul, map_mul,
      show (List.ofFn fun l : Fin m => ((l.castSucc : Fin (m + 1)), f l.castSucc)) =
        (List.ofFn fun l : Fin m => (l, f l.castSucc)).map fun p => (p.1.castSucc, p.2) from by
        rw [List.map_ofFn]; rfl,
      hcast, Fin.prod_univ_castSucc, ← trace_braidHom_ofFn htr m fun l => f l.castSucc]
    rw [braidHom_letter]
    set X := braidHom a b (m + 1) (BraidGroup.mk (m + 1) (FreeGroup.mk
      (List.ofFn fun l : Fin m => (l, f l.castSucc))))
    cases f (Fin.last m) <;> simp only [Bool.false_eq_true, if_false, if_true]
    · rw [mul_smul_comm, mul_sub, mul_smul_comm, mul_one, map_smul, map_sub, map_smul,
        htr.markov_right, htr.map_incl, smul_eq_mul, smul_eq_mul]
      show ⅟b * (z * tr (m + 1) X - a * tr (m + 1) X) = tr (m + 1) X * (⅟b * (z - a))
      generalize tr (m + 1) X = y
      ring
    · exact (htr.markov_right m X).trans (mul_comm _ _)

variable {v s : Kˣ}

/-- **The value of a closed product of all the generators once.** -/
theorem skeinTrace_ofFn (hs : (s : K) - (s : K)⁻¹ ≠ 0) (hv : (v : K) ^ 2 ≠ 1) (m : ℕ)
    (f : Fin m → Bool) :
    skeinTrace 1 v s (m + 1) (SkeinAlgebra.ofBraid _ _ (BraidGroup.mk (m + 1)
        (FreeGroup.mk (List.ofFn fun l => (l, f l))))) =
      circleValue v s * ∏ l, if f l then (v : K)⁻¹ else (v : K) := by
  have : Invertible (1 : K) := invertibleOne
  obtain ⟨tr, htr⟩ := exists_isOcneanuTrace ((s : K) - (s : K)⁻¹) 1
    (((s : K) - (s : K)⁻¹) / (1 - (v : K) ^ 2))
  rw [skeinTrace_ofBraid 1 v s htr, trace_braidHom_ofFn htr, Units.val_one, one_zpow, mul_one,
    pow_succ', mul_assoc, ← Fin.prod_const m, ← prod_mul_distrib]
  refine congrArg _ (prod_congr rfl fun l _ => ?_)
  have h1 : (1 : K) - (v : K) ^ 2 ≠ 0 := sub_ne_zero.2 hv.symm
  rw [circleValue]
  have hv0 : (v : K) ≠ 0 := v.ne_zero
  have hδ : ((v : K)⁻¹ - v) / ((s : K) - (s : K)⁻¹) *
      (((s : K) - (s : K)⁻¹) / (1 - (v : K) ^ 2)) = (v : K)⁻¹ := by
    rw [div_mul_div_cancel₀ hs]
    field_simp
  cases f l <;> simp only [Bool.false_eq_true, if_false, if_true, invOf_one, one_mul]
  · rw [mul_sub, hδ, div_mul_cancel₀ _ hs]
    ring
  · exact hδ

/-- **The value of the power sum at the unknot**: `(v^(-k) - v^k) / (s^k - s^(-k))`. -/
theorem apply_powerSum_of_skeinTrace (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1)
    (hv : (v : K) ^ 2 ≠ 1) {ev : AnnulusAlgebra v s →ₗ[K] K}
    (hclos : ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      ev (FramedAnnulus.closure (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
          (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) w :) =
        skeinTrace 1 v s n (SkeinAlgebra.ofBraid _ _ (BraidGroup.mk n (FreeGroup.mk w))))
    {k : ℕ} (hk : 0 < k) :
    ev (FramedAnnulus.powerSum v s k) =
      ((v : K)⁻¹ ^ k - (v : K) ^ k) / ((s : K) ^ k - (s : K)⁻¹ ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hq : ∀ j : ℕ, 0 < j → (s : K) ^ j - (s : K)⁻¹ ^ j ≠ 0 := fun j hj => by
    have h := qDiff_ne_zero s hs (Int.natCast_ne_zero.2 hj.ne')
    simpa [qDiff, inv_pow] using h
  have h1 : (s : K) - (s : K)⁻¹ ≠ 0 := by simpa using hq 1 one_pos
  have hterm : ∀ i ∈ range (m + 1),
      ev (FramedAnnulus.closure (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
          (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) (crossingWord (m + 1) i) :) =
        circleValue v s * ((v : K)⁻¹ ^ i * (v : K) ^ (m - i)) := fun i hi => by
    rw [hclos, crossingWord]
    refine (skeinTrace_ofFn h1 hv m fun l => decide ((l : ℕ) < i)).trans (congrArg _ ?_)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hi))
    rw [Nat.add_sub_cancel_left]
    simp only [decide_eq_true_eq]
    rw [Fin.prod_univ_eq_prod_range (fun l => if l < i then (v : K)⁻¹ else v), prod_range_add,
      prod_congr rfl fun l hl => if_pos (mem_range.1 hl),
      prod_congr rfl fun l (_ : l ∈ range d) => if_neg (show ¬ i + l < i by omega)]
    simp
  have hgeom := geom_sum₂_mul (v : K)⁻¹ (v : K) (m + 1)
  rw [Nat.add_sub_cancel] at hgeom
  have h := SlopeRelations.smul_sum_map_closure_crossingWord v s hs hk ev
  rw [sum_congr rfl hterm, ← mul_sum, smul_eq_mul, smul_eq_mul, circleValue] at h
  simp only [Units.val_inv_eq_inv_val] at h
  rw [← mul_assoc, mul_div_cancel₀ _ h1] at h
  rw [eq_div_iff (hq _ hk), ← hgeom, mul_comm,
    show (s : K) ^ (m + 1) - (s : K)⁻¹ ^ (m + 1) = qDiff s ((m + 1 : ℕ) : ℤ) by
      rw [qDiff, zpow_neg, zpow_natCast, inv_pow, Units.val_pow_eq_pow_val,
        Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val],
    ← h, mul_comm]

end SkeinStructure.UnknotEvaluation

end
