/-
The products of shears that present a monodromy by a necklace.
-/
import Canon.Lemmas.LinearAlgebra.ChainMatrix
import Canon.Lemmas.TorusBundle.Necklace

/-!
# Words of shears for hyperbolic matrices

The monodromy of a necklace is up to sign the product of the matrices `T ^ a S`, whose entries
are continuants of the chain of the framings.  Every matrix with non-zero lower left entry is, up
to conjugation by a power of `T`, the monodromy of a necklace whose chains that begin after the
first ring all have non-zero continuants: Euclid's algorithm gives such a product up to sign, and
the identity `S = T S T S T` makes it one factor longer, so that the length may be taken even and
the sign be absorbed.

## Main definitions

* `Canon.shearProd`: the product of the matrices `T ^ a S`.

## Main results

* `Canon.coe_shearProd`: the product through the continuants of the chain.
* `Canon.necklaceWord_eq`: the monodromy of a necklace is the product up to the sign `(-1) ^ m`.
* `Canon.exists_necklaceWord_eq_conj`: a necklace for every matrix with non-zero lower left entry.
-/

noncomputable section

open scoped MatrixGroups

namespace Canon

open ModularGroup Matrix

variable {n : ℕ}

/-- The product of the matrices `T ^ a S` of a list of framings. -/
def shearProd (a : Fin n → ℤ) : SL(2, ℤ) :=
  (List.ofFn fun i => T ^ a i * S).prod

@[simp] theorem shearProd_zero (a : Fin 0 → ℤ) : shearProd a = 1 := by
  simp [shearProd]

/-- The product by its first factor. -/
theorem shearProd_succ (a : Fin (n + 1) → ℤ) :
    shearProd a = T ^ a 0 * S * shearProd (Fin.tail a) := by
  simp [shearProd, List.ofFn_succ, Fin.tail]

/-- The factor `T ^ a S` as a matrix. -/
theorem coe_T_zpow_mul_S (a : ℤ) :
    (↑(T ^ a * S) : Matrix (Fin 2) (Fin 2) ℤ) = !![a, -1; 1, 0] := by
  simp [coe_T_zpow, coe_S]

/-- The product of the matrices is that of the continued fraction of the chain. -/
theorem coe_shearProd : ∀ {n : ℕ} (a : Fin n → ℤ),
    (↑(shearProd a) : Matrix (Fin 2) (Fin 2) ℤ) = chainState a * !![1, 0; 0, -1]
  | 0, a => by simp [chainState, Matrix.one_fin_two]
  | n + 1, a => by
    rw [shearProd_succ, SpecialLinearGroup.coe_mul, coe_T_zpow_mul_S, coe_shearProd (Fin.tail a),
      chainState, Matrix.mul_assoc]

/-- The entries of the product. -/
theorem shearProd_apply (a : Fin n → ℤ) :
    shearProd a 0 0 = chainState a 0 0 ∧ shearProd a 0 1 = -chainState a 0 1 ∧
      shearProd a 1 0 = chainState a 1 0 ∧ shearProd a 1 1 = -chainState a 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [coe_shearProd, Matrix.mul_apply, Fin.sum_univ_two]

/-- The lower left entry of the product is the continuant of the chain after the first ring. -/
theorem shearProd_one_zero (a : Fin (n + 1) → ℤ) :
    shearProd a 1 0 = chainState (Fin.tail a) 0 0 := by
  rw [(shearProd_apply a).2.2.1, chainState_one_apply]

/-- The identity that makes a product of shears one factor longer. -/
theorem S_eq_T_mul_S_mul_T_mul_S_mul_T : S = T * S * T * S * T := by
  refine SpecialLinearGroup.ext _ _ fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [coe_S, coe_T, Matrix.mul_apply, Fin.sum_univ_two]

/-- Multiplying by a power of `T` on the right keeps the first column. -/
theorem mul_T_zpow_apply_zero (g : SL(2, ℤ)) (t : ℤ) (i : Fin 2) : (g * T ^ t) i 0 = g i 0 := by
  fin_cases i <;> simp [coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]

/-- A product can be made one factor longer, at the cost of a `T` on the right, with the same
continuants. -/
theorem exists_shearProd_succ : ∀ {n : ℕ} (a : Fin (n + 1) → ℤ), IsChainRegular (Fin.tail a) →
    ∃ b : Fin (n + 2) → ℤ, IsChainRegular (Fin.tail b) ∧ shearProd b * T = shearProd a
  | 0, a, _ => by
    refine ⟨![a 0 + 1, 1], ⟨by simp [chainState, Fin.tail], trivial⟩, ?_⟩
    calc shearProd ![a 0 + 1, 1] * T = T ^ a 0 * (T * S * T * S * T) := by
          simp [shearProd, List.ofFn_succ, _root_.zpow_add, mul_assoc]
      _ = _ := by rw [← S_eq_T_mul_S_mul_T_mul_S_mul_T]; simp [shearProd, List.ofFn_succ]
  | n + 1, a, h => by
    obtain ⟨b, hb, he⟩ := exists_shearProd_succ (Fin.tail a) h.2
    have h0 : chainState b 0 0 = chainState (Fin.tail a) 0 0 := by
      rw [← (shearProd_apply b).1, ← (shearProd_apply _).1, ← he]
      simpa using (mul_T_zpow_apply_zero (shearProd b) 1 0).symm
    refine ⟨Fin.cons (a 0) b, ?_, ?_⟩
    · rw [Fin.tail_cons]
      exact ⟨h0 ▸ h.1, hb⟩
    · rw [shearProd_succ, Fin.cons_zero, Fin.tail_cons, mul_assoc, he, ← shearProd_succ]

/-- A product can be made any number of factors longer. -/
theorem exists_shearProd_add (a : Fin (n + 1) → ℤ) (ha : IsChainRegular (Fin.tail a)) :
    ∀ j : ℕ, ∃ b : Fin (n + j + 1) → ℤ, IsChainRegular (Fin.tail b) ∧
      shearProd b * T ^ (j : ℤ) = shearProd a
  | 0 => ⟨a, ha, by simp⟩
  | j + 1 => by
    obtain ⟨b, hb, he⟩ := exists_shearProd_add a ha j
    obtain ⟨c, hc, hce⟩ := exists_shearProd_succ b hb
    refine ⟨c, hc, ?_⟩
    rw [← he, ← hce, show ((j + 1 : ℕ) : ℤ) = 1 + j by push_cast; ring, _root_.zpow_add, zpow_one,
      mul_assoc]

/-- **Euclid's algorithm:** a matrix with non-zero lower left entry is up to sign a product of
shears with non-zero continuants, times a power of `T`. -/
theorem exists_shearProd (g : SL(2, ℤ)) (hg : g 1 0 ≠ 0) :
    ∃ (n : ℕ) (a : Fin (n + 1) → ℤ) (t : ℤ), IsChainRegular (Fin.tail a) ∧
      (g = shearProd a * T ^ t ∨ g = -(shearProd a * T ^ t)) := by
  induction hN : (g 1 0).natAbs using Nat.strong_induction_on generalizing g with
  | _ N ih =>
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have := g.det_coe
      rwa [Matrix.det_fin_two] at this
    by_cases h1 : (g 1 0).natAbs = 1
    · refine ⟨0, fun _ => g 0 0 * g 1 0, g 1 1 * g 1 0, trivial, ?_⟩
      have hval : ∀ u v : ℤ, (↑(shearProd (fun _ : Fin 1 => u) * T ^ v) :
          Matrix (Fin 2) (Fin 2) ℤ) = !![u, u * v - 1; 1, v] := fun u v => by
        simp [shearProd, List.ofFn_succ, coe_T_zpow, coe_S, sub_eq_add_neg]
      rcases Int.natAbs_eq_iff.1 h1 with hr | hr
      · refine Or.inl (SpecialLinearGroup.ext _ _ fun i j => ?_)
        rw [Nat.cast_one] at hr
        rw [hval, hr]
        rw [hr] at hdet
        fin_cases i <;> fin_cases j <;> simp [hr]
        linarith
      · refine Or.inr (SpecialLinearGroup.ext _ _ fun i j => ?_)
        simp only [SpecialLinearGroup.coe_neg, Matrix.neg_apply]
        rw [Nat.cast_one] at hr
        rw [hval, hr]
        rw [hr] at hdet
        fin_cases i <;> fin_cases j <;> simp [hr]
        linarith
    · set a₀ := g 0 0 / g 1 0 with ha₀
      set g' := S⁻¹ * (T ^ a₀)⁻¹ * g with hg'
      have hgg : g = T ^ a₀ * S * g' := by rw [hg']; group
      have he : g 0 0 = a₀ * g' 0 0 - g' 1 0 ∧ g 1 0 = g' 0 0 := by
        constructor <;>
          · conv_lhs => rw [hgg]
            rw [SpecialLinearGroup.coe_mul, coe_T_zpow_mul_S]
            simp [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
      have hmod : g' 1 0 = -(g 0 0 % g 1 0) := by
        have h := he.1
        rw [← he.2] at h
        rw [Int.emod_def, ← ha₀]
        linarith
      have hne : g' 1 0 ≠ 0 := by
        rw [hmod, neg_ne_zero]
        intro h0
        obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h0
        exact h1 (Int.isUnit_iff_natAbs_eq.1
          (.of_mul_eq_one (c * g 1 1 - g 0 1) (by rw [hc] at hdet; linear_combination hdet)))
      have hlt : (g' 1 0).natAbs < (g 1 0).natAbs := by
        rw [hmod, Int.natAbs_neg]
        have h2 := Int.emod_nonneg (g 0 0) hg
        have h3 := Int.emod_lt_abs (g 0 0) hg
        rw [Int.abs_eq_natAbs] at h3
        omega
      obtain ⟨n, b, t, hb, hs⟩ := ih _ (hN ▸ hlt) g' hne rfl
      have hb0 : chainState b 0 0 ≠ 0 := by
        intro h0
        refine hg ?_
        rw [he.2]
        rcases hs with e | e <;>
          simp only [e, SpecialLinearGroup.coe_neg, Matrix.neg_apply, mul_T_zpow_apply_zero,
            (shearProd_apply b).1, h0, neg_zero]
      refine ⟨n + 1, Fin.cons a₀ b, t, ?_, ?_⟩
      · rw [Fin.tail_cons]
        exact ⟨hb0, hb⟩
      · rw [shearProd_succ, Fin.cons_zero, Fin.tail_cons, hgg]
        rcases hs with e | e <;> rw [e]
        · exact Or.inl (mul_assoc _ _ _).symm
        · exact Or.inr (by rw [mul_neg, mul_assoc (T ^ a₀ * S)])

/-- **The monodromy of a necklace is up to sign the product of the shears.** -/
theorem necklaceWord_eq : ∀ {m : ℕ} (a : Fin (2 * m) → ℤ),
    necklaceWord a = (-1) ^ m * shearProd a
  | 0, a => by simp [necklaceWord]
  | m + 1, a => by
    let b : Fin (2 * m) → ℤ := fun i => a ⟨i + 2, by omega⟩
    have h1 : necklaceWord a = T ^ a ⟨0, by omega⟩ * (S * T ^ a ⟨1, by omega⟩ * S⁻¹) *
        necklaceWord b := by
      rw [necklaceWord, necklaceWord, List.ofFn_succ, List.prod_cons]
      rfl
    have h2 : shearProd a = T ^ a ⟨0, by omega⟩ * S * (T ^ a ⟨1, by omega⟩ * S) * shearProd b := by
      unfold shearProd
      rw [List.ofFn_congr (show 2 * (m + 1) = 2 * m + 1 + 1 by omega), List.ofFn_succ,
        List.prod_cons, List.ofFn_succ, List.prod_cons, ← mul_assoc]
      rfl
    have hS : S⁻¹ = -S := inv_eq_of_mul_eq_one_right (by
      refine SpecialLinearGroup.ext _ _ fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [coe_S])
    rw [h1, h2, necklaceWord_eq b, hS, pow_succ]
    rcases neg_one_pow_eq_or SL(2, ℤ) m with e | e <;> rw [e] <;> simp [mul_assoc]

/-- **A necklace for a matrix.**  Every matrix with non-zero lower left entry is conjugate by a
power of `T` to the monodromy of a necklace whose chain after the first ring has non-zero
continuants. -/
theorem exists_necklaceWord_eq_conj (g : SL(2, ℤ)) (hg : g 1 0 ≠ 0) :
    ∃ (m : ℕ) (a : Fin (2 * (m + 1)) → ℤ) (t : ℤ),
      IsChainRegular (Fin.tail (a : Fin (2 * m + 1 + 1) → ℤ)) ∧
        necklaceWord a = T ^ t * g * (T ^ t)⁻¹ := by
  obtain ⟨n, a, t, ha, hs⟩ := exists_shearProd g hg
  obtain ⟨j, m, hj, hsign⟩ : ∃ j m : ℕ, n + j + 1 = 2 * (m + 1) ∧
      g = (-1) ^ (m + 1) * (shearProd a * T ^ t) := by
    rcases hs with e | e
    · exact ⟨3 * n + 3, 2 * n + 1, by omega,
        by rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, pow_mul]; simpa using e⟩
    · exact ⟨3 * n + 1, 2 * n, by omega,
        by rw [pow_succ, pow_mul]; simpa using e⟩
  obtain ⟨b, hb, hbe⟩ : ∃ b : Fin (2 * m + 1 + 1) → ℤ, IsChainRegular (Fin.tail b) ∧
      shearProd b * T ^ (j : ℤ) = shearProd a := by
    rw [show 2 * m + 1 = n + j by omega]
    exact exists_shearProd_add a ha j
  set u : ℤ := j + t with hu
  have hg' : g = (-1) ^ (m + 1) * (shearProd b * T ^ u) := by
    rw [hsign, ← hbe, hu, _root_.zpow_add, mul_assoc (shearProd b)]
  refine ⟨m, Fin.cons (u + b 0) (Fin.tail b), u, ?_, ?_⟩
  · rw [Fin.tail_cons]; exact hb
  have hcons : shearProd (Fin.cons (u + b 0) (Fin.tail b) : Fin (2 * m + 1 + 1) → ℤ) =
      T ^ u * shearProd b := by
    rw [shearProd_succ, shearProd_succ b, Fin.cons_zero, Fin.tail_cons, _root_.zpow_add]
    simp [mul_assoc]
  refine (necklaceWord_eq (m := m + 1) _).trans ?_
  refine (congrArg ((-1) ^ (m + 1) * ·) hcons).trans ?_
  rw [hg']
  rcases neg_one_pow_eq_or SL(2, ℤ) (m + 1) with e | e <;> rw [e] <;> simp [mul_assoc]

end Canon

end
