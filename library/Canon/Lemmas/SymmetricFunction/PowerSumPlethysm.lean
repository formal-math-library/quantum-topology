/-
The plethysm with a power sum.
-/
import Canon.Lemmas.Hecke.Seminormal.Count
import Canon.Lemmas.Hecke.Seminormal.TorusPlethysmSym
import Canon.SymmetricFunction.PowerSum

/-!
# The plethysm with a power sum

For `m ≥ 1` the ring of symmetric functions over `ℤ` has exactly one endomorphism `ψ` with
`ψ p_k = p_(m k)`: it is determined by Newton's recursion, and its values at the complete
functions are the integral combinations of Schur functions read from the block traces of the
cabled torus braid at `t = 1`.  It takes `s_λ` to a combination of the Schur functions of the
diagrams with `m |λ|` cells.

## Main results

* `SymmetricFunction.succ_mul_complete`: Newton's identity for `SymmetricFunction.powerSum`.
* `SymmetricFunction.existsUnique_isPowerSumPlethysm`: existence and uniqueness.
* `SymmetricFunction.exists_isPowerSumPlethysm_schur_eq`: the expansion of the image of `s_λ`.
-/

noncomputable section

namespace SymmetricFunction

open MvPolynomial HeckeAlgebraB HeckeAlgebraB.ContentRep JacobiTrudi

/-- The complete function of degree zero is `1`. -/
theorem complete_zero (R : Type*) [CommRing R] : complete R ((0 : ℕ) : ℤ) = 1 := by
  simp [complete]

/-- The complete functions of positive degree are the generators. -/
theorem complete_succ (R : Type*) [CommRing R] (j : ℕ) :
    complete R ((j + 1 : ℕ) : ℤ) = X j := by
  rw [complete, if_neg (by omega), if_neg (by omega)]
  congr 1

/-- **Newton's identity** `k h_k = ∑ p_i h_(k - i)`. -/
theorem succ_mul_complete (R : Type*) [CommRing R] (j : ℕ) :
    ((j + 1 : ℕ) : MvPolynomial ℕ R) * complete R ((j + 1 : ℕ) : ℤ) =
      ∑ i ∈ Finset.range (j + 1), powerSum R (i + 1) * complete R ((j - i : ℕ) : ℤ) := by
  rw [Finset.sum_range_succ, Nat.sub_self, complete_zero, mul_one, powerSum,
    ← Fin.sum_univ_eq_sum_range (fun i => powerSum R (i + 1) * complete R ((j - i : ℕ) : ℤ)) j]
  have h : ∀ i : Fin j, complete R ((j : ℤ) - (i : ℕ)) = complete R ((j - i : ℕ) : ℤ) := fun i => by
    rw [Nat.cast_sub i.2.le]
  simp only [h, Nat.cast_add, Nat.cast_one]
  ring

variable {m : ℕ}

/-- The values at the complete functions of an endomorphism with `ψ p_k = p_(m k)` satisfy
Newton's recursion. -/
theorem IsPowerSumPlethysm.succ_mul {ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ}
    (hψ : IsPowerSumPlethysm m ψ) (j : ℕ) :
    ((j + 1 : ℕ) : MvPolynomial ℕ ℤ) * ψ (complete ℤ ((j + 1 : ℕ) : ℤ)) =
      ∑ i ∈ Finset.range (j + 1),
        powerSum ℤ (m * (i + 1)) * ψ (complete ℤ ((j - i : ℕ) : ℤ)) := by
  have h := congrArg ψ (succ_mul_complete ℤ j)
  rw [map_mul, map_natCast, map_sum] at h
  rw [h]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hψ _ i.succ_pos]

/-- An endomorphism with `ψ p_k = p_(m k)` is unique. -/
theorem IsPowerSumPlethysm.unique {ψ ψ' : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ}
    (hψ : IsPowerSumPlethysm m ψ) (hψ' : IsPowerSumPlethysm m ψ') : ψ = ψ' := by
  have key : ∀ j : ℕ, ψ (complete ℤ (j : ℤ)) = ψ' (complete ℤ (j : ℤ)) := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j with
      | zero => rw [complete_zero, map_one, map_one]
      | succ j =>
        refine mul_left_cancel₀ (Nat.cast_ne_zero.2 j.succ_ne_zero) ?_
        rw [hψ.succ_mul, hψ'.succ_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [ih (j - i) (by omega)]
  refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun j => ?_
  rw [← complete_succ]
  exact key (j + 1)

/-- The image of `s_λ` is a combination of the Schur functions of diagrams with `m |λ|` cells,
for `λ` not empty. -/
theorem exists_schur_eq_of_std {k b : ℕ} {ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ}
    (hψ : IsPowerSumPlethysm (k + 1) ψ) (U : YoungDiagram.Std (b + 1)) :
    ∃ c : YoungDiagram →₀ ℤ, (∀ μ ∈ c.support, μ.cells.card = (k + 1) * (b + 1)) ∧
      ψ (schur ℤ U.shape) = c.sum fun μ a => a • schur ℤ μ := by
  classical
  obtain ⟨r, -, h2⟩ := exists_torusPlethysm_schur (N := (k + 1) * (b + 1)) rfl U 1
    isCoprime_one_right
  refine ⟨∑ ν ∈ (Finset.univ : Finset (YoungDiagram.Std ((k + 1) * (b + 1)))).image
    YoungDiagram.Std.shape, Finsupp.single ν (r ν), fun μ hμ => ?_, ?_⟩
  · obtain ⟨ν, hν, hμν⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hμ)
    obtain ⟨V, -, rfl⟩ := Finset.mem_image.1 hν
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hμν)]
    exact V.card_shape
  · rw [h2 (powerSum ℤ) (succ_mul_complete ℤ) ψ fun j => hψ _ j.succ_pos,
      ← Finsupp.sum_finsetSum_index (h := fun μ (a : ℤ) => a • schur ℤ μ)
        (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _]
    simp only [zero_smul, Finsupp.sum_single_index]

/-- **The plethysm with a power sum** exists and is unique. -/
theorem existsUnique_isPowerSumPlethysm (hm : 0 < m) :
    ∃! ψ, IsPowerSumPlethysm m ψ := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  let φ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  have hinj : Function.Injective φ := MvPolynomial.map_injective _ Int.cast_injective
  set g : ℕ → MvPolynomial ℕ ℚ := rowValue
    (cycleTraceFamily (K := ℚ) fun i => φ (powerSum ℤ ((k + 1) * i))) admissible_one with hg
  have hh : rowValue (cycleTraceFamily (K := ℚ) fun j => φ (powerSum ℤ j)) admissible_one =
      fun j : ℕ => φ (complete ℤ (j : ℤ)) :=
    rowValue_cycleTraceFamily_eq_of_newton _ _ (by rw [complete_zero, map_one]) fun j => by
      have h := congrArg φ (succ_mul_complete ℤ j)
      simpa only [map_mul, map_natCast, map_sum] using h
  -- the values at the complete functions are integral
  have hint : ∀ j : ℕ, ∃ y : MvPolynomial ℕ ℤ, φ y = g (j + 1) := by
    intro j
    obtain ⟨r, -, h2⟩ := exists_torusPlethysm (N := (k + 1) * (j + 1)) (k := k) (b := j)
      rfl (YoungDiagram.Std.row (j + 1)) 1 isCoprime_one_right
    refine ⟨∑ ν ∈ (Finset.univ : Finset (YoungDiagram.Std ((k + 1) * (j + 1)))).image
      YoungDiagram.Std.shape, r ν • schur ℤ ν, ?_⟩
    have h := h2 fun i => φ (powerSum ℤ i)
    rw [hh] at h
    have hrow := (isTraceFamily_cycleTraceFamily (K := ℚ)
      fun i => φ (powerSum ℤ ((k + 1) * i))).apply_matUnit_eq_jtDet admissible_one
        ((YoungDiagram.Std.row (j + 1)).shape.colLen 0) (YoungDiagram.Std.row (j + 1)) le_rfl
    rw [← hrow] at h
    rw [map_sum, hg, rowValue]
    refine (Finset.sum_congr rfl fun ν _ => ?_).trans h
    rw [map_zsmul, zsmul_eq_mul, map_schur φ (h := fun i : ℕ => φ (complete ℤ (i : ℤ)))
      (by rw [complete_zero, map_one]) (fun i => by rw [complete_succ]) ν le_rfl]
    rfl
  choose v hv using hint
  set ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ := eval₂Hom (Int.castRingHom _) v with hψdef
  have hval : ∀ j : ℕ, φ (ψ (complete ℤ (j : ℤ))) = g j := by
    intro j
    cases j with
    | zero =>
      rw [complete_zero, map_one, map_one, hg, (isTraceFamily_cycleTraceFamily _).rowValue_zero]
    | succ j => rw [complete_succ, hψdef, eval₂Hom_X', hv]
  have hψ : IsPowerSumPlethysm (k + 1) ψ := by
    intro i hi
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    clear hi
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      apply hinj
      have h := congrArg (φ.comp ψ) (succ_mul_complete ℤ i)
      simp only [RingHom.comp_apply, map_mul, map_natCast, map_sum, hval] at h
      rw [hg, succ_mul_rowValue_cycleTraceFamily, ← hg, Finset.sum_range_succ,
        Finset.sum_range_succ, Nat.sub_self, hg,
        (isTraceFamily_cycleTraceFamily _).rowValue_zero, mul_one, mul_one] at h
      rw [Finset.sum_congr rfl fun l hl => ?_] at h
      · exact (add_left_cancel h).symm
      · rw [ih l (Finset.mem_range.1 hl)]
  exact ⟨ψ, hψ, fun ψ' hψ' => hψ'.unique hψ⟩

/-- **The plethysm of a Schur function** is a combination of the Schur functions of diagrams with
`m |λ|` cells. -/
theorem exists_isPowerSumPlethysm_schur_eq (hm : 0 < m) (lam : YoungDiagram) :
    ∃ c : YoungDiagram →₀ ℤ, (∀ μ ∈ c.support, μ.cells.card = m * lam.cells.card) ∧
      ∀ ψ, IsPowerSumPlethysm m ψ → ψ (schur ℤ lam) = c.sum fun μ a => a • schur ℤ μ := by
  classical
  obtain ⟨ψ₀, hψ₀, huniq⟩ := existsUnique_isPowerSumPlethysm hm
  suffices ∃ c : YoungDiagram →₀ ℤ, (∀ μ ∈ c.support, μ.cells.card = m * lam.cells.card) ∧
      ψ₀ (schur ℤ lam) = c.sum fun μ a => a • schur ℤ μ by
    obtain ⟨c, hc, hc'⟩ := this
    exact ⟨c, hc, fun ψ hψ => by rw [huniq ψ hψ, hc']⟩
  rcases Nat.eq_zero_or_pos lam.cells.card with h0 | hpos
  · obtain rfl : lam = ⊥ := YoungDiagram.ext (by rw [Finset.card_eq_zero.1 h0]; rfl)
    refine ⟨Finsupp.single ⊥ 1, fun μ hμ => ?_, ?_⟩
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hμ)]
      simp
    · have h1 : schur ℤ (⊥ : YoungDiagram) = 1 := by
        rw [schur]
        refine Matrix.det_eq_one_of_card_eq_zero ?_
        rw [Fintype.card_fin]
        by_contra hne
        exact YoungDiagram.notMem_bot _
          (YoungDiagram.mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero hne))
      rw [Finsupp.sum_single_index (by simp), h1, map_one, one_smul]
  · obtain ⟨t⟩ := Seminormal.nonempty_std lam
    obtain ⟨T, hT⟩ := Seminormal.stdEquiv lam lam.card t
    obtain ⟨b, hb⟩ : ∃ b, lam.card = b + 1 := ⟨lam.card - 1, Nat.succ_pred_eq_of_pos hpos |>.symm⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hcard : lam.card = b + 1 := hb
    revert T
    rw [hcard]
    intro T hT
    obtain ⟨c, hc, hc'⟩ := exists_schur_eq_of_std hψ₀ T
    rw [hT] at hc'
    exact ⟨c, fun μ hμ => by rw [hc μ hμ]; exact congrArg _ hcard.symm, hc'⟩

end SymmetricFunction
