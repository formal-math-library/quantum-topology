/-
The quasi-R-matrix in the decreasing monomials in the root vectors.
-/
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationRelation
import Canon.Lemmas.QuantumGroup.RMatrix.ProductFormula
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiDivided
import Canon.Lemmas.Tilting.Ribbon.HighestWeightRestricted

/-!
# The quasi-R-matrix in the decreasing monomials

The components of the quasi-R-matrix are invariant under the anti-involution that fixes the `E_i`
and the `F_i`.  So they are sums of the tensors of the decreasing monomials in the root vectors and
their images under the Chevalley involution.  With one of the two legs in divided powers the
coefficients are Laurent polynomials that do not vanish at `ζ`.

## Main results

* `QuantumGroup.Uq.map_sigma_quasiR`: the invariance.
* `QuantumGroup.Uq.exists_quasiFamily_eq_sum`: the two expansions.
-/

noncomputable section

namespace QuantumGroup

open TensorProduct

namespace Words

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {ν : Multiset I}

/-- Reversal preserves the weight. -/
theorem rev_mem_wt {x : List I →₀ k} (hx : x ∈ wt k ν) : rev x ∈ wt k ν := by
  refine (wt_le_comap rev (wt k ν) ν fun w hw => ?_) hx
  rw [rev_single]
  have h := single_mem_wt (k := k) w.reverse 1
  rwa [Multiset.coe_reverse, hw] at h

/-- The reversed families of a dual pair are a dual pair. -/
theorem IsDualPair.rev [DecidableEq I] {n : ℕ} {b b' : Fin n → List I →₀ k}
    (h : IsDualPair q C ν b b') :
    IsDualPair q C ν (fun s => Words.rev (b s)) fun s => Words.rev (b' s) where
  mem s := rev_mem_wt (h.mem s)
  mem' s := rev_mem_wt (h.mem' s)
  expand x hx := by
    have h1 := rev_mem_radical q C (h.expand _ (rev_mem_wt hx))
    have h2 (s) : form q C (Words.rev x) (b' s) = form q C x (Words.rev (b' s)) := by
      rw [← form_rev, rev_rev]
    simpa only [map_sub, map_sum, map_smul, rev_rev, h2] using h1
  expand' x hx := by
    have h1 := rev_mem_radical q C (h.expand' _ (rev_mem_wt hx))
    have h2 (s) : form q C (b s) (Words.rev x) = form q C (Words.rev (b s)) x := by
      rw [← form_rev, rev_rev]
    simpa only [map_sub, map_sum, map_smul, rev_rev, h2] using h1

end Words

namespace Uq

variable {I : Type*} {C : CartanDatum I}

/-- **The quasi-R-matrix is invariant** under the anti-involution that fixes the `E_i` and the
`F_i`. -/
theorem map_sigma_quasiR [Fintype I] [DecidableEq I] {k : Type*} [Field k] {q : kˣ}
    (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (ν : Multiset I) :
    TensorProduct.map (sigma k q (RootDatum.rootLattice C)) (sigma k q (RootDatum.rootLattice C))
        (Words.quasiR q C (fun i => E k q (RootDatum.rootLattice C) i ⊗ₜ[k] 1)
          (fun i => 1 ⊗ₜ[k] F k q (RootDatum.rootLattice C) i) ν) =
      Words.quasiR q C (fun i => E k q (RootDatum.rootLattice C) i ⊗ₜ[k] 1)
        (fun i => 1 ⊗ₜ[k] F k q (RootDatum.rootLattice C) i) ν := by
  have hr₁ : ∀ y ∈ Words.radical q C, Words.evalRev (fun i =>
      E k q (RootDatum.rootLattice C) i ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C))) y = 0 :=
    fun y hy => by
      rw [Words.evalRev_tmul_one, evalRev_E_eq_zero_of_mem_radical hC hq hy, zero_tmul]
  have hr₂ : ∀ y ∈ Words.radical q C, Words.evalRev (fun i =>
      (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] F k q (RootDatum.rootLattice C) i) y = 0 :=
    fun y hy => by
      rw [Words.evalRev_one_tmul, evalRev_F_eq_zero_of_mem_radical hC hq hy, tmul_zero]
  have h (a : I → Uq k q (RootDatum.rootLattice C))
      (ha : ∀ i, sigma k q (RootDatum.rootLattice C) (a i) = a i) (x : List I →₀ k) :
      sigma k q (RootDatum.rootLattice C) (Words.evalRev a x) = Words.evalRev a (Words.rev x) := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single w c =>
      simp only [Words.rev_single, Words.evalRev_single, map_smul, sigma_list_prod, List.map_map,
        ← List.map_reverse, Function.comp_def, ha]
  obtain ⟨n, b, b', hb⟩ := Words.exists_isDualPair q C (k := k) ν
  refine (congrArg _ (Words.quasiR_eq hr₁ hr₂ hb)).trans
    (Eq.trans ?_ (Words.quasiR_eq hr₁ hr₂ hb.rev).symm)
  rw [map_smul, Words.canonSum, Words.canonSum, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  simp only [Words.evalRev_tmul_one, Words.evalRev_one_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul, map_tmul, h _ sigma_E, h _ sigma_F]

/-- The coefficients of the quasi-R-matrix in monomials in root vectors, one of them in divided
powers, are Laurent polynomials that do not vanish at `ζ`. -/
theorem exists_coe_eq_inv_pbwNorm_mul {w : List I} {k : Type*} [Field k] {ζ : kˣ}
    (hζ : ∀ i, (ζ : k) ^ (2 * C.d i) ≠ 1) (n : Fin w.length → ℕ) :
    ∃ a : laurentSubalgebra ℤ ℚ, RestrictedUq.specializationHom k ζ a ≠ 0 ∧
      ∀ s : Multiset I, ∑ r, n r • C.wordRoot w r = multisetRoot C s →
        (a : RatFunc ℚ) = (-1) ^ s.card * (pbwNorm (genericParameter ℚ) C w n)⁻¹ *
          ∏ r, qFactorial (genericParameter ℚ ^ C.d (w.get r)) (n r) := by
  let U := laurentUnit ℤ ℚ
  refine ⟨((∏ r, ((U⁻¹ ^ C.d (w.get r)) ^ (n r * (n r + 1) / 2) *
    (((-1) ^ (height (C.wordRoot w r) - 1) *
      U ^ ((C.d (w.get r) : ℤ) - C.dHeight (C.wordRoot w r))) ^ n r)⁻¹) :
        (laurentSubalgebra ℤ ℚ)ˣ) : laurentSubalgebra ℤ ℚ) *
    ∏ r, (1 - ((U ^ (2 * C.d (w.get r)) : (laurentSubalgebra ℤ ℚ)ˣ) :
      laurentSubalgebra ℤ ℚ)) ^ n r, ?_, fun s hs => ?_⟩
  · rw [map_mul, map_prod]
    refine mul_ne_zero ((Units.isUnit _).map _).ne_zero (Finset.prod_ne_zero_iff.2 fun r _ => ?_)
    rw [map_pow, map_sub, map_one]
    refine pow_ne_zero _ (sub_ne_zero.2 fun h => hζ (w.get r) ?_)
    have h1 := congrArg Units.val (map_pow (Units.map (RestrictedUq.specializationHom k ζ :
      laurentSubalgebra ℤ ℚ →* k)) U (2 * C.d (w.get r)))
    rw [RestrictedUq.map_specializationHom_laurentUnit, Units.val_pow_eq_pow_val] at h1
    exact h1.symm.trans h.symm
  · have hv (d : ℕ) (hd : 0 < d) (n : ℕ) (hn : n ≠ 0) : ((genericParameter ℚ)⁻¹ ^ d) ^ n ≠ 1 := by
      rw [← pow_mul, inv_pow, ne_eq, inv_eq_one]
      exact genericParameter_pow_ne_one _ (mul_ne_zero hd.ne' hn)
    have h1 := neg_one_pow_mul_inv_pbwNorm_mul (genericParameter ℚ) hs
    rw [← Units.eq_mul_inv_iff_mul_eq] at h1
    have h2 := Finset.prod_congr (s₁ := Finset.univ) rfl fun r _ =>
      quasiCoeff_mul_qFactorial (k := RatFunc ℚ) (hv _ (C.d_pos (w.get r))) (n r)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at h2
    let φ : laurentSubalgebra ℤ ℚ →+* RatFunc ℚ := algebraMap _ _
    let ψ : (laurentSubalgebra ℤ ℚ)ˣ →* (RatFunc ℚ)ˣ := Units.map (φ : laurentSubalgebra ℤ ℚ →* _)
    have hcoe (a : laurentSubalgebra ℤ ℚ) : (a : RatFunc ℚ) = φ a := rfl
    have hφ (u : (laurentSubalgebra ℤ ℚ)ˣ) : φ u = (ψ u : RatFunc ℚ) := rfl
    have hψ : ψ (-1) = -1 := Units.ext (by rw [← hφ]; simp)
    have hU : ψ U = genericParameter ℚ := map_laurentUnit ℤ ℚ
    have hsq (d : ℕ) : genericParameter ℚ ^ (2 * d) = ((genericParameter ℚ)⁻¹ ^ d) ^ (-2 : ℤ) := by
      rw [inv_pow, inv_zpow', neg_neg, ← zpow_natCast, ← zpow_natCast, ← zpow_mul]
      push_cast
      rw [mul_comm]
    rw [hcoe, h1, map_mul, hφ, map_prod, map_prod φ]
    simp only [map_mul, map_inv, map_pow, map_zpow, map_sub, map_one, hφ, hψ, hU, hsq]
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Units.val_mul, Units.coe_prod,
      mul_right_comm, ← h2, mul_right_comm]
    simp only [inv_pow, qFactorial_inv]
    rfl

section Monomials

variable [Fintype I] [DecidableEq I] {w : List I} (hC : C.IsFiniteType) (hw : C.IsLongestWord w)

/-- The monomials in the powers of the root vectors and in their divided powers. -/
theorem genericE_eq_smul (n : Fin w.length → ℕ) :
    genericE C w n = (∏ r, qFactorial (genericParameter ℚ ^ C.d (w.get r)) (n r)) •
      (integralE hC hw n).1 := by
  refine Eq.trans ?_ (congrArg _ (pbwDividedE_eq_smul (genericParameter ℚ) C _ _ _ _ w n)).symm
  rw [smul_smul, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun r _ => ?_, one_smul]
  · rfl
  · refine Ring.mul_inverse_cancel _ (KBinomial.qFactorial_ne_zero (fun j hj h => ?_) _).isUnit
    rw [← pow_mul] at h
    exact genericParameter_pow_ne_one _ (Nat.mul_ne_zero (C.d_pos _).ne' hj) h

/-- **The components of the quasi-R-matrix** in the decreasing monomials in the root vectors, one of
the two legs in divided powers. -/
theorem exists_quasiFamily_eq_sum {k : Type*} [Field k] {ζ : kˣ}
    (hζ : ∀ i, (ζ : k) ^ (2 * C.d i) ≠ 1) :
    ∃ c : (Fin w.length → ℕ) → laurentSubalgebra ℤ ℚ,
      (∀ n, RestrictedUq.specializationHom k ζ (c n) ≠ 0) ∧ ∀ s : Multiset I,
        quasiFamily (genericParameter ℚ) C (multisetRoot C s) =
            ∑ n ∈ pbwFiber C w (multisetRoot C s), (c n : RatFunc ℚ) •
              chevalleyHom _ _ _ (integralE hC hw n).1 ⊗ₜ[RatFunc ℚ] genericE C w n ∧
          quasiFamily (genericParameter ℚ) C (multisetRoot C s) =
            ∑ n ∈ pbwFiber C w (multisetRoot C s), (c n : RatFunc ℚ) •
              chevalleyHom _ _ _ (genericE C w n) ⊗ₜ[RatFunc ℚ] (integralE hC hw n).1 := by
  choose c hc hc' using exists_coe_eq_inv_pbwNorm_mul (C := C) (w := w) hζ
  refine ⟨c, hc, fun s => ?_⟩
  have h : quasiFamily (genericParameter ℚ) C (multisetRoot C s) =
      ∑ n ∈ pbwFiber C w (multisetRoot C s),
        ((-1) ^ s.card * (pbwNorm (genericParameter ℚ) C w n)⁻¹) •
          chevalleyHom _ _ _ (genericE C w n) ⊗ₜ[RatFunc ℚ] genericE C w n := by
    rw [quasiFamily_multisetRoot, ← map_sigma_quasiR hC genericParameter_pow_ne_one,
      quasiR_eq_sum_pbwFiber hC genericParameter_pow_ne_one hw]
    simp only [map_smul, map_sum, map_tmul, sigma_sigma, Algebra.TensorProduct.comm_tmul,
      Finset.smul_sum, smul_smul]
    rfl
  rw [h]
  refine ⟨Finset.sum_congr rfl fun n hn => ?_, Finset.sum_congr rfl fun n hn => ?_⟩
  · rw [hc' n s ((mem_pbwFiber hw.1).1 hn), mul_smul _ (∏ r, _)]
    refine (congrArg (fun x => _ • chevalleyHom _ _ _ x ⊗ₜ[RatFunc ℚ] genericE C w n)
      (genericE_eq_smul hC hw n)).trans ?_
    rw [map_smul, ← smul_tmul']
  · rw [hc' n s ((mem_pbwFiber hw.1).1 hn), mul_smul _ (∏ r, _)]
    refine (congrArg (fun x => _ • chevalleyHom _ _ _ (genericE C w n) ⊗ₜ[RatFunc ℚ] x)
      (genericE_eq_smul hC hw n)).trans ?_
    rw [tmul_smul]

end Monomials

end Uq

end QuantumGroup

end
