import Canon.QuantumGroup.Idempotented
import Canon.QuantumGroup.LusztigForm
import Canon.Lemmas.QuantumGroup.LusztigForm
import Canon.Lemmas.QuantumGroup.BarField
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.Idempotented

/-!
# The relations of `U̇` are stable under the bar involution

The bar involution `LusztigFree.bar` of the free algebra on the letters `E_i`, `F_i` over `ℚ(q)`
fixes the letters and acts on the scalars by `q ↦ q⁻¹`.  It fixes the quantum integers and the
Gaussian binomial coefficients of `q_i = q ^ d`, hence every defining relation of the
idempotented quantum group `U̇`, and so it maps the left ideal `UdotOver.relIdeal` of the
relations at a weight into itself.
-/

namespace QuantumGroup

namespace Udot

open UdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

theorem map_ratFuncBar_indeterminate_pow (d : ℕ) :
    Units.map (ratFuncBar : RatFunc ℚ →* RatFunc ℚ) (indeterminate ^ d) =
      (indeterminate ^ d)⁻¹ := by
  ext
  simp [indeterminate]

/-- The bar involution of `ℚ(q)` fixes the quantum integers of `q_i = q ^ d`. -/
theorem ratFuncBar_qInt (d : ℕ) (n : ℤ) :
    ratFuncBar (qInt (indeterminate ^ d) n) = qInt (indeterminate ^ d) n := by
  rw [map_qInt, map_ratFuncBar_indeterminate_pow, qInt_inv]

/-- The bar involution of `ℚ(q)` fixes the Gaussian binomial coefficients of `q_i = q ^ d`. -/
theorem ratFuncBar_qBinomial (d n l : ℕ) :
    ratFuncBar (qBinomial (indeterminate ^ d) n l) = qBinomial (indeterminate ^ d) n l := by
  rw [map_qBinomial, map_ratFuncBar_indeterminate_pow, qBinomial_inv]

/-- The bar involution of `ℚ(q)` fixes the quantum factorials of `q_i = q ^ d`. -/
theorem ratFuncBar_qFactorial (d n : ℕ) :
    ratFuncBar (qFactorial (indeterminate ^ d) n) = qFactorial (indeterminate ^ d) n := by
  rw [map_qFactorial, map_ratFuncBar_indeterminate_pow, qFactorial_inv]

/-- The bar involution of the free algebra fixes the monomials of words. -/
theorem bar_word (v : List (ℤˣ × I)) :
    LusztigFree.bar (word (RatFunc ℚ) v) = word (RatFunc ℚ) v :=
  LusztigFree.bar_word v

/-- The bar involution commutes with the substitution of the letters `(e, i)` for the
generators `θ_i`. -/
theorem bar_lift_ι {I : Type*} (e : ℤˣ) (a : FreeAlgebra (RatFunc ℚ) I) :
    LusztigFree.bar (FreeAlgebra.lift (RatFunc ℚ)
        (fun i => FreeAlgebra.ι (RatFunc ℚ) (e, i)) a) =
      FreeAlgebra.lift (RatFunc ℚ) (fun i => FreeAlgebra.ι (RatFunc ℚ) (e, i))
        (LusztigFree.bar a) := by
  induction a using LusztigFree.induction_word with
  | hw w =>
    rw [LusztigFree.bar_word]
    induction w with
    | nil => rw [LusztigFree.word_nil, map_one, map_one]
    | cons k w ih =>
      rw [LusztigFree.word_cons, map_mul, map_mul, FreeAlgebra.lift_ι_apply, LusztigFree.bar_ι,
        ih]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | hsmul c x hx => rw [map_smul, LusztigFree.bar_smul, hx, LusztigFree.bar_smul, map_smul]

/-- The bar involution of the free algebra fixes the quantum Serre elements. -/
theorem bar_qSerre (d n : ℕ) (x y : FreeAlgebra (RatFunc ℚ) (ℤˣ × I))
    (hx : LusztigFree.bar x = x) (hy : LusztigFree.bar y = y) :
    LusztigFree.bar (qSerre (RatFunc ℚ) (indeterminate ^ d) n x y) =
      qSerre (RatFunc ℚ) (indeterminate ^ d) n x y := by
  rw [qSerre, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LusztigFree.bar_smul]
  simp only [map_mul, map_pow, map_neg, map_one, hx, hy, ratFuncBar_qBinomial]

/-- The bar involution of the free algebra fixes the divided powers of the letters. -/
theorem bar_dividedPower (d : ℕ) (s : ℤˣ × I) (a : ℕ) :
    LusztigFree.bar (dividedPowerB (indeterminate ^ d) (FreeAlgebra.ι (RatFunc ℚ) s) a) =
      dividedPowerB (indeterminate ^ d) (FreeAlgebra.ι (RatFunc ℚ) s) a := by
  rw [dividedPowerB, LusztigFree.bar_smul, map_pow, LusztigFree.bar_ι, Ring.inverse_eq_inv',
    map_inv₀, ratFuncBar_qFactorial]

/-- The bar involution of the free algebra fixes the products of divided powers. -/
theorem bar_divWordFree (w : List (ℤˣ × I × ℕ)) :
    LusztigFree.bar (divWordFree C (RatFunc ℚ) indeterminate w) =
      divWordFree C (RatFunc ℚ) indeterminate w := by
  induction w with
  | nil => simp [divWordFree]
  | cons s w ih =>
    have h1 : divWordFree C (RatFunc ℚ) indeterminate (s :: w) =
        dividedPowerB (indeterminate ^ C.d s.2.1) (FreeAlgebra.ι (RatFunc ℚ) (s.1, s.2.1)) s.2.2 *
          divWordFree C (RatFunc ℚ) indeterminate w := by
      simp [divWordFree]
    rw [h1, map_mul, ih, bar_dividedPower]

/-- The left ideal of the relations of `U̇ 1_lam` is stable under the bar involution of the free
algebra. -/
theorem bar_mem_relIdeal (lam : X) {x : FreeAlgebra (RatFunc ℚ) (ℤˣ × I)}
    (hx : x ∈ relIdeal C α h (RatFunc ℚ) indeterminate lam) :
    LusztigFree.bar x ∈ relIdeal C α h (RatFunc ℚ) indeterminate lam := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    apply Submodule.subset_span
    rcases hx with ((⟨i, v, rfl⟩ | ⟨i, j, v, hij, rfl⟩) | ⟨e, i, j, v, hij, rfl⟩) | hx
    · refine Or.inl (Or.inl (Or.inl ⟨i, v, ?_⟩))
      rw [map_mul, bar_word, map_sub, map_sub, map_mul, map_mul, LusztigFree.bar_ι,
        LusztigFree.bar_ι, LusztigFree.bar_algebraMap, ratFuncBar_qInt]
    · refine Or.inl (Or.inl (Or.inr ⟨i, j, v, hij, ?_⟩))
      rw [map_mul, bar_word, map_sub, map_mul, map_mul, LusztigFree.bar_ι, LusztigFree.bar_ι]
    · refine Or.inl (Or.inr ⟨e, i, j, v, hij, ?_⟩)
      rw [map_mul, bar_word, bar_qSerre _ _ _ _ (LusztigFree.bar_ι _) (LusztigFree.bar_ι _)]
    · exact Or.inr hx
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Submodule.smul_mem _ _ hx

end Udot

end QuantumGroup
