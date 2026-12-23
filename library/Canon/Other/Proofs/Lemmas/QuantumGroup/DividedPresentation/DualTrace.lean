import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.DualChart
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.FrobeniusPower
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.WordSpan

/-!
# The trace on Laurent functionals in characteristic `p`

Let `q = p ^ r`. Composing a Laurent functional with the Frobenius endomorphism and keeping of its
values the exponents divisible by `q`, divided by `q`, gives a linear map that sends the weight
`q l + (q - 1) ρ` to the weight `l`. It commutes with the second charts up to `t ^ (q - 1)`,
keeps the annihilator of a word, and over `ZMod p` it inverts the `q`-th power.

## Main definitions

* `Canon.DividedPresentation.contractLaurent`: the contraction of Laurent polynomials.
* `Canon.DividedPresentation.dualTrace`: the trace.

## Main statements

* `Canon.DividedPresentation.dualChart_dualTrace`: the trace commutes with the charts.
* `Canon.DividedPresentation.dualTrace_pow`: it inverts the `q`-th power.
-/

noncomputable section

open Finset LaurentPolynomial WithConv

namespace Canon

variable {I : Type*} {C : GeneralizedCartanMatrix I} {R : Type*} [CommRing R]

namespace DividedPresentation

variable (R) in
/-- The exponents divisible by `q`, divided by `q`. -/
def contractLaurent (q : ℕ) : R[T;T⁻¹] →ₗ[R] R[T;T⁻¹] :=
  (Finsupp.lsum R fun n : ℤ =>
    if (q : ℤ) ∣ n then LinearMap.toSpanSingleton R R[T;T⁻¹] (T (n / q)) else 0) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

lemma contractLaurent_C_mul_T (q : ℕ) (a : R) (n : ℤ) :
    contractLaurent R q (LaurentPolynomial.C a * T n) =
      if (q : ℤ) ∣ n then LaurentPolynomial.C a * T (n / q) else 0 := by
  rw [← single_eq_C_mul_T, contractLaurent, LinearMap.comp_apply, LinearEquiv.coe_coe,
    AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.coeff_single, Finsupp.lsum_single]
  split_ifs
  · rw [LinearMap.toSpanSingleton_apply, ← smul_eq_C_mul]
  · rfl

lemma contractLaurent_T_mul (q : ℕ) (hq : q ≠ 0) (a : ℤ) (P : R[T;T⁻¹]) :
    contractLaurent R q (T (q * a) * P) = T a * contractLaurent R q P := by
  induction P using LaurentPolynomial.induction_on' with
  | add P Q hP hQ => simp only [mul_add, map_add, hP, hQ]
  | C_mul_T n c =>
    rw [mul_left_comm, ← T_add, contractLaurent_C_mul_T, contractLaurent_C_mul_T]
    by_cases h : (q : ℤ) ∣ n
    · rw [if_pos ((dvd_add_right (dvd_mul_right _ _)).2 h), if_pos h, mul_left_comm, ← T_add,
        Int.add_ediv_of_dvd_left (dvd_mul_right _ _),
        Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.2 hq)]
    · rw [if_neg fun h' => h ((dvd_add_right (dvd_mul_right _ _)).1 h'), if_neg h, mul_zero]

variable (p : ℕ) [Fact p.Prime] [CharP R p] (r : ℕ)

variable (C R) in
/-- The trace: the contraction of the values at the images of the Frobenius endomorphism. -/
def dualTrace : LaurentDual C R →ₗ[R] LaurentDual C R where
  toFun f := toConv (contractLaurent R (p ^ r) ∘ₗ f.ofConv ∘ₗ (frobeniusHom C R p r).toLinearMap)
  map_add' f g := by ext u; simp
  map_smul' a f := by ext u; simp

lemma dualTrace_apply (f : LaurentDual C R) (u : DividedPresentation C R) :
    dualTrace C R p r f u = contractLaurent R (p ^ r) (f (frobeniusHom C R p r u)) :=
  rfl

/-- Exponents below `q` become exponents at most `0`. -/
theorem dualTrace_mem_valuesBelow {f : LaurentDual C R} {D : ℤ} (h : D < (p ^ r : ℕ))
    (hf : f ∈ valuesBelow C R D) : dualTrace C R p r f ∈ valuesBelow C R 0 := fun u => by
  rw [dualTrace_apply]
  refine (Submodule.span_le.2 ?_ : laurentBelow (⊤ : Submodule R R) D ≤
    (laurentBelow (⊤ : Submodule R R) 0).comap (contractLaurent R (p ^ r))) (hf _)
  rintro _ ⟨c, -, a, ha, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, contractLaurent_C_mul_T]
  split_ifs with hd
  · obtain ⟨b, rfl⟩ := hd
    have hq : (0 : ℤ) < (p ^ r : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos r
    rw [Int.mul_ediv_cancel_left _ hq.ne']
    refine Submodule.subset_span ⟨c, Submodule.mem_top, b, ?_, rfl⟩
    by_contra! hb
    have := le_mul_of_one_le_right hq.le (show (1 : ℤ) ≤ b by omega)
    omega
  · exact zero_mem _

/-- The trace commutes with the second charts, up to `t ^ (q - 1)`. -/
theorem dualChart_dualTrace {l : I → ℕ} {i : I} (f : LaurentDual C R) :
    dualChart C R (fun j => (l j : ℤ)) i (dualTrace C R p r f) =
      dualTrace C R p r ((T ((p ^ r - 1 : ℕ) : ℤ) : R[T;T⁻¹]) •
        dualChart C R (fun j => ((p ^ r * l j + (p ^ r - 1) : ℕ) : ℤ)) i f) := by
  refine WithConv.ext (LinearMap.ext fun u => ?_)
  induction u using induction_weightPiece with
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | piece ν u hu =>
    set q := p ^ r with hq_def
    have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos r
    set l' : I → ℤ := fun j => (l j : ℤ)
    set L' : I → ℤ := fun j => ((q * l j + (q - 1) : ℕ) : ℤ)
    have hL : L' i = (q : ℕ) * l' i + ((q : ℕ) - 1) := by simp only [L', l']; omega
    have hw : stringWeight C L' i (q • ν) = q * stringWeight C l' i ν + (q - 1) := by
      rw [stringWeight, stringWeight, hL, Finsupp.sum_smul_index (fun k => by simp),
        mul_sub, Finsupp.mul_sum]
      simp only [Nat.cast_mul, mul_assoc]
      ring
    show dualChart C R l' i (dualTrace C R p r f) u = dualTrace C R p r
      ((T ((q - 1 : ℕ) : ℤ) : R[T;T⁻¹]) • dualChart C R L' i f) u
    rw [dualTrace_apply, WithConv.ofConv_smul, LinearMap.smul_apply, smul_eq_mul,
      dualChart_apply l' i hu, dualChart_apply L' i (frobeniusHom_mem_weightPiece p r hu),
      mul_sum, map_sum]
    refine sum_of_injOn (fun k => q * k)
      (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq h) ?_ ?_ ?_
    · intro k hk
      have hk := mem_range.1 hk
      refine mem_range.2 (Nat.lt_succ_of_le ?_)
      rw [Finsupp.smul_apply, smul_eq_mul]
      exact Nat.mul_le_mul_left _ (by omega)
    · intro m hm hout
      rw [raising_frobeniusHom p r hL, if_neg fun hd => hout ?_]
      · simp
      · obtain ⟨k, rfl⟩ := hd
        rw [mem_range, Finsupp.smul_apply, smul_eq_mul, Nat.lt_succ_iff] at hm
        exact ⟨k, mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_left hm hq)), rfl⟩
    · intro k _
      rw [raising_frobeniusHom p r hL, if_pos (dvd_mul_right q k), Nat.mul_div_cancel_left _ hq,
        dualTrace_apply, mul_smul_comm, map_zsmul, ← mul_assoc, ← T_add, hw,
        show ((q - 1 : ℕ) : ℤ) +
            (-((q : ℤ) * stringWeight C l' i ν + ((q : ℤ) - 1)) - ((q * k : ℕ) : ℤ)) =
          (q : ℤ) * (-stringWeight C l' i ν - k) by push_cast [Nat.cast_sub hq]; ring,
        contractLaurent_T_mul q hq.ne', ← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R]
      congr 1
      push_cast
      rw [pow_mul, neg_one_pow_char_pow]

/-- The Frobenius endomorphism keeps the monomials on a word. -/
lemma frobeniusHom_mem_wordSpan {n : ℕ} {w : Fin n → I} {u : DividedPresentation C R}
    (hu : u ∈ wordSpan C R w) : frobeniusHom C R p r u ∈ wordSpan C R w := by
  refine (Submodule.span_le.2 ?_ :
    wordSpan C R w ≤ (wordSpan C R w).comap (frobeniusHom C R p r).toLinearMap) hu
  rintro _ ⟨m, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply]
  suffices h : frobeniusHom C R p r (wordProd w m) = wordProd w (p ^ r • m) from
    h ▸ wordProd_mem_wordSpan w _
  simp [wordProd, map_list_prod, List.map_ofFn, Function.comp_def]

/-- The pullback along the Frobenius of a functional of weight `ν` that vanishes on a word lies in
the homogeneous such functionals of the weight `l`. -/
theorem pullback_frobeniusHom_mem {n : ℕ} {w : Fin n → I} {l : I → ℕ} {ν : I →₀ ℕ}
    {η : WithConv (DividedPresentation C R →ₗ[R] R)}
    (hη : η ∈ dualPiece C R R (fun j => p ^ r * l j + (p ^ r - 1)) ν)
    (hw : η ∈ wordAnnihilator C R w) :
    pullback (frobeniusHom C R p r).toLinearMap η ∈
      ⨆ κ, dualPiece C R R l κ ⊓ wordAnnihilator C R w := by
  have hq : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  obtain ⟨κ, hκ⟩ : ∃ κ, ∀ μ, μ ≠ κ → p ^ r • μ ≠ ν := by
    by_cases h : ∃ μ, p ^ r • μ = ν
    · obtain ⟨κ, rfl⟩ := h
      exact ⟨κ, fun μ hμ e => hμ (Finsupp.ext fun k =>
        Nat.eq_of_mul_eq_mul_left hq (by simpa using DFunLike.congr_fun e k))⟩
    · exact ⟨0, fun μ _ e => h ⟨μ, e⟩⟩
  refine Submodule.mem_iSup_of_mem κ ⟨⟨fun u hu => ?_, fun μ hμ u hu => ?_⟩, fun u hu => ?_⟩
  · refine hη.1 _ (frobeniusHom_mem_integrableKernel p r (fun i => ?_) hu)
    rw [mul_add]
    omega
  · exact hη.2 _ (hκ μ hμ) _ (frobeniusHom_mem_weightPiece p r hu)
  · exact hw _ (frobeniusHom_mem_wordSpan p r hu)

/-- The trace of a monomial in `t`. -/
theorem dualTrace_T_smul_constDual (a : ℤ) (η : WithConv (DividedPresentation C R →ₗ[R] R)) :
    dualTrace C R p r ((T a : R[T;T⁻¹]) • constDual C R η) =
      if ((p ^ r : ℕ) : ℤ) ∣ a then (T (a / (p ^ r : ℕ)) : R[T;T⁻¹]) •
        constDual C R (pullback (frobeniusHom C R p r).toLinearMap η) else 0 := by
  refine WithConv.ext (LinearMap.ext fun u => ?_)
  rw [dualTrace_apply, WithConv.ofConv_smul, LinearMap.smul_apply, constDual_apply, smul_eq_mul,
    mul_comm, contractLaurent_C_mul_T]
  split_ifs
  · rw [WithConv.ofConv_smul, LinearMap.smul_apply, constDual_apply, smul_eq_mul, mul_comm]
    rfl
  · rfl

omit [CharP R p] in
/-- Over `ZMod p` the trace inverts the `q`-th power. -/
theorem dualTrace_pow (n : ℤ) (ξ : WithConv (DividedPresentation C (ZMod p) →ₗ[ZMod p] ZMod p)) :
    dualTrace C (ZMod p) p r
      (((T n : (ZMod p)[T;T⁻¹]) • constDual C (ZMod p) ξ) ^ p ^ r) =
        (T n : (ZMod p)[T;T⁻¹]) • constDual C (ZMod p) ξ := by
  refine WithConv.ext (LinearMap.ext fun u => ?_)
  rw [dualTrace_apply, pow_apply_frobeniusHom, WithConv.ofConv_smul, LinearMap.smul_apply,
    constDual_apply, smul_eq_mul, mul_pow, T_pow, ← map_pow, ZMod.pow_card_pow, mul_comm,
    contractLaurent_C_mul_T, if_pos (dvd_mul_right _ _), mul_comm (T n),
    Int.mul_ediv_cancel_left _ (by exact_mod_cast (pow_pos (Fact.out : p.Prime).pos r).ne')]

end DividedPresentation

end Canon

end
