/-
Finite type bounds the number of letters of nonpositive colour norm.
-/
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Lemmas.YangianWord.FiniteDimensional
import Mathlib.Algebra.Order.Chebyshev

/-!
# Finite type bounds the colour norm from below

For a positive definite form with an integer vector dual to a colour up to a positive factor,
Cauchy–Schwarz bounds the square of that coefficient by a multiple of the norm.  Hence only
boundedly many letters have norm at most twice their pairing with a fixed weight.

## Main declarations

* `QuantumGroup.CartanDatum.IsFiniteType.exists_card_le`: the bound.
-/

open Matrix

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- A sum over a multiset, read through multiplicities. -/
theorem multiset_map_sum_eq [DecidableEq I] (μ : Multiset I) (f : I → ℤ) :
    (μ.map f).sum = ∑ i, (μ.count i : ℤ) * f i := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons j μ ih =>
    simp [ih, Multiset.count_cons, add_mul, Finset.sum_add_distrib, ite_mul, add_comm]

/-- The square of a coefficient is bounded by a multiple of the norm. -/
theorem IsFiniteType.exists_sq_le_mul_rootNorm (hC : C.IsFiniteType) :
    ∃ U : ℕ, ∀ (β : I → ℤ) (i : I), β i ^ 2 ≤ U * C.rootNorm β := by
  classical
  set M : Matrix I I ℤ := Matrix.of C.pairing
  have hdual : ∀ i, ∃ u : I → ℤ, M *ᵥ u = Pi.single i (M.det ^ 2) := fun i => by
    refine ⟨M.det • (M.adjugate *ᵥ Pi.single i 1), ?_⟩
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, ← sq]
    ext j
    simp [Pi.single_apply]
  choose u hu using hdual
  have hD : 0 < M.det ^ 2 := pow_two_pos_of_ne_zero hC.det_pairing_ne_zero
  have hsymm : ∀ x y : I → ℤ, x ⬝ᵥ M *ᵥ y = y ⬝ᵥ M *ᵥ x := fun x y => by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose,
      show Mᵀ = M from Matrix.ext fun a b => C.symm b a]
  have hpos : ∀ i, 0 < u i i := fun i => by
    have hne : u i ≠ 0 := fun h => by
      have := congrFun (hu i) i
      rw [h, Matrix.mulVec_zero, Pi.single_eq_same] at this
      exact hD.ne this
    have h := hC _ hne
    rw [rootNorm_eq_dotProduct, hu, dotProduct_single] at h
    exact pos_of_mul_pos_left h hD.le
  refine ⟨∑ i, (u i i).toNat, fun β i => ?_⟩
  have hnonneg := hC.rootNorm_nonneg (u i i • β + (-β i) • u i)
  rw [rootNorm_eq_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    dotProduct_add, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, hsymm (u i) β, hu, dotProduct_single, dotProduct_single,
    ← rootNorm_eq_dotProduct] at hnonneg
  simp only [smul_eq_mul] at hnonneg
  have h1 : M.det ^ 2 * β i ^ 2 ≤ u i i * C.rootNorm β :=
    le_of_mul_le_mul_left (by linarith) (hpos i)
  have h2 : β i ^ 2 ≤ M.det ^ 2 * β i ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hD
  have h3 : u i i ≤ ((∑ j, (u j j).toNat : ℕ) : ℤ) := by
    refine (Int.self_le_toNat _).trans ?_
    exact_mod_cast Finset.single_le_sum (f := fun j => (u j j).toNat) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  exact h2.trans (h1.trans (mul_le_mul_of_nonneg_right h3 (hC.rootNorm_nonneg β)))

/-- **Finite type bounds the number of letters of nonpositive colour norm.** -/
theorem IsFiniteType.exists_card_le (hC : C.IsFiniteType) (N : I → ℕ) :
    ∃ T, ∀ μ : Multiset I,
      YangianWord.colourNorm C.cartan C.d N μ ≤ 0 → μ.card ≤ T := by
  classical
  obtain ⟨U, hU⟩ := hC.exists_sq_le_mul_rootNorm
  set W := ∑ i, C.d i * N i
  refine ⟨Fintype.card I * (Fintype.card I * (U * (2 * W))), fun μ hμ => ?_⟩
  set β : I → ℤ := fun i => μ.count i
  have hnorm : YangianWord.colourNorm C.cartan C.d N μ
      = C.rootNorm β - 2 * ∑ i, β i * ((C.d i : ℤ) * N i) := by
    unfold YangianWord.colourNorm
    rw [multiset_map_sum_eq, multiset_map_sum_eq, rootNorm_eq_dotProduct]
    simp only [multiset_map_sum_eq, dotProduct, mulVec, of_apply, pairing, β, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hcard : (μ.card : ℤ) = ∑ i, β i := by
    simpa using multiset_map_sum_eq μ (fun _ => (1 : ℤ))
  have hlin : ∑ i, β i * ((C.d i : ℤ) * N i) ≤ μ.card * W := by
    rw [hcard, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _)
    exact_mod_cast Finset.single_le_sum (f := fun j => C.d j * N j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hsq : ∀ i, β i ^ 2 ≤ U * (2 * (μ.card * W)) := fun i =>
    (hU β i).trans (mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _))
  have hsum := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := β)
  rw [← hcard, Finset.card_univ] at hsum
  have h4 : (μ.card : ℤ) * μ.card
      ≤ μ.card * (Fintype.card I * (Fintype.card I * (U * (2 * W)))) := by
    calc (μ.card : ℤ) * μ.card = (μ.card : ℤ) ^ 2 := (sq _).symm
      _ ≤ Fintype.card I * ∑ i, β i ^ 2 := hsum
      _ ≤ Fintype.card I * ∑ _i : I, (U * (2 * (μ.card * W)) : ℤ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hsq i) (Int.natCast_nonneg _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rcases Nat.eq_zero_or_pos μ.card with h | h
  · omega
  · exact_mod_cast le_of_mul_le_mul_left h4 (by exact_mod_cast h)

end QuantumGroup.CartanDatum
