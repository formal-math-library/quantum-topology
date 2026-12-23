/-
The leading term of the Verlinde numbers as the level grows.
-/
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Lemmas.Verlinde.KacPeterson
import Canon.Lemmas.WittenVolume.VerlindeAsymptotic.Fibre

/-!
# The leading term of the Verlinde numbers

For the datum of a simple Lie algebra of rank `r` with `N` positive roots and for `g ≥ 2`,
the Verlinde number of level `k` is `A k ^ n + O(k ^ (n - 1))` with `n = (g - 1) (r + 2 N)`, half
the dimension of the moduli space of flat connections.

## Main results

* `WittenVolume.exists_norm_number_sub_le`: the asymptotic.
-/

open QuantumGroup Finset Real

namespace WittenVolume

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The coefficient of the leading term of the Verlinde numbers of genus `g`: the index of the
coroot lattice in the weight lattice to the power `g - 1`, times the number of special vertices,
over `(2 π) ^ (2 (g - 1) N)`, times the sum over the dominant weights of the products of the
inverse powers of their values at the positive roots. -/
noncomputable def leadingCoeff (g : ℕ) : ℝ :=
  ((C.cartan.det : ℝ) * ∏ i, (C.rootNorm C.highestRoot : ℝ) / (2 * (C.d i : ℝ))) ^ (g - 1) *
    (1 + Set.ncard {j | C.highestRoot j = 1}) /
    ((2 * π) ^ (2 * (g - 1))) ^ C.positiveRoots.ncard * ∑' n, limitTerm C (g - 1) n

variable {C} (hC : C.IsFiniteType) (hI : C.IsIndecomposable)

include hC in
/-- The Verlinde number is a power of `K` times the sum of the summands. -/
theorem number_eq_sum_sineTerm {g : ℕ} (hg : 1 ≤ g) (k : ℕ) :
    Verlinde.number C k g =
      (((((k : ℝ) + C.dualCoxeterNumber) ^ Fintype.card I * (C.cartan.det : ℝ) *
        ∏ i, (C.rootNorm C.highestRoot : ℝ) / (2 * (C.d i : ℝ))) ^ (g - 1) *
          ∑ σ ∈ Verlinde.levelWeights C k, sineTerm C k (g - 1) σ : ℝ) : ℂ) := by
  rw [Verlinde.LevelWeights.number_eq_sum, mul_sum, Complex.ofReal_sum,
    ← Finset.sum_coe_sort (Verlinde.levelWeights C k)]
  refine sum_congr rfl fun σ _ => ?_
  have hpos := Verlinde.LevelWeights.projectorTrace_pos C k σ.2
  have hdom := (mem_levelWeights_iff_sum.1 σ.2).2.2.1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [add_comm 1 m, pow_succ', ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hpos.ne'),
    one_mul, Nat.add_sub_cancel, ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.ofReal_inj]
  rw [Verlinde.projectorTrace, sineTerm, finprod_mem_eq_finite_toFinset_prod _ hC.finite_positiveRoots,
    finprod_mem_eq_finite_toFinset_prod _ hC.finite_positiveRoots, inv_div, div_pow, div_eq_mul_inv,
    ← prod_pow, ← prod_inv_distrib]
  refine congrArg₂ (· * ·) rfl (prod_congr rfl fun β _ => ?_)
  rw [rootValue_shiftedPoint_natCoord hdom, ← pow_mul]
  congr 4
  rw [mul_div_assoc', div_div]

include hC hI in
/-- **The leading term of the Verlinde numbers.**  For `g ≥ 2` the Verlinde number of level `k`
is `A k ^ n + O(k ^ (n - 1))` with `n = (g - 1) (r + 2 N)`. -/
theorem exists_norm_number_sub_le {g : ℕ} (hg : 2 ≤ g) :
    ∃ c : ℝ, ∀ k : ℕ, 1 ≤ k →
      ‖Verlinde.number C k g -
          ((leadingCoeff C g *
            (k : ℝ) ^ ((g - 1) * (Fintype.card I + 2 * C.positiveRoots.ncard)) : ℝ) : ℂ)‖ ≤
        c * (k : ℝ) ^ ((g - 1) * (Fintype.card I + 2 * C.positiveRoots.ncard) - 1) := by
  classical
  set p := g - 1 with hpdef
  have hp : 1 ≤ p := by omega
  set S := hC.finite_positiveRoots.toFinset
  have hN : C.positiveRoots.ncard = S.card :=
    Set.ncard_eq_toFinset_card _ hC.finite_positiveRoots
  set N := S.card
  have hN1 : 1 ≤ N := Finset.card_pos.2
    ⟨Pi.single hI.1.some 1, single_mem_positiveRoots hC hI.1.some⟩
  set L := ∑' n, limitTerm C p n
  set W := ∏ i, (C.rootNorm C.highestRoot : ℝ) / (2 * (C.d i : ℝ))
  set D := (C.cartan.det : ℝ) * W
  set T := (2 * π) ^ (2 * p)
  have hT : 0 < T := by positivity
  choose a ha hsp using fun o : {o : Option I // IsSpecialVertex C o} =>
    exists_abs_sum_fibre_sub_le hC hI o.2 hp
  choose b hb hns using fun o : {o : Option I // ¬IsSpecialVertex C o} =>
    exists_abs_sum_fibre_le hC hI o.2 hp
  have hcard : (Fintype.card {o : Option I // IsSpecialVertex C o} : ℝ) =
      1 + ({j | C.highestRoot j = 1}).ncard := by
    have h : Fintype.card {o : Option I // IsSpecialVertex C o} =
        Fintype.card (Option {j // C.highestRoot j = 1}) := Fintype.card_congr
      { toFun := fun o => match o with
          | ⟨none, _⟩ => none
          | ⟨some j, h⟩ => some ⟨j, h j rfl⟩
        invFun := fun o => match o with
          | none => ⟨none, fun j h => nomatch h⟩
          | some j => ⟨some j.1, fun i h => Option.some.inj h ▸ j.2⟩
        left_inv := fun o => by rcases o with ⟨_ | j, h⟩ <;> rfl
        right_inv := fun o => by cases o <;> rfl }
    rw [h, Fintype.card_option, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    push_cast
    rw [add_comm]
    rfl
  rw [hN]
  set n := p * (Fintype.card I + 2 * N)
  have hn1 : 1 ≤ n := one_le_mul hp (by omega)
  set A := leadingCoeff C g
  have hA : A = D ^ p * (1 + ({j | C.highestRoot j = 1}).ncard) / T ^ N * L := by
    simp only [A, leadingCoeff, hN]
    rfl
  set c₀ := |D ^ p| * ((∑ o, a o) / T ^ N + ∑ o, b o) with hc₀
  set h := (C.dualCoxeterNumber : ℝ)
  refine ⟨(c₀ + |A| * (n * h)) * (1 + h) ^ (n - 1), fun k hk => ?_⟩
  set K := (k : ℝ) + C.dualCoxeterNumber with hKdef
  have hh : 0 ≤ h := Nat.cast_nonneg _
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hK1 : 1 ≤ K := le_add_of_le_of_nonneg hk' hh
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  set X := (K / (2 * π)) ^ (2 * p)
  have hX : X ^ N = (K ^ (2 * p)) ^ N / T ^ N := by
    simp only [X, T, div_pow]
  set S₀ := ∑ σ ∈ Verlinde.levelWeights C k, sineTerm C k p σ
  have hsum : |S₀ - Fintype.card {o : Option I // IsSpecialVertex C o} * (X ^ N * L)| ≤
      (∑ o, a o) * X ^ N / K + (∑ o, b o) * (K ^ (2 * p)) ^ (N - 1) := by
    have hfib : S₀ = (∑ o : {o : Option I // IsSpecialVertex C o},
          ∑ σ ∈ vertexFibre C k o, sineTerm C k p σ) +
        ∑ o : {o : Option I // ¬IsSpecialVertex C o},
          ∑ σ ∈ vertexFibre C k o, sineTerm C k p σ := by
      rw [Fintype.sum_subtype_add_sum_subtype (IsSpecialVertex C)
        fun o => ∑ σ ∈ vertexFibre C k o, sineTerm C k p σ]
      exact (sum_fiberwise _ _ _).symm
    rw [hfib, add_sub_right_comm, sum_mul, sum_mul, sum_div, ← nsmul_eq_mul,
      ← Finset.card_univ, ← sum_const, ← sum_sub_distrib]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun o _ => hsp o k))
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun o _ => hns o k)))
  have hpow : K ^ (n - 1) * K = K ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn1]
  have hKn : (K ^ Fintype.card I) ^ p * (K ^ (2 * p)) ^ N = K ^ n := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    simp only [n]
    ring
  have hKn' : (K ^ Fintype.card I) ^ p * (K ^ (2 * p)) ^ (N - 1) ≤ K ^ (n - 1) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    refine pow_le_pow_right₀ hK1 ?_
    obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_le hN1
    simp only [n, hM, Nat.add_sub_cancel_left]
    have : p * (Fintype.card I + 2 * (1 + M)) = Fintype.card I * p + 2 * p * M + 2 * p := by ring
    omega
  set P := (K ^ Fintype.card I * (C.cartan.det : ℝ) * W) ^ p
  have hP : P = (K ^ Fintype.card I) ^ p * D ^ p := by
    simp only [P, D]
    rw [← mul_pow, mul_assoc]
  have hmain : |P * S₀ - A * K ^ n| ≤ c₀ * K ^ (n - 1) := by
    have hAK : A * K ^ n =
        P * (Fintype.card {o : Option I // IsSpecialVertex C o} * (X ^ N * L)) := by
      rw [hA, hP, hcard, hX, ← hKn]
      ring
    rw [hAK, ← mul_sub, abs_mul, hP, abs_mul, abs_of_pos (by positivity : 0 < (K ^ Fintype.card I) ^ p)]
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
    rw [mul_add, hc₀, mul_add, add_mul]
    refine add_le_add (le_of_eq ?_) ?_
    · rw [(eq_div_iff hK0.ne').2 hpow, hX, ← hKn]
      ring
    · calc (K ^ Fintype.card I) ^ p * |D ^ p| * ((∑ o, b o) * (K ^ (2 * p)) ^ (N - 1))
          = |D ^ p| * (∑ o, b o) * ((K ^ Fintype.card I) ^ p * (K ^ (2 * p)) ^ (N - 1)) := by ring
        _ ≤ |D ^ p| * (∑ o, b o) * K ^ (n - 1) := mul_le_mul_of_nonneg_left hKn'
            (mul_nonneg (abs_nonneg _) (sum_nonneg fun o _ => hb o))
  have hshift : |A * K ^ n - A * (k : ℝ) ^ n| ≤ |A| * (n * h) * K ^ (n - 1) := by
    have hkK : (k : ℝ) ≤ K := le_add_of_nonneg_right hh
    rw [← mul_sub, abs_mul, mul_assoc |A|,
      abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (by linarith) hkK n))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg A)
    have hgeom := geom_sum₂_mul K (k : ℝ) n
    rw [← hgeom, show K - (k : ℝ) = h from add_sub_cancel_left _ _,
      mul_right_comm (n : ℝ) h]
    refine mul_le_mul_of_nonneg_right ?_ hh
    calc ∑ i ∈ range n, K ^ i * (k : ℝ) ^ (n - 1 - i)
        ≤ ∑ i ∈ range n, K ^ i * K ^ (n - 1 - i) := by gcongr
      _ = ∑ _i ∈ range n, K ^ (n - 1) := sum_congr rfl fun i hi => by
          rw [← pow_add]
          congr 1
          have := mem_range.1 hi
          omega
      _ = (n : ℝ) * K ^ (n - 1) := by simp
  have hKk : K ^ (n - 1) ≤ (1 + h) ^ (n - 1) * (k : ℝ) ^ (n - 1) := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ hK0.le ?_ _
    rw [hKdef]
    nlinarith
  have hc0 : 0 ≤ c₀ + |A| * (n * h) := by
    have := fun o => ha o
    have h1 : 0 ≤ ∑ o, a o := sum_nonneg fun o _ => ha o
    have h2 : 0 ≤ ∑ o, b o := sum_nonneg fun o _ => hb o
    positivity
  rw [number_eq_sum_sineTerm hC (by omega) k, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  calc |P * S₀ - A * (k : ℝ) ^ n| ≤ |P * S₀ - A * K ^ n| + |A * K ^ n - A * (k : ℝ) ^ n| :=
        abs_sub_le _ _ _
    _ ≤ (c₀ + |A| * (n * h)) * K ^ (n - 1) := by rw [add_mul]; exact add_le_add hmain hshift
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hKk hc0

include hC hI in
/-- The leading coefficient is positive. -/
theorem leadingCoeff_pos {g : ℕ} (hg : 2 ≤ g) : 0 < leadingCoeff C g := by
  have hlim : 0 < ∑' n, limitTerm C (g - 1) n := by
    refine (summable_limitTerm hC hI (by omega)).tsum_pos (fun n => ?_) 0 ?_
    all_goals rw [limitTerm, finprod_mem_eq_finite_toFinset_prod _ hC.finite_positiveRoots]
    · exact prod_nonneg fun β _ => inv_nonneg.2 ((even_two_mul _).pow_nonneg _)
    · exact prod_pos fun β hβ => inv_pos.2 (pow_pos
        (rootValue_shiftedPoint_pos hC hI 0 (hC.finite_positiveRoots.mem_toFinset.1 hβ)) _)
  have hdet : (0 : ℝ) < C.cartan.det := Int.cast_pos.2 hC.det_cartan_pos
  have hW : 0 < ∏ i, (C.rootNorm C.highestRoot : ℝ) / (2 * (C.d i : ℝ)) :=
    prod_pos fun i _ => div_pos
      (Int.cast_pos.2 (C.rootNorm_pos_of_mem_roots (hC.isGreatest_highestRoot hI).1))
      (mul_pos two_pos (Nat.cast_pos.2 (C.d_pos i)))
  simp only [leadingCoeff]
  positivity

end WittenVolume
