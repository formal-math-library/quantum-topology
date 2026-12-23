/-
The curvature of the twisted connection on tensors.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Regular
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.SeriesFamilies
import Canon.Lemmas.ConformalBlock.Sugawara.Virasoro

/-!
# The curvature of the connection

Along a motion `a` a family of forms with one pole changes by `-d (a C)` and a combination of the
forms which keeps the principal parts.  Read on the diagonal this gives the change of the series
of the projective connection.  For two motions the central term of the commutator of the Sugawara
operators is then cancelled, so the curvature of the connection is the operator of the bracket of
the motions.  Only the forms with one pole enter: no symmetry of their coefficients is used.

## Main definitions

* `FarTopology.ConformalBlocks.Connection.secondKindVariation`: the change of a form with one pole.

## Main results

* `FarTopology.ConformalBlocks.Connection.scalarCurvature_eq_zero`: the central terms cancel.
* `FarTopology.ConformalBlocks.motionOperator_commutator`: the commutator of two motions.
* `FarTopology.ConformalBlocks.connectionOperator_curvature`: the curvature.
-/

open HahnSeries
open CFT.InsertionData (powerTuples)

noncomputable section

namespace FarTopology.ConformalBlocks.Connection

/-- A sum over an interval about zero by pairs of opposite numbers. -/
theorem sum_Icc_eq_pairs (F : ℤ → ℂ) : ∀ L : ℕ, ∑ k ∈ Finset.Icc (-(L : ℤ)) L, F k =
    F 0 + ∑ n ∈ Finset.range L, (F ((n : ℤ) + 1) + F (-((n : ℤ) + 1)))
  | 0 => by simp
  | L + 1 => by
    have h : Finset.Icc (-((L : ℤ) + 1)) ((L : ℤ) + 1) =
        insert ((L : ℤ) + 1) (insert (-((L : ℤ) + 1)) (Finset.Icc (-(L : ℤ)) L)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [Nat.cast_succ, h,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), sum_Icc_eq_pairs F L,
      Finset.sum_range_succ]
    ring

/-- A double sum along the diagonals, for a factor which vanishes from `L` on. -/
theorem sum_range_sum_range_diag {L : ℕ} (g : ℕ → ℕ → ℂ) (f : ℕ → ℂ)
    (hf : ∀ k, L ≤ k → f k = 0) :
    ∑ m ∈ Finset.range L, ∑ n ∈ Finset.range L, g m n * f (m + n) =
      ∑ k ∈ Finset.range L, (∑ m ∈ Finset.range (k + 1), g m (k - m)) * f k := by
  simp only [Finset.sum_mul]
  rw [← Finset.sum_product', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun q _ _ => ⟨q.1 + q.2, q.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨m, n⟩ - hne
    have hlt : m + n < L := by
      by_contra hc
      exact hne (by rw [hf _ (by omega), mul_zero])
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · rintro ⟨m, n⟩ - - ⟨m', n'⟩ - - e
    simp only [Sigma.mk.injEq, heq_eq_eq] at e
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨k, m⟩ hq hne
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨(m, k - m), by simp only [Finset.mem_product, Finset.mem_range]; omega, ?_, ?_⟩
    · rwa [show m + (k - m) = k by omega]
    · simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
      exact Nat.add_sub_cancel' (Nat.lt_succ_iff.1 hq.2)
  · rintro ⟨m, n⟩ - -
    rw [show m + n - m = n by omega]

/-- The sum whose sixth is the binomial coefficient of the third derivative. -/
theorem sum_succ_mul_sub (K : ℕ) (c : ℂ) :
    6 * ∑ m ∈ Finset.range K, ((m : ℂ) + 1) * (c - m) = K * (K + 1) * (3 * c - 2 * K + 2) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- **The residue against a series read on the diagonal of a table.** -/
theorem coeff_mul_eq_sum_table {s u : LaurentSeries ℂ} {L : ℕ} {G : ℕ → ℤ → ℂ}
    (hs : ∀ k < 0, s.coeff k = 0) (hu : ∀ k : ℤ, k < -(L : ℤ) → u.coeff k = 0)
    (hG : ∀ k : ℕ, s.coeff (k : ℤ) =
      6 * ∑ m ∈ Finset.range (k + 1), ((m : ℂ) + 1) * G m ((k : ℤ) - m)) :
    (s * u).coeff (-1) = 6 * ∑ m ∈ Finset.range L, ∑ n ∈ Finset.range L,
      ((m : ℂ) + 1) * G m n * u.coeff (-1 - ((m : ℤ) + n)) := by
  have h := sum_range_sum_range_diag (L := L) (fun m n => ((m : ℂ) + 1) * G m n)
    (fun k => u.coeff (-1 - (k : ℤ))) fun k hk => hu _ (by omega)
  simp only [Nat.cast_add] at h
  rw [h, IsSeriesFamily.coeff_mul_eq_sum hs hu, Finset.mul_sum,
    show (-1 : ℤ) - -(L : ℤ) = (L : ℤ) - 1 by ring,
    show Finset.Icc (0 : ℤ) ((L : ℤ) - 1) = (Finset.range L).map Nat.castEmbedding by
      ext q
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
      constructor
      · exact fun hq => ⟨q.toNat, by omega, by omega⟩
      · rintro ⟨p, hp, rfl⟩
        omega,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.castEmbedding_apply, hG, mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Nat.cast_sub (by have := Finset.mem_range.1 hm; omega : m ≤ k)]

/-- The kernel of the change of the diagonal from one coefficient of a form. -/
def diagonalKernel (L : ℕ) (x y : LaurentSeries ℂ) (u v : ℕ) : ℂ :=
  ∑ n ∈ Finset.range L,
    ((n : ℂ) + 1) * (x.coeff ((n : ℤ) + 1 - v) * y.coeff (-1 - ((u : ℤ) + n)))

/-- The antisymmetric part of the kernel is a coefficient of a product. -/
theorem diagonalKernel_sub {L M : ℕ} {x y : LaurentSeries ℂ}
    (hx : ∀ k : ℤ, k < -(M : ℤ) → x.coeff k = 0) (hy : ∀ k : ℤ, k < -(M : ℤ) → y.coeff k = 0)
    (p q : ℕ) (hL : M ≤ L) :
    diagonalKernel L x y q p - diagonalKernel L y x p q =
      (LaurentSeries.eulerDerivation ℂ x * y).coeff (-((p : ℤ) + q)) +
        p * (x * y).coeff (-((p : ℤ) + q)) := by
  have hEx : ∀ k : ℤ, k < -(M : ℤ) → (LaurentSeries.eulerDerivation ℂ x).coeff k = 0 :=
    fun k hk => by rw [LaurentSeries.coeff_eulerDerivation, hx k hk, mul_zero]
  set c : ℤ := -((p : ℤ) + q) with hc
  have e : diagonalKernel L x y q p - diagonalKernel L y x p q =
      ∑ k ∈ Finset.Icc (-(L : ℤ)) L,
        (k : ℂ) * (x.coeff (k - p) * y.coeff (c - (k - p))) := by
    rw [sum_Icc_eq_pairs, Int.cast_zero, zero_mul, zero_add, diagonalKernel, diagonalKernel,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show c - ((n : ℤ) + 1 - p) = -1 - ((q : ℤ) + n) by ring,
      show c - (-((n : ℤ) + 1) - p) = (n : ℤ) + 1 - q by ring,
      show -((n : ℤ) + 1) - p = -1 - ((p : ℤ) + n) by ring]
    push_cast
    ring
  rw [e, IsSeriesFamily.coeff_mul_eq_sum hEx hy, IsSeriesFamily.coeff_mul_eq_sum hx hy,
    Finset.mul_sum, ← Finset.sum_add_distrib, eq_comm]
  refine Finset.sum_bij_ne_zero (fun j _ _ => j + p) ?_ (fun j _ _ j' _ _ h => by omega) ?_ ?_
  · intro j hj _
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro k hk hne
    refine ⟨k - p, ?_, ?_, by ring⟩
    · simp only [Finset.mem_Icc]
      by_contra hmem
      rcases not_and_or.1 hmem with h1 | h1
      · exact hne (by rw [hx (k - p) (by omega), zero_mul, mul_zero])
      · exact hne (by rw [hy (c - (k - p)) (by omega), mul_zero, mul_zero])
    · convert hne using 1
      rw [LaurentSeries.coeff_eulerDerivation]
      push_cast
      ring
  · intro j _ _
    rw [LaurentSeries.coeff_eulerDerivation, add_sub_cancel_right]
    push_cast
    ring

/-- The central form in the coefficients of the series. -/
theorem virasoroForm_eq_sum {x y : LaurentSeries ℂ} {L M : ℕ}
    (hx : ∀ k : ℤ, k < -(M : ℤ) → x.coeff k = 0) (hy : ∀ k : ℤ, k < -(M : ℤ) → y.coeff k = 0)
    (hL : M + 1 ≤ L) :
    LaurentSeries.virasoroForm (single (-1 : ℤ) (1 : ℂ) * x) (single (-1 : ℤ) (1 : ℂ) * y) =
      ∑ k ∈ Finset.Icc (-(L : ℤ)) L,
        ((k : ℂ) ^ 3 - k) * (x.coeff (k + 1) * y.coeff (1 - k)) := by
  have hshift : ∀ (z : LaurentSeries ℂ) (k : ℤ),
      (single (-1 : ℤ) (1 : ℂ) * z).coeff k = z.coeff (k + 1) := fun z k => by
    have h := coeff_single_mul_add (r := (1 : ℂ)) (b := (-1 : ℤ)) (a := k + 1) (x := z)
    rwa [add_neg_cancel_right, one_mul] at h
  show ((LaurentSeries.eulerDerivation ℂ (LaurentSeries.eulerDerivation ℂ
      (LaurentSeries.eulerDerivation ℂ (single (-1 : ℤ) (1 : ℂ) * x))) -
    LaurentSeries.eulerDerivation ℂ (single (-1 : ℤ) (1 : ℂ) * x)) *
      (single (-1 : ℤ) (1 : ℂ) * y)).coeff 0 = _
  rw [IsSeriesFamily.coeff_mul_eq_sum (a := -(M : ℤ) - 1) (b := -(M : ℤ) - 1)
    (fun k hk => by
      rw [coeff_sub, LaurentSeries.coeff_eulerDerivation, LaurentSeries.coeff_eulerDerivation,
        LaurentSeries.coeff_eulerDerivation, hshift, hx _ (by omega)]
      simp)
    (fun k hk => by rw [hshift, hy _ (by omega)])]
  refine (Finset.sum_subset (fun k hk => ?_) fun k _ hk => ?_).trans
    (Finset.sum_congr rfl fun k _ => ?_)
  · simp only [Finset.mem_Icc] at hk ⊢
    omega
  · simp only [coeff_sub, LaurentSeries.coeff_eulerDerivation, hshift]
    simp only [Finset.mem_Icc] at hk
    rcases not_and_or.1 hk with h1 | h1
    · rw [hx (k + 1) (by omega)]
      ring
    · rw [hy (0 - k + 1) (by omega)]
      ring
  · simp only [coeff_sub, LaurentSeries.coeff_eulerDerivation, hshift]
    rw [show (0 : ℤ) - k + 1 = 1 - k by ring]
    ring

/-- **The third derivative from the double pole.** -/
theorem sum_polar_sub_eq_virasoroForm {x y : LaurentSeries ℂ} {L M : ℕ}
    (hx : ∀ k : ℤ, k < -(M : ℤ) → x.coeff k = 0) (hy : ∀ k : ℤ, k < -(M : ℤ) → y.coeff k = 0)
    (hL : M + 2 ≤ L) :
    6 * (∑ m ∈ Finset.range L, ∑ n ∈ Finset.range L, ((m : ℂ) + 1) * ((n : ℂ) + 1) *
          (x.coeff ((m : ℤ) + n + 3) * y.coeff (-1 - ((m : ℤ) + n))) -
        ∑ m ∈ Finset.range L, ∑ n ∈ Finset.range L, ((m : ℂ) + 1) * ((n : ℂ) + 1) *
          (y.coeff ((m : ℤ) + n + 3) * x.coeff (-1 - ((m : ℤ) + n)))) =
      LaurentSeries.virasoroForm (single (-1 : ℤ) (1 : ℂ) * x) (single (-1 : ℤ) (1 : ℂ) * y) := by
  have hd : ∀ {z w : LaurentSeries ℂ}, (∀ k : ℤ, k < -(M : ℤ) → w.coeff k = 0) →
      6 * ∑ m ∈ Finset.range L, ∑ n ∈ Finset.range L, ((m : ℂ) + 1) * ((n : ℂ) + 1) *
          (z.coeff ((m : ℤ) + n + 3) * w.coeff (-1 - ((m : ℤ) + n))) =
        ∑ k ∈ Finset.range L, ((k : ℂ) + 1) * (k + 2) * (k + 3) *
          (z.coeff ((k : ℤ) + 3) * w.coeff (-1 - (k : ℤ))) := by
    intro z w hw
    have h := sum_range_sum_range_diag (L := L) (fun m n => ((m : ℂ) + 1) * ((n : ℂ) + 1))
      (fun k => z.coeff ((k : ℤ) + 3) * w.coeff (-1 - (k : ℤ)))
      fun k hk => by rw [hw (-1 - (k : ℤ)) (by omega), mul_zero]
    simp only [Nat.cast_add] at h
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc]
    congr 1
    have h6 := sum_succ_mul_sub (k + 1) ((k : ℂ) + 1)
    rw [show ∑ m ∈ Finset.range (k + 1), ((m : ℂ) + 1) * (((k - m : ℕ) : ℂ) + 1) =
      ∑ m ∈ Finset.range (k + 1), ((m : ℂ) + 1) * ((k : ℂ) + 1 - m) from
        Finset.sum_congr rfl fun m hm => by
          rw [Nat.cast_sub (by have := Finset.mem_range.1 hm; omega : m ≤ k)]
          ring, h6]
    push_cast
    ring
  rw [mul_sub, hd hy, hd hx, virasoroForm_eq_sum (L := L + 1) hx hy (by omega), sum_Icc_eq_pairs,
    ← Finset.sum_sub_distrib, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_add, Int.cast_zero, Int.cast_neg, Int.cast_one]
  ring_nf
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring_nf

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The change along the motion `a` of the form `C i m`: `-d (a C)` and the combination of the
forms which keeps the principal parts.  The bound `-M` is one for the orders of `a`. -/
def secondKindVariation (a : ι → LaurentSeries ℂ) (M : ℕ)
    (C : ι → ℕ → ι → LaurentSeries ℂ) (i : ι) (m : ℕ) : ι → LaurentSeries ℂ :=
  -differential (a * C i m) - ∑ j, ∑ r ∈ Finset.range (M + m + 2),
    ((r + 1 : ℂ) * (a j * C i m j).coeff (-(r + 1 : ℤ))) • C j r

omit [Fintype ι] [DecidableEq ι] in
/-- The coefficients of a derivative. -/
theorem coeff_differential (f : ι → LaurentSeries ℂ) (j : ι) (n : ℤ) :
    (differential f j).coeff n = ((n + 1 : ℤ) : ℂ) * (f j).coeff (n + 1) := by
  have h := coeff_single_mul_add (r := (1 : ℂ)) (b := (-1 : ℤ)) (a := n + 1)
    (x := LaurentSeries.eulerDerivation ℂ (f j))
  rw [add_neg_cancel_right, one_mul, LaurentSeries.coeff_eulerDerivation] at h
  exact h

/-- **The central terms cancel.**  If `σa` and `σb` are read on the diagonal from the changes of
the forms as `σ` is from the forms, the central form of two motions, their residues against these
and the residue of the bracket against `σ` add up to zero. -/
theorem scalarCurvature_eq_zero {a b : ι → LaurentSeries ℂ}
    {C : ι → ℕ → ι → LaurentSeries ℂ}
    (hC : ∀ i m j, ∀ n : ℤ, n < 0 →
      (C i m j).coeff n = if j = i ∧ n = -((m : ℤ) + 2) then 1 else 0)
    {σ σa σb : ι → LaurentSeries ℂ} (hσ0 : σ ∈ powerTuples ι) (hσa0 : σa ∈ powerTuples ι)
    (hσb0 : σb ∈ powerTuples ι)
    (hσ : ∀ j (k : ℕ), (σ j).coeff (k : ℤ) =
      6 * ∑ m ∈ Finset.range (k + 1), (m + 1 : ℂ) * (C j m j).coeff ((k : ℤ) - m))
    {M : ℕ} (ha : ∀ j, ∀ n : ℤ, n < -(M : ℤ) → (a j).coeff n = 0)
    (hb : ∀ j, ∀ n : ℤ, n < -(M : ℤ) → (b j).coeff n = 0)
    (hσa : ∀ j (k : ℕ), (σa j).coeff (k : ℤ) = 6 * ∑ m ∈ Finset.range (k + 1),
      (m + 1 : ℂ) * (secondKindVariation a M C j m j).coeff ((k : ℤ) - m))
    (hσb : ∀ j (k : ℕ), (σb j).coeff (k : ℤ) = 6 * ∑ m ∈ Finset.range (k + 1),
      (m + 1 : ℂ) * (secondKindVariation b M C j m j).coeff ((k : ℤ) - m)) :
    ∑ i, LaurentSeries.virasoroForm (single (-1 : ℤ) (1 : ℂ) * a i)
          (single (-1 : ℤ) (1 : ℂ) * b i) +
        residueSum σa b - residueSum σb a +
        residueSum σ (b * differential a - a * differential b) = 0 := by
  set L : ℕ := 2 * M + 2 with hL
  -- the regular parts
  set R : ι → ℕ → ι → LaurentSeries ℂ :=
    fun i m j => C i m j - monomialAt i (-((m : ℤ) + 2)) j with hR
  have hR0 : ∀ i m j, ∀ n < 0, (R i m j).coeff n = 0 := fun i m j n hn => by
    simp only [hR, coeff_sub, hC i m j n hn, monomialAt]
    rcases eq_or_ne j i with rfl | hj
    · rw [Pi.single_eq_same, coeff_single]
      by_cases hn' : n = -((m : ℤ) + 2) <;> simp [hn']
    · simp [hj]
  have hCR : ∀ i m j, ∀ n, 0 ≤ n → (C i m j).coeff n = (R i m j).coeff n := fun i m j n hn => by
    have : (monomialAt i (-((m : ℤ) + 2)) j).coeff n = 0 := by
      rcases eq_or_ne j i with rfl | hj
      · rw [monomialAt, Pi.single_eq_same, coeff_single_of_ne (by omega)]
      · simp [monomialAt, hj]
    simp only [hR, coeff_sub, this, sub_zero]
  have hxC : ∀ (x : ι → LaurentSeries ℂ) i m j (n : ℤ), (x j * C i m j).coeff n =
      (if j = i then (x j).coeff (n + m + 2) else 0) + (x j * R i m j).coeff n := by
    intro x i m j n
    rw [show C i m j = monomialAt i (-((m : ℤ) + 2)) j + R i m j by simp [hR], mul_add, coeff_add]
    congr 1
    rcases eq_or_ne j i with rfl | hj
    · have h := coeff_single_mul_add (r := (1 : ℂ)) (b := -((m : ℤ) + 2)) (a := n + m + 2)
        (x := x j)
      rw [one_mul, show n + m + 2 + -((m : ℤ) + 2) = n by ring] at h
      rw [if_pos rfl, monomialAt, Pi.single_eq_same, mul_comm, h]
    · simp [monomialAt, hj]
  have hxR : ∀ {x : ι → LaurentSeries ℂ}, (∀ j, ∀ n : ℤ, n < -(M : ℤ) → (x j).coeff n = 0) →
      ∀ i m j (n : ℤ), n + M < L → (x j * R i m j).coeff n =
        ∑ p ∈ Finset.range L, (R i m j).coeff (p : ℤ) * (x j).coeff (n - p) := by
    intro x hx i m j n hn
    rw [mul_comm, IsSeriesFamily.coeff_mul_eq_sum (hR0 i m j) (hx j)]
    refine Finset.sum_bij_ne_zero (fun q _ _ => q.toNat) ?_ ?_ ?_ ?_
    · intro q hq _
      simp only [Finset.mem_Icc, Finset.mem_range] at hq ⊢
      omega
    · intro q hq _ q' hq' _ h
      simp only [Finset.mem_Icc] at hq hq'
      omega
    · intro p hp hne
      refine ⟨p, ?_, hne, by simp⟩
      simp only [Finset.mem_Icc]
      by_contra hmem
      exact hne (by rw [hx j (n - p) (by omega), mul_zero])
    · intro q hq _
      rw [Int.toNat_of_nonneg (Finset.mem_Icc.1 hq).1]
  -- the residue of the change of `σ`, in three sums
  set T1 : LaurentSeries ℂ → LaurentSeries ℂ → ℂ := fun x y =>
    ∑ m ∈ Finset.range L, ∑ n ∈ Finset.range L, ((m : ℂ) + 1) * ((n : ℂ) + 1) *
      (x.coeff ((m : ℤ) + n + 3) * y.coeff (-1 - ((m : ℤ) + n))) with hT1
  set Tlin : ι → LaurentSeries ℂ → LaurentSeries ℂ → ℂ := fun i x y =>
    ∑ q ∈ Finset.range L, ∑ p ∈ Finset.range L, ((q : ℂ) + 1) * (R i q i).coeff (p : ℤ) *
      (diagonalKernel L x y q p + diagonalKernel L x y p q) with hTlin
  set W : (ι → LaurentSeries ℂ) → ι → ℕ → ι → ℕ → ℂ := fun x i m j r =>
    ((r : ℂ) + 1) * ∑ q ∈ Finset.range L,
      (R i m j).coeff (q : ℤ) * (x j).coeff (-((r : ℤ) + 1 + q)) with hW
  set Q : (ι → LaurentSeries ℂ) → (ι → LaurentSeries ℂ) → ℂ := fun x y =>
    ∑ i, ∑ m ∈ Finset.range L, ∑ n ∈ Finset.range L, ∑ j, ∑ r ∈ Finset.range L,
      ((m : ℂ) + 1) * (y i).coeff (-((m : ℤ) + 1 + n)) * (W x i m j r * (R j r i).coeff (n : ℤ))
    with hQ
  have hchange : ∀ (x y : ι → LaurentSeries ℂ), (∀ j, ∀ n : ℤ, n < -(M : ℤ) → (x j).coeff n = 0) →
      (∀ j, ∀ n : ℤ, n < -(M : ℤ) → (y j).coeff n = 0) → ∀ (s : ι → LaurentSeries ℂ),
      s ∈ powerTuples ι → (∀ j (k : ℕ), (s j).coeff (k : ℤ) = 6 * ∑ m ∈ Finset.range (k + 1),
        (m + 1 : ℂ) * (secondKindVariation x M C j m j).coeff ((k : ℤ) - m)) →
      residueSum s y = -6 * ((∑ i, T1 (x i) (y i)) + (∑ i, Tlin i (x i) (y i)) + Q x y) := by
    intro x y hx hy s hs0 hs
    simp only [hQ, hT1, hTlin, residueSum_apply]
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_mul_eq_sum_table (L := L) (hs0 i) (fun k hk => hy i k (by omega)) (hs i)
      (G := fun m k => (secondKindVariation x M C i m i).coeff k)]
    have hterm : ∀ m n : ℕ, ((m : ℂ) + 1) * (secondKindVariation x M C i m i).coeff (n : ℤ) *
        (y i).coeff (-1 - ((m : ℤ) + n)) =
        -(((m : ℂ) + 1) * ((n : ℂ) + 1) *
            ((x i).coeff ((m : ℤ) + n + 3) * (y i).coeff (-1 - ((m : ℤ) + n))) +
          (∑ p ∈ Finset.range L, ((m : ℂ) + 1) * (R i m i).coeff (p : ℤ) * (((n : ℂ) + 1) *
            ((x i).coeff ((n : ℤ) + 1 - p) * (y i).coeff (-1 - ((m : ℤ) + n))))) +
          (∑ r ∈ Finset.range L, ((r : ℂ) + 1) * (R i r i).coeff (n : ℤ) * (((m : ℂ) + 1) *
            ((x i).coeff ((m : ℤ) + 1 - r) * (y i).coeff (-1 - ((n : ℤ) + m))))) +
          ∑ j, ∑ r ∈ Finset.range L, ((m : ℂ) + 1) * (y i).coeff (-((m : ℤ) + 1 + n)) *
            (W x i m j r * (R j r i).coeff (n : ℤ))) := by
      intro m n
      rw [show -1 - ((n : ℤ) + m) = -1 - ((m : ℤ) + n) by ring,
        show -((m : ℤ) + 1 + n) = -1 - ((m : ℤ) + n) by ring]
      by_cases hy0 : (y i).coeff (-1 - ((m : ℤ) + n)) = 0
      · simp [hy0]
      have hmn : m + n < M := by
        by_contra hc
        exact hy0 (hy i _ (by omega))
      have hpolar : ∀ j, ∑ r ∈ Finset.range (M + m + 2),
          ((r + 1 : ℂ) * (x j * C i m j).coeff (-(r + 1 : ℤ))) * (C j r i).coeff (n : ℤ) =
          (if j = i then ∑ r ∈ Finset.range L,
            ((r : ℂ) + 1) * (x i).coeff ((m : ℤ) + 1 - r) * (R i r i).coeff (n : ℤ) else 0) +
          ∑ r ∈ Finset.range L, W x i m j r * (R j r i).coeff (n : ℤ) := by
        intro j
        have hcongr : ∀ r : ℕ,
            ((r + 1 : ℂ) * (x j * C i m j).coeff (-(r + 1 : ℤ))) * (C j r i).coeff (n : ℤ) =
            (if j = i then ((r : ℂ) + 1) * (x i).coeff ((m : ℤ) + 1 - r) * (R i r i).coeff (n : ℤ)
              else 0) + W x i m j r * (R j r i).coeff (n : ℤ) := fun r => by
          rw [hxC, hxR hx i m j _ (by omega), hCR j r i _ (Int.natCast_nonneg n)]
          simp only [hW]
          rw [show -((r : ℤ) + 1) + m + 2 = (m : ℤ) + 1 - r by ring]
          simp only [show ∀ q : ℕ, -((r : ℤ) + 1) - q = -((r : ℤ) + 1 + q) from fun q => by ring]
          rcases eq_or_ne j i with rfl | hj
          · rw [if_pos rfl, if_pos rfl]
            ring
          · rw [if_neg hj, if_neg hj]
            ring
        rw [Finset.sum_congr rfl fun r _ => hcongr r, Finset.sum_subset
          (Finset.range_subset_range.2 (by omega : M + m + 2 ≤ L)) fun r _ hr => ?_,
          Finset.sum_add_distrib]
        · congr 1
          split_ifs <;> simp
        · rw [Finset.mem_range] at hr
          have hW0 : W x i m j r = 0 := by
            simp only [hW]
            rw [Finset.sum_eq_zero fun q _ => by rw [hx j _ (by omega), mul_zero], mul_zero]
          rw [hW0, zero_mul, add_zero, hx i _ (by omega)]
          split_ifs <;> simp
      have hV : (secondKindVariation x M C i m i).coeff (n : ℤ) =
          -(((n : ℂ) + 1) * (x i).coeff ((m : ℤ) + n + 3) + ((n : ℂ) + 1) *
              ∑ p ∈ Finset.range L, (R i m i).coeff (p : ℤ) * (x i).coeff ((n : ℤ) + 1 - p) +
            (∑ r ∈ Finset.range L,
              ((r : ℂ) + 1) * (x i).coeff ((m : ℤ) + 1 - r) * (R i r i).coeff (n : ℤ)) +
            ∑ j, ∑ r ∈ Finset.range L, W x i m j r * (R j r i).coeff (n : ℤ)) := by
        simp only [secondKindVariation, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply,
          Pi.smul_apply, coeff_sub, coeff_neg, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
          smul_eq_mul, coeff_differential, Pi.mul_apply]
        rw [Finset.sum_congr rfl fun j _ => hpolar j, Finset.sum_add_distrib,
          Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i), hxC, if_pos rfl,
          hxR hx i m i _ (by omega), show (n : ℤ) + 1 + m + 2 = (m : ℤ) + n + 3 by ring]
        push_cast
        ring
      rw [hV]
      rw [show ∑ p ∈ Finset.range L, ((m : ℂ) + 1) * (R i m i).coeff (p : ℤ) * (((n : ℂ) + 1) *
            ((x i).coeff ((n : ℤ) + 1 - p) * (y i).coeff (-1 - ((m : ℤ) + n)))) =
          ((m : ℂ) + 1) * ((n : ℂ) + 1) * (∑ p ∈ Finset.range L, (R i m i).coeff (p : ℤ) *
            (x i).coeff ((n : ℤ) + 1 - p)) * (y i).coeff (-1 - ((m : ℤ) + n)) by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ => by ring,
        show ∑ r ∈ Finset.range L, ((r : ℂ) + 1) * (R i r i).coeff (n : ℤ) * (((m : ℂ) + 1) *
            ((x i).coeff ((m : ℤ) + 1 - r) * (y i).coeff (-1 - ((m : ℤ) + n)))) =
          ((m : ℂ) + 1) * (∑ r ∈ Finset.range L, ((r : ℂ) + 1) *
            (x i).coeff ((m : ℤ) + 1 - r) * (R i r i).coeff (n : ℤ)) *
              (y i).coeff (-1 - ((m : ℤ) + n)) by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => by ring,
        show ∑ j, ∑ r ∈ Finset.range L, ((m : ℂ) + 1) * (y i).coeff (-1 - ((m : ℤ) + n)) *
            (W x i m j r * (R j r i).coeff (n : ℤ)) =
          ((m : ℂ) + 1) * (y i).coeff (-1 - ((m : ℤ) + n)) *
            ∑ j, ∑ r ∈ Finset.range L, W x i m j r * (R j r i).coeff (n : ℤ) by
        simp only [Finset.mul_sum]]
      ring
    have eA : (∑ m ∈ Finset.range L, ∑ n ∈ Finset.range L, ∑ p ∈ Finset.range L,
          ((m : ℂ) + 1) * (R i m i).coeff (p : ℤ) * (((n : ℂ) + 1) *
            ((x i).coeff ((n : ℤ) + 1 - p) * (y i).coeff (-1 - ((m : ℤ) + n))))) =
        ∑ q ∈ Finset.range L, ∑ p ∈ Finset.range L, ((q : ℂ) + 1) * (R i q i).coeff (p : ℤ) *
          diagonalKernel L (x i) (y i) q p := by
      simp only [diagonalKernel, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
    have eB : (∑ m ∈ Finset.range L, ∑ n ∈ Finset.range L, ∑ r ∈ Finset.range L,
          ((r : ℂ) + 1) * (R i r i).coeff (n : ℤ) * (((m : ℂ) + 1) *
            ((x i).coeff ((m : ℤ) + 1 - r) * (y i).coeff (-1 - ((n : ℤ) + m))))) =
        ∑ q ∈ Finset.range L, ∑ p ∈ Finset.range L, ((q : ℂ) + 1) * (R i q i).coeff (p : ℤ) *
          diagonalKernel L (x i) (y i) p q := by
      simp only [diagonalKernel, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun m _ => Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
    simp only [hterm, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    rw [eA, eB]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  have hQsymm : Q a b = Q b a := by
    have e : ∀ x y, Q x y = ∑ u ∈ Finset.univ ×ˢ (Finset.range L ×ˢ Finset.range L),
        ∑ v ∈ Finset.univ ×ˢ (Finset.range L ×ˢ Finset.range L),
          ((u.2.1 : ℂ) + 1) * (y u.1).coeff (-((u.2.1 : ℤ) + 1 + u.2.2)) *
            ((R u.1 u.2.1 v.1).coeff (v.2.2 : ℤ) * (R v.1 v.2.1 u.1).coeff (u.2.2 : ℤ)) *
            (((v.2.1 : ℂ) + 1) * (x v.1).coeff (-((v.2.1 : ℤ) + 1 + v.2.2))) := fun x y => by
      simp only [hQ, hW, Finset.sum_product, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
        Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
      ring
    rw [e, e, Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have hbracket : residueSum σ (b * differential a - a * differential b) =
      6 * ∑ i, ∑ q ∈ Finset.range L, ∑ p ∈ Finset.range L,
        ((q : ℂ) + 1) * (R i q i).coeff (p : ℤ) *
          ((b * differential a - a * differential b) i).coeff (-1 - ((q : ℤ) + p)) := by
    have hD : ∀ {x : ι → LaurentSeries ℂ}, (∀ j, ∀ n : ℤ, n < -(M : ℤ) → (x j).coeff n = 0) →
        ∀ j, ∀ n : ℤ, n < -(M : ℤ) - 1 → (differential x j).coeff n = 0 := fun hx j n hn => by
      rw [coeff_differential, hx j _ (by omega), mul_zero]
    rw [residueSum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_mul_eq_sum_table (L := L) (hσ0 i) (fun k hk => ?_) (hσ i)
      (G := fun m k => (C i m i).coeff k)]
    · simp only [hCR _ _ _ _ (Int.natCast_nonneg _)]
    · rw [Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, coeff_sub,
        LaurentSeries.coeff_mul_eq_zero_of_lt (hb i) (hD ha i) (by omega),
        LaurentSeries.coeff_mul_eq_zero_of_lt (ha i) (hD hb i) (by omega), sub_zero]
  have hlin : ∀ i, Tlin i (a i) (b i) - Tlin i (b i) (a i) =
      ∑ q ∈ Finset.range L, ∑ p ∈ Finset.range L, ((q : ℂ) + 1) * (R i q i).coeff (p : ℤ) *
        ((b * differential a - a * differential b) i).coeff (-1 - ((q : ℤ) + p)) := by
    intro i
    simp only [hTlin, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => congrArg _ ?_
    have h1 := diagonalKernel_sub (L := L) (ha i) (hb i) p q (by omega)
    have h2 := diagonalKernel_sub (L := L) (ha i) (hb i) q p (by omega)
    set c : ℤ := -((p : ℤ) + q) with hc
    rw [show -((q : ℤ) + p) = c by omega] at h2
    have hl := congrArg (fun z : LaurentSeries ℂ => z.coeff c)
      ((LaurentSeries.eulerDerivation ℂ).leibniz (a i) (b i))
    simp only [LaurentSeries.coeff_eulerDerivation, coeff_add, smul_eq_mul] at hl
    have hd : ∀ x y : ι → LaurentSeries ℂ, ((x * differential y) i).coeff (-1 - ((q : ℤ) + p)) =
        (x i * LaurentSeries.eulerDerivation ℂ (y i)).coeff c := fun x y => by
      show (x i * (single (-1 : ℤ) (1 : ℂ) * LaurentSeries.eulerDerivation ℂ (y i))).coeff _ = _
      have h := coeff_single_mul_add (r := (1 : ℂ)) (b := (-1 : ℤ)) (a := c)
        (x := x i * LaurentSeries.eulerDerivation ℂ (y i))
      rw [mul_left_comm, show -1 - ((q : ℤ) + p) = c + -1 by omega, h, one_mul]
    rw [Pi.sub_apply, coeff_sub, hd, hd]
    rw [mul_comm (b i) (LaurentSeries.eulerDerivation ℂ (a i))] at hl ⊢
    have hcc : (c : ℂ) = -((p : ℂ) + q) := by simp [hc]
    linear_combination h1 + h2 - hl + (a i * b i).coeff c * hcc
  have hvir : ∀ i, LaurentSeries.virasoroForm (single (-1 : ℤ) (1 : ℂ) * a i)
      (single (-1 : ℤ) (1 : ℂ) * b i) = 6 * (T1 (a i) (b i) - T1 (b i) (a i)) := fun i =>
    (sum_polar_sub_eq_virasoroForm (ha i) (hb i) (by omega)).symm
  rw [hchange a b ha hb σa hσa0 hσa, hchange b a hb ha σb hσb0 hσb, hbracket, hQsymm]
  simp only [hvir, ← hlin, mul_sub, ← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

end FarTopology.ConformalBlocks.Connection

namespace FarTopology.ConformalBlocks

open BordismB CFT LieAlgebra QuantumGroup

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S : MarkedSurface} {m : ℕ}

/-- The bracket of two series divided by the coordinate, read on the series. -/
theorem witt_single_mul (x y : LaurentSeries ℂ) :
    LaurentSeries.witt (single (-1 : ℤ) (1 : ℂ) * x) (single (-1 : ℤ) (1 : ℂ) * y) =
      single (-1 : ℤ) (1 : ℂ) * (y * (single (-1 : ℤ) (1 : ℂ) * LaurentSeries.eulerDerivation ℂ x) -
        x * (single (-1 : ℤ) (1 : ℂ) * LaurentSeries.eulerDerivation ℂ y)) := by
  simp only [LaurentSeries.witt_apply, Derivation.leibniz, smul_eq_mul,
    LaurentSeries.eulerDerivation_single, ← C_mul_eq_smul]
  ring

/-- **The commutator of the operators of two motions**: the operator of their bracket and the
central term. -/
theorem motionOperator_commutator (l : S.points → Weight N K)
    (a b : PointIndex S m → LaurentSeries ℂ) :
    motionOperator hN l a * motionOperator hN l b - motionOperator hN l b * motionOperator hN l a =
      motionOperator hN l (a * Connection.differential b - b * Connection.differential a) +
        (centralCharge N K / 12 * ∑ i, LaurentSeries.virasoroForm
          (single (-1 : ℤ) (1 : ℂ) * a i) (single (-1 : ℤ) (1 : ℂ) * b i)) • 1 := by
  classical
  have : NeZero N := ⟨by omega⟩
  have hsum : (K : ℂ) + (N : ℂ) ≠ 0 := by
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.2 (by omega)
  have hvir : ∀ (i : PointIndex S m) (p q : ℤ),
      sugawaraOperator hN (pointWeight hN l i) p * sugawaraOperator hN (pointWeight hN l i) q -
          sugawaraOperator hN (pointWeight hN l i) q * sugawaraOperator hN (pointWeight hN l i) p =
        ((p - q : ℤ) : ℂ) • sugawaraOperator hN (pointWeight hN l i) (p + q) +
          (if p + q = 0 then centralCharge N K / 12 * ((p ^ 3 - p : ℤ) : ℂ) else 0) • 1 := by
    intro i p q
    have h := (AffineLaurent.currents (slRep hN (pointWeight hN l i))
      (isSmoothModule_slRep hN _)).sugawara_virasoro SpecialLinear.traceForm_nondegenerate
        (Module.finBasis ℂ (SpecialLinear.sl (Fin N) ℂ)) (slTraceForm_isSymm N) (h := (N : ℂ))
        (slTraceForm_lieInvariant N) (SpecialLinear.sum_lie_lie_dualBasis_trace _) hsum p q
    rw [Fintype.card_fin, finrank_sl (by omega : 1 ≤ N)] at h
    exact h
  rw [motionOperator_eq_neg_tupleOperator, motionOperator_eq_neg_tupleOperator,
    motionOperator_eq_neg_tupleOperator]
  have hneg : ∀ A B : Module.End ℂ (StateSpace hN l m), -A * -B = A * B := fun A B =>
    LinearMap.ext fun v => by simp [Module.End.mul_apply]
  erw [hneg, hneg]
  rw [tupleOperator_seriesOperator_commutator
      (fun i => exists_sugawaraOperator_apply_eq_zero hN (pointWeight hN l i)) hvir]
  refine congrArg (· + _) ?_
  rw [tupleOperator_apply, tupleOperator_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_neg, ← map_neg, witt_single_mul]
  refine congrArg _ (congrArg _ ?_)
  simp only [Pi.sub_apply, Pi.mul_apply, Connection.differential, LinearMap.coe_mk, AddHom.coe_mk]
  ring

/-- **The curvature of the connection.**  For two motions with derivatives `db` of `b` along `a`
and `da` of `a` along `b`, when the central terms cancel the curvature is the operator of
`a b' - b a' + db - da`. -/
theorem connectionOperator_curvature (l : S.points → Weight N K)
    {a b da db σ σa σb : PointIndex S m → LaurentSeries ℂ}
    (hscalar : ∑ i, LaurentSeries.virasoroForm (single (-1 : ℤ) (1 : ℂ) * a i)
          (single (-1 : ℤ) (1 : ℂ) * b i) +
        Connection.residueSum σa b - Connection.residueSum σb a +
        Connection.residueSum σ
          (b * Connection.differential a - a * Connection.differential b) = 0) :
    connectionOperator hN l a σ * connectionOperator hN l b σ -
          connectionOperator hN l b σ * connectionOperator hN l a σ +
        (connectionOperator hN l db σ +
          (centralCharge N K / 12 * Connection.residueSum σa b) • 1) -
        (connectionOperator hN l da σ +
          (centralCharge N K / 12 * Connection.residueSum σb a) • 1) =
      connectionOperator hN l
        (a * Connection.differential b - b * Connection.differential a + db - da) σ := by
  have hsub : ∀ x y : PointIndex S m → LaurentSeries ℂ, motionOperator hN l (x - y) =
      motionOperator hN l x - motionOperator hN l y := fun x y => by
    classical
    simp only [motionOperator_eq_neg_tupleOperator, tupleOperator_apply, Pi.sub_apply, mul_sub,
      map_sub, Finset.sum_sub_distrib, neg_sub]
    abel
  have hadd : ∀ x y : PointIndex S m → LaurentSeries ℂ, motionOperator hN l (x + y) =
      motionOperator hN l x + motionOperator hN l y := fun x y => by
    classical
    simp only [motionOperator_eq_neg_tupleOperator, tupleOperator_apply, Pi.add_apply, mul_add,
      map_add, Finset.sum_add_distrib, neg_add]
  have hc := motionOperator_commutator (hN := hN) l a b
  have e : ∀ x, connectionOperator hN l x σ = motionOperator hN l x +
      (centralCharge N K / 12 * Connection.residueSum σ x) • 1 := fun _ => rfl
  have hk : centralCharge N K / 12 * ∑ i, LaurentSeries.virasoroForm
        (single (-1 : ℤ) (1 : ℂ) * a i) (single (-1 : ℤ) (1 : ℂ) * b i) =
      -(centralCharge N K / 12) * (Connection.residueSum σa b - Connection.residueSum σb a +
        Connection.residueSum σ
          (b * Connection.differential a - a * Connection.differential b)) := by
    linear_combination (centralCharge N K / 12) * hscalar
  rw [hk, sub_eq_iff_eq_add, map_sub] at hc
  simp only [e, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hsub, hadd,
    map_sub, map_add, smul_add, smul_smul]
  rw [hc]
  simp only [hsub]
  module

end FarTopology.ConformalBlocks

end
