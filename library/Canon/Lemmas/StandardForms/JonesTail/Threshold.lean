/-
Stable sequences of Laurent series with an explicit threshold.
-/
import Canon.Lemmas.ColoredJones.Tail.Stability

/-!
# Stability from an explicit place on

A sequence is stable of order `k` from a threshold `B` on when its limits have no exponent below
`-B` and its error of order `k` has no coefficient below `d` from the place `max B (d + B)` on.
The closure properties of stable sequences hold with explicit thresholds, so that a stable
sequence built by them has its limits after a computable number of steps.

## Main results

* `StandardForms.JonesTail.StableFrom.mul`, `StandardForms.JonesTail.stableFrom_sum`: sums and
  products.
* `StandardForms.JonesTail.stableFrom_family`: summation of a family.
* `StandardForms.JonesTail.StableFrom.changeNormalisation`: passage between the normalisations.
* `StandardForms.JonesTail.StableFrom.of_limits`: the threshold holds for the limits.
-/

open Finset HahnSeries ColoredJones.Tail

open scoped LaurentSeries

namespace StandardForms.JonesTail

/-- The sequence `f` is stable of order `k` from the place `B` on: some series without exponents
below `-B` approximate it, up to exponents below `k * (n + 1) + d`, when `B ≤ n` and
`d + B ≤ n`. -/
def StableFrom (k B : ℕ) (f : ℕ → LaurentSeries ℤ) : Prop :=
  ∃ Φ : ℕ → LaurentSeries ℤ, (∀ j ≤ k, VanishBelow (-(B : ℤ)) (Φ j)) ∧
    ∀ (d : ℤ) (n : ℕ), B ≤ n → d + B ≤ n →
      VanishBelow (k * (n + 1) + d) (f n - ∑ j ∈ range (k + 1), Φ j * qPow (j * (n + 1)))

variable {k B B' : ℕ} {t C : ℤ} {f g : ℕ → LaurentSeries ℤ}

/-- A threshold may be raised. -/
theorem StableFrom.mono (hf : StableFrom k B f) (h : B ≤ B') : StableFrom k B' f := by
  obtain ⟨a, ha, hfa⟩ := hf
  exact ⟨a, fun j hj => (ha j hj).mono (by omega),
    fun d n hn hd => hfa d n (by omega) (by omega)⟩

/-- A threshold passes to a sequence with the same values from it on. -/
theorem StableFrom.congr (hf : StableFrom k B f) (h : ∀ n, B ≤ n → g n = f n) :
    StableFrom k B g := by
  obtain ⟨a, ha, hfa⟩ := hf
  exact ⟨a, ha, fun d n hn hd => h n hn ▸ hfa d n hn hd⟩

/-- An expansion of order `k` and type `(t, C)` gives a threshold. -/
theorem stableFrom_of_hasExpansion (hf : HasExpansion k t C f) (ht : t ≤ B + 1)
    (hC : (k + 1) * t + C ≤ B) (hk : k * t + C ≤ B) (ht0 : 0 ≤ t) : StableFrom k B f := by
  obtain ⟨a, ha, hfa⟩ := hf
  refine ⟨a, fun j hj => (ha j hj).mono ?_, fun d n hn hd => (hfa n (by omega)).mono ?_⟩
  · have : t * (j : ℤ) ≤ t * k := mul_le_mul_of_nonneg_left (by exact_mod_cast hj) ht0
    linarith
  · have : d + ((k + 1) * t + C) ≤ (n : ℤ) + 1 := by omega
    nlinarith

/-- The zero sequence is stable from the first place on. -/
theorem stableFrom_zero (k B : ℕ) : StableFrom k B fun _ => 0 :=
  ⟨fun _ => 0, fun _ _ => vanishBelow_zero _, fun _ _ _ _ => by simpa using vanishBelow_zero _⟩

/-- Two sequences with one threshold have a sum with that threshold. -/
theorem StableFrom.add (hf : StableFrom k B f) (hg : StableFrom k B g) :
    StableFrom k B fun n => f n + g n := by
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨b, hb, hgb⟩ := hg
  refine ⟨fun j => a j + b j, fun j hj => (ha j hj).add (hb j hj), fun d n hn hd => ?_⟩
  simpa [add_mul, Finset.sum_add_distrib, add_sub_add_comm] using
    (hfa d n hn hd).add (hgb d n hn hd)

/-- A finite sum of sequences with one threshold has that threshold. -/
theorem stableFrom_sum {α : Type*} (s : Finset α) {F : α → ℕ → LaurentSeries ℤ}
    (h : ∀ a ∈ s, StableFrom k B (F a)) : StableFrom k B fun n => ∑ a ∈ s, F a n := by
  classical
  induction s using Finset.induction with
  | empty => simpa using stableFrom_zero k B
  | insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- A product with a sequence without negative exponents adds the thresholds. -/
theorem StableFrom.mul (hf : StableFrom k B f) (hg : StableFrom k B' g)
    (h0 : ∀ n, VanishBelow 0 (g n)) : StableFrom k (B + B') fun n => f n * g n := by
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨b, hb, hgb⟩ := hg
  have hlt : ∀ {j : ℕ}, j ∈ range (k + 1) → j ≤ k :=
    fun h => Nat.lt_succ_iff.1 (Finset.mem_range.1 h)
  set P := fun n : ℕ => ∑ j ∈ range (k + 1), a j * qPow (j * (n + 1))
  set R := fun n : ℕ => ∑ j ∈ range (k + 1), b j * qPow (j * (n + 1))
  have h1 : StableFrom k (B + B') fun n => P n * R n := by
    refine stableFrom_of_hasExpansion (t := 0) (C := B + B') ((hasExpansion_sum
      (range (k + 1) ×ˢ range (k + 1))
      (F := fun p n => a p.1 * b p.2 * qPow ((p.1 + p.2 : ℕ) * (n + 1))) fun p hp => ?_).congr ?_)
      (by omega) (by simp) (by simp) le_rfl
    · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      exact hasExpansion_monomial _ (((ha _ (hlt h1)).mul (hb _ (hlt h2))).mono
        (by simp only [zero_mul, sub_zero]; omega))
    · intro n _
      simp only [P, R, Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show (((i + j : ℕ) : ℤ)) * (n + 1) = i * (n + 1) + j * (n + 1) by push_cast; ring,
        qPow_add]
      ring
  have h2 : StableFrom k (B + B') fun n => (f n - P n) * g n + P n * (g n - R n) := by
    refine ⟨fun _ => 0, fun _ _ => vanishBelow_zero _, fun d n hn hd => ?_⟩
    have hP : VanishBelow (-(B : ℤ)) (P n) := vanishBelow_sum fun j hj =>
      ((ha j (hlt hj)).mul (vanishBelow_qPow le_rfl)).mono (by simp)
    simpa using (((hfa d n (by omega) (by omega)).mul (h0 n)).mono
      (e := k * (n + 1) + d) (by omega)).add
      ((hP.mul (hgb (d + B) n (by omega) (by omega))).mono (by omega))
  exact (h1.add h2).congr fun n _ => by ring

/-- **Summation of a family, from an explicit place on.** Let each `F z` have an expansion of type
`(t z, -W z)` with `W z - (k + 1) * t z` at least `-B` and `W z - k * t z` tending to infinity.  If
the finite index sets `S n` contain all `z` with `t z ≤ n` and the terms with `t z > n + 1` are
small, then the partial sums over `S n` are stable of order `k` from `B + k + 1` on. -/
theorem stableFrom_family {Z : Type*} (t W : Z → ℤ) (F : Z → ℕ → LaurentSeries ℤ) (B : ℕ)
    (hF : ∀ z, HasExpansion k (t z) (-W z) (F z)) (ht : ∀ z, 0 ≤ t z)
    (hW : ∀ z, -(B : ℤ) ≤ W z - (k + 1) * t z) (hfin : ∀ M, {z | W z - k * t z < M}.Finite)
    (S : ℕ → Finset Z) (hS : ∀ (n : ℕ) (z : Z), t z ≤ n → z ∈ S n)
    (hbig : ∀ n, ∀ z ∈ S n, ((n : ℤ) + 1 < t z) → VanishBelow (W z) (F z n)) :
    StableFrom k (B + k + 1) fun n => ∑ z ∈ S n, F z n := by
  choose a ha hFa using hF
  simp only [neg_neg, sub_neg_eq_add] at ha hFa
  have hlow : ∀ j ≤ k, ∀ z i, (a z j).coeff i ≠ 0 → W z - k * t z ≤ i := by
    intro j hj z i hi
    have h1 : ¬ i < W z - t z * j := fun h => hi (ha z j hj i h)
    have : t z * (j : ℤ) ≤ t z * k := mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (ht z)
    nlinarith
  have hneg : ∀ j ≤ k, ∀ i : ℤ, i < -(B : ℤ) → ∀ z, (a z j).coeff i = 0 := fun j hj i hi z => by
    by_contra hz
    have := hlow j hj z i hz
    have := hW z
    have := ht z
    linarith
  set Φ : ℕ → LaurentSeries ℤ := fun j => HahnSeries.ofSuppBddBelow
    (fun i => if j ≤ k then ∑ᶠ z, (a z j).coeff i else 0) (by
      refine ⟨-(B : ℤ), fun i hi => ?_⟩
      by_contra hlt
      apply hi
      split
      · rename_i hj
        exact finsum_eq_zero_of_forall_eq_zero (hneg j hj i (not_le.1 hlt))
      · rfl)
  refine ⟨Φ, fun j hj i hi => ?_, fun d n hn hd i hi => ?_⟩
  · show (if j ≤ k then ∑ᶠ z, (a z j).coeff i else 0) = 0
    rw [if_pos hj]
    exact finsum_eq_zero_of_forall_eq_zero (hneg j hj i (by omega))
  classical
  set T : Finset Z := S n ∪ (hfin (i + 1)).toFinset
  have hΦ : ∀ j ∈ range (k + 1), (Φ j * qPow (j * (n + 1))).coeff i =
      ∑ z ∈ T, (a z j * qPow (j * (n + 1))).coeff i := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    simp only [coeff_mul_qPow]
    show (if j ≤ k then ∑ᶠ z, (a z j).coeff _ else 0) = _
    rw [if_pos hjk]
    refine finsum_eq_sum_of_support_subset _ fun z hz => ?_
    have := hlow j hjk z _ hz
    have : (0 : ℤ) ≤ j * ((n : ℤ) + 1) := by positivity
    refine Finset.mem_coe.2 (Finset.mem_union_right _ ?_)
    rw [Set.Finite.mem_toFinset]
    show W z - k * t z < i + 1
    omega
  have hdB : d + B + k + 1 ≤ (n : ℤ) := by omega
  have hout : ∀ z, (z ∉ S n ∨ (n : ℤ) + 1 < t z) → ∀ j ∈ range (k + 1),
      (a z j * qPow (j * (n + 1))).coeff i = 0 := by
    intro z hz j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    refine ((ha z j hjk).mul (vanishBelow_qPow le_rfl)) i ?_
    have hkj : (j : ℤ) ≤ k := by exact_mod_cast hjk
    have h1 := hW z
    have h2 : (n : ℤ) < t z := by
      rcases hz with hz | hz
      · exact lt_of_not_ge fun h => hz (hS n z h)
      · omega
    nlinarith [mul_le_mul_of_nonneg_left (le_of_lt h2) (by omega : (0 : ℤ) ≤ k + 1 - j),
      Int.natCast_nonneg j]
  have e1 : (∑ j ∈ range (k + 1), Φ j * qPow (j * (n + 1))).coeff i =
      ∑ z ∈ T, (∑ j ∈ range (k + 1), a z j * qPow (j * (n + 1))).coeff i := by
    simp only [coeff_sum]
    rw [Finset.sum_congr rfl hΦ, Finset.sum_comm]
  have e2 : ∑ z ∈ S n, (∑ j ∈ range (k + 1), a z j * qPow (j * (n + 1))).coeff i =
      ∑ z ∈ T, (∑ j ∈ range (k + 1), a z j * qPow (j * (n + 1))).coeff i :=
    Finset.sum_subset Finset.subset_union_left fun z _ hz => by
      rw [coeff_sum]; exact Finset.sum_eq_zero fun j hj => hout z (Or.inl hz) j hj
  rw [coeff_sub, e1, ← e2, coeff_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun z hz => ?_
  rcases lt_or_ge ((n : ℤ) + 1) (t z) with h | h
  · rw [coeff_sum, Finset.sum_eq_zero fun j hj => hout z (Or.inr h) j hj]
    refine hbig n z hz h i ?_
    nlinarith [hW z, mul_le_mul_of_nonneg_left (le_of_lt h) (by omega : (0 : ℤ) ≤ (k : ℤ) + 1)]
  · rw [← sub_eq_zero, ← coeff_sub]
    refine hFa z n h i ?_
    nlinarith [hW z]

/-- The passage from the value `[n + 1]` at the unknot to the value `1` keeps the threshold. -/
theorem StableFrom.changeNormalisation (hf : StableFrom k B f) (h0 : ∀ n, VanishBelow 0 (f n))
    (hg : ∀ n : ℕ, (1 - qPow ((n : ℤ) + 1)) * g n = (1 - qPow 1) * f n) : StableFrom k B g := by
  choose u hu0 hu using fun n : ℕ => exists_inverse_one_sub_qPow (i := n + 1) (by omega)
  have h1 : HasExpansion k 0 0 u := by
    have hsum : HasExpansion k 0 0 fun n : ℕ =>
        ∑ i ∈ range (k + 1), (1 : LaurentSeries ℤ) * qPow (i * (n + 1)) :=
      hasExpansion_sum _ fun i _ => hasExpansion_monomial i (vanishBelow_one (by simp))
    refine (hsum.add (hasExpansion_remainder (f := fun n : ℕ =>
      u n * qPow (((k : ℤ) + 1) * (n + 1))) fun n _ => ?_)).congr fun n _ => ?_
    · simpa using (hu0 n).mul (vanishBelow_qPow (le_refl (((k : ℤ) + 1) * ((n : ℤ) + 1))))
    · have e : ∀ i : ℕ, qPow ((i : ℤ) * ((n : ℤ) + 1)) = qPow ((n : ℤ) + 1) ^ i := fun i =>
        (qPow_pow _ i).symm
      have e' : qPow (((k : ℤ) + 1) * ((n : ℤ) + 1)) = qPow ((n : ℤ) + 1) ^ (k + 1) := by
        rw [qPow_pow]; push_cast; ring_nf
      have hun : (1 - qPow ((n : ℤ) + 1)) * u n = 1 := by simpa using hu n
      simp only [one_mul, e, e']
      linear_combination u n * mul_geom_sum (qPow ((n : ℤ) + 1)) (k + 1) +
        (∑ i ∈ range (k + 1), qPow ((n : ℤ) + 1) ^ i) * hun
  have hc : HasExpansion k 0 0 fun n => (1 - qPow 1) * u n := by
    simpa using (hasExpansion_const (k := k) (t := 0) (C := 0) (b := 1 - qPow 1)
      (by simpa using (vanishBelow_one le_rfl).sub (vanishBelow_qPow (m := 1) zero_le_one))).mul h1
  refine (((stableFrom_of_hasExpansion (B := 0) hc (by simp) (by simp) (by simp) le_rfl).mul hf
    h0).mono (by omega)).congr fun n _ => ?_
  have hun : (1 - qPow ((n : ℤ) + 1)) * u n = 1 := by simpa using hu n
  linear_combination (-g n) * hun + u n * hg n

/-- Powers of `1 + q + ... + q ^ n` are stable from the exponent on. -/
theorem stableFrom_geometric_pow (k l : ℕ) :
    StableFrom k l fun n : ℕ =>
      HahnSeries.ofPowerSeries ℤ ℤ ((∑ i ∈ range (n + 1), PowerSeries.X ^ i) ^ l) := by
  induction l with
  | zero =>
    exact (stableFrom_of_hasExpansion (hasExpansion_const (t := 0) (C := 0)
      (vanishBelow_one (le_refl _))) (by simp) (by simp) (by simp) le_rfl).congr
        fun n _ => by simp
  | succ l ih =>
    have hsum : StableFrom k 1 fun n : ℕ =>
        ∑ m ∈ range (n + 1), qPow ((1 : ℕ) * (m : ℤ)) * (1 : LaurentSeries ℤ) :=
      stableFrom_of_hasExpansion ((hasExpansion_partialSum (k := k) (c := 1) le_rfl
        (hasExpansion_const (t := 0) (C := 0) (vanishBelow_one (le_refl _)))).shift_add 1)
        (by simp) (by simp) (by simp) le_rfl
    refine (ih.mul (hsum.congr (g := fun n : ℕ =>
      HahnSeries.ofPowerSeries ℤ ℤ (∑ i ∈ range (n + 1), PowerSeries.X ^ i)) fun n _ => ?_)
      fun n => vanishBelow_ofPowerSeries _).congr fun n _ => by rw [pow_succ, map_mul]
    rw [map_sum]
    exact sum_congr rfl fun i _ => by
      simp [qPow, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow]

/-- The limits of a stable sequence have the threshold of the sequence: no exponent below `-B`,
and the coefficients below `d` of the error before the `k`-th limit are those of that limit from
the place `max B (d + B)` on. -/
theorem StableFrom.of_limits (hf : StableFrom k B f) {Ψ : ℕ → LaurentSeries ℤ}
    (hΨ : QSeries.IsStableWith f Ψ) :
    (∀ j ≤ k, VanishBelow (-(B : ℤ)) (Ψ j)) ∧ ∀ (d : ℤ) (n : ℕ), B ≤ n → d + B ≤ n → ∀ e < d,
      (HahnSeries.single (-((k * (n + 1) : ℕ) : ℤ)) 1 *
        (f n - ∑ j ∈ range k, Ψ j * HahnSeries.single ((j * (n + 1) : ℕ) : ℤ) 1)).coeff e =
      (Ψ k).coeff e := by
  obtain ⟨a, ha, hfa⟩ := hf
  have he : ∀ j ≤ k, a j = Ψ j := eq_of_qTendsto ((qTendsto_stabilityRemainder_iff a k).2
    fun d => Filter.eventually_atTop.2 ⟨B + (d + B).toNat,
      fun n hn => hfa d n (by omega) (by omega)⟩) (hΨ k)
  refine ⟨fun j hj => he j hj ▸ ha j hj, fun d n hn hd e hed => ?_⟩
  have h := hfa d n hn hd (e + k * (n + 1)) (by omega)
  rw [Finset.sum_range_succ, ← sub_sub, coeff_sub, coeff_mul_qPow, add_sub_cancel_right,
    sub_eq_zero, he k le_rfl, Finset.sum_congr rfl fun j hj => by
      rw [he j (Finset.mem_range.1 hj).le]] at h
  rw [← h]
  have h2 := HahnSeries.coeff_single_mul_add (r := (1 : ℤ))
    (x := f n - ∑ j ∈ range k, Ψ j * qPow (j * (n + 1))) (a := e + k * ((n : ℤ) + 1))
    (b := -(k * ((n : ℤ) + 1)))
  rw [add_neg_cancel_right, one_mul] at h2
  simp only [qPow] at h2 ⊢
  push_cast at h2 ⊢
  exact h2

end StandardForms.JonesTail
