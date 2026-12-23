import Canon.Lemmas.Soergel.Yified.HFour

/-!
# Contracting the cycle of a composite of two permutations

Two systems of dot-sliding homotopies, for `σ` from the points `inl i` to the points `inr (σ i)`
and for `τ` from `inr p` to `inl (τ p)`, form one cycle of double length. The correction for this
cycle differs from the correction for the composite cycle, plus the term of the tensor product
of twisted actions, by a graded commutator with the differential.

## Main results

* `Soergel.sum_eq_sum_range_pow_apply`: a sum over the points of a cycle.
* `Soergel.exists_cycleCorrection_contraction`.
* `Soergel.cycleCorrection_comp_equiv`: relabelling the points of a cycle.
-/

namespace Soergel

/-- For a permutation that is a single cycle through `r`, a sum over all the points is the sum
along the cycle, and the cycle closes after as many steps as there are points. -/
theorem sum_eq_sum_range_pow_apply {ι A : Type*} [Fintype ι] [AddCommMonoid A] {σ : Equiv.Perm ι}
    {r : ι} (hσ : ∀ i, σ.SameCycle r i) (f : ι → A) :
    ∑ i, f i = ∑ m ∈ Finset.range (Fintype.card ι), f ((σ ^ m) r) ∧
      (σ ^ Fintype.card ι) r = r := by
  have hc : σ.IsCycleOn ((Finset.univ : Finset ι) : Set ι) :=
    ⟨by simp, fun a _ b _ => (hσ a).symm.trans (hσ b)⟩
  refine ⟨(Finset.sum_bij (fun m _ => (σ ^ m) r) (fun _ _ => Finset.mem_univ _) ?_ ?_
    (fun _ _ => rfl)).symm, hc.pow_card_apply (Finset.mem_univ r)⟩
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    exact ((hc.pow_apply_eq_pow_apply (Finset.mem_univ r)).mp hab).eq_of_lt_of_lt ha hb
  · intro b _
    obtain ⟨m, hm, hmb⟩ := hc.exists_pow_eq (Finset.mem_univ r) (Finset.mem_univ b)
    exact ⟨m, Finset.mem_range.mpr hm, hmb⟩

/-- A sum over an interval with even ends, two terms at a time. -/
theorem sum_Ico_two_mul {A : Type*} [AddCommGroup A] (f : ℕ → A) {a b : ℕ} (h : a ≤ b) :
    ∑ j ∈ Finset.Ico (2 * a) (2 * b), f j =
      ∑ m ∈ Finset.Ico a b, (f (2 * m) + f (2 * m + 1)) := by
  have hr : ∀ c, ∑ j ∈ Finset.range (2 * c), f j =
      ∑ m ∈ Finset.range c, (f (2 * m) + f (2 * m + 1)) := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Finset.sum_range_succ _ c, ← ih, show 2 * (c + 1) = 2 * c + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
  rw [Finset.sum_Ico_eq_sub _ (by omega), Finset.sum_Ico_eq_sub _ h, hr, hr]

variable {ι κ A : Type*} [Fintype ι] [Fintype κ] [Ring A]

/-- The correction for a relabelled cycle is the correction of the relabelled families. -/
theorem cycleCorrection_comp_equiv (e : ι ≃ κ) (σ : Equiv.Perm κ) (x ξ : κ → A) (r : ι) (l : ℕ) :
    cycleCorrection ((e.trans σ).trans e.symm) (x ∘ e) (ξ ∘ e) r l =
      cycleCorrection σ x ξ (e r) l := by
  have h : ∀ m : ℕ, e ((((e.trans σ).trans e.symm : Equiv.Perm ι) ^ m) r) = (σ ^ m) (e r) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih]
      simp
  simp [cycleCorrection, h, Fintype.card_congr e]

variable {σ τ : Equiv.Perm ι} {x ξ : ι ⊕ ι → A} {d : A}

/-- The correction for the cycle of `σ` and `τ` on two copies of the points differs from the
correction for the composite cycle, with homotopies `ξ (inl i) + ξ (inr (σ i))`, plus the
correction term of the tensor product, by a graded commutator with `d`. -/
theorem exists_cycleCorrection_contraction (hxx : ∀ p q, Commute (x p) (x q))
    (hxd : ∀ p, Commute (x p) d) (hxξ : ∀ p q, Commute (x p) (ξ q))
    (hξξ : ∀ p q, ξ p * ξ q = -(ξ q * ξ p))
    (hl : ∀ i, d * ξ (.inl i) + ξ (.inl i) * d = x (.inl i) - x (.inr (σ i)))
    (hr : ∀ p, d * ξ (.inr p) + ξ (.inr p) * d = x (.inr p) - x (.inl (τ p))) {r : ι}
    (hσ : ∀ i, (τ * σ).SameCycle r i) (l : ℕ) :
    ∃ Z : A, (∀ q, ξ q * Z + Z * ξ q = 0) ∧ (∀ q, Commute (x q) Z) ∧
      cycleCorrection (τ * σ) (fun i => x (.inl i))
          (fun i => ξ (.inl i) + ξ (.inr (σ i))) r l +
        (∑ i, hThree l (x (.inl i)) (x (.inr (σ i))) (x (.inl (τ (σ i)))) *
          (ξ (.inl i) * ξ (.inr (σ i)))) -
        cycleCorrection ((Equiv.sumCongr σ τ).trans (Equiv.sumComm ι ι)) x ξ (.inl r) l =
      d * Z + Z * d := by
  set π : Equiv.Perm (ι ⊕ ι) := (Equiv.sumCongr σ τ).trans (Equiv.sumComm ι ι) with hπ
  have hcyc := sum_eq_sum_range_pow_apply hσ (A := A)
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card ι = N := ⟨_, rfl⟩
  have hN0 : 0 < N := hN ▸ Fintype.card_pos_iff.mpr ⟨r⟩
  set q : ℕ → ι := fun m => ((τ * σ) ^ m) r with hq
  have hqs : ∀ m, τ (σ (q m)) = q (m + 1) := fun m => by simp [hq, pow_succ']
  have hqN : q N = r := hN ▸ (hcyc (fun _ => 0)).2
  set p : ℕ → A := fun m => x (.inl (q m)) with hp
  set c : ℕ → A := fun m => x (.inr (σ (q m))) with hc
  set a : ℕ → A := fun m => ξ (.inl (q m)) with ha
  set b : ℕ → A := fun m => ξ (.inr (σ (q m))) with hb
  set S : ℕ → A := fun m => ∑ i ∈ Finset.Ico m N, (a i + b i) with hS
  set H : ℕ → A := fun m => hFour l (p 0) (p m) (c m) (p (m + 1)) with hH
  -- the cycle of double length
  have hπq : ∀ m, (π ^ (2 * m)) (.inl r) = .inl (q m) ∧
      (π ^ (2 * m + 1)) (.inl r) = .inr (σ (q m)) := by
    intro m
    induction m with
    | zero => exact ⟨rfl, by simp [hπ, hq]⟩
    | succ m ih =>
      have h : (π ^ (2 * (m + 1))) (.inl r) = .inl (q (m + 1)) := by
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, pow_succ', Equiv.Perm.mul_apply, ih.2]
        simp [hπ, hqs]
      exact ⟨h, by rw [pow_succ', Equiv.Perm.mul_apply, h]; simp [hπ]⟩
  have hξS : ∀ u m, ξ u * S m = -(S m * ξ u) := fun u m => by
    simp only [hS, ha, hb, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, add_mul, hξξ u, hξξ u]
    abel
  have hξH : ∀ u m, Commute (ξ u) (H m) := fun u m =>
    commute_hFour (hxξ _ _).symm (hxξ _ _).symm (hxξ _ _).symm (hxξ _ _).symm l
  have hdH : ∀ m, Commute d (H m) := fun m =>
    commute_hFour (hxd _).symm (hxd _).symm (hxd _).symm (hxd _).symm l
  refine ⟨∑ m ∈ Finset.range N, H m * (a m * b m * S (m + 1)), fun u => ?_, fun u => ?_, ?_⟩
  · simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun m _ => ?_
    have h3 : ξ u * (a m * b m * S (m + 1)) = -(a m * b m * S (m + 1) * ξ u) := by
      simp only [ha, hb]
      rw [← mul_assoc, ← mul_assoc, hξξ u, neg_mul, mul_assoc (ξ _) (ξ u), hξξ u, mul_neg,
        neg_neg, mul_assoc, mul_assoc (ξ _) (ξ u), hξS]
      noncomm_ring
    rw [← mul_assoc (ξ u), (hξH u m).eq, mul_assoc, h3]
    noncomm_ring
  · exact Commute.sum_right _ _ _ fun m _ =>
      (commute_hFour (hxx u _) (hxx u _) (hxx u _) (hxx u _) l).mul_right
        (((hxξ u _).mul_right (hxξ u _)).mul_right
          (Commute.sum_right _ _ _ fun i _ => (hxξ u _).add_right (hxξ u _)))
  -- the commutator with one summand of the homotopy
  have hdS : ∀ m, m ≤ N → d * S m + S m * d = p m - p 0 := by
    intro m hm
    have h1 : ∀ i, d * (a i + b i) + (a i + b i) * d = p i - p (i + 1) := fun i => by
      simp only [ha, hb, hp, ← hqs]
      rw [mul_add, add_mul, add_add_add_comm, hl, hr]
      abel
    simp only [hS, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, h1]
    rw [Finset.sum_Ico_eq_sum_range]
    have h := Finset.sum_range_sub' (fun i => p (m + i)) (N - m)
    rw [show m + (N - m) = N by omega, add_zero,
      show p N = p 0 from congrArg (fun i => x (.inl i)) hqN] at h
    exact h
  have hterm : ∀ m, m < N →
      d * (H m * (a m * b m * S (m + 1))) + H m * (a m * b m * S (m + 1)) * d =
        hThree l (p 0) (p m) (p (m + 1)) * ((a m + b m) * S (m + 1)) +
            hThree l (p m) (c m) (p (m + 1)) * (a m * b m) -
          (hThree l (p 0) (p m) (c m) * (a m * (b m + S (m + 1))) +
            hThree l (p 0) (c m) (p (m + 1)) * (b m * S (m + 1))) := by
    intro m hm
    have e : d * (a m * b m * S (m + 1)) + a m * b m * S (m + 1) * d =
        (d * a m + a m * d) * b m * S (m + 1) - a m * (d * b m + b m * d) * S (m + 1) +
          a m * b m * (d * S (m + 1) + S (m + 1) * d) := by
      noncomm_ring
    have c1 : Commute (a m) (c m - p (m + 1)) := (hxξ _ _).symm.sub_right (hxξ _ _).symm
    have c2 : Commute (a m * b m) (p (m + 1) - p 0) :=
      ((hxξ _ _).mul_right (hxξ _ _)).symm.sub_right ((hxξ _ _).mul_right (hxξ _ _)).symm
    obtain ⟨i1, i2, -⟩ := hFour_mul (a := p 0) (b := p m) (c := c m) (d := p (m + 1)) (hxx _ _)
      (hxx _ _) (hxx _ _) (hxx _ _) (hxx _ _) (hxx _ _) l
    have i4 := hFour_mul_sub (a := p 0) (b := p m) (c := c m) (d := p (m + 1)) (hxx _ _)
      (hxx _ _) (hxx _ _) (hxx _ _) (hxx _ _) (hxx _ _) l
    rw [← mul_assoc d, (hdH m).eq, mul_assoc (H m) d, mul_assoc (H m) _ d, ← mul_add, e,
      show d * a m + a m * d = p m - c m from hl _,
      show d * b m + b m * d = c m - p (m + 1) by rw [hb, hr, hqs],
      hdS _ (by omega), c1.eq, c2.eq]
    simp only [hH, mul_add, mul_sub, ← mul_assoc]
    simp only [← mul_sub, i1, i2, i4]
    noncomm_ring
  have hC : cycleCorrection (τ * σ) (fun i => x (.inl i))
      (fun i => ξ (.inl i) + ξ (.inr (σ i))) r l =
      ∑ m ∈ Finset.range N, hThree l (p 0) (p m) (p (m + 1)) * ((a m + b m) * S (m + 1)) := by
    conv_rhs => rw [show N = N - 1 + 1 by omega, Finset.sum_range_succ]
    rw [show N - 1 + 1 = N by omega, show S N = 0 by simp [hS], mul_zero, mul_zero, add_zero,
      cycleCorrection, hN]
    rfl
  have hT : (∑ i, hThree l (x (.inl i)) (x (.inr (σ i))) (x (.inl (τ (σ i)))) *
      (ξ (.inl i) * ξ (.inr (σ i)))) =
      ∑ m ∈ Finset.range N, hThree l (p m) (c m) (p (m + 1)) * (a m * b m) := by
    rw [(hcyc _).1, hN]
    exact Finset.sum_congr rfl fun m _ => by simp only [hp, hc, ha, hb, ← hqs]; rfl
  have hR : ∀ m, m < N →
      (∑ j ∈ Finset.Ico (2 * m + 2) (2 * N), ξ ((π ^ j) (.inl r)) = S (m + 1)) ∧
      ∑ j ∈ Finset.Ico (2 * m + 1) (2 * N), ξ ((π ^ j) (.inl r)) = b m + S (m + 1) := by
    intro m hm
    have h : ∑ j ∈ Finset.Ico (2 * m + 2) (2 * N), ξ ((π ^ j) (.inl r)) = S (m + 1) := by
      rw [show 2 * m + 2 = 2 * (m + 1) by ring, sum_Ico_two_mul _ (by omega)]
      exact Finset.sum_congr rfl fun i _ => by rw [(hπq i).1, (hπq i).2]
    refine ⟨h, ?_⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), h, (hπq m).2]
  have hCπ : cycleCorrection π x ξ (.inl r) l = ∑ m ∈ Finset.range N,
      (hThree l (p 0) (p m) (c m) * (a m * (b m + S (m + 1))) +
        hThree l (p 0) (c m) (p (m + 1)) * (b m * S (m + 1))) := by
    set F : ℕ → A := fun j => hThree l (x (.inl r)) (x ((π ^ j) (.inl r)))
      (x ((π ^ (j + 1)) (.inl r))) *
        (ξ ((π ^ j) (.inl r)) * ∑ i ∈ Finset.Ico (j + 1) (2 * N), ξ ((π ^ i) (.inl r))) with hF
    have h : cycleCorrection π x ξ (.inl r) l = ∑ j ∈ Finset.Ico (2 * 0) (2 * N), F j := by
      rw [mul_zero, ← Finset.range_eq_Ico]
      conv_rhs => rw [show 2 * N = 2 * N - 1 + 1 by omega, Finset.sum_range_succ]
      rw [show F (2 * N - 1) = 0 by
          simp [hF, show 2 * N - 1 + 1 = 2 * N by omega], add_zero, cycleCorrection,
        Fintype.card_sum, hN, ← two_mul]
    rw [h, sum_Ico_two_mul F (Nat.zero_le N), ← Finset.range_eq_Ico]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    simp only [hF, show 2 * m + 1 + 1 = 2 * m + 2 from rfl]
    rw [(hR m hm).1, (hR m hm).2, (hπq m).1, (hπq m).2, show 2 * m + 2 = 2 * (m + 1) by ring,
      (hπq (m + 1)).1]
    rfl
  rw [hC, hT, hCπ, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m hm => (hterm m (Finset.mem_range.mp hm)).symm

end Soergel
