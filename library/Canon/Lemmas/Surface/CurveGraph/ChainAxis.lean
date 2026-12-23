/-
The axis of the monodromy of a boundary chain.
-/
import Canon.Lemmas.Surface.CurveGraph.ArcsAvoid
import Canon.Lemmas.Surface.CurveGraph.Chain

/-!
# The axis of a boundary chain

When a hyperbolic matrix `γ` of the group shifts a boundary chain of a family of compatible arcs
along itself, the cusps of the chain follow each other monotonically on one side of the axis of
`γ` and cover this side up to the gaps between consecutive ones. A pair of cusps which crosses no
arc of the family and enters no corner of the chain is therefore not separated by the axis, and an
axis which separates no side of the chain does not cross it.

* `Surface.chain_sbtw_of_lt`: the chain never returns.
* `Surface.sameSide_of_chain`, `Surface.not_axesCross_of_chain`.
* `Surface.exists_axisClass_of_chain`: the class of the axis is avoided by the family and equal or
  adjacent to every such class.
-/

open scoped MatrixGroups
open FareySet FareySet.Modular

namespace Surface

variable {Γ : Subgroup SL(2, ℤ)} {A : Set (ArcOrbit Cusp (deckGroup Γ))} {z : ℤ → Cusp}
  {γ δ : SL(2, ℤ)} {m : ℤ}

section Chain

variable (hA : ∀ a ∈ A, ∀ b ∈ A, ArcOrbit.Compatible a b) (hz : IsBoundaryChain A z)
include hz

omit hz in
/-- Lifts of pairwise compatible arcs do not cross. -/
theorem not_cr_of_isFamilyLift (hA : ∀ a ∈ A, ∀ b ∈ A, ArcOrbit.Compatible a b) {s t : Cusp × Cusp}
    (hs : IsFamilyLift A s) (ht : IsFamilyLift A t) : ¬ Cr s t := by
  obtain ⟨a, ha, hs⟩ := hs
  obtain ⟨b, hb, ht⟩ := ht
  exact hA a ha b hb _ _ hs ht

/-- Two successive chords determine the next one. -/
theorem chain_next_unique {i j : ℤ} (h0 : z i = z j) (h1 : z (i + 1) = z (j + 1)) :
    z (i + 2) = z (j + 2) := by
  by_contra hne
  have e : ∀ k, z (k + 1 + 1) = z (k + 2) := fun k => by rw [add_assoc, one_add_one_eq_two]
  have a1 := hz.sbtw i
  have a2 := hz.sbtw j
  have b1 := hz.consecutive i (z (j + 2)) (by rw [h1, ← e]; exact hz.isLift (j + 1))
  have b2 := hz.consecutive j (z (i + 2)) (by rw [← h1, ← e]; exact hz.isLift (i + 1))
  rw [← h0, ← h1] at a2
  rw [← h0] at b2
  simp only [Modular.sbtw_iff] at a1 a2 b1 b2
  grind

include hA

/-- A chain without periods never returns. -/
theorem chain_sbtw_of_lt (hper : ∀ i : ℤ, ∀ p : ℕ, 0 < p → z (i + p) = z i →
      z (i + p + 1) ≠ z (i + 1)) {a b c : ℤ} (hab : a < b) (hbc : b < c) :
    sbtw (z c) (z b) (z a) := by
  suffices h : ∀ n : ℕ, ∀ i : ℤ, ∀ j : ℕ, 0 < j → j < n → sbtw (z (i + n)) (z (i + j)) (z i) by
    have := h (c - a).toNat a (b - a).toNat (by omega) (by omega)
    rwa [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), add_sub_cancel,
      add_sub_cancel] at this
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i j hj hjn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rcases Nat.lt_or_ge n 2 with hn | hn
    · obtain rfl : j = 1 := by omega
      obtain rfl : n = 1 := by omega
      have := hz.sbtw i
      simp only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one, Modular.sbtw_iff] at this ⊢
      grind
    -- the windows before the new cusp
    have hB : sbtw (z (i + n)) (z (i + 1)) (z i) := by simpa using ih n (by omega) i 1 one_pos hn
    have h2 : sbtw (z (i + 2)) (z (i + 1)) (z i) := by simpa using ih 2 (by omega) i 1 one_pos one_lt_two
    have hA' : sbtw (z (i + (n + 1 : ℕ))) (z (i + n)) (z (i + 1)) := by
      have := ih n (by omega) (i + 1) (n - 1) (by omega) (by omega)
      rwa [Nat.cast_sub (by omega), Nat.cast_one, show i + 1 + ((n : ℤ) - 1) = i + n by ring,
        show i + 1 + (n : ℤ) = i + (n + 1 : ℕ) by push_cast; ring] at this
    have hC : sbtw (z (i + n + 2)) (z (i + (n + 1 : ℕ))) (z (i + 2)) := by
      have := ih n (by omega) (i + 2) (n - 1) (by omega) (by omega)
      rwa [Nat.cast_sub (by omega), Nat.cast_one,
        show i + 2 + ((n : ℤ) - 1) = i + (n + 1 : ℕ) by push_cast; ring,
        show i + 2 + (n : ℤ) = i + n + 2 by ring] at this
    have en : i + ((n + 1 : ℕ) : ℤ) = i + n + 1 := by push_cast; ring
    rw [en] at hA' hC ⊢
    have hne : z (i + n + 1) ≠ z i := fun hv => by
      rw [hv] at hC
      have hw : z (i + n + 2) ≠ z (i + 1) := fun h => hper i (n + 1) (by omega) (by rw [en, hv])
        (by rw [en, ← h]; ring_nf)
      have hcross : ¬ sbtw (z (i + 2)) (z (i + n + 2)) (z (i + 1)) := fun h => by
        have l1 : IsFamilyLift A (z (i + 1), z (i + 2)) := by
          simpa [add_assoc] using hz.isLift (i + 1)
        have l2 : IsFamilyLift A (z i, z (i + n + 2)) := by
          have := hz.isLift (i + n + 1)
          rwa [hv, show i + (n : ℤ) + 1 + 1 = i + n + 2 by ring] at this
        refine not_cr_of_isFamilyLift hA l1 l2 ⟨_, _, _, _, rfl, rfl, ?_, h⟩
        simp only [Modular.sbtw_iff] at h2 ⊢
        grind
      have hcons := hz.consecutive (i + n) (z (i + 1)) (by rw [hv]; exact hz.isLift i)
      simp only [Modular.sbtw_iff] at hB h2 hC hcross hcons
      grind
    have hS : sbtw (z (i + n + 1)) (z (i + n)) (z i) := by
      by_contra hn'
      refine not_cr_of_isFamilyLift hA (hz.isLift i) (hz.isLift (i + n))
        ⟨_, _, _, _, rfl, rfl, ?_, ?_⟩
      · simp only [Modular.sbtw_iff] at hB ⊢
        grind
      · simp only [Modular.sbtw_iff] at hA' hB hn' ⊢
        grind
    rcases Nat.lt_or_ge j n with h | h
    · have := ih n (by omega) i j hj h
      simp only [Modular.sbtw_iff] at hS this ⊢
      grind
    · obtain rfl : j = n := by omega
      exact hS

end Chain

section Shift

variable (hγ : 2 < |γ 0 0 + γ 1 1|) (hm : m ≠ 0) (hshift : ∀ i, z (i + m) = γ • z i)
include hγ hshift

/-- Shifting the chain by periods multiplies the coordinate by powers of the factor. -/
theorem axisCoord_shift (i k : ℤ) :
    axisCoord γ (z (i + k * m)) = axisFactor γ ^ k * axisCoord γ (z i) := by
  have h0 := (axisFactor_pos hγ).ne'
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_mul, one_mul, ← add_assoc, hshift, axisCoord_smul hγ, ih, zpow_add_one₀ h0]
    ring
  | pred k ih =>
    have h := hshift (i + (-(k : ℤ) - 1) * m)
    rw [show i + (-(k : ℤ) - 1) * m + m = i + -(k : ℤ) * m by ring] at h
    rw [h, axisCoord_smul hγ, ← sub_add_cancel (-(k : ℤ)) 1, zpow_add_one₀ h0,
      sub_add_cancel, mul_comm (axisFactor γ ^ (-(k : ℤ) - 1)), mul_assoc] at ih
    exact mul_left_cancel₀ h0 ih

include hm

/-- Some positive shift multiplies the coordinate by a positive factor other than one. -/
theorem exists_pos_shift : ∃ M : ℤ, ∃ ν : ℝ, 0 < M ∧ 0 < ν ∧ ν ≠ 1 ∧
    ∀ i k : ℤ, axisCoord γ (z (i + k * M)) = ν ^ k * axisCoord γ (z i) := by
  rcases lt_or_gt_of_ne hm with h | h
  · exact ⟨-m, (axisFactor γ)⁻¹, by omega, inv_pos.2 (axisFactor_pos hγ),
      inv_ne_one.2 (axisFactor_ne_one hγ), fun i k => by
        rw [mul_neg, ← neg_mul, axisCoord_shift hγ hshift, inv_zpow']⟩
  · exact ⟨m, _, h, axisFactor_pos hγ, axisFactor_ne_one hγ, axisCoord_shift hγ hshift⟩

variable (hA : ∀ a ∈ A, ∀ b ∈ A, ArcOrbit.Compatible a b) (hz : IsBoundaryChain A z)
include hA hz

/-- The shifted chain runs monotonically round the circle. -/
theorem chain_sbtw_of_shift {a b c : ℤ} (hab : a < b) (hbc : b < c) :
    sbtw (z c) (z b) (z a) := by
  refine chain_sbtw_of_lt hA hz (fun i p hp h0 h1 => ?_) hab hbc
  have hper : ∀ k : ℕ, z (i + k + p) = z (i + k) ∧ z (i + k + 1 + p) = z (i + k + 1) := by
    intro k
    induction k with
    | zero => simpa [add_right_comm] using And.intro h0 h1
    | succ k ih =>
      refine ⟨by push_cast; simpa [add_assoc, add_comm, add_left_comm] using ih.2, ?_⟩
      have := chain_next_unique hz ih.1 (by rw [← ih.2]; congr 1; ring)
      convert this using 2 <;> push_cast <;> ring
  have hiter : ∀ q k : ℕ, z (i + k + (q * p : ℕ)) = z (i + k) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro k
      have := (hper (k + q * p)).1
      push_cast at this ih ⊢
      rw [← ih k]
      convert this using 2 <;> ring
  obtain ⟨M, ν, hM, hν, hν1, hco⟩ := exists_pos_shift hγ hm hshift
  have := hiter M.toNat 0
  rw [Nat.cast_mul, Int.toNat_of_nonneg hM.le, mul_comm] at this
  have e := congrArg (axisCoord γ) this
  rw [Nat.cast_zero, add_zero, hco, zpow_natCast] at e
  have h1' := mul_right_cancel₀ (axisCoord_ne_zero hγ (z i)) (e.trans (one_mul _).symm)
  exact hν1 ((pow_eq_one_iff_of_nonneg hν.le hp.ne').1 h1')

/-- The chain lies on one side of the axis, runs monotonically and covers it. -/
theorem axisCoord_chain : (∀ a, 0 < axisCoord γ (z a) * axisCoord γ (z 0)) ∧
    (∀ a b, a < b → axisCoord γ (z b) < axisCoord γ (z a)) ∧
    ∀ r : ℝ, 0 < r * axisCoord γ (z 0) →
      ∃ i, axisCoord γ (z (i + 1)) ≤ r ∧ r < axisCoord γ (z i) := by
  obtain ⟨M, ν, hM, hν, hν1, hco⟩ := exists_pos_shift hγ hm hshift
  set ρ := fun a => axisCoord γ (z a) with hρ
  have hne : ∀ a, ρ a ≠ 0 := fun a => axisCoord_ne_zero hγ _
  have htri : ∀ {a b c : ℤ}, a < b → b < c →
      ρ c < ρ b ∧ ρ b < ρ a ∨ ρ b < ρ a ∧ ρ a < ρ c ∨ ρ a < ρ c ∧ ρ c < ρ b := fun hab hbc =>
    (sbtw_iff_axisCoord hγ _ _ _).1 (chain_sbtw_of_shift hγ hm hshift hA hz hab hbc)
  have hstep : ∀ a, ν * ρ a < ρ a := fun a => by
    have h1 := hco a 1
    have h2 := hco a 2
    have := htri (a := a) (b := a + 1 * M) (c := a + 2 * M) (by linarith) (by linarith)
    simp only [hρ] at this ⊢
    rw [h1, h2, zpow_one, zpow_two] at this
    rcases this with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact h.2
    · exact h
    · nlinarith
  have hsign : ∀ a b, 0 < ρ a * ρ b := fun a b => by
    have ha := hstep a
    have hb := hstep b
    rcases lt_or_gt_of_ne (hne a) with h | h <;> rcases lt_or_gt_of_ne (hne b) with h' | h'
    · exact mul_pos_of_neg_of_neg h h'
    · nlinarith
    · nlinarith
    · exact mul_pos h h'
  have hpow : ∀ a, ∀ k : ℕ, ν ^ (k + 1) * ρ a < ρ a := fun a k => by
    induction k with
    | zero => simpa using hstep a
    | succ k ih =>
      calc ν ^ (k + 1 + 1) * ρ a = ν * (ν ^ (k + 1) * ρ a) := by ring
        _ < ν * ρ a := mul_lt_mul_of_pos_left ih hν
        _ < ρ a := hstep a
  have hmono : ∀ a b, a < b → ρ b < ρ a := fun a b hab => by
    set k : ℕ := (b - a).toNat
    have hk : b < a + ((k + 1 : ℕ) : ℤ) * M := by
      have e : ((k + 1 : ℕ) : ℤ) = b - a + 1 := by
        push_cast
        simp only [k, Int.toNat_of_nonneg (by omega : 0 ≤ b - a)]
      nlinarith
    have h1 := hpow a k
    have hc : ρ (a + ((k + 1 : ℕ) : ℤ) * M) = ν ^ (k + 1) * ρ a := by
      simp only [hρ, hco, zpow_natCast]
    rcases htri hab hk with h | h | h
    · exact h.2
    · exact h.1
    · linarith [h.1]
  refine ⟨fun a => hsign a 0, hmono, fun r hr => ?_⟩
  obtain ⟨i₁, hi₁⟩ : ∃ i, ρ i ≤ r := by
    rcases lt_or_gt_of_ne (hne 0) with h | h
    · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r / ρ 0) (y := ν) (by nlinarith [hstep 0])
      refine ⟨0 + (k : ℤ) * M, ?_⟩
      simp only [hρ, hco, zpow_natCast]
      exact ((div_lt_iff_of_neg h).1 hk).le
    · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (x := r / ρ 0) (y := ν)
        (div_pos (by nlinarith) h) (by nlinarith [hstep 0])
      refine ⟨0 + (k : ℤ) * M, ?_⟩
      simp only [hρ, hco, zpow_natCast]
      exact ((lt_div_iff₀ h).1 hk).le
  obtain ⟨i₂, hi₂⟩ : ∃ i, r < ρ i := by
    rcases lt_or_gt_of_ne (hne 0) with h | h
    · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (ρ 0 / r) (y := ν) (by nlinarith [hstep 0])
      refine ⟨0 + -(k : ℤ) * M, ?_⟩
      simp only [hρ, hco, zpow_neg, zpow_natCast, inv_mul_eq_div]
      rw [lt_div_iff₀ (by positivity)]
      have hr' : r < 0 := by nlinarith
      have := (div_lt_iff_of_neg hr').1 hk
      linarith
    · have hr' : 0 < r := by nlinarith
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (x := ρ 0 / r) (y := ν)
        (div_pos h hr') (by nlinarith [hstep 0])
      refine ⟨0 + -(k : ℤ) * M, ?_⟩
      simp only [hρ, hco, zpow_neg, zpow_natCast, inv_mul_eq_div]
      rw [lt_div_iff₀ (by positivity)]
      have := (lt_div_iff₀ hr').1 hk
      linarith
  obtain ⟨i, hi, hmax⟩ := Int.exists_greatest_of_bdd (P := fun i => r < ρ i)
    ⟨i₁, fun i hi => le_of_not_gt fun h => (hi₁.trans_lt hi).not_gt (hmono _ _ h)⟩ ⟨i₂, hi₂⟩
  exact ⟨i, le_of_not_gt fun h => by linarith [hmax (i + 1) h], hi⟩

/-- A pair which crosses no arc of the family and enters no corner of the chain is on one side of
the axis. -/
theorem sameSide_of_chain {u v : Cusp} (hcr : ∀ t, IsFamilyLift A t → ¬ Cr t (u, v))
    (hu : ∀ j, z j = u → ¬ sbtw (z (j - 1)) v (z (j + 1)))
    (hv : ∀ j, z j = v → ¬ sbtw (z (j - 1)) u (z (j + 1))) : SameSide γ u v := by
  obtain ⟨hs, hmono, hcover⟩ := axisCoord_chain hγ hm hshift hA hz
  by_contra hn
  rw [sameSide_iff_axisCoord hγ, not_lt] at hn
  have key : ∀ u v : Cusp, 0 < axisCoord γ u * axisCoord γ (z 0) →
      axisCoord γ u * axisCoord γ v ≤ 0 → (∀ t, IsFamilyLift A t → ¬ Cr t (u, v)) →
      (∀ j, z j = u → ¬ sbtw (z (j - 1)) v (z (j + 1))) → False := by
    intro u v hu0 huv hcr hu
    obtain ⟨i, h1, h2⟩ := hcover _ hu0
    have hout : ∀ a b, axisCoord γ (z b) < axisCoord γ (z a) →
        axisCoord γ v < axisCoord γ (z b) ∨ axisCoord γ (z a) < axisCoord γ v := fun a b hab => by
      by_contra! hc
      have := hs a
      have := hs b
      have h0 := axisCoord_ne_zero hγ v
      rcases lt_or_gt_of_ne (axisCoord_ne_zero hγ (z 0)) with h | h
      · nlinarith [lt_of_le_of_ne (le_of_not_gt fun hp => by nlinarith) h0]
      · nlinarith [lt_of_le_of_ne (le_of_not_gt fun hp => by nlinarith) h0.symm]
    rcases h1.lt_or_eq with h1 | h1
    · refine hcr _ (hz.isLift i).swap ⟨z (i + 1), z i, u, v, rfl, rfl, ?_, ?_⟩
      · exact (sbtw_iff_axisCoord hγ _ _ _).2 (Or.inl ⟨h1, h2⟩)
      · rw [sbtw_iff_axisCoord hγ]
        rcases hout i (i + 1) (hmono _ _ (by omega)) with h | h
        · exact Or.inr (Or.inl ⟨h, h1.trans h2⟩)
        · exact Or.inr (Or.inr ⟨h1.trans h2, h⟩)
    · refine hu (i + 1) (axisCoord_injective hγ h1) ?_
      rw [add_sub_cancel_right, sbtw_iff_axisCoord hγ]
      have h3 : axisCoord γ (z (i + 1 + 1)) < axisCoord γ (z i) := hmono _ _ (by omega)
      rcases hout i (i + 1 + 1) h3 with h | h
      · exact Or.inr (Or.inl ⟨h, h3⟩)
      · exact Or.inr (Or.inr ⟨h3, h⟩)
  have hu0 := axisCoord_ne_zero hγ u
  have hv0 := axisCoord_ne_zero hγ v
  have hz0 := axisCoord_ne_zero hγ (z 0)
  rcases lt_or_gt_of_ne (mul_ne_zero hu0 hz0) with h | h
  · refine key v u ?_ (by linarith) (fun t ht hx => hcr t ht ?_) hv
    · by_contra! hc
      nlinarith [mul_pos_of_neg_of_neg h (hc.lt_of_ne (mul_ne_zero hv0 hz0)), mul_self_pos.2 hz0,
        mul_ne_zero hu0 hv0]
    · simpa only [Cr, Sym2.eq_swap (a := v)] using hx
  · exact key u v h hn hcr hu

/-- The lifts of the family are not separated by the axis. -/
theorem sameSide_of_isFamilyLift {s : Cusp × Cusp} (h : IsFamilyLift A s) :
    SameSide γ s.1 s.2 := by
  refine sameSide_of_chain hγ hm hshift hA hz (fun t ht => not_cr_of_isFamilyLift hA ht h)
    (fun j e => ?_) fun j e => ?_ <;>
    (have := hz.consecutive (j - 1); rw [sub_add_cancel, show j - 1 + 2 = j + 1 by ring, e] at this)
  exacts [this _ h, this _ h.swap]

/-- An axis which separates no side of the chain does not cross the axis of the chain. -/
theorem not_axesCross_of_chain
    (h : ∀ i, SameSide δ (z i) (z (i + 1))) : ¬ AxesCross γ δ := by
  rw [axesCross_iff_axisValue hγ]
  intro hx
  obtain ⟨hs, hmono, hcover⟩ := axisCoord_chain hγ hm hshift hA hz
  obtain ⟨B, hB⟩ := axisForm_eq_coord hγ δ
  set Ql := axisValue δ (axisLo γ)
  set Qh := axisValue δ (axisHi γ)
  have hQl : Ql ≠ 0 := right_ne_zero_of_mul hx.ne
  -- the root on the side of the chain
  obtain ⟨r, hr, hr0⟩ : ∃ r : ℝ, Ql * r ^ 2 + B * r + Qh = 0 ∧ 0 < r * axisCoord γ (z 0) := by
    have hD : 0 ≤ B ^ 2 - 4 * Ql * Qh := by nlinarith
    have hroot : ∀ S : ℝ, S ^ 2 = B ^ 2 - 4 * Ql * Qh →
        Ql * ((-B + S) / (2 * Ql)) ^ 2 + B * ((-B + S) / (2 * Ql)) + Qh = 0 := fun S hS => by
      field_simp
      linear_combination hS
    set r₁ := (-B + √(B ^ 2 - 4 * Ql * Qh)) / (2 * Ql)
    set r₂ := (-B + -√(B ^ 2 - 4 * Ql * Qh)) / (2 * Ql)
    have h1 := hroot _ (Real.sq_sqrt hD)
    have h2 := hroot _ ((neg_sq _).trans (Real.sq_sqrt hD))
    have hp : r₁ * r₂ < 0 := by
      have e : r₁ * r₂ * (Ql * Ql) = Ql * Qh := by
        simp only [r₁, r₂]
        field_simp
        linear_combination -Real.sq_sqrt hD
      nlinarith [mul_self_pos.2 hQl]
    have hz0 := axisCoord_ne_zero hγ (z 0)
    rcases lt_or_gt_of_ne (mul_ne_zero (left_ne_zero_of_mul hp.ne) hz0) with h' | h'
    · refine ⟨r₂, h2, ?_⟩
      by_contra! hc
      nlinarith [mul_nonneg_of_nonpos_of_nonpos h'.le hc, mul_self_pos.2 hz0]
    · exact ⟨r₁, h1, h'⟩
  have hr1 : r ≠ 0 := left_ne_zero_of_mul hr0.ne'
  obtain ⟨i, hi1, hi2⟩ := hcover r hr0
  -- the form at a cusp of the chain has the sign of its distance from the root
  have hval : ∀ a, ∃ p : ℝ, 0 < p ∧ (axisForm δ (vec (z a)) : ℝ) =
      p * (Ql * axisCoord γ (z 0)) * (axisCoord γ (z a) - r) := fun a => by
    have e := hB (z a)
    set x := axisCoord γ (z a)
    set L := ((vec (z a)).1 : ℝ) - axisLo γ * (vec (z a)).2
    have hd := sub_pos.2 (axisLo_lt_axisHi hγ)
    have hq : (Ql * x ^ 2 + B * x + Qh) = (x - r) * (Ql * x - Qh / r) := by
      field_simp
      linear_combination x * hr
    have hL := (factors_ne_zero hγ (z a)).2
    refine ⟨L ^ 2 / (axisHi γ - axisLo γ) ^ 2 *
      ((Ql * x - Qh / r) / (Ql * axisCoord γ (z 0))), mul_pos ?_ ?_, ?_⟩
    · exact div_pos (sq_pos_of_ne_zero hL) (pow_pos hd 2)
    · have hxz := hs a
      have hQ : 0 < (Ql * x - Qh / r) * (Ql * axisCoord γ (z 0)) := by
        have e1 : (Ql * x - Qh / r) * (Ql * axisCoord γ (z 0)) =
            Ql * Ql * (x * axisCoord γ (z 0)) -
              Qh * Ql * axisCoord γ (z 0) ^ 2 / (r * axisCoord γ (z 0)) := by
          field_simp
        have := mul_pos (mul_self_pos.2 hQl) hxz
        have : Qh * Ql * axisCoord γ (z 0) ^ 2 / (r * axisCoord γ (z 0)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hx.le (sq_nonneg _)) hr0.le
        linarith
      exact (div_pos_iff.2 (mul_pos_iff.1 hQ))
    · have hz0 := axisCoord_ne_zero hγ (z 0)
      calc (axisForm δ (vec (z a)) : ℝ)
          = L ^ 2 * ((x - r) * (Ql * x - Qh / r)) / (axisHi γ - axisLo γ) ^ 2 := by
            rw [← hq, ← e]
            field_simp
        _ = _ := by field_simp
  obtain ⟨p, hp, ep⟩ := hval i
  obtain ⟨p', hp', ep'⟩ := hval (i + 1)
  have hi : (0 : ℝ) < axisForm δ (vec (z i)) * axisForm δ (vec (z (i + 1))) := by
    exact_mod_cast (h i)
  rw [ep, ep'] at hi
  have : (axisCoord γ (z i) - r) * (axisCoord γ (z (i + 1)) - r) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  nlinarith [mul_nonneg (mul_nonneg hp.le hp'.le) (mul_self_nonneg (Ql * axisCoord γ (z 0)))]

/-- The axis of the monodromy gives a class avoided by the family, and every such class is this
one or is adjacent to it. -/
theorem exists_axisClass_of_chain (hmem : γ ∈ Γ) : ∃ c : AxisClass Γ, IsAxisOf γ c ∧
    (∀ a ∈ A, ArcAvoids a c) ∧
    ∀ d, (∀ a ∈ A, ArcAvoids a d) → c = d ∨ (axisGraph Γ).Adj c d := by
  have hlift : ∀ s, IsFamilyLift A s → ∀ k ∈ Γ, SameSide (k * γ * k⁻¹) s.1 s.2 := fun s hs k hk => by
    have := sameSide_of_isFamilyLift hγ hm hshift hA hz (hs.smul (deck ⟨k⁻¹, Γ.inv_mem hk⟩))
    rw [Prod.smul_fst, Prod.smul_snd, deck_smul, deck_smul, sameSide_conj_inv] at this
    simpa using this
  have hsimple : IsSimpleHyperbolic Γ γ := ⟨hmem, hγ, fun k hk =>
    not_axesCross_of_chain hγ hm hshift hA hz fun i =>
      hlift _ (hz.isLift i) k hk⟩
  have hc : IsAxisOf γ (Quot.mk _ ⟨γ, hsimple⟩ : AxisClass Γ) := ⟨hsimple, rfl⟩
  refine ⟨_, hc, fun a ha => (arcAvoids_iff hc a).2 fun s hs => hlift s ⟨a, ha, hs⟩,
    fun d hd => ?_⟩
  obtain ⟨δ, hδ⟩ := exists_isAxisOf d
  refine or_iff_not_imp_left.2 fun hne => (axisGraph_adj_iff hc hδ).2 ⟨hne, fun k hk => ?_⟩
  refine not_axesCross_of_chain hγ hm hshift hA hz fun i => ?_
  obtain ⟨a, ha, hl⟩ := hz.isLift i
  exact hd a ha _ hl _ (hδ.conj hk)

end Shift

end Surface
