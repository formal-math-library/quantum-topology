/-
Near dilations move the blow-up of a configuration by a bounded amount.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Blowup
import Canon.Lemmas.QuantisationTheory.BVBFV.NearDilation

/-!
# Velocities of the blown-up configuration

Points in coordinates are placed in a Euclidean space by maps with bounded derivatives which are
shared in a class, separate the points of a class at least in proportion to their coordinates and
keep points of different classes apart.  Near dilations of the coordinates then move the blown-up
configuration by a bounded amount.

## Main definitions

* `QuantisationTheory.BVBFV.IsPlacing`: these maps.

## Main results

* `QuantisationTheory.BVBFV.exists_velocityBound`: the bound.
-/

open FieldTheoryResults.BVBFV Function

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m D : ℕ}

theorem supNorm_le_norm (d : EuclideanSpace ℝ (Fin n)) : supNorm d ≤ ‖d‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg d)).2 fun a => PiLp.norm_apply_le d a

/-- The maps `g`, with derivatives `g'`, **place** the points of the sets `B` in classes `cl`,
with constant `M`. -/
structure IsPlacing {γ : Type*} (cl : Fin m → γ) (B : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin D))
    (g' : Fin m → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin D)) (M : ℝ) : Prop where
  /-- The constant is at least one. -/
  one_le : 1 ≤ M
  /-- Points of a class are placed alike. -/
  congr : ∀ p q, cl p = cl q → B p = B q ∧ g p = g q ∧ g' p = g' q
  /-- The derivatives are bounded. -/
  bound : ∀ r, ∀ a ∈ B r, ‖g' r a‖ ≤ M
  /-- They are Lipschitz. -/
  lipschitz : ∀ r, ∀ a ∈ B r, ∀ b ∈ B r, ‖g' r a - g' r b‖ ≤ M * ‖a - b‖
  /-- They approximate to second order. -/
  taylor : ∀ r, ∀ a ∈ B r, ∀ b ∈ B r, ‖g r a - g r b - g' r b (a - b)‖ ≤ M * ‖a - b‖ ^ 2
  /-- The maps are bounded below on differences. -/
  lower : ∀ r, ∀ a ∈ B r, ∀ b ∈ B r, ‖a - b‖ ≤ M * ‖g r a - g r b‖
  /-- Different classes stay apart. -/
  apart : ∀ p q, cl p ≠ cl q → ∀ a ∈ B p, ∀ b ∈ B q, 1 ≤ M * ‖g p a - g q b‖

/-- A placing takes configurations separated in each class to distinct points. -/
theorem IsPlacing.injective {γ : Type*} {cl : Fin m → γ} {B : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin D)}
    {g' : Fin m → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin D)} {M : ℝ}
    (h : IsPlacing cl B g g' M) {z : Fin m → EuclideanSpace ℝ (Fin n)} (hz : ∀ r, z r ∈ B r)
    (hne : ∀ p q, cl p = cl q → p ≠ q → z p ≠ z q) : Injective fun r => g r (z r) := by
  intro p q he
  by_contra hpq
  by_cases hc : cl p = cl q
  · obtain ⟨hB, hg, -⟩ := h.congr p q hc
    have h1 := h.lower p (z p) (hz p) (z q) (hB ▸ hz q)
    have he' : g p (z p) = g p (z q) := by
      simp only at he
      rwa [← hg] at he
    rw [he', sub_self, norm_zero, mul_zero] at h1
    exact hne p q hc hpq (sub_eq_zero.1 (norm_le_zero_iff.1 h1))
  · have h1 := h.apart p q hc (z p) (hz p) (z q) (hz q)
    simp only at he
    rw [he, sub_self, norm_zero, mul_zero] at h1
    linarith

/-- **Near dilations move the blown-up configuration by a bounded amount.** -/
theorem exists_velocityBound {γ : Type*} {cl : Fin m → γ}
    {B : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin D)}
    {g' : Fin m → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin D)} {M : ℝ}
    (h : IsPlacing cl B g g' M) {C : ℝ} (hC : 0 ≤ C) :
    ∃ C' : ℝ, ∀ z : Fin m → EuclideanSpace ℝ (Fin n), (∀ r, z r ∈ B r) →
      (∀ p q, cl p = cl q → p ≠ q → z p ≠ z q) → ∀ v, IsNearDilation cl C z v →
        ‖fderiv ℝ blowupMap (fun r => g r (z r)) fun r => g' r (z r) (v r)‖ ≤ C' := by
  refine ⟨max (M * C) (2 * m * (4 * M ^ 2 * C * (n + 1))), fun z hz hne v hv => ?_⟩
  obtain ⟨hvC, σ, lam, hlam, hlamσ, hpair⟩ := hv
  have hM : 0 ≤ M := zero_le_one.trans h.one_le
  have hx := h.injective hz hne
  set x : Fin m → EuclideanSpace ℝ (Fin D) := fun r => g r (z r) with hxdef
  set w : Fin m → EuclideanSpace ℝ (Fin D) := fun r => g' r (z r) (v r) with hwdef
  have hvr : ∀ r, ‖v r‖ ≤ C := fun r => (norm_le_pi_norm v r).trans hvC
  have hwr : ∀ r, ‖w r‖ ≤ M * C := fun r =>
    ((g' r (z r)).le_opNorm _).trans (mul_le_mul (h.bound r _ (hz r)) (hvr r) (norm_nonneg _) hM)
  have hd := (contDiffAt_blowupMap hx).differentiableAt (by simp)
  rw [Prod.norm_def]
  refine max_le_max ?_ ?_
  · have h1 := ((ContinuousLinearMap.fst ℝ (Fin m → EuclideanSpace ℝ (Fin D))
      (Finset (Fin m) → Fin m → EuclideanSpace ℝ (Fin D))).hasFDerivAt.comp x
        hd.hasFDerivAt).unique (hasFDerivAt_id x)
    rw [show (fderiv ℝ blowupMap x w).1 = w from congrArg (fun T => T w) h1]
    exact (pi_norm_le_iff_of_nonneg (mul_nonneg hM hC)).2 hwr
  have hK : 0 ≤ 4 * M ^ 2 * C * ((n : ℝ) + 1) := by positivity
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun S =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  -- points of the class of a pair, and the second order error
  have hclass : ∀ p q, cl p = cl q → ‖z p - z q‖ ≤ M * ‖x p - x q‖ ∧ ∀ (c : ℝ),
      ‖(w p - w q) - c • (x p - x q)‖ ≤ M * ‖(v p - v q) - c • (z p - z q)‖ +
        M * ‖z p - z q‖ * C + 2 * |c| * M * ‖z p - z q‖ ^ 2 := by
    intro p q hpq
    obtain ⟨hB, hg, hg'⟩ := h.congr p q hpq
    have hq : z q ∈ B p := hB ▸ hz q
    refine ⟨by simpa [hxdef, ← hg] using h.lower p _ (hz p) _ hq, fun c => ?_⟩
    set d := z p - z q
    set A := g' p (z p) - g' p (z q)
    set R := g p (z p) - g p (z q) - g' p (z q) d
    have e : (w p - w q) - c • (x p - x q) =
        g' p (z p) ((v p - v q) - c • d) + A (v q) + c • A d - c • R := by
      simp only [hwdef, hxdef, ← hg, ← hg', A, R, map_sub, map_smul, sub_apply, smul_sub]
      abel
    have hA : ‖A‖ ≤ M * ‖d‖ := h.lipschitz p _ (hz p) _ hq
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add₃_le).trans (add_le_add (add_le_add
      (((g' p (z p)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h.bound p _ (hz p))
        (norm_nonneg _))) ((A.le_opNorm _).trans (mul_le_mul hA (hvr q) (norm_nonneg _)
          (by positivity)))) le_rfl)) le_rfl).trans ?_)
    have h1 : ‖c • A d‖ ≤ |c| * (M * ‖d‖ * ‖d‖) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) (abs_nonneg c)
    have h2 : ‖c • R‖ ≤ |c| * (M * ‖d‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (h.taylor p _ (hz p) _ hq) (abs_nonneg c)
    nlinarith [h1, h2]
  suffices hS : ∃ c : ℝ, ∀ p ∈ S, ∀ q ∈ S, ‖(w p - w q) - c • (x p - x q)‖ ≤
      4 * M ^ 2 * C * ((n : ℝ) + 1) * clusterScale x S by
    obtain ⟨c, hc⟩ := hS
    exact norm_fderiv_blowupMap_snd_le hx hK hc i
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hs0 : 0 ≤ clusterScale x S := Real.sqrt_nonneg _
  have hscale : ∀ p ∈ S, ∀ q ∈ S, cl p = cl q → ‖z p - z q‖ ≤ 2 * M * clusterScale x S :=
    fun p hp q hq hpq => ((hclass p q hpq).1.trans (mul_le_mul_of_nonneg_left
      (norm_sub_le_two_mul_clusterScale x hp hq) hM)).trans_eq (by ring)
  by_cases hcross : ∃ p ∈ S, ∃ q ∈ S, cl p ≠ cl q
  · obtain ⟨a, ha, b, hb, hab⟩ := hcross
    refine ⟨0, fun p _ q _ => ?_⟩
    rw [zero_smul, sub_zero]
    have h1 : 1 ≤ 2 * M * clusterScale x S :=
      (h.apart a b hab _ (hz a) _ (hz b)).trans ((mul_le_mul_of_nonneg_left
        (norm_sub_le_two_mul_clusterScale x ha hb) hM).trans_eq (by ring))
    calc ‖w p - w q‖ ≤ 2 * (M * C) :=
          ((norm_sub_le _ _).trans (add_le_add (hwr p) (hwr q))).trans_eq (by ring)
      _ ≤ 2 * (M * C) * (2 * M * clusterScale x S) := le_mul_of_one_le_right (by positivity) h1
      _ = 4 * M ^ 2 * C * 1 * clusterScale x S := by ring
      _ ≤ _ := by gcongr
  push Not at hcross
  by_cases hhigh : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ σ < supNorm (z p - z q)
  · obtain ⟨a, ha, b, hb, hne', hab⟩ := hhigh
    refine ⟨0, fun p hp q hq => ?_⟩
    rcases eq_or_ne p q with rfl | hpq
    · simp only [sub_self, smul_zero, norm_zero]
      positivity
    have hd1 := hscale p hp q hq (hcross p hp q hq)
    have hv' : ‖v p - v q‖ ≤ 2 * M * C * ((n : ℝ) + 1) * clusterScale x S := by
      rcases le_or_gt (supNorm (z p - z q)) σ with hlo | hhi
      · rw [((hpair p q (hcross p hp q hq) hpq).1 hlo), norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hlam]
        have h1 := norm_le_card_mul (d := z p - z q) (R := σ) fun a =>
          (abs_apply_le_supNorm _ a).trans hlo
        have h2 : lam * σ ≤ C * (2 * M * clusterScale x S) :=
          ((hpair a b (hcross a ha b hb) hne').2 hab).2.trans (mul_le_mul_of_nonneg_left
            ((supNorm_le_norm _).trans (hscale a ha b hb (hcross a ha b hb))) hC)
        calc lam * ‖z p - z q‖ ≤ n * (lam * σ) :=
              (mul_le_mul_of_nonneg_left h1 hlam).trans_eq (by ring)
          _ ≤ n * (C * (2 * M * clusterScale x S)) :=
              mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
          _ ≤ _ := by
              have : 0 ≤ C * (2 * M * clusterScale x S) := by positivity
              nlinarith
      · refine (((hpair p q (hcross p hp q hq) hpq).2 hhi).1.trans (mul_le_mul_of_nonneg_left
          ((supNorm_le_norm _).trans hd1) hC)).trans ?_
        have : 0 ≤ C * (2 * M * clusterScale x S) * n := by positivity
        nlinarith
    refine ((hclass p q (hcross p hp q hq)).2 0).trans ?_
    rw [zero_smul, sub_zero, abs_zero]
    have h3 := mul_le_mul_of_nonneg_left hv' hM
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd1 hM) hC
    have h5 : 0 ≤ 2 * M ^ 2 * C * (n : ℝ) * clusterScale x S := by positivity
    nlinarith
  push Not at hhigh
  refine ⟨lam, fun p hp q hq => ?_⟩
  rcases eq_or_ne p q with rfl | hpq
  · simp only [sub_self, smul_zero, norm_zero]
    positivity
  have hd1 := hscale p hp q hq (hcross p hp q hq)
  have hlo := hhigh p hp q hq hpq
  have h1 : lam * ‖z p - z q‖ ≤ n * C := by
    refine ((mul_le_mul_of_nonneg_left (norm_le_card_mul (R := σ) fun a =>
      (abs_apply_le_supNorm (z p - z q) a).trans hlo) hlam).trans_eq ?_).trans
        (mul_le_mul_of_nonneg_left hlamσ (Nat.cast_nonneg n))
    ring
  refine ((hclass p q (hcross p hp q hq)).2 lam).trans ?_
  rw [(hpair p q (hcross p hp q hq) hpq).1 hlo, sub_self, norm_zero, mul_zero, zero_add,
    abs_of_nonneg hlam]
  have hd0 : 0 ≤ M * ‖z p - z q‖ := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hd0
  have h3 := mul_le_mul_of_nonneg_left hd1 (show 0 ≤ M * C * (2 * n + 1) by positivity)
  have h4 : 0 ≤ 2 * M ^ 2 * C * clusterScale x S := by positivity
  nlinarith

end QuantisationTheory.BVBFV

end
