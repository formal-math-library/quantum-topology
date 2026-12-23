/-
Tame bounds for the jets of compositions with smooth functions.
-/
import Canon.Lemmas.Parabolic.Torus.Jet

/-!
# Jets of compositions

If `G` is smooth and the jets of order `j` of the functions `J b` stay bounded, then for every
`k ≤ 2 j + 1` the jet of order `k` of `y ↦ G (J y)` grows at most linearly in the jets of order
`k` of the `J b`:

* `Parabolic.exists_jet_comp_le`: for `G` of finitely many real variables;
* `Parabolic.exists_jet_comp_le_of_periodic`: for `G (t, y, J y)`, periodic in `y`, with the time in
  a bounded interval, uniformly in the point.
-/

open scoped ContDiff Topology
open Finset

noncomputable section

namespace Parabolic

variable {d : ℕ} {κ : Type*} [Fintype κ]

/-- The chain rule for a function of finitely many functions on the torus. -/
theorem pd_comp [DecidableEq κ] {G : (κ → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G)
    {J : κ → (Fin d → ℝ) → ℝ} (hJ : ∀ b, ContDiff ℝ ∞ (J b)) (i : Fin d) :
    pd i (fun y => G (fun b => J b y)) =
      ∑ b, (fun y => fderiv ℝ G (fun c => J c y) (Pi.single b 1)) * pd i (J b) := by
  funext x
  have hd : ∀ b, HasFDerivAt (J b) (fderiv ℝ (J b) x) x := fun b =>
    ((hJ b).differentiable (by simp) x).hasFDerivAt
  have h := ((hG.differentiable (by simp) (fun b => J b x)).hasFDerivAt).comp x
    (hasFDerivAt_pi.2 hd)
  have e : ∀ v : κ → ℝ, v = ∑ b, v b • (Pi.single b 1 : κ → ℝ) := fun v => by
    funext c
    simp [Finset.sum_apply, Pi.single_apply]
  change fderiv ℝ (fun y => G (fun b => J b y)) x (Pi.single i 1) = _
  rw [show (fun y => G (fun b => J b y)) = G ∘ fun y b => J b y from rfl, h.fderiv,
    ContinuousLinearMap.comp_apply]
  conv_lhs => rw [e ((ContinuousLinearMap.pi fun b => fderiv ℝ (J b) x) (Pi.single i 1)), map_sum]
  simp [pd, Finset.sum_apply, mul_comm]

/-- A function of finitely many smooth functions is smooth. -/
theorem contDiff_comp {G : (κ → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) {J : κ → (Fin d → ℝ) → ℝ}
    (hJ : ∀ b, ContDiff ℝ ∞ (J b)) : ContDiff ℝ ∞ (fun y => G (fun b => J b y)) :=
  hG.comp (contDiff_pi.2 hJ)

/-- The jet of a composition grows linearly in the jets of the inner functions, as long as their
jets of half the order are bounded. -/
theorem exists_jet_comp_le {j k : ℕ} (hk : k ≤ 2 * j + 1) (R : ℝ) :
    ∀ G : (κ → ℝ) → ℝ, ContDiff ℝ ∞ G →
      ∃ C, 0 ≤ C ∧ ∀ J : κ → (Fin d → ℝ) → ℝ, (∀ b, ContDiff ℝ ∞ (J b)) → ∀ x,
        ∑ b, jet j (J b) x ≤ R →
        jet k (fun y => G (fun b => J b y)) x ≤ C * (1 + ∑ b, jet k (J b) x) := by
  classical
  have bound : ∀ G : (κ → ℝ) → ℝ, ContDiff ℝ ∞ G →
      ∃ C, 0 ≤ C ∧ ∀ J : κ → (Fin d → ℝ) → ℝ, ∀ x,
        ∑ b, jet j (J b) x ≤ R → |G (fun b => J b x)| ≤ C := by
    intro G hG
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := fun _ : κ => -R) (b := fun _ : κ => R)).exists_bound_of_continuousOn
      hG.continuous.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun J x hJ => (hC _ ?_).trans (le_max_left _ _)⟩
    have h : ∀ b, |J b x| ≤ R := fun b => ((abs_le_jet j (J b) x).trans
      (Finset.single_le_sum (f := fun b => jet j (J b) x) (fun _ _ => jet_nonneg _ _ _)
        (Finset.mem_univ b))).trans hJ
    exact ⟨fun b => (abs_le.1 (h b)).1, fun b => (abs_le.1 (h b)).2⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro G hG
    obtain ⟨B, hB0, hB⟩ := bound G hG
    rcases k with _ | k
    · refine ⟨B, hB0, fun J _ x hJ => (hB J x hJ).trans ?_⟩
      exact le_mul_of_one_le_right hB0
        (le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => jet_nonneg _ _ _))
    have hG' : ∀ b, ContDiff ℝ ∞ (fun v => fderiv ℝ G v (Pi.single b 1)) := fun b =>
      (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    choose C hC0 hC using fun (b : κ) (i : Fin (k + 1)) =>
      ih i.1 i.2 (by omega) (fun v => fderiv ℝ G v (Pi.single b 1)) (hG' b)
    have hCs : 0 ≤ ∑ b, ∑ i, C b i := Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun i _ => hC0 b i
    refine ⟨B + 3 ^ k * (∑ b, ∑ i, C b i) * (1 + max R 0),
      add_nonneg hB0 (mul_nonneg (mul_nonneg (by positivity) hCs) (by positivity)),
      fun J hJ x hR => ?_⟩
    set Q := ∑ b, jet (k + 1) (J b) x with hQ
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun b _ => jet_nonneg _ _ _
    set D : κ → (Fin d → ℝ) → ℝ := fun b y => fderiv ℝ G (fun c => J c y) (Pi.single b 1) with hD
    have hDs : ∀ b, ContDiff ℝ ∞ (D b) := fun b => contDiff_comp (hG' b) hJ
    have key : ∀ (b : κ) (i : Fin (k + 1)),
        jet i.1 (D b) x * jet (k + 1 - i.1) (J b) x ≤ C b i * ((1 + max R 0) * (1 + Q)) := by
      intro b i
      have hi : i.1 ≤ k := Nat.lt_succ_iff.1 i.2
      refine (mul_le_mul_of_nonneg_right (hC b i J hJ x hR) (jet_nonneg _ _ _)).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hC0 b i)
      rcases le_or_gt i.1 j with h | h
      · refine mul_le_mul (add_le_add le_rfl ((Finset.sum_le_sum fun c _ =>
          jet_mono h (J c) x).trans (hR.trans (le_max_left _ _)))) ?_ (jet_nonneg _ _ _)
          (by positivity)
        exact ((jet_mono (Nat.sub_le _ _) (J b) x).trans
          (Finset.single_le_sum (f := fun b => jet (k + 1) (J b) x) (fun _ _ => jet_nonneg _ _ _)
            (Finset.mem_univ b))).trans (le_add_of_nonneg_left zero_le_one)
      · rw [mul_comm]
        refine mul_le_mul ((((jet_mono (by omega) (J b) x).trans
          (Finset.single_le_sum (f := fun b => jet j (J b) x) (fun _ _ => jet_nonneg _ _ _)
            (Finset.mem_univ b))).trans (hR.trans (le_max_left _ _))).trans
              (le_add_of_nonneg_left zero_le_one)) ?_
          (add_nonneg zero_le_one (Finset.sum_nonneg fun c _ => jet_nonneg _ _ _)) (by positivity)
        exact add_le_add le_rfl (Finset.sum_le_sum fun c _ => jet_mono (by omega) (J c) x)
    calc jet (k + 1) (fun y => G (fun b => J b y)) x
        ≤ B + ∑ p, ∑ b, 3 ^ k * ∑ i : Fin (k + 1),
            jet i.1 (D b) x * jet (k - i.1) (pd p (J b)) x := by
          refine add_le_add (hB J x hR) (Finset.sum_le_sum fun p _ => ?_)
          rw [pd_comp hG hJ p]
          refine (jet_sum_le k _ (fun b _ => (hDs b).mul (contDiff_pd (hJ b) p)) x).trans
            (Finset.sum_le_sum fun b _ => ?_)
          refine (jet_mul_le_sum k (hDs b) (contDiff_pd (hJ b) p) x).trans (le_of_eq ?_)
          rw [Finset.sum_range (fun i => jet i (D b) x * jet (k - i) (pd p (J b)) x)]
      _ ≤ B + 3 ^ k * ∑ b, ∑ i : Fin (k + 1), jet i.1 (D b) x * jet (k + 1 - i.1) (J b) x := by
          refine add_le_add le_rfl ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_le_sum fun b _ => ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
          rw [← Finset.mul_sum, Nat.succ_sub (Nat.lt_succ_iff.1 i.2)]
          exact mul_le_mul_of_nonneg_left (sum_jet_pd_le _ (J b) x) (jet_nonneg _ _ _)
      _ ≤ B + 3 ^ k * ∑ b, ∑ i : Fin (k + 1), C b i * ((1 + max R 0) * (1 + Q)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun i _ => key b i) (by positivity))
      _ ≤ _ := by
          simp only [← Finset.sum_mul]
          refine le_trans (add_le_add (le_mul_of_one_le_right hB0
            (le_add_of_nonneg_right hQ0)) le_rfl) (le_of_eq ?_)
          ring

/-- The partial derivative commutes with translations. -/
theorem pd_comp_add (f : (Fin d → ℝ) → ℝ) (v : Fin d → ℝ) (i : Fin d) :
    pd i (fun y => f (y + v)) = fun y => pd i f (y + v) := by
  funext y
  simp [pd, fderiv_comp_add_right]

/-- The jet commutes with translations. -/
theorem jet_comp_add (k : ℕ) (f : (Fin d → ℝ) → ℝ) (v x : Fin d → ℝ) :
    jet k (fun y => f (y + v)) x = jet k f (x + v) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp [jet, pd_comp_add, ih]

/-- The jet of a coordinate function. -/
theorem jet_coord_le (k : ℕ) (p : Fin d) (x : Fin d → ℝ) :
    jet k (fun y => y p) x ≤ |x p| + 1 := by
  have h : ∀ i : Fin d, pd i (fun y : Fin d → ℝ => y p) =
      fun _ => (Pi.single i 1 : Fin d → ℝ) p := by
    intro i
    funext y
    simp [pd, (hasFDerivAt_apply (𝕜 := ℝ) p y).fderiv]
  rcases k with _ | k
  · exact le_add_of_nonneg_right zero_le_one
  · refine add_le_add le_rfl ?_
    simp [h, Pi.single_apply, apply_ite]

/-- The jet of `y ↦ G (t, y, J y)`, for `G` periodic in the point and `t` in a bounded interval,
grows linearly in the jets of `J`, uniformly in the point. -/
theorem exists_jet_comp_le_of_periodic {j k : ℕ} (hk : k ≤ 2 * j + 1)
    {G : ℝ → (Fin d → ℝ) → (κ → ℝ) → ℝ}
    (hG : ContDiff ℝ ∞ (fun z : ℝ × (Fin d → ℝ) × (κ → ℝ) => G z.1 z.2.1 z.2.2))
    (hGp : ∀ t x p u, G t (x + Pi.single p 1) u = G t x u) (τ R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t, |t| ≤ τ → ∀ J : κ → (Fin d → ℝ) → ℝ, (∀ b, ContDiff ℝ ∞ (J b)) → ∀ x,
      ∑ b, jet j (J b) x ≤ R →
      jet k (fun y => G t y (fun b => J b y)) x ≤ C * (1 + ∑ b, jet k (J b) x) := by
  have hG' : ContDiff ℝ ∞ (fun v : Option (Fin d ⊕ κ) → ℝ =>
      G (v none) (fun p => v (some (.inl p))) (fun b => v (some (.inr b)))) :=
    hG.comp ((contDiff_apply ℝ ℝ (none : Option (Fin d ⊕ κ))).prodMk
      ((contDiff_pi.2 fun p => contDiff_apply ℝ ℝ (some (Sum.inl p))).prodMk
        (contDiff_pi.2 fun b => contDiff_apply ℝ ℝ (some (Sum.inr b)))))
  obtain ⟨C, hC0, hC⟩ := exists_jet_comp_le (d := d) hk (τ + 2 * d + R) _ hG'
  refine ⟨C * (1 + (max τ 0 + 2 * d)), mul_nonneg hC0 (by positivity), fun t ht J hJ x hR => ?_⟩
  obtain ⟨x₀, m, hx₀, rfl⟩ : ∃ (x₀ : Fin d → ℝ) (m : Fin d → ℤ),
      (∀ p, |x₀ p| ≤ 1) ∧ x = x₀ + fun p => (m p : ℝ) := by
    refine ⟨fun p => Int.fract (x p), fun p => ⌊x p⌋, fun p => ?_,
      funext fun p => (Int.fract_add_floor (x p)).symm⟩
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  set v : Fin d → ℝ := fun p => (m p : ℝ) with hv
  set J' : Option (Fin d ⊕ κ) → (Fin d → ℝ) → ℝ := fun o y =>
    match o with
    | none => t
    | some (.inl p) => y p
    | some (.inr b) => J b (y + v) with hJ'
  have hJs : ∀ o, ContDiff ℝ ∞ (J' o) := by
    rintro (_ | p | b)
    · exact contDiff_const
    · exact contDiff_apply ℝ ℝ p
    · exact (hJ b).comp (contDiff_id.add contDiff_const)
  have hsum : ∀ i : ℕ, ∑ o, jet i (J' o) x₀ ≤ |t| + 2 * d + ∑ b, jet i (J b) (x₀ + v) := by
    intro i
    have h1 : ∑ p, jet i (fun y : Fin d → ℝ => y p) x₀ ≤ 2 * d := by
      refine (Finset.sum_le_card_nsmul _ _ 2 fun p _ => ?_).trans (le_of_eq ?_)
      · exact (jet_coord_le i p x₀).trans ((add_le_add (hx₀ p) le_rfl).trans (by norm_num))
      · simp [mul_comm]
    simp only [Fintype.sum_option, Fintype.sum_sum_type, hJ', jet_const, jet_comp_add]
    linarith
  have e : (fun y => G t y (fun b => J b y)) =
      fun y => (fun z => G t z fun b => J b (z + v)) (y + -v) := by
    funext y
    have hp : IsPeriodic (fun z : Fin d → ℝ => G t z fun b => J b y) := fun z p => hGp t z p _
    have h := hp.add_int (y + -v) m
    simp only [neg_add_cancel_right] at h ⊢
    rw [← h]
    rw [show y + -v + (fun i => (m i : ℝ)) = y from neg_add_cancel_right y v]
  rw [e, jet_comp_add k (fun z => G t z fun b => J b (z + v)) (-v), add_neg_cancel_right]
  refine (hC J' hJs x₀ ((hsum j).trans (by linarith))).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  have hQ : 0 ≤ ∑ b, jet k (J b) (x₀ + v) := Finset.sum_nonneg fun b _ => jet_nonneg _ _ _
  have hd0 : (0 : ℝ) ≤ max τ 0 + 2 * d := by positivity
  nlinarith [hsum k, mul_nonneg hd0 hQ, ht.trans (le_max_left τ 0)]

end Parabolic
