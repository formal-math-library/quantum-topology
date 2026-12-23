/-
Uniqueness of expansions at the boundary.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Terms
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order.Basic

/-!
# Uniqueness of expansions

A finite sum of terms `y ^ γ (log y) ^ p c(x)` with `Re γ < M` that is conormal of order `M` has
coefficients zero: applying `y ∂_y - γ` lowers the degree in `log y` at `γ` and loses no other
top coefficient.

## Main results

* `KapustinWitten.coeff_eq_zero_of_isConormal`: the uniqueness.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten

variable {X : Type*}

/-- The action of `y ∂_y` on the coefficients of sums of terms. -/
def coeffNormalDeriv (a : ℂ → ℕ → X → ℂ) (γ : ℂ) (p : ℕ) (x : X) : ℂ :=
  γ * a γ p x + ((p : ℂ) + 1) * a γ (p + 1) x

/-- The value at height `y` of the sum with exponents in `Γ` and powers of the logarithm below
`P`. -/
def coeffSum (Γ : Finset ℂ) (P : ℕ) (a : ℂ → ℕ → X → ℂ) (x : X) (y : ℝ) : ℂ :=
  ∑ γ ∈ Γ, ∑ p ∈ Finset.range P, Complex.exp (γ * Real.log y) * (Real.log y : ℂ) ^ p * a γ p x

/-- Coefficients whose sums are, with all their images under `y ∂_y`, `O(y ^ M)` at a point
vanish there, for exponents below `M`. -/
theorem coeff_eq_zero_of_bounds {Γ : Finset ℂ} {P : ℕ} {M η : ℝ} (hη : 0 < η)
    (hΓ : ∀ γ ∈ Γ, γ.re < M) (x : X) : ∀ (N : ℕ) (n : ℂ → ℕ) (a : ℂ → ℕ → X → ℂ),
      ∑ γ ∈ Γ, n γ = N → (∀ γ, n γ ≤ P) → (∀ γ p, n γ ≤ p → a γ p x = 0) →
      (∀ k, ∃ C : ℝ, ∀ y, 0 < y → y < η →
        ‖coeffSum Γ P (coeffNormalDeriv^[k] a) x y‖ ≤ C * y ^ M) →
      ∀ γ ∈ Γ, ∀ p, a γ p x = 0 := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro n a hN hP hv hb γ₁ hγ₁ p₁
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · exact hv γ₁ p₁ (by rw [Finset.sum_eq_zero_iff.1 hN γ₁ hγ₁]; exact Nat.zero_le _)
    obtain ⟨γ₀, hγ₀, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hN.trans_ne hpos.ne')
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
    set n' := Function.update n γ₀ j
    set a' : ℂ → ℕ → X → ℂ := fun γ p y => coeffNormalDeriv a γ p y - γ₀ * a γ p y
    have hN' : ∑ γ ∈ Γ, n' γ < N := by
      rw [← hN]
      refine Finset.sum_lt_sum (fun γ _ => ?_) ⟨γ₀, hγ₀, by simp [n', hj]⟩
      rcases eq_or_ne γ γ₀ with rfl | h
      · simp [n', hj]
      · simp [n', h]
    have hiter : ∀ k γ p, coeffNormalDeriv^[k] a' γ p x =
        coeffNormalDeriv^[k + 1] a γ p x - γ₀ * coeffNormalDeriv^[k] a γ p x := by
      intro k
      induction k with
      | zero => exact fun γ p => rfl
      | succ k ihk =>
        intro γ p
        simp only [Function.iterate_succ_apply', coeffNormalDeriv] at ihk ⊢
        rw [ihk, ihk]
        ring
    have hv' : ∀ γ p, n' γ ≤ p → a' γ p x = 0 := by
      intro γ p hp
      rcases eq_or_ne γ γ₀ with rfl | h
      · simp only [n', Function.update_self] at hp
        simp only [a', coeffNormalDeriv, hv γ (p + 1) (by omega), mul_zero, add_zero, sub_self]
      · simp only [n', Function.update_of_ne h] at hp
        simp only [a', coeffNormalDeriv, hv γ p hp, hv γ (p + 1) (by omega)]
        ring
    have hP' : ∀ γ, n' γ ≤ P := fun γ => by
      rcases eq_or_ne γ γ₀ with rfl | h
      · simp only [n', Function.update_self]; have := hP γ; omega
      · simpa [n', h] using hP γ
    have hb' : ∀ k, ∃ C : ℝ, ∀ y, 0 < y → y < η →
        ‖coeffSum Γ P (coeffNormalDeriv^[k] a') x y‖ ≤ C * y ^ M := by
      intro k
      obtain ⟨C, hC⟩ := hb (k + 1)
      obtain ⟨C', hC'⟩ := hb k
      refine ⟨C + ‖γ₀‖ * C', fun y hy hyη => ?_⟩
      have e : coeffSum Γ P (coeffNormalDeriv^[k] a') x y =
          coeffSum Γ P (coeffNormalDeriv^[k + 1] a) x y -
            γ₀ * coeffSum Γ P (coeffNormalDeriv^[k] a) x y := by
        simp only [coeffSum, hiter, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun p _ => by ring
      rw [e, add_mul, mul_assoc]
      exact (norm_sub_le _ _).trans (add_le_add (hC y hy hyη)
        ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hC' y hy hyη) (norm_nonneg _))))
    have hz := ih _ hN' n' a' rfl hP' hv' hb'
    have hother : ∀ γ ∈ Γ, γ ≠ γ₀ → ∀ p, a γ p x = 0 := by
      intro γ hγ hne' p
      suffices h : ∀ d p, P ≤ p + d → a γ p x = 0 from h P p (by omega)
      intro d
      induction d with
      | zero => exact fun p hp => hv γ p ((hP γ).trans (by omega))
      | succ d ihd =>
        intro p hp
        have := hz γ hγ p
        simp only [a', coeffNormalDeriv, ihd (p + 1) (by omega), mul_zero, add_zero,
          ← sub_mul, mul_eq_zero, sub_eq_zero] at this
        exact this.resolve_left hne'
    have hhigh : ∀ p, a γ₀ (p + 1) x = 0 := fun p => by
      have := hz γ₀ hγ₀ p
      simp only [a', coeffNormalDeriv, add_sub_cancel_left, mul_eq_zero] at this
      exact this.resolve_left (Nat.cast_add_one_ne_zero p)
    have hzero : a γ₀ 0 x = 0 := by
      obtain ⟨C, hC⟩ := hb 0
      have hP0 : 0 ∈ Finset.range P := Finset.mem_range.2 (by have := hP γ₀; omega)
      have key : ∀ y, 0 < y → y < η → ‖a γ₀ 0 x‖ ≤ C * y ^ (M - γ₀.re) := fun y hy hyη => by
        have h := hC y hy hyη
        have e : coeffSum Γ P a x y = Complex.exp (γ₀ * Real.log y) * a γ₀ 0 x := by
          rw [coeffSum, Finset.sum_eq_single_of_mem γ₀ hγ₀ fun γ hγ h' =>
            Finset.sum_eq_zero fun p _ => by rw [hother γ hγ h' p, mul_zero],
            Finset.sum_eq_single_of_mem 0 hP0 fun p _ hp => by
              obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
              rw [hhigh q, mul_zero]]
          simp
        rw [Function.iterate_zero_apply, e, norm_mul, norm_exp_mul_log _ hy] at h
        rwa [Real.rpow_sub hy, ← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos hy _), mul_comm]
      have hlim : Tendsto (fun y : ℝ => C * y ^ (M - γ₀.re)) (𝓝[>] 0) (𝓝 0) := by
        have h := ((Real.continuousAt_rpow_const (0 : ℝ) _
          (Or.inr (sub_pos.2 (hΓ γ₀ hγ₀)).le)).tendsto.const_mul C).mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa [Real.zero_rpow (sub_pos.2 (hΓ γ₀ hγ₀)).ne'] using h
      refine norm_le_zero_iff.1 (ge_of_tendsto hlim ?_)
      filter_upwards [Ioo_mem_nhdsGT hη] with y hy
      exact key y hy.1 hy.2
    rcases eq_or_ne γ₁ γ₀ with rfl | h
    · cases p₁
      exacts [hzero, hhigh _]
    · exact hother γ₁ hγ₁ h p₁

/-- **Uniqueness of expansions.**  A finite sum of terms with exponents below `M` that is conormal
of order `M` has all coefficients zero. -/
theorem coeff_eq_zero_of_isConormal {U : Set (Fin 3 → ℝ)} {Y : ℝ} (hU : IsOpen U) (hY : 0 < Y)
    {M : ℝ} {s : Finset (ℂ × ℕ)} {c : ℂ × ℕ → (Fin 3 → ℝ) → ℂ}
    (hc : ∀ q ∈ s, ContDiffOn ℝ ∞ (c q) U) (hs : ∀ q ∈ s, q.1.re < M)
    (h : IsConormal M (boundaryBox U Y) fun z => ∑ q ∈ s, complexTerm q.1 q.2 (c q) z)
    {q : ℂ × ℕ} (hq : q ∈ s) {x : Fin 3 → ℝ} (hx : x ∈ U) : c q x = 0 := by
  classical
  set Γ := s.image Prod.fst
  set P := s.sup Prod.snd + 1
  set a : ℂ → ℕ → (Fin 3 → ℝ) → ℂ := fun γ p => if (γ, p) ∈ s then c (γ, p) else fun _ => 0
  have hac : ∀ γ p, ContDiffOn ℝ ∞ (a γ p) U := fun γ p => by
    simp only [a]; split_ifs with h'
    exacts [hc _ h', contDiffOn_const]
  have hsP : ∀ q ∈ s, q.2 < P := fun q hq => Nat.lt_succ_of_le (Finset.le_sup hq)
  have hav : ∀ γ p, P ≤ p → a γ p = fun _ => 0 := fun γ p hp => by
    simp only [a]
    rw [if_neg fun h' => (hsP _ h').not_ge hp]
  have hW := isOpen_boundaryBox hU Y
  have hO := hW.inter isOpen_upperPart
  set T : (ℂ → ℕ → (Fin 3 → ℝ) → ℂ) → Coord → ℂ := fun b z =>
    ∑ γ ∈ Γ, ∑ p ∈ Finset.range P, complexTerm γ p (b γ p) z
  have hsum : ∀ z, T a z = ∑ q ∈ s, complexTerm q.1 q.2 (c q) z := fun z => by
    simp only [T]
    rw [← Finset.sum_product', ← Finset.sum_subset (s₁ := s) (s₂ := Γ ×ˢ Finset.range P)
      (fun q hq =>
        Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hq, Finset.mem_range.2 (hsP q hq)⟩)
      fun q _ hq' => by simp [a, hq', complexTerm]]
    exact Finset.sum_congr rfl fun q hq' => by simp [a, hq']
  have hstep : ∀ b : ℂ → ℕ → (Fin 3 → ℝ) → ℂ, (∀ γ p, ContDiffOn ℝ ∞ (b γ p) U) →
      (∀ γ p, P ≤ p → b γ p = fun _ => 0) →
      EqOn (conormalDeriv [3] (T b)) (T (coeffNormalDeriv b)) (boundaryBox U Y ∩ upperPart) := by
    intro b hb hbv z hz
    have hd : ∀ γ p, DifferentiableAt ℝ (complexTerm γ p (b γ p)) z := fun γ p =>
      (contDiffAt_complexTerm γ p hU (hb γ p) hz.1.1 hz.2).differentiableAt (by simp)
    have hd2 : ∀ γ, DifferentiableAt ℝ
        (fun w => ∑ p ∈ Finset.range P, complexTerm γ p (b γ p) w) z := fun γ =>
      DifferentiableAt.fun_sum fun p _ => hd γ p
    have hlin : conormalDeriv [3] (T b) z =
        ∑ γ ∈ Γ, ∑ p ∈ Finset.range P, conormalDeriv [3] (complexTerm γ p (b γ p)) z := by
      simp only [conormalDeriv, T, if_true]
      rw [fderiv_fun_sum fun γ _ => hd2 γ]
      simp only [_root_.sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [fderiv_fun_sum fun p _ => hd γ p, _root_.sum_apply, Finset.smul_sum]
    rw [hlin]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [normalDeriv_complexTerm γ _ hU (hb γ _) hz.1.1 hz.2, Finset.sum_add_distrib]
    have hlast : complexTerm γ (P - 1) (fun x => (P : ℂ) * b γ P x) z = 0 := by
      simp [complexTerm, hbv γ P le_rfl]
    have hshift : ∑ p ∈ Finset.range P, complexTerm γ (p - 1) (fun x => (p : ℂ) * b γ p x) z =
        ∑ p ∈ Finset.range P, complexTerm γ p (fun x => ((p : ℂ) + 1) * b γ (p + 1) x) z := by
      have h1 := Finset.sum_range_succ' (fun p => complexTerm γ (p - 1)
        (fun x => (p : ℂ) * b γ p x) z) P
      rw [Finset.sum_range_succ, hlast, add_zero] at h1
      rw [h1]
      simp [complexTerm]
    rw [hshift, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by simp [coeffNormalDeriv, complexTerm]; ring
  have hk : ∀ k : ℕ, (∀ γ p, ContDiffOn ℝ ∞ (coeffNormalDeriv^[k] a γ p) U) ∧
      (∀ γ p, P ≤ p → coeffNormalDeriv^[k] a γ p = fun _ => 0) ∧
      EqOn (conormalDeriv (List.replicate k 3) (T a)) (T (coeffNormalDeriv^[k] a))
        (boundaryBox U Y ∩ upperPart) := by
    intro k
    induction k with
    | zero => exact ⟨hac, hav, fun z _ => rfl⟩
    | succ k ihk =>
      obtain ⟨h1, h2, h3⟩ := ihk
      refine ⟨fun γ p => ?_, fun γ p hp => funext fun y => ?_, fun z hz => ?_⟩
      · rw [Function.iterate_succ_apply']
        exact (contDiffOn_const.mul (h1 γ p)).add (contDiffOn_const.mul (h1 γ (p + 1)))
      · rw [Function.iterate_succ_apply', coeffNormalDeriv, h2 γ p hp, h2 γ (p + 1) (by omega)]
        simp
      · rw [Function.iterate_succ_apply', List.replicate_succ, ← hstep _ h1 h2 hz]
        simp only [conormalDeriv, (h3.eventuallyEq_of_mem (hO.mem_nhds hz)).fderiv_eq]
  have hbound : ∀ k, ∃ C : ℝ, ∀ y, 0 < y → y < Y / 2 →
      ‖coeffSum Γ P (coeffNormalDeriv^[k] a) x y‖ ≤ C * y ^ M := by
    intro k
    have hK : IsCompact ((fun y : ℝ => (Fin.snoc x y : Coord)) '' Icc 0 (Y / 2)) :=
      isCompact_Icc.image (continuous_pi fun μ => by
        induction μ using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; exact continuous_id
        | cast b => simp only [Fin.snoc_castSucc]; exact continuous_const)
    have h3 : ∀ y : ℝ, (Fin.snoc x y : Coord) 3 = y := fun y =>
      Fin.snoc_last (α := fun _ : Fin 4 => ℝ) y x
    have hKW : (fun y : ℝ => (Fin.snoc x y : Coord)) '' Icc 0 (Y / 2) ⊆ boundaryBox U Y := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨by simpa [Fin.init_snoc] using hx, by
        simp only [h3, abs_of_nonneg hy.1]; linarith [hy.2]⟩
    obtain ⟨C, hC⟩ := (h (List.replicate k (3 : Fin 4)).length).2 _ le_rfl _ hK hKW
    refine ⟨C, fun y hy hyY => ?_⟩
    have hz : (Fin.snoc x y : Coord) ∈ boundaryBox U Y ∩ upperPart :=
      ⟨hKW ⟨y, ⟨hy.le, hyY.le⟩, rfl⟩, (h3 y).symm ▸ hy⟩
    have := hC _ ⟨⟨y, ⟨hy.le, hyY.le⟩, rfl⟩, hz.2⟩
    rw [conormalDeriv_congr hO (fun w _ => (hsum w).symm) _ hz, (hk k).2.2 hz] at this
    simp only [h3] at this
    simpa [T, coeffSum, complexTerm, h3, Fin.init_snoc] using this
  have := coeff_eq_zero_of_bounds (half_pos hY) (fun γ hγ => by
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hγ; exact hs q' hq') x _ (fun _ => P) a rfl
      (fun _ => le_rfl) (fun γ p hp => by rw [hav γ p hp]) hbound q.1 (Finset.mem_image_of_mem _ hq)
      q.2
  simpa [a, hq] using this

end KapustinWitten
