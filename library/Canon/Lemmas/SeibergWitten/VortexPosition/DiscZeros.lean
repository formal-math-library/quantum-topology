/-
The zeros of nearly holomorphic sections on discs.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Entire
import Canon.Lemmas.SeibergWitten.VortexPosition.DiscSection
import Mathlib.Analysis.Complex.AbsMax

/-!
# The zeros of nearly holomorphic sections

A section on a disc that is holomorphic up to a small error `η` is a polynomial times a function
without zeros, up to an error of size `η r ^ n`.

## Main result

* `SeibergWitten.VortexPosition.IsDiscSection.exists_eval_mul_exp`
-/

open Complex EmbeddedContact.Ends Metric Polynomial Set
open MeasurableRiemann SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexPosition

/-- A monic polynomial is not small far from its roots, and not large near them. -/
theorem norm_eval_mem_Icc {P : ℂ[X]} (hP : P.Monic) {z : ℂ} {c C : ℝ} (hc : 0 ≤ c)
    (h : ∀ a, P.eval a = 0 → ‖z - a‖ ∈ Icc c C) :
    ‖P.eval z‖ ∈ Icc (c ^ P.natDegree) (C ^ P.natDegree) := by
  have h1 (a : ℂ) (ha : a ∈ P.roots) := h a ((mem_roots hP.ne_zero).1 ha)
  have h2 := IsAlgClosed.splits P
  rw [h2.natDegree_eq_card_roots, h2.eval_eq_prod_roots_of_monic hP, ← normHom_apply,
    map_multiset_prod, Multiset.map_map, ← Multiset.prod_replicate, ← Multiset.prod_replicate,
    ← Multiset.map_const', ← Multiset.map_const']
  exact ⟨Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => hc) fun a ha => (h1 a ha).1,
    Multiset.prod_map_le_prod_map₀ _ _ (fun a _ => norm_nonneg (z - a)) fun a ha => (h1 a ha).2⟩

variable {K d : ℝ} {m : ℕ}

/-- **A nearly holomorphic section** is a polynomial times a function without zeros, up to a small
error. -/
theorem IsDiscSection.exists_eval_mul_exp (hd : 0 < d) (K : ℝ) (m : ℕ) {R : ℝ} (hR : 3 / 4 * d < R)
    (hRd : R < d) : ∃ n : ℕ, ∀ {r η : ℝ} {q w : ℂ → ℂ}, n ≤ r → 0 ≤ η → η * r ^ n ≤ 1 →
      IsDiscSection K r η d m q w → ∃ (P : ℂ[X]) (v : ℂ → ℂ), P.Monic ∧ P.natDegree = m ∧
        (∀ z, P.eval z = 0 → ‖z‖ < d / 2) ∧ ContDiffOn ℝ ∞ v (ball 0 R) ∧ ∀ z ∈ ball 0 R,
          wirtingerBar v z = I / 2 * q z ∧ ‖exp (v z)‖ ≤ r ^ n ∧ ‖exp (-v z)‖ ≤ r ^ n ∧
            ‖w z - P.eval z * exp (v z)‖ ≤ η * r ^ n := by
  obtain ⟨R₁, hR1, h1⟩ := exists_between hRd
  obtain ⟨R₂, hR2, h2⟩ := exists_between h1
  obtain ⟨R₃, hR3, h3⟩ := exists_between h2
  obtain ⟨R₄, hR4, h4⟩ := exists_between h3
  obtain ⟨R₅, hR5, h5⟩ := exists_between h4
  obtain ⟨n, hn⟩ := exists_gauge hd K m (R := R₅) (by linarith) h5
  set C := Real.pi⁻¹ * kernelBound R₄
  set c := R₁ - d / 2
  have hc : 0 < c := by
    simp only [c]
    linarith
  refine ⟨2 * n + 2 + ⌈C⌉₊ + ⌈(c ^ m)⁻¹⌉₊ + ⌈6 * (2 * d) ^ m⌉₊ + 3,
    fun {r η q w} hr hη hηr h => ?_⟩
  set N := 2 * n + 2 + ⌈C⌉₊ + ⌈(c ^ m)⁻¹⌉₊ + ⌈6 * (2 * d) ^ m⌉₊ + 3 with hN
  obtain ⟨hnr, hrC, hrc, hrd, hr3⟩ :
      n ≤ r ∧ C ≤ r ∧ (c ^ m)⁻¹ ≤ r ∧ 6 * (2 * d) ^ m ≤ r ∧ 3 ≤ r := by
    have e1 := Nat.le_ceil C
    have e2 := Nat.le_ceil (c ^ m)⁻¹
    have e3 := Nat.le_ceil (6 * (2 * d) ^ m)
    rw [hN] at hr
    push_cast at hr
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hpow : r ^ (2 * n + 2) ≤ r ^ N := pow_le_pow_right₀ (by linarith) (by omega)
  have hη2 : η * r ^ (2 * n + 2) ≤ 1 := (mul_le_mul_of_nonneg_left hpow hη).trans hηr
  have hη1 : η ≤ 1 := (le_mul_of_one_le_right hη (one_le_pow₀ (by linarith))).trans hη2
  obtain ⟨u, hu, hu'⟩ := hn hnr hη1 h
  have hsd := ball_subset_ball (x := (0 : ℂ)) h5.le
  have hud (z : ℂ) (hz : z ∈ ball 0 R₅) : DifferentiableAt ℝ u z :=
    (hu.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  -- the function `f` is nearly holomorphic
  set f : ℂ → ℂ := fun z => exp (-u z) * w z
  have hf : ContDiffOn ℝ ∞ f (ball 0 R₅) := hu.neg.cexp.mul (h.contDiffOn.mono hsd)
  have hfbar (z : ℂ) (hz : z ∈ ball 0 R₅) : ‖wirtingerBar f z‖ ≤ η * r ^ n := by
    have e1 : wirtingerBar f z = exp (-u z) * (dbar q w z / 2) := by
      have e2 : wirtingerBar (fun z => -u z) z = -(I / 2 * q z) := by
        rw [← (hu' z hz).1, wirtingerBar, wirtingerBar, fderiv_fun_neg]
        simp only [neg_apply]
        ring
      change wirtingerBar (fun z => exp (-u z) * w z) z = _
      rw [(wirtinger_mul (hud z hz).fun_neg.cexp ((h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds
        (hsd hz))).differentiableAt (by simp))).2, (wirtinger_exp (hud z hz).fun_neg).2, e2, dbar]
      ring
    rw [e1, norm_mul, norm_div, norm_ofNat, mul_comm]
    exact mul_le_mul (by linarith [h.norm_dbar_le z (hsd hz)]) (hu' z hz).2.2 (norm_nonneg _) hη
  let X : ContDiffBump (0 : ℂ) := ⟨R₃, R₄, by linarith, hR4⟩
  have hXs : tsupport (fun z => (X z : ℂ)) ⊆ closedBall 0 R₄ := by
    refine (tsupport_comp_subset (g := ((↑) : ℝ → ℂ)) ofReal_zero X).trans ?_
    rw [X.tsupport_eq]
  set σ : ℂ → ℂ := fun z => wirtingerBar f z * X z
  have hσ : ContDiff ℝ ∞ σ := contDiff_mul_of_tsupport isOpen_ball
    (contDiffOn_wirtinger isOpen_ball hf).2 (ofRealCLM.contDiff.comp X.contDiff)
      (hXs.trans (closedBall_subset_ball hR5))
  have hσ0 (z : ℂ) (hz : z ∉ closedBall (0 : ℂ) R₄) : σ z = 0 := by
    simp only [σ, X.zero_of_le_dist (not_le.1 hz).le, ofReal_zero, mul_zero]
  have hσn (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R₄) : ‖σ z - 0‖ ≤ η * r ^ n := by
    rw [sub_zero, norm_mul, norm_real, Real.norm_of_nonneg X.nonneg]
    exact (mul_le_of_le_one_right (norm_nonneg _) X.le_one).trans
      (hfbar z (closedBall_subset_ball hR5 hz))
  set E := cauchyTransform σ
  have hE := contDiff_cauchyTransform hσ (HasCompactSupport.intro (isCompact_closedBall 0 R₄) hσ0)
  have hEn (z : ℂ) : ‖E z‖ ≤ η * r ^ (n + 1) := by
    have e1 := norm_cauchyTransform_sub_le (τ := fun _ => 0) (by positivity) hσ.continuous
      continuous_const hσ0 (fun _ _ => rfl) hσn z
    have e2 : cauchyTransform (fun _ => 0) z = 0 := by simp [cauchyTransform]
    rw [e2, sub_zero] at e1
    refine e1.trans ((mul_le_mul_of_nonneg_right hrC (by positivity)).trans_eq ?_)
    ring
  set f₀ : ℂ → ℂ := fun z => f z - E z
  have hf₀ : DifferentiableOn ℂ f₀ (ball 0 R₃) := fun z hz => by
    have e1 : DifferentiableAt ℝ f z := (hf.contDiffAt (isOpen_ball.mem_nhds
      (ball_subset_ball (hR4.trans hR5).le hz))).differentiableAt (by simp)
    have e2 := hE.1.differentiable (by simp) z
    refine (differentiableAt_of_wirtingerBar_eq_zero (e1.sub e2) ?_).differentiableWithinAt
    have e3 : wirtingerBar E z = wirtingerBar f z := by
      simp only [E, hE.2, σ, X.one_of_mem_closedBall (ball_subset_closedBall hz), ofReal_one,
        mul_one]
    rw [wirtingerBar, fderiv_sub e1 e2]
    simp only [wirtingerBar, sub_apply] at e3 ⊢
    linear_combination -e3
  have hwf (z : ℂ) : w z = exp (u z) * f z := by
    simp only [f]
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have hsmall : η * r ^ (2 * n + 1) ≤ 1 / 3 := by
    have e1 : 0 ≤ η * r ^ (2 * n + 1) := by positivity
    rw [pow_succ, ← mul_assoc] at hη2
    nlinarith
  have huE (z : ℂ) (hz : z ∈ ball 0 R₅) : ‖exp (u z) * E z‖ ≤ η * r ^ (2 * n + 1) := by
    rw [norm_mul]
    refine (mul_le_mul (hu' z hz).2.1 (hEn z) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hf₀0 (z : ℂ) (hz : z ∈ ball 0 R₃) (hz' : d / 2 ≤ ‖z‖) : f₀ z ≠ 0 := fun h0 => by
    have hz5 := ball_subset_ball (hR4.trans hR5).le hz
    have e1 := h.half_lt_norm (mem_ball_zero_iff.1 (hsd hz5)) hz'
    rw [hwf, sub_eq_zero.1 h0] at e1
    linarith [huE z hz5]
  have hd3 : ‖((3 / 4 * d : ℝ) : ℂ)‖ = 3 / 4 * d := by
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
  obtain ⟨P, ℓ, hP, hP0, hℓ, hPℓ⟩ := exists_eq_eval_mul_exp_of_lt hR3 hf₀ (x := (3 / 4 * d : ℝ))
    (by linarith) (hf₀0 _ (by rw [mem_ball_zero_iff]; linarith) (by linarith))
  replace hP0 (z : ℂ) (hz : P.eval z = 0) : ‖z‖ < d / 2 := by
    by_contra! h0
    exact hf₀0 z (mem_ball_zero_iff.2 ((hP0 z hz).1.trans_lt hR3)) h0 (hP0 z hz).2
  have hs5 : ball (0 : ℂ) R₂ ⊆ ball 0 R₅ := ball_subset_ball (by linarith)
  have hwP (z : ℂ) (hz : z ∈ ball 0 R₂) :
      ‖w z - P.eval z * exp (u z + ℓ z)‖ ≤ η * r ^ (2 * n + 1) := by
    refine le_of_eq_of_le (congrArg _ ?_) (huE z (hs5 hz))
    have e1 : f z - E z = P.eval z * exp (ℓ z) := hPℓ z hz
    rw [exp_add]
    linear_combination hwf z + exp (u z) * e1
  have hv : ContDiffOn ℝ ∞ (fun z => u z + ℓ z) (ball 0 R₂) :=
    (hu.mono hs5).add ((hℓ.contDiffOn isOpen_ball).restrict_scalars ℝ)
  have hdeg : P.natDegree = m := by
    classical
    have hd0 : 0 < 3 / 4 * d := by positivity
    have e0 (t : ℝ) := circle_mem_sphere 0 hd0.le t
    simp only [zero_add, mem_sphere_zero_iff_norm] at e0
    have e1 (t : ℝ) : ((3 / 4 * d : ℝ) * exp (2 * Real.pi * t * I) : ℂ) ∈ ball 0 R₂ := by
      rw [mem_ball_zero_iff, e0]
      linarith
    have e2 := (hasWinding_eval (Q := P) (z := 0) hd0 fun x hx h0 => by
      have := hP0 x h0
      rw [mem_sphere_zero_iff_norm.1 hx] at this
      linarith).mul (hasWinding_exp (T := 1) (hv.continuousOn.comp_continuous (by fun_prop) e1)
        (by simp))
    have e3 : HasWinding (fun t => w ((3 / 4 * d : ℝ) * exp (2 * Real.pi * t * I))) 1 m := by
      simpa using h.hasWinding
    have e4 := e3.of_norm_sub_lt (f := fun t => P.eval (0 + (3 / 4 * d : ℝ) *
      exp (2 * Real.pi * t * I)) * exp (u ((3 / 4 * d : ℝ) * exp (2 * Real.pi * t * I)) +
        ℓ ((3 / 4 * d : ℝ) * exp (2 * Real.pi * t * I))))
      (h.contDiffOn.continuousOn.comp_continuous (by fun_prop) fun t => hsd (hs5 (e1 t))) (by simp)
      ((P.continuous.comp (by fun_prop)).mul
        (hv.continuousOn.comp_continuous (by fun_prop) e1).cexp) (by simp) (r := 1) fun t => by
          rw [ofReal_one, one_mul, one_mul, zero_add, norm_sub_rev]
          have := h.half_lt_norm (z := (3 / 4 * d : ℝ) * exp (2 * Real.pi * t * I))
            (by rw [e0]; linarith) (by rw [e0]; linarith)
          linarith [hwP _ (e1 t)]
    have e5 := e2.unique e4
    have e6 : P.roots.filter (· ∈ ball 0 (3 / 4 * d)) = P.roots :=
      Multiset.filter_eq_self.2 fun a ha => by
        rw [mem_ball_zero_iff]
        linarith [hP0 a ((mem_roots hP.ne_zero).1 ha)]
    rw [(IsAlgClosed.splits P).natDegree_eq_card_roots, ← e6]
    rw [add_zero] at e5
    convert Nat.cast_injective (R := ℤ) e5
  have hexp (x : ℂ) (hx : x ∈ frontier (ball (0 : ℂ) R₁)) :
      ‖exp (ℓ x)‖ ≤ r ^ (n + 2) ∧ ‖exp (-ℓ x)‖ ≤ r ^ (n + 2) := by
    rw [frontier_ball _ (by linarith), mem_sphere_zero_iff_norm] at hx
    have hx2 : x ∈ ball 0 R₂ := by rwa [mem_ball_zero_iff, hx]
    obtain ⟨e1, e2⟩ := norm_eval_mem_Icc (z := x) (C := 2 * d) hP hc.le fun a ha => by
      have e1 := norm_sub_norm_le x a
      have e2 := norm_sub_le x a
      have e3 := hP0 a ha
      simp only [c]
      constructor <;> linarith
    rw [hdeg] at e1 e2
    have e3 := (hwP x hx2).trans hsmall
    have e4 := h.half_lt_norm (mem_ball_zero_iff.1 (hsd (hs5 hx2))) (by linarith)
    have e5 := h.norm_le x (hsd (hs5 hx2))
    have e6 := norm_sub_norm_le (w x) (P.eval x * exp (u x + ℓ x))
    have e7 := norm_sub_norm_le (P.eval x * exp (u x + ℓ x)) (w x)
    rw [norm_sub_rev, norm_mul] at e7
    rw [norm_mul] at e6
    have e8 : ‖exp (ℓ x)‖ = ‖exp (u x + ℓ x)‖ * ‖exp (-u x)‖ := by
      rw [← norm_mul, ← exp_add, add_neg_cancel_comm]
    have e9 : ‖exp (-ℓ x)‖ = ‖exp (-(u x + ℓ x))‖ * ‖exp (u x)‖ := by
      rw [← norm_mul, ← exp_add, neg_add_rev, neg_add_cancel_right]
    have e10 : 0 < ‖exp (u x + ℓ x)‖ := norm_pos_iff.2 (exp_ne_zero _)
    rw [e8, e9, pow_add, mul_comm (r ^ n), exp_neg (u x + ℓ x), norm_inv]
    refine ⟨mul_le_mul ?_ (hu' x (hs5 hx2)).2.2 (norm_nonneg _) (by positivity),
      mul_le_mul ?_ (hu' x (hs5 hx2)).2.1 (norm_nonneg _) (by positivity)⟩
    · have e11 : c ^ m * ‖exp (u x + ℓ x)‖ ≤ r :=
        (mul_le_mul_of_nonneg_right e1 e10.le).trans (by linarith)
      rw [← le_inv_mul_iff₀ (by positivity)] at e11
      exact e11.trans ((mul_le_mul_of_nonneg_right hrc (by linarith)).trans_eq (sq r).symm)
    · rw [inv_le_iff_one_le_mul₀ e10]
      have e11 := mul_le_mul_of_nonneg_right e2 e10.le
      have e12 := mul_le_mul_of_nonneg_right (hrd.trans (le_self_pow₀ (by linarith) two_ne_zero))
        e10.le
      linarith
  refine ⟨P, fun z => u z + ℓ z, hP, hdeg, hP0, hv.mono (ball_subset_ball (hR1.trans hR2).le),
    fun z hz => ?_⟩
  have hz2 := ball_subset_ball (hR1.trans hR2).le hz
  have hz1 := subset_closure (ball_subset_ball hR1.le hz)
  refine ⟨?_, ?_, ?_, (hwP z hz2).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith)
    (by omega)) hη)⟩
  · have e1 := hℓ.differentiableAt (isOpen_ball.mem_nhds hz2)
    rw [(wirtinger_add (hud z (hs5 hz2)) (e1.restrictScalars ℝ)).2, (hu' z (hs5 hz2)).1,
      (wirtinger_of_differentiableAt e1).2, add_zero]
  · rw [exp_add, norm_mul]
    refine (mul_le_mul (hu' z (hs5 hz2)).2.1 (norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hℓ.cexp.diffContOnCl_ball (closedBall_subset_ball hR2)) (fun x hx => (hexp x hx).1) hz1)
        (norm_nonneg _) (by positivity)).trans (le_of_eq_of_le ?_ hpow)
    ring
  · rw [neg_add, exp_add, norm_mul]
    refine (mul_le_mul (hu' z (hs5 hz2)).2.2 (norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hℓ.neg.cexp.diffContOnCl_ball (closedBall_subset_ball hR2)) (fun x hx => (hexp x hx).2) hz1)
        (norm_nonneg _) (by positivity)).trans (le_of_eq_of_le ?_ hpow)
    ring

end SeibergWitten.VortexPosition
