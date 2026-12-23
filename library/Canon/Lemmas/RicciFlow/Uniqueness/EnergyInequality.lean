/-
An energy inequality for a parabolic part coupled with a part without diffusion.
-/
import Canon.Lemmas.Riemannian.Coordinate.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Energy of a difference of two solutions in one chart

The differences `u` (metric and its first derivatives) and `s` (curvature) of two Ricci flows in a
chart satisfy differential inequalities in which only `s` diffuses, in divergence form.  For a
cut-off `ψ` the derivative in time of `∫ ψ² (|u|² + |s|²)` is at most a constant times the
integral of `|u|² + |s|²` over a compact set containing the support of `ψ`: the terms in the
derivatives of `s` are absorbed by the ellipticity.

* `Riemannian.RicciFlowUniqueness.density`, `energy`: the integrand and the localised energy.
* `Riemannian.RicciFlowUniqueness.pointwise_le`: the algebraic inequality.
* `Riemannian.RicciFlowUniqueness.integral_pd_eq_zero`: a divergence has integral zero.
* `Riemannian.RicciFlowUniqueness.exists_energy_deriv_le`: the energy inequality.
-/

open MeasureTheory Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace Riemannian

namespace RicciFlowUniqueness

open Coord

section Algebra

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}

/-- The square of a sum of absolute values is at most the number of terms times the sum of
squares. -/
theorem sq_sum_abs_le {α : Type*} [Fintype α] (x : α → ℝ) :
    (∑ i, |x i|) ^ 2 ≤ Fintype.card α * ∑ i, x i ^ 2 := by
  simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |x i|)

/-- A product of a value bounded by `A` and one bounded by `C (A + B)`, times the square of the
cut-off. -/
theorem zeroth_order_le {C A B b w x y : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hb : b = |w| * B)
    (hw : |w| ≤ C) (hx : |x| ≤ A) (hy : |y| ≤ C * (A + B)) :
    2 * w ^ 2 * (x * y) ≤ 2 * C ^ 2 * (A * b) + 2 * C ^ 3 * A ^ 2 := by
  have h : |x * y| ≤ A * (C * (A + B)) := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) hA
  calc 2 * w ^ 2 * (x * y) ≤ 2 * w ^ 2 * (A * (C * (A + B))) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (by positivity)
    _ = 2 * C * A * (|w| * (|w| * A) + |w| * b) := by
        rw [hb, ← sq_abs w]
        ring
    _ ≤ 2 * C * A * (C * (C * A) + C * b) := by
        have hb0 : 0 ≤ C * (A + B) := (abs_nonneg _).trans hy
        rcases eq_or_lt_of_le hC with rfl | hC'
        · simp
        have hAB : 0 ≤ A + B := nonneg_of_mul_nonneg_right hb0 hC'
        have h1 : |w| * (|w| * A + b) ≤ C * (|w| * A + b) :=
          mul_le_mul_of_nonneg_right hw (by rw [hb, ← mul_add]; positivity)
        have h2 : C * (|w| * A) ≤ C * (C * A) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hA) hC
        gcongr 2 * C * A * ?_
        linarith
    _ = _ := by ring

/-- The bound of the flux times the cut-off. -/
theorem abs_flux_le {C A B b w f : ℝ} {n : ℕ} {a d : Fin n → ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hb : b = |w| * B) (hw : |w| ≤ C) (hd : ∑ q, |d q| ≤ B) (ha : ∀ q, |a q| ≤ C)
    (hf : |f - ∑ q, a q * d q| ≤ C * A) : |w| * |f| ≤ C ^ 2 * A + C * b := by
  have hs : |∑ q, a q * d q| ≤ C * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd hC)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (ha q) (abs_nonneg _)
  have h := abs_sub_abs_le_abs_sub f (∑ q, a q * d q)
  have hf' : |f| ≤ C * A + C * B := by linarith
  calc |w| * |f| ≤ |w| * (C * A + C * B) := mul_le_mul_of_nonneg_left hf' (abs_nonneg _)
    _ = C * (|w| * A) + C * b := by rw [hb]; ring
    _ ≤ C * (C * A) + C * b := by gcongr
    _ = _ := by ring

/-- The flux against the derivatives: the ellipticity gives the good term. -/
theorem flux_deriv_le {C A lam w : ℝ} {n : ℕ} {a : Fin n → Fin n → ℝ} {d F : Fin n → ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hw : |w| ≤ C)
    (hell : ∀ x : Fin n → ℝ, lam * ∑ p, x p ^ 2 ≤ ∑ p, ∑ q, a p q * (x p * x q))
    (hF : ∀ p, |F p - ∑ q, a p q * d q| ≤ C * A) :
    (-2 * w ^ 2) * ∑ p, d p * F p ≤
      -2 * lam * (w ^ 2 * ∑ p, d p ^ 2) + 2 * C ^ 2 * A * (|w| * ∑ p, |d p|) := by
  have hsplit : ∑ p, d p * F p = (∑ p, ∑ q, a p q * (d p * d q))
      + ∑ p, d p * (F p - ∑ q, a p q * d q) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_sub, Finset.mul_sum]
    have : ∀ q, a p q * (d p * d q) = d p * (a p q * d q) := fun q => by ring
    simp [this]
  have hr : |∑ p, d p * (F p - ∑ q, a p q * d q)| ≤ C * A * ∑ p, |d p| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul, mul_comm (C * A)]
    exact mul_le_mul_of_nonneg_left (hF p) (abs_nonneg _)
  rw [hsplit]
  have hw2 : (0 : ℝ) ≤ w ^ 2 := sq_nonneg w
  have e1 := mul_le_mul_of_nonneg_left (hell d) hw2
  have e2 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hr) hw2
  have e3 : w ^ 2 * (C * A * ∑ p, |d p|) ≤ C * (C * A * (|w| * ∑ p, |d p|)) := by
    calc w ^ 2 * (C * A * ∑ p, |d p|) = |w| * (C * A * (|w| * ∑ p, |d p|)) := by
          rw [← sq_abs w]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hw (by positivity)
  linarith

/-- The mixed term is absorbed by the good one. -/
theorem mixed_le {c lam N A b D : ℝ} (hlam : 0 < lam) (hN : 0 < N) (hb : b ^ 2 ≤ N * D) :
    c * (A * b) ≤ 2 * lam * D + c ^ 2 * N / (8 * lam) * A ^ 2 := by
  have h : 0 ≤ 2 * lam / N * (b - c * N / (4 * lam) * A) ^ 2 := by positivity
  have e : 2 * lam / N * (b - c * N / (4 * lam) * A) ^ 2 =
      2 * lam / N * b ^ 2 - c * (A * b) + c ^ 2 * N / (8 * lam) * A ^ 2 := by
    field_simp
    ring
  have h6 : 2 * lam / N * b ^ 2 ≤ 2 * lam * D := by
    calc 2 * lam / N * b ^ 2 ≤ 2 * lam / N * (N * D) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by field_simp
  linarith

/-- **The pointwise inequality behind the energy estimate.** Here `w`, `dw` stand for the cut-off
and its derivative, `d` for the derivatives of `s`, `F` for the flux and `G` for the other terms
of the evolution of `s`, `u'` for the time derivative of `u`. -/
theorem pointwise_le (C lam : ℝ) (hC : 0 ≤ C) (hlam : 0 < lam) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u u' : ι → ℝ) (s G : κ → ℝ) (d F : κ → Fin n → ℝ) (a : Fin n → Fin n → ℝ)
      (w : ℝ) (dw : Fin n → ℝ),
      let A := (∑ i, |u i|) + ∑ j, |s j|
      let B := ∑ j, ∑ p, |d j p|
      (∀ i, |u' i| ≤ C * (A + B)) → (∀ j p, |F j p - ∑ q, a p q * d j q| ≤ C * A) →
      (∀ j, |G j| ≤ C * (A + B)) → (∀ x : Fin n → ℝ, lam * ∑ p, x p ^ 2 ≤
        ∑ p, ∑ q, a p q * (x p * x q)) → (∀ p q, |a p q| ≤ C) → |w| ≤ C → (∀ p, |dw p| ≤ C) →
      2 * w ^ 2 * ∑ i, u i * u' i + ∑ j, ((-4 * w) * ∑ p, dw p * (s j * F j p)
          + (-2 * w ^ 2) * ∑ p, d j p * F j p + 2 * w ^ 2 * (s j * G j))
        ≤ K * ((∑ i, u i ^ 2) + ∑ j, s j ^ 2) := by
  set N : ℝ := (Fintype.card κ * n : ℕ) + 1 with hN
  set I : ℝ := (Fintype.card ι : ℝ) with hI
  set J : ℝ := (Fintype.card κ : ℝ) with hJ
  -- the coefficients of `A * (|w| * B)` and of `A ^ 2` in the bound below
  set c₁ : ℝ := I * (2 * C ^ 2) + J * (n * (4 * C ^ 2)) + 2 * C ^ 2 + J * (2 * C ^ 2) with hc₁
  set c₂ : ℝ := I * (2 * C ^ 3) + J * (n * (4 * C ^ 3)) + J * (2 * C ^ 3) with hc₂
  refine ⟨(c₂ + c₁ ^ 2 * N / (8 * lam)) * (I + J), by positivity, ?_⟩
  intro u u' s G d F a w dw A B hu' hF hG hell ha hw hdw
  have hA : 0 ≤ A := by positivity
  have hui : ∀ i, |u i| ≤ A := fun i =>
    le_add_of_le_of_nonneg (Finset.single_le_sum (fun i _ => abs_nonneg (u i)) (Finset.mem_univ i))
      (by positivity)
  have hsj : ∀ j, |s j| ≤ A := fun j =>
    le_add_of_nonneg_of_le (by positivity)
      (Finset.single_le_sum (fun j _ => abs_nonneg (s j)) (Finset.mem_univ j))
  have hdB : ∀ j, ∑ q, |d j q| ≤ B := fun j =>
    Finset.single_le_sum (f := fun j => ∑ p, |d j p|) (fun j _ => by positivity) (Finset.mem_univ j)
  set b : ℝ := |w| * B with hb
  set D : ℝ := w ^ 2 * ∑ j, ∑ p, d j p ^ 2 with hD
  have hbD : b ^ 2 ≤ N * D := by
    have h1 : B ^ 2 ≤ N * ∑ j, ∑ p, d j p ^ 2 := by
      have h := sq_sum_abs_le (fun x : κ × Fin n => d x.1 x.2)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
      refine h.trans ?_
      gcongr
      simp [hN]
    rw [hb, hD, mul_pow, sq_abs]
    exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg w)).trans (le_of_eq (by ring))
  have h1 : 2 * w ^ 2 * ∑ i, u i * u' i ≤ I * (2 * C ^ 2 * (A * b) + 2 * C ^ 3 * A ^ 2) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_card_nsmul _ _ _
      fun i _ => zeroth_order_le hA hC hb hw (hui i) (hu' i)).trans (le_of_eq (by simp [hI, mul_add]))
  have h2 : ∀ j, (-4 * w) * ∑ p, dw p * (s j * F j p) ≤
      n * (4 * C ^ 2 * (A * b) + 4 * C ^ 3 * A ^ 2) := fun j => by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ (4 * C ^ 2 * (A * b) + 4 * C ^ 3 * A ^ 2)
      fun p _ => ?_).trans (le_of_eq (by simp [mul_add]))
    calc -4 * w * (dw p * (s j * F j p)) ≤ |-4 * w * (dw p * (s j * F j p))| := le_abs_self _
      _ = 4 * |dw p| * |s j| * (|w| * |F j p|) := by simp [abs_mul]; ring
      _ ≤ 4 * C * A * (C ^ 2 * A + C * b) := by
          gcongr
          exacts [hdw p, hsj j, abs_flux_le hA hC hb hw (hdB j) (ha p) (hF j p)]
      _ = _ := by ring
  have h3 : ∑ j, (-2 * w ^ 2) * ∑ p, d j p * F j p ≤ -2 * lam * D + 2 * C ^ 2 * (A * b) := by
    refine (Finset.sum_le_sum fun j _ => flux_deriv_le hA hC hw hell (hF j)).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hD, hb]
    ring
  have h24 : ∑ j, ((-4 * w) * ∑ p, dw p * (s j * F j p) + (-2 * w ^ 2) * ∑ p, d j p * F j p
      + 2 * w ^ 2 * (s j * G j)) ≤ J * (n * (4 * C ^ 2 * (A * b) + 4 * C ^ 3 * A ^ 2))
      + (-2 * lam * D + 2 * C ^ 2 * (A * b))
      + J * (2 * C ^ 2 * (A * b) + 2 * C ^ 3 * A ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine add_le_add (add_le_add ?_ h3) ?_
    · exact (Finset.sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans (le_of_eq (by simp [hJ, mul_add]))
    · exact (Finset.sum_le_card_nsmul _ _ _
        fun j _ => zeroth_order_le hA hC hb hw (hsj j) (hG j)).trans (le_of_eq (by simp [hJ, mul_add]))
  have htot : 2 * w ^ 2 * ∑ i, u i * u' i + ∑ j, ((-4 * w) * ∑ p, dw p * (s j * F j p)
      + (-2 * w ^ 2) * ∑ p, d j p * F j p + 2 * w ^ 2 * (s j * G j))
      ≤ c₁ * (A * b) + c₂ * A ^ 2 - 2 * lam * D := by
    refine (add_le_add h1 h24).trans (le_of_eq ?_)
    rw [hc₁, hc₂]
    ring
  have hmix := mixed_le (c := c₁) (A := A) hlam (by positivity : 0 < N) hbD
  have hA2 : A ^ 2 ≤ (I + J) * ((∑ i, u i ^ 2) + ∑ j, s j ^ 2) := by
    have h := sq_sum_abs_le (Sum.elim u s)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.card_sum] at h
    simpa [hI, hJ] using h
  have hc : 0 ≤ c₂ + c₁ ^ 2 * N / (8 * lam) := by positivity
  have := mul_le_mul_of_nonneg_left hA2 hc
  linarith

end Algebra

section Analysis

variable {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  {V K : Set (Space n)} {ψ : Space n → ℝ}

/-- The integrand of the energy. -/
def density (u : ι → ℝ → Space n → ℝ) (s : κ → ℝ → Space n → ℝ) (t : ℝ) (y : Space n) : ℝ :=
  (∑ i, u i t y ^ 2) + ∑ j, s j t y ^ 2

/-- The energy localised by the cut-off `ψ`. -/
def energy (ψ : Space n → ℝ) (u : ι → ℝ → Space n → ℝ) (s : κ → ℝ → Space n → ℝ) (t : ℝ) : ℝ :=
  ∫ y, ψ y ^ 2 * density u s t y

/-- The integrand is nonnegative. -/
theorem density_nonneg (u : ι → ℝ → Space n → ℝ) (s : κ → ℝ → Space n → ℝ) (t : ℝ) (y : Space n) :
    0 ≤ density u s t y :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- A function cut off inside an open set on which it is smooth is smooth everywhere. -/
theorem contDiff_cutoff_mul {m : WithTop ℕ∞} {f : Space n → ℝ} (hV : IsOpen V)
    (hψ : ContDiff ℝ m ψ) (hsupp : tsupport ψ ⊆ V) (hf : ContDiffOn ℝ m f V) :
    ContDiff ℝ m fun y => ψ y * f y := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ V
  · exact hψ.contDiffAt.mul (hf.contDiffAt (hV.mem_nhds hy))
  · exact contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq <| by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds fun h => hy (hsupp h)] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]

/-- A partial derivative of a continuously differentiable function with compact support has
integral zero. -/
theorem integral_pd_eq_zero {f : Space n → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (p : Fin n) : ∫ y, pd p f y = 0 := by
  have hd : Continuous (pd p f) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Space n => (1 : ℝ)) (g := f) (v := vec p)
    (by simp)
    (by
      simp only [one_mul]
      exact hd.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ _))
    (by
      simp only [one_mul]
      exact hf.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const 1) (fun x _ => hf.differentiable (by simp) x)
  simpa [pd] using h

/-- The time derivative of a function of time and place, as a derivative of both. -/
theorem hasDerivAt_time {f : ℝ → Space n → ℝ} {t : ℝ} {y : Space n}
    (hf : DifferentiableAt ℝ (fun p : ℝ × Space n => f p.1 p.2) (t, y)) :
    HasDerivAt (fun r => f r y) (fderiv ℝ (fun p : ℝ × Space n => f p.1 p.2) (t, y) (1, 0)) t :=
  hf.hasFDerivAt.comp_hasDerivAt (f := fun r => (r, y)) t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))

variable {a b : ℝ} {u : ι → ℝ → Space n → ℝ} {s : κ → ℝ → Space n → ℝ}

/-- The cut-off integrand is continuously differentiable in time and place. -/
theorem contDiffOn_cutoff_density (hV : IsOpen V) (hψ : ContDiff ℝ 1 ψ) (hsupp : tsupport ψ ⊆ V)
    (hu : ∀ i, ContDiffOn ℝ 1 (fun p : ℝ × Space n => u i p.1 p.2) (Ioo a b ×ˢ V))
    (hs : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × Space n => s j p.1 p.2) (Ioo a b ×ˢ V)) :
    ContDiffOn ℝ 1 (fun p : ℝ × Space n => ψ p.2 ^ 2 * density u s p.1 p.2)
      (Ioo a b ×ˢ univ) := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hy : p.2 ∈ V
  · have hmem : Ioo a b ×ˢ V ∈ 𝓝 p := (isOpen_Ioo.prod hV).mem_nhds ⟨hp.1, hy⟩
    refine ((hψ.comp contDiff_snd).contDiffAt.pow 2).mul ?_
    exact (ContDiffAt.sum fun i _ => ((hu i).contDiffAt hmem).pow 2).add
      (ContDiffAt.sum fun j _ => ((hs j).contDiffAt hmem).pow 2)
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [((isClosed_tsupport ψ).isOpen_compl.preimage continuous_snd).mem_nhds
      fun h => hy (hsupp h)] with z hz
    simp [image_eq_zero_of_notMem_tsupport hz]

/-- **The energy inequality in one chart.** -/
theorem exists_energy_deriv_le (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (hψ : ContDiff ℝ 1 ψ) (hsupp : tsupport ψ ⊆ K)
    (hu : ∀ i, ContDiffOn ℝ 1 (fun p : ℝ × Space n => u i p.1 p.2) (Ioo a b ×ˢ V))
    (hs : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × Space n => s j p.1 p.2) (Ioo a b ×ˢ V))
    (A : Fin n → Fin n → ℝ → Space n → ℝ) (F : κ → Fin n → ℝ → Space n → ℝ)
    (G : κ → ℝ → Space n → ℝ) (C lam : ℝ) (hlam : 0 < lam)
    (hF : ∀ t ∈ Ioo a b, ∀ j p, ContDiffOn ℝ 1 (F j p t) V)
    (hseq : ∀ t ∈ Ioo a b, ∀ y ∈ V, ∀ j,
      HasDerivAt (fun r => s j r y) ((∑ p, pd p (F j p t) y) + G j t y) t)
    (hubound : ∀ t ∈ Ioo a b, ∀ y ∈ K, ∀ i, |deriv (fun r => u i r y) t| ≤
      C * ((∑ i, |u i t y|) + (∑ j, |s j t y|) + ∑ j, ∑ p, |pd p (s j t) y|))
    (hFbound : ∀ t ∈ Ioo a b, ∀ y ∈ K, ∀ j p, |F j p t y - ∑ q, A p q t y * pd q (s j t) y| ≤
      C * ((∑ i, |u i t y|) + ∑ j, |s j t y|))
    (hGbound : ∀ t ∈ Ioo a b, ∀ y ∈ K, ∀ j, |G j t y| ≤
      C * ((∑ i, |u i t y|) + (∑ j, |s j t y|) + ∑ j, ∑ p, |pd p (s j t) y|))
    (hell : ∀ t ∈ Ioo a b, ∀ y ∈ K, ∀ x : Fin n → ℝ, lam * ∑ p, x p ^ 2 ≤
      ∑ p, ∑ q, A p q t y * (x p * x q))
    (hA : ∀ t ∈ Ioo a b, ∀ y ∈ K, ∀ p q, |A p q t y| ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Ioo a b, ∃ e : ℝ, HasDerivAt (energy ψ u s) e t ∧
      e ≤ L * ∫ y in K, density u s t y := by
  have hsV : tsupport ψ ⊆ V := hsupp.trans hKV
  have hψc : HasCompactSupport ψ := hK.of_isClosed_subset (isClosed_tsupport ψ) hsupp
  obtain ⟨Cψ, hCψ⟩ : ∃ c, ∀ y, |ψ y| ≤ c := by
    obtain ⟨c, hc⟩ := hψc.exists_bound_of_continuous hψ.continuous
    exact ⟨c, fun y => hc y⟩
  obtain ⟨Cd, hCd⟩ : ∃ c, ∀ y p, |pd p ψ y| ≤ c := by
    have hd : Continuous fun y => fderiv ℝ ψ y := hψ.continuous_fderiv (by simp)
    obtain ⟨c, hc⟩ := (hψc.fderiv ℝ).exists_bound_of_continuous hd
    refine ⟨c, fun y p => ?_⟩
    have := (fderiv ℝ ψ y).le_opNorm (vec p)
    simp only [PiLp.norm_single, norm_one, mul_one] at this
    exact this.trans (hc y)
  set C' : ℝ := max (max C Cψ) (max Cd 0) with hC'
  have hC'0 : 0 ≤ C' := le_trans (le_max_right _ _) (le_max_right _ _)
  have hCC' : C ≤ C' := le_trans (le_max_left _ _) (le_max_left _ _)
  obtain ⟨L, hL0, hL⟩ := pointwise_le (ι := ι) (κ := κ) (n := n) C' lam hC'0 hlam
  refine ⟨L, hL0, fun t ht => ?_⟩
  set w : ℝ × Space n → ℝ := fun p => ψ p.2 ^ 2 * density u s p.1 p.2 with hw
  have hwC : ContDiffOn ℝ 1 w (Ioo a b ×ˢ univ) := contDiffOn_cutoff_density hV hψ hsV hu hs
  have hopen : IsOpen (Ioo a b ×ˢ (univ : Set (Space n))) := isOpen_Ioo.prod isOpen_univ
  set w' : ℝ → Space n → ℝ := fun r y => fderiv ℝ w (r, y) (1, 0) with hw'
  have hw'c : ContinuousOn (fun p : ℝ × Space n => fderiv ℝ w p (1, 0)) (Ioo a b ×ˢ univ) :=
    (hwC.continuousOn_fderiv_of_isOpen hopen le_rfl).clm_apply continuousOn_const
  have hdw : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun r => w (r, y)) (w' r y) r := fun r hr y =>
    hasDerivAt_time (f := fun r y => w (r, y))
      (((hwC.contDiffAt (hopen.mem_nhds ⟨hr, mem_univ y⟩))).differentiableAt (by simp))
  have hw'0 : ∀ r ∈ Ioo a b, ∀ y ∉ K, w' r y = 0 := fun r _ y hy => by
    have h0 : w =ᶠ[𝓝 (r, y)] fun _ => 0 := by
      filter_upwards [((isClosed_tsupport ψ).isOpen_compl.preimage continuous_snd).mem_nhds
        (fun h => hy (hsupp h) : (r, y) ∈ Prod.snd ⁻¹' (tsupport ψ)ᶜ)] with z hz
      simp [hw, image_eq_zero_of_notMem_tsupport hz]
    simp [hw', h0.fderiv_eq]
  obtain ⟨δ, hδ, hδt⟩ : ∃ δ > 0, Icc (t - δ) (t + δ) ⊆ Ioo a b := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_Ioo t ht
    refine ⟨δ / 2, by linarith, fun r hr => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2]
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.prod hK).bddAbove_image
    ((hw'c.mono (prod_mono hδt (subset_univ K))).norm)
  have hwcont : ∀ r ∈ Ioo a b, Continuous fun y => w (r, y) := fun r hr =>
    hwC.continuousOn.comp_continuous (by fun_prop) fun y => ⟨hr, mem_univ y⟩
  have hwsupp : ∀ r, HasCompactSupport fun y => w (r, y) := fun r =>
    HasCompactSupport.intro hK fun y hy => by
      simp [hw, image_eq_zero_of_notMem_tsupport fun h => hy (hsupp h)]
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (Space n)))
    (F := fun r y => w (r, y)) (F' := w') (x₀ := t) (s := Icc (t - δ) (t + δ))
    (bound := K.indicator fun _ => max B₀ 0)
    (Icc_mem_nhds (by linarith) (by linarith))
    (by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      exact (hwcont r hr).aestronglyMeasurable)
    ((hwcont t ht).integrable_of_hasCompactSupport (hwsupp t))
    ((hw'c.comp_continuous (by fun_prop) fun y => ⟨ht, mem_univ y⟩).aestronglyMeasurable)
    (Eventually.of_forall fun y r hr => by
      by_cases hy : y ∈ K
      · rw [indicator_of_mem hy]
        exact le_max_of_le_left (hB₀ ⟨(r, y), ⟨hr, hy⟩, rfl⟩)
      · simp [hw'0 r (hδt hr) y hy, indicator_of_notMem hy])
    (integrableOn_const hK.measure_ne_top |>.integrable_indicator hK.measurableSet)
    (Eventually.of_forall fun y r hr => hdw r (hδt hr) y)
  refine ⟨_, hmain.2, ?_⟩
  -- the flux
  set v : Fin n → Space n → ℝ := fun p y => ∑ j, ψ y * (2 * ψ y * (s j t y * F j p t y)) with hv
  have hslice : ∀ {f : ℝ → Space n → ℝ},
      ContDiffOn ℝ 1 (fun p : ℝ × Space n => f p.1 p.2) (Ioo a b ×ˢ V) → ContDiffOn ℝ 1 (f t) V :=
    fun hf => hf.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) fun y hy => ⟨ht, hy⟩
  have hvC : ∀ p, ContDiff ℝ 1 (v p) := fun p => ContDiff.sum fun j _ =>
    contDiff_cutoff_mul hV hψ hsV
      (((contDiff_const.mul hψ).contDiffOn).mul ((hslice (hs j)).mul (hF t ht j p)))
  have hvS : ∀ p, HasCompactSupport (v p) := fun p =>
    HasCompactSupport.intro hK fun y hy => by
      simp [hv, image_eq_zero_of_notMem_tsupport fun h => hy (hsupp h)]
  have hdv : ∀ y ∉ K, ∀ p, pd p (v p) y = 0 := fun y hy p => by
    have h0 : v p =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds fun h => hy (hsupp h)] with z hz
      simp [hv, image_eq_zero_of_notMem_tsupport hz]
    simp [pd, h0.fderiv_eq]
  have hdvi : ∀ p, Integrable (fun y => pd p (v p) y) := fun p =>
    (((hvC p).continuous_fderiv (by simp)).clm_apply continuous_const)
      |>.integrable_of_hasCompactSupport ((hvS p).fderiv_apply ℝ _)
  have hdens : ContinuousOn (fun y => density u s t y) K :=
    ((continuousOn_finsetSum _ fun i _ => (hslice (hu i)).continuousOn.pow 2).add
      (continuousOn_finsetSum _ fun j _ => (hslice (hs j)).continuousOn.pow 2)).mono hKV
  have hle : ∀ y, w' t y ≤ (∑ p, pd p (v p) y) + K.indicator (fun y => L * density u s t y) y := by
    intro y
    by_cases hy : y ∈ K
    swap
    · simp [hw'0 t ht y hy, hdv y hy, indicator_of_notMem hy]
    rw [indicator_of_mem hy]
    have hyV : y ∈ V := hKV hy
    have hmem : Ioo a b ×ˢ V ∈ 𝓝 (t, y) := (isOpen_Ioo.prod hV).mem_nhds ⟨ht, hyV⟩
    have hut : ∀ i, HasDerivAt (fun r => u i r y) (deriv (fun r => u i r y) t) t := fun i =>
      (hasDerivAt_time (((hu i).contDiffAt hmem).differentiableAt (by simp))).differentiableAt
        |>.hasDerivAt
    have hwt : w' t y = ψ y ^ 2 * ((∑ i, 2 * u i t y * deriv (fun r => u i r y) t)
        + ∑ j, 2 * s j t y * ((∑ p, pd p (F j p t) y) + G j t y)) := by
      refine (hdw t ht y).unique ?_
      have h1 : HasDerivAt (fun r => ∑ i, u i r y ^ 2)
          (∑ i, 2 * u i t y * deriv (fun r => u i r y) t) t :=
        HasDerivAt.fun_sum fun i _ => by simpa using (hut i).fun_pow 2
      have h2 : HasDerivAt (fun r => ∑ j, s j r y ^ 2)
          (∑ j, 2 * s j t y * ((∑ p, pd p (F j p t) y) + G j t y)) t :=
        HasDerivAt.fun_sum fun j _ => by simpa using (hseq t ht y hyV j).fun_pow 2
      exact (h1.add h2).const_mul (ψ y ^ 2)
    have hvt : ∀ p, pd p (v p) y = ∑ j, (4 * ψ y * pd p ψ y * (s j t y * F j p t y)
        + 2 * ψ y ^ 2 * (pd p (s j t) y * F j p t y)
        + 2 * ψ y ^ 2 * (s j t y * pd p (F j p t) y)) := fun p => by
      have h1 := (hψ.differentiable (by simp) y).hasFDerivAt
      have h2 : ∀ j, HasFDerivAt (s j t) (fderiv ℝ (s j t) y) y := fun j =>
        (((hslice (hs j)).contDiffAt (hV.mem_nhds hyV)).differentiableAt (by simp)).hasFDerivAt
      have h3 : ∀ j, HasFDerivAt (F j p t) (fderiv ℝ (F j p t) y) y := fun j =>
        (((hF t ht j p).contDiffAt (hV.mem_nhds hyV)).differentiableAt (by simp)).hasFDerivAt
      have h4 := HasFDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
        h1.mul ((h1.const_mul 2).mul ((h2 j).mul (h3 j)))
      have h5 : fderiv ℝ (v p) y = _ := h4.fderiv
      rw [pd, h5]
      simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
        smul_eq_mul, pd]
      exact Finset.sum_congr rfl fun j _ => by
        simp only [Pi.mul_apply]
        ring
    have key := hL (fun i => u i t y) (fun i => deriv (fun r => u i r y) t) (fun j => s j t y)
      (fun j => G j t y) (fun j p => pd p (s j t) y) (fun j p => F j p t y)
      (fun p q => A p q t y) (ψ y) (fun p => pd p ψ y)
    simp only at key
    have hsum0 : 0 ≤ (∑ i, |u i t y|) + ∑ j, |s j t y| := by positivity
    specialize key (fun i => (hubound t ht y hy i).trans (by gcongr))
      (fun j p => (hFbound t ht y hy j p).trans (by gcongr))
      (fun j => (hGbound t ht y hy j).trans (by gcongr))
      (hell t ht y hy) (fun p q => (hA t ht y hy p q).trans hCC')
      ((hCψ y).trans (le_trans (le_max_right _ _) (le_max_left _ _)))
      (fun p => (hCd y p).trans (le_trans (le_max_left _ _) (le_max_right _ _)))
    have heq : w' t y - ∑ p, pd p (v p) y = 2 * ψ y ^ 2 * ∑ i, u i t y * deriv (fun r => u i r y) t
        + ∑ j, ((-4 * ψ y) * ∑ p, pd p ψ y * (s j t y * F j p t y)
          + (-2 * ψ y ^ 2) * ∑ p, pd p (s j t) y * F j p t y
          + 2 * ψ y ^ 2 * (s j t y * G j t y)) := by
      rw [hwt]
      simp only [hvt]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
      ring_nf
    unfold density
    linarith
  have hid : Integrable (K.indicator fun y => L * density u s t y) :=
    ((continuousOn_const.mul hdens).integrableOn_compact hK).integrable_indicator hK.measurableSet
  have his : Integrable (fun y => ∑ p, pd p (v p) y) := integrable_finsetSum _ fun p _ => hdvi p
  calc ∫ y, w' t y ≤ ∫ y, ((∑ p, pd p (v p) y) + K.indicator (fun y => L * density u s t y) y) :=
        integral_mono hmain.1 (his.add hid) hle
    _ = L * ∫ y in K, density u s t y := by
        rw [integral_add his hid, integral_finsetSum _ fun p _ => hdvi p,
          integral_indicator hK.measurableSet, integral_const_mul]
        simp [integral_pd_eq_zero (hvC _) (hvS _)]

/-- A nonnegative continuous function that vanishes at the start and whose derivative is at most a
constant times itself vanishes throughout. -/
theorem eq_zero_of_deriv_le_mul {f : ℝ → ℝ} {L : ℝ} (hcont : ContinuousOn f (Icc a b))
    (hnonneg : ∀ t ∈ Icc a b, 0 ≤ f t) (ha : f a = 0)
    (hderiv : ∀ t ∈ Ioo a b, ∃ e, HasDerivAt f e t ∧ e ≤ L * f t) :
    ∀ t ∈ Icc a b, f t = 0 := by
  intro t ht
  set φ : ℝ → ℝ := fun r => f r * Real.exp (-L * r) with hφ
  have hφc : ContinuousOn φ (Icc a b) := hcont.mul (by fun_prop)
  have hd : ∀ r ∈ Ioo a b, ∃ e, HasDerivAt φ e r ∧ e ≤ 0 := fun r hr => by
    obtain ⟨e, he, hle⟩ := hderiv r hr
    refine ⟨_, he.mul (((hasDerivAt_id r).const_mul (-L)).exp), ?_⟩
    have := Real.exp_pos (-L * r)
    simp only [id_eq, mul_one]
    nlinarith
  have hanti : AntitoneOn φ (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hφc ?_ ?_
    · rw [interior_Icc]
      intro r hr
      obtain ⟨e, he, -⟩ := hd r hr
      exact he.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      obtain ⟨e, he, hle⟩ := hd r hr
      rwa [he.deriv]
  have h1 := hanti (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1
  have h2 := Real.exp_pos (-L * t)
  simp only [hφ, ha, zero_mul] at h1
  exact le_antisymm (by nlinarith) (hnonneg t ht)

end Analysis

end RicciFlowUniqueness

end Riemannian
