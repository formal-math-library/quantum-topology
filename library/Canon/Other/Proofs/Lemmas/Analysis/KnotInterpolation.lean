import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic

/-!
# Increasing interpolation with moving knots

Smoothly moving increasing knots are carried to smoothly moving increasing targets by a family of
increasing maps of the line that is smooth in both variables, and whose slope can be prescribed
between two knots.

## Main results

* `Canon.KnotInterpolation.exists_of_gaps`
* `Canon.KnotInterpolation.exists_of_sameOrder`
* `Canon.KnotInterpolation.exists_of_sameOrder_fixed`
-/

noncomputable section

open Set Function
open scoped ContDiff Topology

namespace Canon.KnotInterpolation

/-- The unit step from `p` to `q`: `0` up to `p` and `1` from `q` on. -/
def step (p q x : ℝ) : ℝ :=
  Real.smoothTransition ((x - p) / (q - p))

/-- The step vanishes up to its first end. -/
theorem step_eq_zero {p q x : ℝ} (hpq : p < q) (hx : x ≤ p) : step p q x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The step is one from its second end on. -/
theorem step_eq_one {p q x : ℝ} (hpq : p < q) (hx : q ≤ x) : step p q x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- The step increases. -/
theorem monotone_step {p q : ℝ} (hpq : p < q) : Monotone (step p q) := fun _ _ h =>
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))

/-- The interpolation of slope `ε` outside the steps between consecutive knots. -/
def interp {n : ℕ} (ε : ℝ) (a b : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  ε * (x - a 0) + b 0 +
    ∑ i : Fin n,
      (b i.succ - b i.castSucc - ε * (a i.succ - a i.castSucc)) * step (a i.castSucc) (a i.succ) x

/-- The interpolation has the prescribed values at the knots. -/
theorem interp_knot {n : ℕ} (ε : ℝ) {a : Fin (n + 1) → ℝ} (b : Fin (n + 1) → ℝ)
    (ha : StrictMono a) (j : Fin (n + 1)) : interp ε a b (a j) = b j := by
  induction j using Fin.induction with
  | zero =>
    simp only [interp, sub_self, mul_zero, zero_add, add_eq_left]
    exact Finset.sum_eq_zero fun i _ => by
      rw [step_eq_zero (ha i.castSucc_lt_succ) (ha.monotone (Fin.zero_le _)), mul_zero]
  | succ j ih =>
    have h : ∀ i : Fin n, step (a i.castSucc) (a i.succ) (a j.succ) =
        step (a i.castSucc) (a i.succ) (a j.castSucc) + if i = j then 1 else 0 := fun i => by
      have hi := ha i.castSucc_lt_succ
      rcases lt_trichotomy i j with h | rfl | h
      · rw [if_neg h.ne, add_zero,
        step_eq_one hi (ha.monotone (Fin.le_iff_val_le_val.2 (by simp; omega))),
          step_eq_one hi (ha.monotone (Fin.le_iff_val_le_val.2 (by simp; omega)))]
      · rw [if_pos rfl, step_eq_one hi le_rfl, step_eq_zero hi le_rfl, zero_add]
      · rw [if_neg h.ne', add_zero,
        step_eq_zero hi (ha.monotone (Fin.le_iff_val_le_val.2 (by simp; omega))),
          step_eq_zero hi (ha.monotone (Fin.le_iff_val_le_val.2 (by simp; omega)))]
    unfold interp at ih ⊢
    simp only [h, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    linarith

/-- If the gaps between targets are at least `ε` times those between knots, the slope of the
interpolation is at least `ε`. -/
theorem add_le_interp {n : ℕ} {ε : ℝ} {a b : Fin (n + 1) → ℝ} (ha : StrictMono a)
    (hab : ∀ i : Fin n, ε * (a i.succ - a i.castSucc) ≤ b i.succ - b i.castSucc) {x x' : ℝ}
    (hx : x ≤ x') : interp ε a b x + ε * (x' - x) ≤ interp ε a b x' := by
  have : ∀ i : Fin n, (b i.succ - b i.castSucc - ε * (a i.succ - a i.castSucc)) *
      step (a i.castSucc) (a i.succ) x ≤
      (b i.succ - b i.castSucc - ε * (a i.succ - a i.castSucc)) *
      step (a i.castSucc) (a i.succ) x' := fun i =>
    mul_le_mul_of_nonneg_left (monotone_step (ha i.castSucc_lt_succ) hx) (by linarith [hab i])
  have := Finset.sum_le_sum (s := Finset.univ) fun i _ => this i
  unfold interp
  linarith

/-- A differentiable function with increments at least `ε` times those of its argument has slope
at least `ε`. -/
theorem le_deriv_of_add_le {f : ℝ → ℝ} {ε : ℝ} (hf : Differentiable ℝ f)
    (h : ∀ x x', x ≤ x' → f x + ε * (x' - x) ≤ f x') (x : ℝ) : ε ≤ deriv f x := by
  have hm : Monotone fun t => f t - ε * t := fun s t hst => by linarith [h s t hst]
  have : deriv (fun t => f t - ε * t) x = deriv f x - ε :=
    ((hf x).hasDerivAt.sub ((hasDerivAt_id x).const_mul ε)).congr_deriv (by simp) |>.deriv
  linarith [hm.deriv_nonneg (x := x)]

/-- Between two knots whose targets are `ε` times as far apart the interpolation is affine. -/
theorem interp_eq_affine {n : ℕ} {ε : ℝ} {a b : Fin (n + 1) → ℝ} (ha : StrictMono a) (j : Fin n)
    (hj : b j.succ - b j.castSucc = ε * (a j.succ - a j.castSucc)) {x : ℝ}
    (hx : x ∈ Icc (a j.castSucc) (a j.succ)) :
    interp ε a b x = ε * (x - a j.castSucc) + b j.castSucc := by
  conv_rhs => rw [← interp_knot ε b ha j.castSucc]
  have : ∀ i : Fin n, (b i.succ - b i.castSucc - ε * (a i.succ - a i.castSucc)) *
      step (a i.castSucc) (a i.succ) x =
      (b i.succ - b i.castSucc - ε * (a i.succ - a i.castSucc)) *
      step (a i.castSucc) (a i.succ) (a j.castSucc) := fun i => by
    have hi := ha i.castSucc_lt_succ
    rcases lt_trichotomy i j with h | rfl | h
    · have hle : a i.succ ≤ a j.castSucc := ha.monotone (Fin.le_iff_val_le_val.2 (by simp; omega))
      rw [step_eq_one hi (hle.trans hx.1), step_eq_one hi hle]
    · rw [hj]; ring
    · have hle : a j.succ ≤ a i.castSucc := ha.monotone (Fin.le_iff_val_le_val.2 (by simp; omega))
      rw [step_eq_zero hi (hx.2.trans hle), step_eq_zero hi ((hx.1.trans hx.2).trans hle)]
  simp only [interp, this]
  ring

/-- The interpolation is smooth in the position and in the parameter of its knots. -/
theorem contDiffOn_interp {n : ℕ} (ε : ℝ) {a b : Fin (n + 1) → ℝ → ℝ} {U : Set ℝ}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) (hb : ∀ i, ContDiffOn ℝ ∞ (b i) U)
    (hm : ∀ y ∈ U, StrictMono fun i => a i y) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => interp ε (fun i => a i q.2) (fun i => b i q.2) q.1)
      (univ ×ˢ U) := by
  have hs : MapsTo (Prod.snd : ℝ × ℝ → ℝ) (univ ×ˢ U) U := fun q hq => hq.2
  have hA := fun i => (ha i).comp contDiffOn_snd hs
  have hB := fun i => (hb i).comp contDiffOn_snd hs
  refine ((contDiffOn_const.mul (contDiffOn_fst.sub (hA 0))).add (hB 0)).add
    (ContDiffOn.sum fun i _ => (((hB _).sub (hB _)).sub
      (contDiffOn_const.mul ((hA _).sub (hA _)))).mul ?_)
  exact Real.smoothTransition.contDiff.comp_contDiffOn ((contDiffOn_fst.sub (hA _)).div
    ((hA _).sub (hA _)) fun q hq => (sub_pos.2 (hm q.2 hq.2 i.castSucc_lt_succ)).ne')

/-- Finitely many conditions that hold at `y₀` by continuity hold on a closed interval about it. -/
theorem exists_Icc_forall {P : ℝ → Prop} {y₀ : ℝ} (h : ∀ᶠ y in 𝓝 y₀, P y) :
    ∃ r > 0, ∀ y ∈ Icc (y₀ - r) (y₀ + r), P y := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨r / 2, half_pos hr, fun y hy => h ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- Moving knots whose targets are at least `ε` times as far apart are interpolated near a
parameter by maps of slope at least `ε`, affine of that slope between two neighbouring knots whose
targets are exactly as far apart as that. -/
theorem exists_of_gaps {ι : Type*} [Finite ι] {a b : ι → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    {y₀ : ℝ} (hy₀ : y₀ ∈ U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) U) (hinj : Injective fun i => a i y₀) {ε : ℝ}
    (hgap : ∀ i j, a i y₀ < a j y₀ → ∀ᶠ y in 𝓝 y₀, ε * (a j y - a i y) ≤ b j y - b i y) :
    ∃ r > 0, ∃ H : ℝ × ℝ → ℝ, Icc (y₀ - r) (y₀ + r) ⊆ U ∧
      ContDiffOn ℝ ∞ H (univ ×ˢ Ioo (y₀ - r) (y₀ + r)) ∧
      ∀ y ∈ Ioo (y₀ - r) (y₀ + r), (∀ i, H (a i y, y) = b i y) ∧
        (∀ x, ε ≤ deriv (fun x => H (x, y)) x) ∧
        ∀ i j, a i y₀ < a j y₀ → (∀ m, a m y₀ ≤ a i y₀ ∨ a j y₀ ≤ a m y₀) →
          b j y - b i y = ε * (a j y - a i y) →
            ∀ x ∈ Icc (a i y) (a j y), H (x, y) = ε * (x - a i y) + b i y := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨r, hr, h⟩ := exists_Icc_forall (hU.eventually_mem hy₀)
    exact ⟨r, hr, fun q => ε * q.1, h, contDiffOn_const.mul contDiffOn_fst, fun y _ =>
      ⟨fun i => isEmptyElim i, fun x => by simp, fun i => isEmptyElim i⟩⟩
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero Fintype.card_pos.ne'
  let : LinearOrder ι := LinearOrder.lift' (fun i => a i y₀) hinj
  let e : Fin (n + 1) ≃o ι := monoEquivOfFin ι hn
  have hlt : ∀ p q : Fin (n + 1), p < q → a (e p) y₀ < a (e q) y₀ := fun p q h => e.strictMono h
  have hc : ∀ i, ContinuousAt (a i) y₀ := fun i =>
    (ha i).continuousOn.continuousAt (hU.mem_nhds hy₀)
  have hev : ∀ᶠ y in 𝓝 y₀, y ∈ U ∧ ∀ i : Fin n, a (e i.castSucc) y < a (e i.succ) y ∧
      ε * (a (e i.succ) y - a (e i.castSucc) y) ≤ b (e i.succ) y - b (e i.castSucc) y :=
    (hU.eventually_mem hy₀).and (Filter.eventually_all.2 fun i =>
      ((hc _).eventually_lt (hc _) (hlt _ _ i.castSucc_lt_succ)).and
        (hgap _ _ (hlt _ _ i.castSucc_lt_succ)))
  obtain ⟨r, hr, hP⟩ := exists_Icc_forall hev
  have hP' : ∀ y ∈ Ioo (y₀ - r) (y₀ + r), _ := fun y hy => hP y (Ioo_subset_Icc_self hy)
  have hm : ∀ y ∈ Ioo (y₀ - r) (y₀ + r), StrictMono fun p => a (e p) y := fun y hy =>
    Fin.strictMono_iff_lt_succ.2 fun i => ((hP' y hy).2 i).1
  have hH := contDiffOn_interp ε (a := fun p => a (e p)) (b := fun p => b (e p))
    (fun p => (ha (e p)).mono fun y hy => (hP' y hy).1)
    (fun p => (hb (e p)).mono fun y hy => (hP' y hy).1) hm
  refine ⟨r, hr, _, fun y hy => (hP y hy).1, hH, fun y hy => ⟨fun i => ?_, fun x => ?_,
    fun i j hij hadj heq x hx => ?_⟩⟩
  · obtain ⟨p, rfl⟩ := e.surjective i
    exact interp_knot ε (fun p => b (e p) y) (hm y hy) p
  · refine le_deriv_of_add_le ?_ (fun x x' h => add_le_interp (b := fun p => b (e p) y) (hm y hy)
      (fun i => ((hP' y hy).2 i).2) h) x
    intro x
    exact ((hH.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hy⟩)).differentiableAt
      (by simp)).comp x (differentiableAt_id.prodMk (differentiableAt_const y))
  · obtain ⟨p, rfl⟩ := e.surjective i
    obtain ⟨q, rfl⟩ := e.surjective j
    have hpq : p < q := e.lt_iff_lt.1 hij
    obtain ⟨i₀, rfl⟩ : ∃ i₀ : Fin n, i₀.castSucc = p :=
      ⟨p.castPred (Fin.ne_last_of_lt hpq), Fin.castSucc_castPred _ _⟩
    obtain rfl : q = i₀.succ := by
      refine le_antisymm ?_ (Fin.castSucc_lt_iff_succ_le.1 hpq)
      rcases hadj (e i₀.succ) with h | h
      · exact absurd (hlt _ _ i₀.castSucc_lt_succ) h.not_gt
      · exact not_lt.1 fun hlt' => (hlt _ _ hlt').not_ge h
    exact interp_eq_affine (b := fun p => b (e p) y) (hm y hy) i₀ heq hx

/-- Knots with the same order as their targets, both moving smoothly, are interpolated near every
parameter by a family of maps with slope bounded below. -/
theorem exists_of_sameOrder {ι : Type*} [Finite ι] {a b : ι → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    {y₀ : ℝ} (hy₀ : y₀ ∈ U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) U) (hinj : Injective fun i => a i y₀)
    (hord : ∀ i j, a i y₀ < a j y₀ → b i y₀ < b j y₀) :
    ∃ r > 0, ∃ H : ℝ × ℝ → ℝ, Icc (y₀ - r) (y₀ + r) ⊆ U ∧
      ContDiffOn ℝ ∞ H (univ ×ˢ Ioo (y₀ - r) (y₀ + r)) ∧
      ∀ y ∈ Ioo (y₀ - r) (y₀ + r), (∀ i, H (a i y, y) = b i y) ∧
        ∃ ε > 0, ∀ x, ε ≤ deriv (fun x => H (x, y)) x := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨ε, hgap, hε⟩ : ∃ ε, (∀ i j, a i y₀ < a j y₀ →
      ε * (a j y₀ - a i y₀) < b j y₀ - b i y₀) ∧ ε ∈ Ioi (0 : ℝ) := by
    have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, a i y₀ < a j y₀ →
        ε * (a j y₀ - a i y₀) < b j y₀ - b i y₀ := by
      refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
      by_cases hij : a i y₀ < a j y₀
      · refine Filter.Eventually.mono (nhdsWithin_le_nhds ?_) fun ε h _ => h
        exact (continuous_id.mul continuous_const).continuousAt.eventually_lt continuousAt_const
          (by simpa using hord i j hij)
      · exact Filter.Eventually.of_forall fun ε h => absurd h hij
    exact (this.and self_mem_nhdsWithin).exists
  have hc : ∀ {f : ι → ℝ → ℝ}, (∀ i, ContDiffOn ℝ ∞ (f i) U) → ∀ i, ContinuousAt (f i) y₀ :=
    fun h i => (h i).continuousOn.continuousAt (hU.mem_nhds hy₀)
  obtain ⟨r, hr, H, hrU, hH, hHy⟩ := exists_of_gaps hU hy₀ ha hb hinj fun i j hij =>
    ((continuousAt_const.mul ((hc ha j).sub (hc ha i))).eventually_lt
      ((hc hb j).sub (hc hb i)) (hgap i j hij)).mono fun y h => le_of_lt h
  exact ⟨r, hr, H, hrU, hH, fun y hy => ⟨(hHy y hy).1, ε, hε, (hHy y hy).2.1⟩⟩

/-- An increasing function that is the identity within `w` of the origin and constant beyond
`2 w` on either side. -/
theorem exists_ramp {w : ℝ} (hw : 0 < w) :
    ∃ R : ℝ → ℝ, ContDiff ℝ ∞ R ∧ Monotone R ∧ (∀ x, |x| ≤ w → R x = x) ∧
      ∃ c c', |c| ≤ 2 * w ∧ |c'| ≤ 2 * w ∧ (∀ x ≤ -(2 * w), R x = c) ∧
        ∀ x, 2 * w ≤ x → R x = c' := by
  let χ : ℝ → ℝ := fun s => Real.smoothTransition ((2 * w - s) / w) *
    Real.smoothTransition ((2 * w + s) / w)
  have hχ : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.add contDiff_id).div_const _))
  have hχ0 : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1 := fun s =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hχ1 : ∀ s, |s| ≤ w → χ s = 1 := fun s hs => by
    rw [abs_le] at hs
    simp only [χ]
    rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul] <;>
      rw [le_div_iff₀ hw] <;> linarith
  have hχout : ∀ s, 2 * w ≤ |s| → χ s = 0 := fun s hs => by
    simp only [χ]
    rcases le_abs.1 hs with h | h
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le), zero_mul]
    · rw [mul_comm, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le), zero_mul]
  let R : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, χ s
  have hR : ∀ x, HasDerivAt R (χ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hχ.continuous.intervalIntegrable _ _)
      (hχ.continuous.stronglyMeasurableAtFilter _ _) hχ.continuous.continuousAt
  have hRd : deriv R = χ := funext fun x => (hR x).deriv
  have hRdiff : Differentiable ℝ R := fun x => (hR x).differentiableAt
  have hsmall : ∀ p q, p ≤ q → (∀ s ∈ Icc p q, χ s = 0) → R q = R p := fun p q hpq h =>
    constant_of_derivWithin_zero hRdiff.differentiableOn (fun s hs => by
      rw [(hR s).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (hs.1.trans_lt hs.2) s (Ico_subset_Icc_self hs)), h s ⟨hs.1, hs.2.le⟩])
      q ⟨hpq, le_rfl⟩
  have hone : ∀ x, |R x| ≤ |x| := fun x => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (f := χ) (C := 1)
      fun s _ => by rw [Real.norm_eq_abs, abs_of_nonneg (hχ0 s).1]; exact (hχ0 s).2
    simpa using this
  refine ⟨R, contDiff_infty_iff_deriv.2 ⟨hRdiff, hRd ▸ hχ⟩,
    monotone_of_deriv_nonneg hRdiff fun x => hRd ▸ (hχ0 x).1, fun x hx => ?_, R (-(2 * w)),
    R (2 * w), (hone _).trans_eq (by rw [abs_neg, abs_of_pos (by linarith)]),
    (hone _).trans_eq (abs_of_pos (by linarith)), fun x hx => ?_, fun x hx => ?_⟩
  · show (∫ s in (0 : ℝ)..x, χ s) = x
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun s hs => hχ1 s
      ((abs_le_of_mem_uIcc_zero hs).trans hx)]
    simp
  · exact (hsmall x _ hx fun s hs => hχout s (le_abs.2 (Or.inr (by linarith [hs.2])))).symm
  · exact hsmall _ x hx fun s hs => hχout s (le_abs.2 (Or.inl hs.1))
where
  abs_le_of_mem_uIcc_zero {x s : ℝ} (hs : s ∈ uIcc 0 x) : |s| ≤ |x| := by
    simpa using abs_sub_left_of_mem_uIcc hs

/-- Knots with the same order as their targets, none at `z`, are interpolated near a parameter by
maps that are the identity in a neighbourhood of `z`. -/
theorem exists_of_sameOrder_fixed {ι : Type*} [Finite ι] {a b : ι → ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) {y₀ z : ℝ} (hy₀ : y₀ ∈ U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) U) (hinj : Injective fun i => a i y₀)
    (hord : ∀ i j, a i y₀ < a j y₀ → b i y₀ < b j y₀)
    (hz : ∀ i, (a i y₀ < z ∧ b i y₀ < z) ∨ (z < a i y₀ ∧ z < b i y₀)) :
    ∃ r > 0, ∃ w > 0, ∃ H : ℝ × ℝ → ℝ, Icc (y₀ - r) (y₀ + r) ⊆ U ∧
      ContDiffOn ℝ ∞ H (univ ×ˢ Ioo (y₀ - r) (y₀ + r)) ∧
      ∀ y ∈ Ioo (y₀ - r) (y₀ + r), (∀ i, H (a i y, y) = b i y) ∧
        (∀ x ∈ Icc (z - w) (z + w), H (x, y) = x) ∧
        ∃ ε > 0, ∀ x, ε ≤ deriv (fun x => H (x, y)) x := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hc : ∀ {f : ι → ℝ → ℝ}, (∀ i, ContDiffOn ℝ ∞ (f i) U) → ∀ i, ContinuousAt (f i) y₀ :=
    fun h i => (h i).continuousOn.continuousAt (hU.mem_nhds hy₀)
  obtain ⟨ε, ⟨⟨hgap, hgapz⟩, hε1⟩, hε⟩ : ∃ ε, (((∀ i j, a i y₀ < a j y₀ →
      ε * (a j y₀ - a i y₀) < b j y₀ - b i y₀) ∧ ∀ i, ε * |a i y₀ - z| < |b i y₀ - z|) ∧
      ε < 1) ∧ ε ∈ Ioi (0 : ℝ) := by
    have hlin : ∀ (p : ℝ) {q : ℝ}, 0 < q → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * p < q := fun p q hq =>
      nhdsWithin_le_nhds <| (continuous_id.mul continuous_const).continuousAt.eventually_lt
        continuousAt_const (by simpa using hq)
    refine ((((Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_).and
      (Filter.eventually_all.2 fun i => hlin _ (abs_pos.2 (sub_ne_zero.2 (by
        rcases hz i with h | h
        · exact h.2.ne
        · exact h.2.ne'))))).and (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))).and
      self_mem_nhdsWithin).exists
    by_cases hij : a i y₀ < a j y₀
    · exact (hlin _ (sub_pos.2 (hord i j hij))).mono fun ε h _ => h
    · exact Filter.Eventually.of_forall fun ε h => absurd h hij
  obtain ⟨w, hwi, hw⟩ : ∃ w, (∀ i, 6 * w < |b i y₀ - z| - ε * |a i y₀ - z| ∧
      2 * w < |a i y₀ - z|) ∧ w ∈ Ioi (0 : ℝ) := by
    have : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ i, 6 * w < |b i y₀ - z| - ε * |a i y₀ - z| ∧
        2 * w < |a i y₀ - z| := by
      have hlin : ∀ (p : ℝ) {q : ℝ}, 0 < q → ∀ᶠ w in 𝓝[>] (0 : ℝ), p * w < q := fun p q hq =>
        nhdsWithin_le_nhds <| (continuous_const.mul continuous_id).continuousAt.eventually_lt
          continuousAt_const (by simpa using hq)
      refine Filter.eventually_all.2 fun i =>
        (hlin 6 (sub_pos.2 (hgapz i))).and (hlin 2 (abs_pos.2 (sub_ne_zero.2 ?_)))
      rcases hz i with h | h
      · exact h.1.ne
      · exact h.1.ne'
    exact (this.and self_mem_nhdsWithin).exists
  have hw2 : 0 < 2 * w := mul_pos two_pos hw
  obtain ⟨R, hR, hRm, hRid, c, c', hc1, hc2, hRl, hRr⟩ := exists_ramp hw
  have hside : ∀ i, (a i y₀ < z - 2 * w ∧
      b i y₀ + (2 + 4 * 1) * w < z + ε * (a i y₀ - z)) ∨
      (z + 2 * w < a i y₀ ∧ z + ε * (a i y₀ - z) < b i y₀ - (2 + 4 * 1) * w) := fun i => by
    obtain ⟨h1, h2⟩ := hwi i
    rcases hz i with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · rw [abs_of_neg (sub_neg.2 hb'), abs_of_neg (sub_neg.2 ha')] at h1
      rw [abs_of_neg (sub_neg.2 ha')] at h2
      exact Or.inl ⟨by linarith, by linarith⟩
    · rw [abs_of_pos (sub_pos.2 hb'), abs_of_pos (sub_pos.2 ha')] at h1
      rw [abs_of_pos (sub_pos.2 ha')] at h2
      exact Or.inr ⟨by linarith, by linarith⟩
  let κ : ι → ℝ := fun i => if a i y₀ < z then c else c'
  let A : ι ⊕ Bool → ℝ → ℝ :=
    Sum.elim a fun d _ => if d then z + 2 * w else z - 2 * w
  let B : ι ⊕ Bool → ℝ → ℝ :=
    Sum.elim (fun i y => b i y - (1 - ε) * κ i) fun d _ =>
      if d then z + 2 * ε * w else z - 2 * ε * w
  obtain ⟨r, hr, H, hrU, hH, hHy⟩ := exists_of_gaps (a := A) (b := B) hU hy₀
    (by rintro (i | d); exacts [ha i, contDiffOn_const])
    (by rintro (i | d); exacts [(hb i).sub contDiffOn_const, contDiffOn_const])
    (by
      rintro (i | d) (j | d') h <;> simp only [A, Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg Sum.inl (hinj h)
      · cases d' <;> simp at h <;> rcases hside i with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith
      · cases d <;> simp at h <;> rcases hside j with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith
      · cases d <;> cases d' <;> simp at h ⊢ <;> linarith) (ε := ε) (by
    have hκ : ∀ i, |κ i| ≤ 2 * w := fun i => by simp only [κ]; split_ifs <;> assumption
    have hk : ∀ i, |(1 - ε) * κ i| ≤ 2 * w := fun i => by
      rw [abs_mul, abs_of_pos (sub_pos.2 hε1)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hε.out])).trans (hκ i)
    rintro (i | d) (j | d') h <;> simp only [A, B, Sum.elim_inl, Sum.elim_inr] at h ⊢
    · refine ((continuousAt_const.mul ((hc ha j).sub (hc ha i))).eventually_lt
        (((hc hb j).sub continuousAt_const).sub ((hc hb i).sub continuousAt_const)) ?_).mono
        fun y h => le_of_lt h
      have := hgap i j h
      have h1 := abs_le.1 (hk i)
      have h2 := abs_le.1 (hk j)
      simp only [Pi.sub_apply, Pi.mul_apply]
      rcases hside i with ⟨hi, hi'⟩ | ⟨hi, hi'⟩ <;> rcases hside j with ⟨hj, hj'⟩ | ⟨hj, hj'⟩
      · simp only [κ, if_pos (show a i y₀ < z by linarith), if_pos (show a j y₀ < z by linarith)]
        linarith
      · linarith
      · linarith
      · simp only [κ, if_neg (show ¬a i y₀ < z by linarith), if_neg (show ¬a j y₀ < z by linarith)]
        linarith
    · refine ((continuousAt_const.mul (continuousAt_const.sub (hc ha i))).eventually_lt
        (continuousAt_const.sub ((hc hb i).sub continuousAt_const)) ?_).mono fun y h => le_of_lt h
      have h1 := abs_le.1 (hk i)
      have := mul_pos hε.out hw2
      have := mul_le_of_le_one_left hw2.le hε1.le
      simp only [Pi.sub_apply, Pi.mul_apply]
      rcases hside i with ⟨hi, hi'⟩ | ⟨hi, hi'⟩ <;> cases d' <;> simp at h ⊢ <;> linarith
    · refine ((continuousAt_const.mul ((hc ha j).sub continuousAt_const)).eventually_lt
        (((hc hb j).sub continuousAt_const).sub continuousAt_const) ?_).mono fun y h => le_of_lt h
      have h1 := abs_le.1 (hk j)
      have := mul_pos hε.out hw2
      have := mul_le_of_le_one_left hw2.le hε1.le
      simp only [Pi.sub_apply, Pi.mul_apply]
      rcases hside j with ⟨hj, hj'⟩ | ⟨hj, hj'⟩ <;> cases d <;> simp at h ⊢ <;> linarith
    · refine Filter.Eventually.of_forall fun y => ?_
      cases d <;> cases d' <;> simp at h ⊢ <;> linarith)
  have hnear : ∀ᶠ y in 𝓝 y₀, ∀ i, (a i y₀ < z → a i y < z - 2 * w) ∧
      (¬a i y₀ < z → z + 2 * w < a i y) := Filter.eventually_all.2 fun i => by
    rcases hside i with ⟨hi, -⟩ | ⟨hi, -⟩
    · exact ((hc ha i).eventually_lt continuousAt_const hi).mono fun y h =>
        ⟨fun _ => h, fun h' => absurd (show a i y₀ < z by linarith) h'⟩
    · exact (continuousAt_const.eventually_lt (hc ha i) hi).mono fun y h =>
        ⟨fun h' => absurd h' (by linarith), fun _ => h⟩
  obtain ⟨r', hr', hnear⟩ := exists_Icc_forall hnear
  refine ⟨min r r', lt_min hr hr', w, hw,
    fun q => H q + (1 - ε) * R (q.1 - z), fun y hy => hrU ⟨?_, ?_⟩, ?_, fun y hy => ?_⟩
  · linarith [hy.1, min_le_left r r']
  · linarith [hy.2, min_le_left r r']
  · refine (hH.mono (prod_mono le_rfl (Ioo_subset_Ioo ?_ ?_))).add (contDiffOn_const.mul
      (hR.comp_contDiffOn (contDiffOn_fst.sub contDiffOn_const))) <;>
    linarith [min_le_left r r']
  have hy1 : y ∈ Ioo (y₀ - r) (y₀ + r) := ⟨by linarith [hy.1, min_le_left r r'],
    by linarith [hy.2, min_le_left r r']⟩
  have hy2 : y ∈ Icc (y₀ - r') (y₀ + r') := ⟨by linarith [hy.1, min_le_right r r'],
    by linarith [hy.2, min_le_right r r']⟩
  obtain ⟨hk, hd, haff⟩ := hHy y hy1
  refine ⟨fun i => ?_, fun x hx => ?_, ε, hε, fun x => ?_⟩
  · have := hk (Sum.inl i)
    simp only [A, B, Sum.elim_inl] at this
    simp only [this]
    by_cases hi : a i y₀ < z
    · rw [hRl _ (by linarith [(hnear y hy2 i).1 hi])]
      simp [κ, hi]
    · rw [hRr _ (by linarith [(hnear y hy2 i).2 hi])]
      simp [κ, hi]
  · have := haff (Sum.inr false) (Sum.inr true) (by simp [A]; linarith) (fun m => ?_)
      (by simp [A, B]; ring) x (by simp [A]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    · simp only [this]
      rw [hRid (x - z) (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
      simp [A, B]
      ring
    · rcases m with i | d
      · simp only [A, Sum.elim_inl, Sum.elim_inr]
        rcases hside i with ⟨hi, -⟩ | ⟨hi, -⟩
        · exact Or.inl (by simpa using hi.le)
        · exact Or.inr (by simpa using hi.le)
      · cases d <;> simp [A]
  · have hHd : DifferentiableAt ℝ (fun x => H (x, y)) x :=
      ((hH.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hy1⟩)).differentiableAt
        (by simp)).comp x (differentiableAt_id.prodMk (differentiableAt_const y))
    have h := hHd.hasDerivAt.add ((((hR.differentiable (by simp)) _).hasDerivAt.comp x
      ((hasDerivAt_id x).sub_const z)).const_mul (1 - ε))
    refine le_of_le_of_eq ?_ h.deriv.symm
    have := mul_nonneg (sub_nonneg.2 hε1.le) (hRm.deriv_nonneg (x := x - z))
    simp only [id_eq, mul_one]
    linarith [hd x]

end Canon.KnotInterpolation

end
