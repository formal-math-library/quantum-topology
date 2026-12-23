/-
The events of the canonical family through a fold.
-/
import Canon.Lemmas.Diagram.EventTime
import Canon.Lemmas.LowDimensionalTopology.Moves.EventDerivatives
import Canon.Lemmas.LowDimensionalTopology.Moves.FoldTimes
import Canon.Lemmas.LowDimensionalTopology.Moves.LoopRate

/-!
# The events of the family through a fold

For small constants the family through a fold is in general position outside at most one time
for the cusp and one for each edge crossing the overlap.  At these times, run through by any
change of time with nonzero speed, it has a nondegenerate cusp or a nondegenerate triple point.

## Main results

* `LowDimensionalTopology.IsFoldTimes.isCuspTime`, `LowDimensionalTopology.IsFoldTimes.isTripleTime`: the two events.
* `LowDimensionalTopology.IsFoldPosition.exists_events`: all events of small families.
-/

open Set Diagram
open scoped ContDiff Topology

noncomputable section

namespace LowDimensionalTopology

variable {k m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)} {v : Fin k × ZMod m → E} {g : Fin k × ZMod m}

omit [NeZero m] in
/-- The family in time is an affine one. -/
theorem foldShadow_add (ε η τ : ℝ) (i : Fin k) (x : ℝ) :
    foldShadow π v g ε η τ i x = foldShadow π v g ε η 0 i x + τ • (foldHat g ε i x •
      Reidemeister.pdir π (Reidemeister.cyclicNext (Fin k) m) v
        (Reidemeister.cyclicNext (Fin k) m (Reidemeister.cyclicNext (Fin k) m g))) := by
  simp only [foldShadow]
  rw [map_foldCurve, map_foldCurve, smul_smul, add_assoc, ← add_smul]
  congr 2
  ring

omit [NeZero m] in
/-- The direction of the motion in the frame. -/
theorem pdir_eq_foldFrame :
    Reidemeister.pdir π (Reidemeister.cyclicNext (Fin k) m) v
      (Reidemeister.cyclicNext (Fin k) m (Reidemeister.cyclicNext (Fin k) m g)) =
      foldFrame π v g !₂[0, 1] := by
  simp [foldFrame]

namespace IsFoldTimes

variable {s₀ δm δ ρ r ε η xs : ℝ} {X S₀ H : ℝ → ℝ}

omit [NeZero m] in
/-- The velocity in the time. -/
theorem deriv_time {σ : ℝ → ℝ} {e : ℝ} (hσ : HasDerivAt σ (deriv σ e) e) (i : Fin k) (x : ℝ) :
    deriv (fun u => foldShadow π v g ε η (σ u) i x) e = deriv σ e • (foldHat g ε i x •
      Reidemeister.pdir π (Reidemeister.cyclicNext (Fin k) m) v
        (Reidemeister.cyclicNext (Fin k) m (Reidemeister.cyclicNext (Fin k) m g))) := by
  rw [funext fun u => foldShadow_add (π := π) (v := v) (g := g) ε η (σ u) i x]
  exact ((hσ.smul_const _).const_add _).deriv

/-- **The cusp.** -/
theorem isCuspTime (h : IsFoldTimes π v g s₀ δm δ ρ r ε η xs X S₀ H) {σ : ℝ → ℝ} {e : ℝ}
    (hσ : HasDerivAt σ (deriv σ e) e) (hσ' : deriv σ e ≠ 0) (he : |σ e| < δ)
    (hcu : σ e = η * X xs) :
    IsCuspTime (fun u i x => foldShadow π v g ε η (σ u) i (x * (m / (2 * Real.pi)))) e g.1
      ((foldParam g + xs) / (m / (2 * Real.pi))) := by
  set ν : ℝ := m / (2 * Real.pi) with hν
  have hν0 : ν ≠ 0 := rate_pos.ne'
  have hx0 : (foldParam g + xs) / ν * ν = foldParam g + xs := div_mul_cancel₀ _ hν0
  have hsm := fun τ i => (h.smooth_periodic τ i).1
  have hdC : ∀ τ i x, deriv (fun x => foldShadow π v g ε η τ i (x * ν)) x =
      ν • deriv (foldShadow π v g ε η τ i) (x * ν) := fun τ i x =>
    deriv_comp_rate ν x ((hsm τ i).differentiable (by simp) _)
  have hit : ∀ n, iteratedDeriv (n + 1) (fun x => foldShadow π v g ε η (σ e) g.1 (x * ν))
      ((foldParam g + xs) / ν) = ν ^ (n + 1) • foldFrame π v g (iteratedDeriv (n + 1)
        (fun x => !₂[X x, S₀ x + (σ e - η * X x) * H x]) xs) := fun n => by
    rw [iteratedDeriv_comp_rate (hsm _ _), hx0, h.window_eq,
      congrFun (iteratedDeriv_frame (h.contDiff_model _) _ _ _ n), add_sub_cancel_left]
  obtain ⟨hc₁, hc₂⟩ := (h.data _ he).cusp h.turn_mem h.turn hcu
  have hε := h.eps_pos; have := h.eps_le; have := h.rho_le_fold; have := h.position.mem.2
  refine ⟨?_, ?_, ?_, fun j t ht => ?_, fun j l s t hst hne => ?_, fun j l o s t r e₁ e₂ => ?_⟩
  · show deriv (fun x => foldShadow π v g ε η (σ e) g.1 (x * ν)) ((foldParam g + xs) / ν) = 0
    have := hit 0
    rw [zero_add, iteratedDeriv_one, iteratedDeriv_one] at this
    rw [this, ((h.data _ he).deriv_eq_zero_iff h.turn_mem h.turn h.turn_up h.turn_down
      ⟨by linarith [h.turn_mem.1], by linarith [h.turn_mem.2, h.rho_pos, h.rho_le_delta]⟩).2
        ⟨rfl, hcu⟩, map_zero, smul_zero]
  · show planeDet (deriv (fun u => deriv (fun x => foldShadow π v g ε η (σ u) g.1 (x * ν))
      ((foldParam g + xs) / ν)) e) (iteratedDeriv 2
        (fun x => foldShadow π v g ε η (σ e) g.1 (x * ν)) ((foldParam g + xs) / ν)) ≠ 0
    have hH' : deriv (foldHat g ε g.1) (foldParam g + xs) = deriv H xs := by
      rw [show H = fun x => foldHat g ε g.1 (foldParam g + x) from funext fun x => (h.hat x).symm,
        deriv_comp_const_add]
    have hvt : ∀ τ, deriv (foldShadow π v g ε η τ g.1) (foldParam g + xs) =
        deriv (foldShadow π v g ε η 0 g.1) (foldParam g + xs) + τ • (deriv H xs •
          foldFrame π v g !₂[0, 1]) := fun τ => by
      rw [funext fun x => foldShadow_add (π := π) (v := v) (g := g) ε η τ g.1 x, ← hH',
        ← pdir_eq_foldFrame]
      exact (((hsm 0 g.1).differentiable (by simp) _).hasDerivAt.add
        ((((contDiff_roundedCurve hε (by linarith) _ g.1).differentiable (by simp) _
          ).hasDerivAt.smul_const _).const_smul τ)).deriv
    have hT' : deriv (fun u => deriv (fun x => foldShadow π v g ε η (σ u) g.1 (x * ν))
        ((foldParam g + xs) / ν)) e =
        ν • (deriv σ e • (deriv H xs • foldFrame π v g !₂[0, 1])) := by
      rw [funext fun u => show deriv (fun x => foldShadow π v g ε η (σ u) g.1 (x * ν))
        ((foldParam g + xs) / ν) = ν • (deriv (foldShadow π v g ε η 0 g.1) (foldParam g + xs) +
          σ u • (deriv H xs • foldFrame π v g !₂[0, 1])) by rw [hdC, hx0, hvt]]
      exact (((hσ.smul_const _).const_add _).const_smul ν).deriv
    rw [hT', hit 1, smul_smul, PlaneDiagram.planeDet_smul_smul, ← map_smul, planeDet_foldFrame]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero hν0 hσ') (pow_ne_zero _ hν0))
      (mul_ne_zero h.position.det_ne_zero ?_)
    rwa [show deriv H xs • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) = !₂[0, deriv H xs] by
      ext j; fin_cases j <;> simp]
  · show planeDet (iteratedDeriv 2 (fun x => foldShadow π v g ε η (σ e) g.1 (x * ν))
        ((foldParam g + xs) / ν)) (iteratedDeriv 3
        (fun x => foldShadow π v g ε η (σ e) g.1 (x * ν)) ((foldParam g + xs) / ν)) ≠ 0
    rw [hit 1, hit 2, PlaneDiagram.planeDet_smul_smul, planeDet_foldFrame]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hν0) (pow_ne_zero _ hν0))
      (mul_ne_zero h.position.det_ne_zero hc₂)
  · rw [hdC, smul_eq_zero] at ht
    rw [← sameParam_rate_iff (m := m), ← hν, hx0]
    exact (h.deriv_eq_zero he (ht.resolve_left hν0)).1
  · rw [hdC, hdC, PlaneDiagram.planeDet_smul_smul]
    exact mul_ne_zero (mul_ne_zero hν0 hν0)
      (h.transversal he hst fun h' => hne ((sameParam_rate_iff j l s t).1 h'))
  · by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨a, ha, hta, -⟩ := h.triple_eq he e₁ e₂ (mt (sameParam_rate_iff j l s t).1 hcon.1)
      (mt (sameParam_rate_iff l o t r).1 hcon.2.1) (mt (sameParam_rate_iff j o s r).1 hcon.2.2)
    exact (h.cusp_time_ne he ha).1 (hcu.symm.trans hta)

/-- The three points of a triple point are different. -/
theorem triple_not_sameParam (h : IsFoldTimes π v g s₀ δm δ ρ r ε η xs X S₀ H)
    {a : Fin k × ZMod m} (ha : Reidemeister.Crosses π (Reidemeister.cyclicNext (Fin k) m) v
      (Reidemeister.cyclicNext (Fin k) m g) a) {U W : ℝ} (hU : U ∈ Ioo (0 : ℝ) 1)
    (hW : W ∈ Ioo (0 : ℝ) 1) :
    ¬ Reidemeister.SameParam (m : ℝ) g.1 g.1 (foldParam g + U)
        (foldParam g + -((1 - s₀) * U)) ∧
      ¬ Reidemeister.SameParam (m : ℝ) g.1 a.1 (foldParam g + U) (a.2.val + W) ∧
      ¬ Reidemeister.SameParam (m : ℝ) g.1 a.1 (foldParam g + -((1 - s₀) * U))
        (a.2.val + W) := by
  obtain ⟨hq, hq1, -⟩ := h.bounds
  obtain ⟨-, -, -, -, hn₁, -⟩ := h.crossing ha
  have hm : (4 : ℝ) ≤ m := by exact_mod_cast h.position.four_le
  have h1 : 0 < (1 - s₀) * U := mul_pos hq hU.1
  have h2 : (1 - s₀) * U < 1 := (mul_lt_of_lt_one_left hU.1 hq1).trans hU.2
  have edge_eq : ∀ (d : ℤ) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 →
      Reidemeister.SameParam (m : ℝ) g.1 a.1 (foldParam g + (d + t)) (a.2.val + W) →
      a = (g.1, ((foldParam g + d : ℤ) : ZMod m)) := by
    rintro d t ht ⟨hi, l, hl⟩
    have hfl : ⌊(a.2.val : ℝ) + W + l * m⌋ = (a.2.val : ℤ) + l * m :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith [hW.1], by push_cast; linarith [hW.2]⟩
    have hfr : ⌊(foldParam g : ℝ) + (d + t)⌋ = foldParam g + d :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩
    rw [show (a.2.val : ℝ) + W + l * m = foldParam g + (d + t) by linarith, hfr] at hfl
    refine Prod.ext hi.symm ?_
    rw [hfl]
    simp
  refine ⟨?_, fun hS => hn₁ ((edge_eq 0 U hU (by simpa using hS)).trans
    (foldParam_edges g).2.1.symm), fun hS => ?_⟩
  · rintro ⟨-, l, hl⟩
    have := eq_of_add_int_mul (m := m) (t := U + (1 - s₀) * U) (u := 0) (a := 0) (b := l)
      (by push_cast; linarith) (abs_lt.2 ⟨by linarith [hU.1], by linarith [hU.2]⟩)
    linarith [this.1, hU.1]
  · have e := edge_eq (-1) (1 - (1 - s₀) * U) ⟨by linarith, by linarith⟩ (by
      push_cast
      rwa [show (-1 : ℝ) + (1 - (1 - s₀) * U) = -((1 - s₀) * U) by ring])
    exact Reidemeister.not_crosses_next v g
      ((e.trans (foldParam_edges g).1.symm) ▸ ha).symm

/-- **The triple point.** -/
theorem isTripleTime (h : IsFoldTimes π v g s₀ δm δ ρ r ε η xs X S₀ H) {σ : ℝ → ℝ} {e : ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hσ' : deriv σ e ≠ 0) (he : |σ e| < δ) {a : Fin k × ZMod m}
    (ha : Reidemeister.Crosses π (Reidemeister.cyclicNext (Fin k) m) v
      (Reidemeister.cyclicNext (Fin k) m g) a)
    (hta : σ e = -(η * (1 - s₀) * Reidemeister.xParam π (Reidemeister.cyclicNext (Fin k) m) v
      (Reidemeister.cyclicNext (Fin k) m g) a)) :
    ∃ i j l s t u, IsTripleTime
      (fun u i x => foldShadow π v g ε η (σ u) i (x * (m / (2 * Real.pi)))) e i j l s t u := by
  obtain ⟨hq, hq1, hqr⟩ := h.bounds
  obtain ⟨⟨hU₁, hU₂⟩, ⟨hW₁, hW₂⟩, hag, hga, hn₁, hn₂⟩ := h.crossing ha
  have hr := h.margin_pos; have hε := h.eps_pos; have := h.eps_le; have := h.rho_le
  have := h.rho_le_fold; have := h.position.mem.2; have := h.rho_pos
  set nx := Reidemeister.cyclicNext (Fin k) m
  set U := Reidemeister.xParam π nx v (nx g) a
  set W := Reidemeister.xParam π nx v a g
  set q := 1 - s₀ with hq_def
  set ν : ℝ := m / (2 * Real.pi) with hν
  have hν0 : ν ≠ 0 := rate_pos.ne'
  have hqU₁ : q * r ≤ q * U := mul_le_mul_of_nonneg_left hU₁ hq.le
  have hqU₂ : q * U ≤ q := mul_le_of_le_one_right hq.le (by linarith)
  have huI : U ∈ Icc ε (1 - ε) := ⟨by linarith, by linarith⟩
  obtain ⟨xu, su, hu'⟩ := (h.model_straight he).2 U huI
  obtain ⟨xt, st, ht'⟩ := (h.model_straight he).1 (-(q * U)) ⟨by linarith, by linarith⟩
  obtain ⟨hz, hz0⟩ := h.resting hn₁ hn₂ (show ε ≤ W by linarith) (by linarith) (σ e)
  have ev₁ : foldShadow π v g ε η (σ e) g.1 (foldParam g + U) =
      π (Reidemeister.edgePoint nx v g (1 + -(q * U))) := by
    rw [h.model, su, xu, show σ e - η * -(q * U) = 0 by rw [hta]; ring, zero_mul, add_zero,
      IsFoldTimes.frame_line]
  have ev₂ : foldShadow π v g ε η (σ e) g.1 (foldParam g + -(q * U)) =
      π (Reidemeister.edgePoint nx v g (1 + -(q * U))) := by
    rw [h.model, st, xt, ht', mul_zero, add_zero, IsFoldTimes.frame_line]
  have ev₃ : foldShadow π v g ε η (σ e) a.1 (a.2.val + W) =
      π (Reidemeister.edgePoint nx v g (1 + -(q * U))) := by
    rw [hz, hag.map_edgePoint_eq, hga, ← sub_eq_add_neg]
  obtain ⟨n12, n13, n23⟩ := h.triple_not_sameParam ha (U := U) (W := W)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have same : ∀ {i j : Fin k} {x y : ℝ}, Diagram.SameParam i j (x / ν) (y / ν) →
      Reidemeister.SameParam (m : ℝ) i j x y := fun {i j x y} hS => by
    have := (sameParam_rate_iff (m := m) i j (x / ν) (y / ν)).2 hS
    rwa [← hν, div_mul_cancel₀ _ hν0, div_mul_cancel₀ _ hν0] at this
  have hdC : ∀ τ i x, deriv (fun x => foldShadow π v g ε η τ i (x * ν)) x =
      ν • deriv (foldShadow π v g ε η τ i) (x * ν) := fun τ i x =>
    deriv_comp_rate ν x ((h.smooth_periodic τ i).1.differentiable (by simp) _)
  have hσd : HasDerivAt σ (deriv σ e) e := (hσ.differentiable (by simp) e).hasDerivAt
  have inj : ∀ b, Reidemeister.Crosses π nx v (nx g) b →
      σ e = -(η * q * Reidemeister.xParam π nx v (nx g) b) → a = b := fun b hb htb =>
    h.crossing_injective ha hb (mul_left_cancel₀ (mul_pos h.slope_pos hq).ne' (by linarith))
  refine ⟨g.1, g.1, a.1, (foldParam g + U) / ν, (foldParam g + -(q * U)) / ν,
    (a.2.val + W) / ν, fun hS => n12 (same hS), fun hS => n13 (same hS),
    fun hS => n23 (same hS), ?_, ?_, ?_, fun l x hx => ?_, fun l o x y hxy hne => ?_,
    fun l x hx => ?_, fun l o p x y z e₁ e₂ n₁ n₂ n₃ => ?_⟩
  · show foldShadow π v g ε η (σ e) g.1 _ = foldShadow π v g ε η (σ e) g.1 _
    rw [div_mul_cancel₀ _ hν0, div_mul_cancel₀ _ hν0, ev₁, ev₂]
  · show foldShadow π v g ε η (σ e) g.1 _ = foldShadow π v g ε η (σ e) a.1 _
    rw [div_mul_cancel₀ _ hν0, div_mul_cancel₀ _ hν0, ev₂, ev₃]
  · have hcd : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        foldShadow π v g ε η (σ p.1) i (p.2 * ν) := fun i =>
      π.contDiff.comp ((contDiff_foldCurve π v g hε (by linarith) i).comp
        ((hσ.comp contDiff_fst).prodMk ((contDiff_const (c := η)).prodMk
          (contDiff_snd.mul contDiff_const))))
    refine Moves.injective_fderiv_triple
      (a := fun u x => foldShadow π v g ε η (σ u) g.1 (x * ν))
      (b := fun u x => foldShadow π v g ε η (σ u) g.1 (x * ν))
      (c := fun u x => foldShadow π v g ε η (σ u) a.1 (x * ν))
      (hcd g.1) (hcd g.1) (hcd a.1) ?_ ?_ ?_ ?_
    · show deriv (fun u => foldShadow π v g ε η (σ u) g.1 ((foldParam g + -(q * U)) / ν * ν))
        e = 0
      rw [deriv_time hσd, div_mul_cancel₀ _ hν0, h.hat, ht', zero_smul, smul_zero]
    · show deriv (fun u => foldShadow π v g ε η (σ u) a.1 ((a.2.val + W) / ν * ν)) e = 0
      rw [deriv_time hσd, div_mul_cancel₀ _ hν0, hz0, zero_smul, smul_zero]
    · show planeDet (deriv (fun x => foldShadow π v g ε η (σ e) g.1 (x * ν))
          ((foldParam g + -(q * U)) / ν))
        (deriv (fun x => foldShadow π v g ε η (σ e) a.1 (x * ν)) ((a.2.val + W) / ν)) ≠ 0
      rw [hdC, hdC, PlaneDiagram.planeDet_smul_smul, div_mul_cancel₀ _ hν0, div_mul_cancel₀ _ hν0]
      exact mul_ne_zero (mul_ne_zero hν0 hν0) (h.transversal he (ev₂.trans ev₃.symm) n23)
    · show planeDet (deriv (fun u => foldShadow π v g ε η (σ u) g.1
          ((foldParam g + U) / ν * ν)) e)
        (deriv (fun x => foldShadow π v g ε η (σ e) g.1 (x * ν)) ((foldParam g + U) / ν)) ≠ 0
      have hv := h.deriv_window (σ e) U 0
      rw [Int.cast_zero, zero_mul, add_zero] at hv
      rw [deriv_time hσd, hdC, div_mul_cancel₀ _ hν0, h.hat, hu', hv, smul_smul,
        pdir_eq_foldFrame, PlaneDiagram.planeDet_smul_smul, planeDet_foldFrame,
        ((h.data _ he).hasDerivAt_first ⟨by linarith, by linarith⟩).2.2.deriv,
        (cornerSlope_spec hε).2.1 _ huI.1]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero hσ' (by linarith)) hν0)
        (mul_ne_zero h.position.det_ne_zero ?_)
      simp [Diagram.planeDet]
      linarith
  · rw [hdC, smul_eq_zero] at hx
    exact (h.cusp_time_ne he ha).1
      ((h.deriv_eq_zero he (hx.resolve_left hν0)).2.symm.trans hta)
  · rw [hdC, hdC, PlaneDiagram.planeDet_smul_smul]
    exact mul_ne_zero (mul_ne_zero hν0 hν0)
      (h.transversal he hxy fun h' => hne ((sameParam_rate_iff l o x y).1 h'))
  · simp only [← sameParam_rate_iff (m := m), ← hν, div_mul_cancel₀ _ hν0] at hx ⊢
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨b, hb, htb, hp⟩ := h.triple_eq he (ev₁.trans ev₂.symm)
      ((ev₂.trans ev₁.symm).trans hx.symm) n12 hcon.2.1 hcon.1
    obtain rfl := inj b hb htb
    rcases hp (l, x * ν) (Or.inr (Or.inr rfl)) with hp | hp | hp
    · exact hcon.2.1 hp
    · exact hcon.1 hp
    · exact hcon.2.2 hp
  · rw [← sameParam_rate_iff (m := m), ← hν] at n₁ n₂ n₃
    obtain ⟨b, hb, htb, hp⟩ := h.triple_eq he e₁ e₂ n₁ n₂ n₃
    obtain rfl := inj b hb htb
    show foldShadow π v g ε η (σ e) l (x * ν) =
      foldShadow π v g ε η (σ e) g.1 ((foldParam g + U) / ν * ν)
    rw [div_mul_cancel₀ _ hν0]
    have move : ∀ (i : Fin k) (y y' : ℝ), Reidemeister.SameParam (m : ℝ) i l y y' →
        foldShadow π v g ε η (σ e) l y' = foldShadow π v g ε η (σ e) i y := by
      rintro i y y' ⟨rfl, d, hd⟩
      rw [show y = y' + d * m by linarith, (h.smooth_periodic _ _).2.int_mul]
    rcases hp (l, x * ν) (Or.inl rfl) with hd | hd | hd <;> rw [move _ _ _ hd]
    · exact ev₂.trans ev₁.symm
    · exact ev₃.trans ev₁.symm

end IsFoldTimes

/-- The small families through a fold are as wanted. -/
theorem IsFoldPosition.exists_isFoldTimes {s₀ : ℝ} (h : IsFoldPosition π v g s₀) :
    ∃ δ > 0, ∀ ε η : ℝ, 0 < ε → ε < δ → 0 < η → η < δ →
      ∃ δm ρ r xs : ℝ, ∃ X S₀ H : ℝ → ℝ, IsFoldTimes π v g s₀ δm δ ρ r ε η xs X S₀ H := by
  obtain ⟨hs₀, hs₁⟩ := h.mem
  set q := 1 - s₀ with hq_def
  have hq : 0 < q := by linarith
  obtain ⟨r, hr, hcr⟩ := IsFoldPosition.exists_margin π v
  obtain ⟨ρ₀, hρ₀, htri⟩ := h.exists_triple
  set δm := min (1 / 16) (min (q / 2) (1 / (2 + 4 * q)))
  have hδm : 0 < δm := by positivity
  have hd₁ : δm ≤ 1 / 16 := min_le_left _ _
  have hd₂ : 1 * δm ≤ q / 2 := by
    rw [one_mul]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hd₃ : δm * (2 + 4 * q) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  set ρ := min (min ρ₀ δm) (min (s₀ / 2) (q * r / 8))
  have hρ : 0 < ρ := by positivity
  have hρ₀' : ρ ≤ ρ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hρδ : ρ ≤ δm := (min_le_left _ _).trans (min_le_right _ _)
  have hρs : 2 * ρ ≤ s₀ := by
    linarith [(min_le_right (min ρ₀ δm) _).trans (min_le_left (s₀ / 2) (q * r / 8))]
  have hρq : 8 * ρ ≤ q * r := by
    linarith [(min_le_right (min ρ₀ δm) _).trans (min_le_right (s₀ / 2) (q * r / 8))]
  obtain ⟨ηa, hηa, hcases⟩ := h.exists_cases hρ hρs (by linarith)
  obtain ⟨ηb, hηb, htri⟩ := htri ρ hρ hρ₀'
  obtain ⟨δn, hδn, hnear⟩ := exists_isNearPolygon_foldCurve π v g 0
    (η₁ := min ηa ηb / (‖π‖ + 1)) (by positivity)
  refine ⟨min δn (ρ / 2), by positivity, fun ε η hε hεδ hη hηδ => ?_⟩
  obtain ⟨hεn, hερ⟩ := lt_min_iff.1 hεδ
  obtain ⟨hηn, hηρ⟩ := lt_min_iff.1 hηδ
  obtain ⟨X, S₀, H, hX, hS, hH, h₁, h₂, hhat, hmodel⟩ :=
    h.exists_model hε (by linarith : ε ≤ 1 / 4)
  have data : ∀ τ, |τ| < min δn (ρ / 2) → IsFoldData δm 1 q 1 ε τ η X S₀ H
      fun x => !₂[X x, S₀ x + (τ - η * X x) * H x] :=
    fun τ hτ => ⟨hq, by linarith, one_pos, hd₁, hd₂, hd₃, hε, by linarith,
      lt_of_lt_of_le hτ (by linarith [min_le_right δn (ρ / 2)]), hη, by linarith, h₁, h₂, rfl⟩
  obtain ⟨xs, hxs, hs', up, down⟩ := (data 0 (by rw [abs_zero]; positivity)).exists_turn
  have hnear' : ∀ τ, |τ| < min δn (ρ / 2) →
      IsNearPolygon (min ηa ηb) (fun a => π (v a)) (foldShadow π v g ε η τ) := fun τ hτ => by
    have hN := hnear ε τ η hε hεn (by rw [sub_zero]; exact (lt_min_iff.1 hτ).1)
      (by rw [abs_of_pos hη]; exact hηn)
    rw [show foldSlide v g 0 = v by simp [foldSlide]] at hN
    refine (hN.map π).mono (max_le (div_le_self (by positivity) (by simp)) ?_)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg π, lt_min hηa hηb]
  refine ⟨δm, ρ, r, xs, X, S₀, H, h, hr, hcr, hρ, hρq, hρs, hρδ, hε, by linarith, hη,
    ⟨hX, hS, hH⟩, hhat, fun τ x => hmodel τ η x, data, hxs, hs', up, down,
    fun τ hτ => (hcases _ ((hnear' τ hτ).mono (min_le_left _ _))).1,
    fun τ hτ => (hcases _ ((hnear' τ hτ).mono (min_le_left _ _))).2,
    fun τ hτ hsep => htri _ ((hnear' τ hτ).mono (min_le_right _ _)) xs
      (abs_lt.2 ⟨by linarith [hxs.1], by linarith [hxs.2]⟩) hsep⟩

/-- **The events of the family through a fold.** -/
theorem IsFoldPosition.exists_events {s₀ : ℝ} (h : IsFoldPosition π v g s₀) :
    ∃ δ > 0, ∀ ε η : ℝ, 0 < ε → ε < δ → 0 < η → η < δ →
      ∃ T : Finset ℝ, T.card ≤ k * m + 1 ∧ (∀ τ ∈ T, |τ| ≤ η) ∧
        (∀ τ, |τ| < δ → τ ∉ T →
          Reidemeister.IsGeneric (m : ℝ) fun i x => π (foldCurve π v g ε τ η i x)) ∧
        ∀ σ : ℝ → ℝ, ContDiff ℝ ∞ σ → ∀ u, deriv σ u ≠ 0 → |σ u| < δ → σ u ∈ T →
          ∃ p, IsEventTimeAt
            (fun u i x => π (foldCurve π v g ε (σ u) η i (x * (m / (2 * Real.pi))))) u p := by
  classical
  obtain ⟨δ, hδ, hex⟩ := h.exists_isFoldTimes
  refine ⟨δ, hδ, fun ε η hε hεδ hη hηδ => ?_⟩
  obtain ⟨δm, ρ, r, xs, X, S₀, H, hd⟩ := hex ε η hε hεδ hη hηδ
  set nx := Reidemeister.cyclicNext (Fin k) m
  refine ⟨insert (η * X xs) ((Finset.univ.filter fun a =>
    Reidemeister.Crosses π nx v (nx g) a).image fun a =>
      -(η * (1 - s₀) * Reidemeister.xParam π nx v (nx g) a)), ?_, ?_, ?_, ?_⟩
  · refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans (by simp [ZMod.card])
  · intro τ hτ
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hτ
    obtain ⟨hq, hq1, -⟩ := hd.bounds
    rcases hτ with rfl | ⟨a, ⟨-, ha⟩, rfl⟩
    · rw [abs_mul, abs_of_pos hη]
      refine mul_le_of_le_one_right hη.le ?_
      have hε := hd.eps_pos; have := hd.eps_le; have := hd.rho_le_fold; have := h.mem.2
      obtain ⟨hxs₁, hxs₂⟩ := hd.turn_mem
      rw [((hd.data 0 (by rw [abs_zero]; exact hδ)).first xs ⟨by linarith, by linarith⟩).1,
        cornerArc]
      obtain ⟨b1, b2⟩ := cornerRamp_mem hε (abs_le.2 ⟨hxs₁.le, hxs₂.le⟩)
      have b3 := mul_le_of_le_one_right b1 hq1.le
      have b4 := mul_nonneg b1 hq.le
      simp only [smul_eq_mul, zero_add]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · obtain ⟨⟨hU₁, hU₂⟩, -⟩ := hd.crossing ha
      have hU0 := hd.margin_pos.le.trans hU₁
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (by positivity) (by linarith [hd.margin_pos])).trans
        (mul_le_of_le_one_right hη.le hq1.le)
  · intro τ hτ hT
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, not_or, not_exists, not_and] at hT
    refine ⟨Nat.cast_pos.2 (NeZero.pos m), fun i => (hd.smooth_periodic τ i).1.of_le (by simp),
      fun i => (hd.smooth_periodic τ i).2, fun i t ht => hT.1 (hd.deriv_eq_zero hτ ht).2,
      fun i j s t hst => hd.transversal hτ hst.1 hst.2, fun i j l s t r e₁ e₂ => ?_⟩
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨a, ha, hτa, -⟩ := hd.triple_eq hτ e₁ e₂ hcon.1 hcon.2.1 hcon.2.2
    exact hT.2 a ha hτa.symm
  · intro σ hσ e hσ' he hT
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hT
    rcases hT with hcu | ⟨a, ha, hta⟩
    · exact ⟨_, Or.inl ⟨_, _,
        hd.isCuspTime (hσ.differentiable (by simp) e).hasDerivAt hσ' he hcu, rfl⟩⟩
    · obtain ⟨i, j, l, s, t, u, htr⟩ := hd.isTripleTime hσ hσ' he ha hta.symm
      exact ⟨_, Or.inr (Or.inr ⟨i, j, l, s, t, u, htr, rfl⟩)⟩

end LowDimensionalTopology
