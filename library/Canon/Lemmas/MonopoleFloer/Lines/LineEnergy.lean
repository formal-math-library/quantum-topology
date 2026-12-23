/-
The energy of monopoles on moving cylinders.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Rise
import Canon.Lemmas.MonopoleFloer.Lines.LineFlows

/-!
# The energy on moving cylinders

A monopole on a moving cylinder in temporal gauge moves against the gradients, up to a term which
comes from the motion of the frames.  Near one time its energy is bounded by the change of the
functional of this time, also while the cylinder rests for a long time.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.IsLineSolution.isLineFlow`: temporal gauge.
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_energy_le`: the energy.
-/

open scoped ContDiff Manifold Matrix Quaternion Topology
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V} {σ : ℝ → V} {hσ : ContDiff ℝ ∞ σ}
  {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {v : ℝ × Y → PairSpace}

/-- **Monopoles in temporal gauge** on a moving cylinder are flows. -/
theorem IsLineSolution.isLineFlow {P : DataPath Y} (hv : P.IsLineSolution p v)
    (h0 : P.height v = 0) : P.IsLineFlow p univ (P.slice v) := by
  have hs := contMDiff_slice hv.isField.1
  refine ⟨⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hs,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff hs⟩, fun t _ => ?_⟩
  have h1 : orbitDirection (P.isLocalFrameOn t) (P.datum t).field (P.slice v t)
      (P.height v t) = 0 :=
    (congrArg (orbitDirection _ _ _) (congrFun h0 t)).trans orbitDirection_zero
  exact eq_sub_of_add_eq (((add_zero _).symm.trans (congrArg (_ + ·) h1.symm)).trans
    (hv.timeDeriv_add t))

/-- The velocity in the frames at the time `t`. -/
theorem IsLineSolution.timeDeriv_transfer (hv : (P.comp hσ).IsLineSolution p v)
    (h0 : (P.comp hσ).height v = 0) (t : V) (τ : ℝ) :
    timeDeriv 1 (fun r => P.transfer (σ r) t ((P.comp hσ).slice v r)) τ =
      -(P.transfer (σ τ) t (P.slope (σ τ) ((P.comp hσ).slice v τ) (p τ ((P.comp hσ).slice v τ))) +
        (0, fun y => -rateTerm ((P.comp hσ).rate τ y) * ((P.comp hσ).slice v τ).2 y)) := by
  set x := (P.comp hσ).slice v
  have h1 (s : ℝ) : P.transfer (σ s) t (x s) =
      P.transfer (σ τ) t ((P.comp hσ).transfer s τ (x s)) :=
    (transfer_transfer (P := P) (r := σ s) (s := σ τ) (t := t)).symm
  have h2 := (hv.isLineFlow h0).2 τ trivial
  simp only [h1]
  rw [DataPath.timeDeriv_transfer (hv.isSmoothFamily_slice τ), h2, transfer_sub, neg_add,
    neg_add_eq_sub]
  refine congrArg (· - _) (Prod.ext (funext fun y => ?_) (funext fun y => ?_))
  · show _ *ᵥ (0 : Fin 3 → ℝ) = -(0 : Fin 3 → ℝ)
    rw [Matrix.mulVec_zero, neg_zero]
  · show rateTerm ((P.comp hσ).rate τ y) * (x τ).2 y =
      -(-rateTerm ((P.comp hσ).rate τ y) * (x τ).2 y)
    rw [neg_mul, neg_neg]

/-- The energy density of a monopole is continuous. -/
theorem IsLineSolution.continuous_fieldNorm_sq [MeasurableSpace Y] [BorelSpace Y]
    (hv : (P.comp hσ).IsLineSolution p v) (t : V) : Continuous fun τ => fieldNorm (P.frame t) 0
      (timeDeriv 1 (fun r => P.transfer (σ r) t ((P.comp hσ).slice v r)) τ) ^ 2 := by
  have h1 := isSmoothFamily_transfer (P := P) (hv.isSmoothFamily_slice 0) (σ 0) t
  rw [show (fun r => P.transfer (σ 0) t ((P.comp hσ).transfer r 0 ((P.comp hσ).slice v r))) =
    fun r => P.transfer (σ r) t ((P.comp hσ).slice v r) from funext fun r =>
      transfer_transfer (P := P) (r := σ r) (s := σ 0) (t := t)] at h1
  exact MonopoleFloer.continuous_fieldNorm_sq (P.isLocalFrameOn t)
    (MonopoleFloer.isSmoothFamily_timeDeriv h1 1) 0

variable (P)

/-- **The functional of the time `t` falls** with the square of the velocity near this time, up to a
small number. -/
theorem exists_forall_hasDerivAt_le_sub (t : V) {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ∀ {σ : ℝ → V}
    (hσ : ContDiff ℝ ∞ σ) {p v}, (P.comp hσ).IsLineSolution p v → (P.comp hσ).height v = 0 → ∀ τ,
      ‖σ τ - t‖ ≤ ρ → ‖deriv σ τ‖ ≤ ρ →
      P.IsNearForm (σ τ) ρ ((P.comp hσ).slice v τ) (p τ ((P.comp hσ).slice v τ)) →
        ∃ c ≤ ε - fieldNorm (P.datum t).frame 0
            (timeDeriv 1 (fun r => P.transfer (σ r) t ((P.comp hσ).slice v r)) τ) ^ 2 / 16,
          HasDerivAt
            (fun τ => (P.datum t).functional (P.transfer (σ τ) t ((P.comp hσ).slice v τ))) c τ := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  set δ := min (1 / 8) (ε / 2)
  have hδ : 0 < δ := by positivity
  obtain ⟨ρ₁, hρ₁, h₁⟩ := P.exists_forall_hasDerivAt_le t hδ
  obtain ⟨ρ₂, hρ₂, h₂⟩ := P.exists_forall_fieldNorm_add_sub_le t hδ
  refine ⟨min ρ₁ ρ₂, by positivity, fun {σ} hσ {p v} hv h0 τ h3 h4 h5 => ?_⟩
  have hn {ρ : ℝ} (hρ : min ρ₁ ρ₂ ≤ ρ) :
      P.IsNearForm (σ τ) ρ ((P.comp hσ).slice v τ) (p τ ((P.comp hσ).slice v τ)) :=
    h5.trans (mul_le_mul_of_nonneg_right hρ (by positivity))
  obtain ⟨c, hc, h6⟩ := h₁ hσ hv τ (h3.trans (min_le_left _ _)) (h4.trans (min_le_left _ _))
    (hn (min_le_left _ _))
  refine ⟨c, hc.trans ?_, h6⟩
  have hx := hv.isSmoothField_slice τ
  have hw := hv.isSmoothField_perturbation τ
  have h7 := h₂ hσ (h3.trans (min_le_right _ _)) (h4.trans (min_le_right _ _)) hx hw
    (hn (min_le_right _ _))
  have h8 := hv.timeDeriv_transfer h0 t τ
  set x := (P.comp hσ).slice v
  set G := P.slope t (P.transfer (σ τ) t (x τ)) (P.form t, 0)
  set T := P.transfer (σ τ) t (P.slope (σ τ) (x τ) (p τ (x τ))) +
    (0, fun y => -rateTerm ((P.comp hσ).rate τ y) * (x τ).2 y)
  set N := P.slopeNorm t (P.transfer (σ τ) t (x τ)) (P.form t, 0)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hG : IsSmoothField G :=
    P.isSmoothField_slope t (isSmoothField_transfer hx) (P.isSmoothField_form t)
  have hT : IsSmoothField T := by
    have hR := (P.comp hσ).isSmoothField_rateTerm τ hx
    have hT := isSmoothField_transfer (P := P) (s := σ τ) (t := t)
      (P.isSmoothField_slope (σ τ) hx hw)
    exact ⟨hT.1.add hR.1, hT.2.add hR.2⟩
  have h9 : fieldNorm (P.frame t) 0 (-T) ≤ N + δ * (1 + N) := by
    have h9 := fieldNorm_smul (P.isLocalFrameOn t) 0 hT (-1)
    rw [neg_one_smul, abs_neg, abs_one, one_mul] at h9
    have h10 := fieldNorm_add_le (P.isLocalFrameOn t) 0 hG (y := T - G)
      ⟨hT.1.sub hG.1, hT.2.sub hG.2⟩
    rw [add_sub_cancel] at h10
    exact h9.trans_le (h10.trans (add_le_add le_rfl h7))
  have h10 : δ ≤ 1 / 8 := min_le_left _ _
  have h11 : δ ≤ ε / 2 := min_le_right _ _
  have h12 : fieldNorm (P.frame t) 0 (-T) ^ 2 ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h9 2
  rw [← h8] at h12
  change _ ≤ ε -
    fieldNorm (P.frame t) 0 (timeDeriv 1 (fun r => P.transfer (σ r) t (x r)) τ) ^ 2 / 16
  nlinarith [sq_nonneg (N - 1), mul_le_mul_of_nonneg_right h10 (sq_nonneg N), mul_nonneg hδ.le hN]

/-- **The energy during a rest** near the time `t`, however long, is bounded by the change of the
functional of this time. -/
theorem exists_forall_energy_le (t : V) {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ∀ {σ : ℝ → V}
    (hσ : ContDiff ℝ ∞ σ) {p v}, (P.comp hσ).IsLineSolution p v → (P.comp hσ).height v = 0 →
      ∀ {s q a b}, a ≤ b → ‖s - t‖ ≤ ρ → (∀ x, IsSmoothField x → P.IsNearForm s ρ x (q x)) →
      P.IsRest σ p s q (Icc a b) →
        ∫ τ in a..b, fieldNorm (P.datum t).frame 0
            (timeDeriv 1 (fun r => P.transfer (σ r) t ((P.comp hσ).slice v r)) τ) ^ 2 ≤
          64 * ((P.datum t).functional (P.transfer s t ((P.comp hσ).slice v a)) -
            (P.datum t).functional (P.transfer s t ((P.comp hσ).slice v b)) + ε) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  set δ := ε / 5
  have hδ : 0 < δ := by positivity
  obtain ⟨ρ₁, hρ₁, h₁⟩ := P.exists_forall_rest t hδ
  obtain ⟨ρ₂, hρ₂, h₂⟩ := P.exists_forall_hasDerivAt_le_sub t hδ
  obtain ⟨ρ₃, hρ₃, h₃⟩ := P.exists_fieldNorm_transfer_le t
  refine ⟨min ρ₁ (min ρ₂ ρ₃), by positivity, ?_⟩
  intro σ hσ p v hv h0 s q a b hab hs hn hq
  have hρ {r : ℝ} (hr : min ρ₁ (min ρ₂ ρ₃) ≤ r) :
      ‖s - t‖ ≤ r ∧ ∀ x, IsSmoothField x → P.IsNearForm s r x (q x) :=
    ⟨hs.trans hr, fun x hx => (hn x hx).trans (mul_le_mul_of_nonneg_right hr (by positivity))⟩
  obtain ⟨h4, h5⟩ := hρ (min_le_left _ _)
  obtain ⟨h6, h7⟩ := hρ ((min_le_right _ _).trans (min_le_left _ _))
  replace h₁ := h₁ hσ hv hq.1 h4 h5
  set x := (P.comp hσ).slice v
  have hx (τ : ℝ) : IsSmoothField (x τ) := hv.isSmoothField_slice τ
  set E := fun τ => fieldNorm (P.frame t) 0
    (timeDeriv 1 (fun r => P.transfer (σ r) t (x r)) τ) ^ 2 with hE
  have hEc : Continuous E := hv.continuous_fieldNorm_sq t
  have hE' (c τ : ℝ) : HasDerivAt (fun τ => (∫ r in c..τ, E r) / 16) (E τ / 16) τ :=
    (hEc.integral_hasStrictDerivAt c τ).hasDerivAt.div_const 16
  have hσ0 {τ : ℝ} (hab : a < b) (hτ : τ ∈ Icc a b) : deriv σ τ = 0 := by
    rw [← (hσ.differentiable (by simp) τ).derivWithin (uniqueDiffOn_Icc hab τ hτ),
      derivWithin_congr (fun τ hτ => (hq.2 τ hτ).1) (hq.2 τ hτ).1, derivWithin_fun_const,
      Pi.zero_apply]
  set F := fun τ => (P.datum t).value (P.transfer s t (x τ)) 0
  set G := fun τ => ((P.datum s).perturb hq.1).value (x τ) 0
  -- short times
  have hS {c d : ℝ} (hc : a ≤ c) (hcd : c ≤ d) (hd : d ≤ b) :
      ∫ τ in c..d, E τ ≤ 16 * (F c - F d) + 16 * δ * (d - c) := by
    rcases hcd.eq_or_lt with rfl | hcd'
    · simp
    have hI {τ : ℝ} (hτ : τ ∈ Icc c d) : τ ∈ Icc a b := ⟨hc.trans hτ.1, hτ.2.trans hd⟩
    set f := fun τ => (P.datum t).functional (P.transfer (σ τ) t (x τ)) + (∫ r in c..τ, E r) / 16
      with hf
    have h8 := le_add_mul_of_hasDerivAt (f := f) (C := δ) hcd fun τ hτ => by
      obtain ⟨h8, h9⟩ := hq.2 τ (hI hτ)
      obtain ⟨r, hr, h10⟩ := h₂ hσ hv h0 τ (h8.symm ▸ h6)
        (by rw [hσ0 (hc.trans_lt (hcd'.trans_le hd)) (hI hτ), norm_zero]; exact hρ₂.le)
        (h8.symm ▸ h9.symm ▸ h7 _ (hx τ))
      exact ⟨r + E τ / 16, le_sub_iff_add_le.1 hr, h10.add (hE' c τ)⟩
    simp only [hf, (hq.2 c (hI ⟨le_rfl, hcd⟩)).1, (hq.2 d (hI ⟨hcd, le_rfl⟩)).1,
      intervalIntegral.integral_same] at h8
    simp only [F, SliceDatum.value]
    linarith
  -- long times
  have hX {c d : ℝ} (hc : a < c) (hcd : c ≤ d) (hd : d < b) :
      ∫ τ in c..d, E τ ≤ 16 * (G c - G d) := by
    have hI {τ : ℝ} (hτ : τ ∈ Icc c d) : τ ∈ Ioo a b := ⟨hc.trans_le hτ.1, hτ.2.trans_lt hd⟩
    have h8 := le_add_mul_of_hasDerivAt (f := fun τ => G τ + (∫ r in c..τ, E r) / 16) (C := 0) hcd
      fun τ hτ => ⟨_, ?_, (((hv.hasDerivAt_functional hq.1 isOpen_Ioo
        (fun τ hτ => hq.2 τ (Ioo_subset_Icc_self hτ)) (hI hτ)).sub_const _).add_const _).add
          (hE' c τ)⟩
    · simp only [intervalIntegral.integral_same] at h8
      linarith
    obtain ⟨h9, h10⟩ := hq.2 τ (Ioo_subset_Icc_self (hI hτ))
    set g := P.slope s (x τ) (q (x τ))
    have hg : IsSmoothField g :=
      P.isSmoothField_slope s (hx τ) (isSmoothField_apply hq.1.smooth (hx τ))
    have h11 : timeDeriv 1 (fun r => P.transfer (σ r) t (x r)) τ = (-1 : ℝ) • P.transfer s t g := by
      have h11 : (P.comp hσ).rate τ = 0 := rate_comp_eq_zero <| by
        filter_upwards [Ioo_mem_nhds (hI hτ).1 (hI hτ).2] with r hr
        exact (hq.2 r (Ioo_subset_Icc_self hr)).1
      have h12 := hv.timeDeriv_transfer h0 t τ
      simp only [h11, Pi.zero_apply, map_zero, neg_zero, zero_mul] at h12
      rw [h12, h9, h10, neg_one_smul]
      exact congrArg Neg.neg (add_zero _)
    have h12 := (h₃ s (hρ ((min_le_right _ _).trans (min_le_right _ _))).1 g hg).1
    have h13 := fieldNorm_zero_sq_le_fieldInner (P.isLocalFrameOn s) hg
    have h14 : fieldNorm (P.frame t) 0 (P.transfer s t g) ^ 2 ≤ _ :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h12 2
    have h15 := fieldNorm_smul (P.isLocalFrameOn t) 0
      (isSmoothField_transfer (P := P) (s := s) (t := t) hg) (-1)
    rw [← h11, abs_neg, abs_one, one_mul] at h15
    rw [← h15] at h14
    change -fieldInner (P.frame s) g g + E τ / 16 ≤ 0
    change E τ ≤ _ at h14
    linarith
  have hadd (c d e : ℝ) : ∫ τ in c..e, E τ = (∫ τ in c..d, E τ) + ∫ τ in d..e, E τ :=
    (intervalIntegral.integral_add_adjacent_intervals (hEc.intervalIntegrable _ _)
      (hEc.intervalIntegrable _ _)).symm
  suffices h8 : ∫ τ in a..b, E τ ≤ 64 * (F a - F b + ε) by
    simp only [F, SliceDatum.value] at h8
    refine h8.trans_eq ?_
    ring
  have hJ {c d : ℝ} (hc : a ≤ c) (hd : d ≤ b) : ∀ τ ∈ Icc c d, σ τ = s ∧ p τ = q :=
    fun τ hτ => hq.2 τ ⟨hc.trans hτ.1, hτ.2.trans hd⟩
  have hεδ : ε = 5 * δ := (mul_div_cancel₀ ε (by norm_num)).symm
  rcases le_or_gt b (a + 5) with hb | hb
  · have h8 := (h₁ a b hab (hJ le_rfl le_rfl)).1
    have h9 := hS le_rfl hab le_rfl
    nlinarith
  · have hF {c d : ℝ} (hc : a ≤ c) (hcd : d = c + 1) (hd : d ≤ b) : F d ≤ F c + δ := by
      have h8 := (h₁ c d (by linarith) (hJ hc hd)).1
      rwa [hcd, add_sub_cancel_left, mul_one, ← hcd] at h8
    have hG {c d : ℝ} (hc : a ≤ c - 1) (hcd : c ≤ d) (hd : d + 1 ≤ b) := (h₁ c d hcd
      (hJ (hc.trans (by linarith)) ((by linarith : d ≤ d + 1).trans hd))).2 (hJ hc hd)
    have h8 := hF (c := a) (d := a + 1) le_rfl rfl (by linarith)
    have h9 := hF (c := b - 1) (d := b) (by linarith) (by ring) le_rfl
    have h10 := ((hG (c := a + 1) (d := a + 2) (by linarith) (by linarith) (by linarith)).2
      (by ring)).2
    have h11 := ((hG (c := b - 2) (d := b - 1) (by linarith) (by linarith) (by linarith)).2
      (by ring)).1
    have h12 := ((hG (c := a + 2) (d := a + 3) (by linarith) (by linarith) (by linarith)).2
      (by ring)).2
    have h13 := ((hG (c := b - 3) (d := b - 2) (by linarith) (by linarith) (by linarith)).2
      (by ring)).1
    have h14 := (hG (c := a + 3) (d := b - 2) (by linarith) (by linarith) (by linarith)).1
    have h15 := (hG (c := a + 2) (d := b - 3) (by linarith) (by linarith) (by linarith)).1
    have h16 := (hG (c := a + 2) (d := b - 2) (by linarith) (by linarith) (by linarith)).1
    have h17 := hS (c := a) (d := a + 2) le_rfl (by linarith) (by linarith)
    have h18 := hX (c := a + 2) (d := b - 2) (by linarith) (by linarith) (by linarith)
    have h19 := hS (c := b - 2) (d := b) (by linarith) (by linarith) le_rfl
    rw [hadd a (a + 2) b, hadd (a + 2) (b - 2) b]
    linarith

end FurtherProofs.MonopoleKnot.DataPath
