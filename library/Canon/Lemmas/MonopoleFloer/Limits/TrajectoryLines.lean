/-
Lines over trajectories of bounded energy.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.PairPoint
import Canon.Lemmas.MonopoleFloer.Limits.IntervalTrajectories
import Canon.Lemmas.MonopoleFloer.Limits.Rate
import Canon.Lemmas.MonopoleFloer.Limits.Windows

/-!
# Lines over trajectories of bounded energy

Let the perturbations be near a tame one up to hills whose radii are small.  Trajectories of bounded
energy have lines in Coulomb gauge with one bound, which have their rates and their energies.  So
the rates do not jump.

## Main results

* `MonopoleFloer.IsFiniteLine.comp_add_right`: a line may start at another time.
* `MonopoleFloer.exists_isLineOver_of_isTrajectoryOn`: the lines.
* `MonopoleFloer.exists_rate_le_add_of_le_one`: the rates over times of length one.
-/

open scoped Manifold ContDiff Quaternion
open Set Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (contMDiff_direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

section Translation

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- A line on a smaller set. -/
theorem IsFiniteLine.subset {q : ℝ → Field Y → Field Y} {A : ℝ} {I J : Set ℝ}
    {w : ℝ → FrameFields e.isFrame SpinorPair} (h : IsFiniteLine u q A I w) (hJ : J ⊆ I) :
    IsFiniteLine u q A J w where
  isSmoothFamily := h.isSmoothFamily
  hasDerivAt t y ht := h.hasDerivAt t y (hJ ht)
  integral_eq_zero t ht := h.integral_eq_zero t (hJ ht)
  integral_le s t hs ht := h.integral_le s t (hJ hs) (hJ ht)
  norm_le_add s t hs ht := h.norm_le_add s t (hJ hs) (hJ ht)

/-- A line may start at another time. -/
theorem IsFiniteLine.comp_add_right {q : ℝ → Field Y → Field Y} {A : ℝ} {I J : Set ℝ}
    {w : ℝ → FrameFields e.isFrame SpinorPair} (h : IsFiniteLine u q A I w) (c : ℝ)
    (hJ : ∀ t ∈ J, t + c ∈ I) :
    IsFiniteLine u (fun t => q (t + c)) A J fun t => w (t + c) where
  isSmoothFamily := h.isSmoothFamily.comp
    ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)
  hasDerivAt t y ht := (h.hasDerivAt (t + c) y (hJ t ht)).comp_add_const t c
  integral_eq_zero t ht := h.integral_eq_zero (t + c) (hJ t ht)
  integral_le s t hs ht := by
    have h1 := h.integral_le (s + c) (t + c) (hJ s hs) (hJ t ht)
    rwa [← intervalIntegral.integral_comp_add_right] at h1
  norm_le_add s t hs ht := by
    have h1 := h.norm_le_add (s + c) (t + c) (hJ s hs) (hJ t ht)
    rwa [add_sub_add_right_eq_sub] at h1

end Translation

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

section Gauge

variable {γ : ℝ → BlownUp Y} (hγ : ∀ t, IsConfiguration e.toFun (γ t)) {g : Y → ℂ}
  (hg : g ∈ gaugeGroup Y) {θ : ℝ → Y → ℝ} {v w : ℝ → FrameFields e.isFrame SpinorPair}
  (hv : IsCoulombPath u (fun t => (γ t).gauge e.isFrame u g) θ v) {q : Field Y → Field Y}
  (hq : IsTame e.isFrame u q) (t : ℝ)
include hu hu0 hγ hg hv hq

/-- The rates of a path are those of its triples. -/
theorem IsCoulombPath.rate_eq : rate e.isFrame u q (pairPoint e.toFun
    (extendedSection.symm ⇑(v t)).2) = rate e.isFrame u q (γ t) := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  rw [hv.pairPoint_eq hn hu0 (fun t => (hγ t).gauge hn hg hu0),
    rate_gauge hu hu0 hq (hv.mem_gaugeGroup t) ((hγ t).gauge hn hg hu0).1,
    rate_gauge hu hu0 hq hg (hγ t).1]

/-- The gradients along a path have the norms of those along the triples below. -/
theorem IsCoulombPath.fieldNorm_gradient_eq {I : Set ℝ} {p : ℝ → Field Y → Field Y}
    (hw : IsLineOver u I p v w) :
    fieldNorm e.toFun 0 (gradient e.isFrame u q (extendedSection.symm ⇑(w t)).2) =
      fieldNorm e.toFun 0 (gradient e.isFrame u q (γ t).blowDown) := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have h1 {c : BlownUp Y} (hc : IsConfiguration e.toFun c) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) :
      fieldNorm e.toFun 0 (gradient e.isFrame u q (c.gauge e.isFrame u g).blowDown) =
        fieldNorm e.toFun 0 (gradient e.isFrame u q c.blowDown) := by
    rw [blowDown_gauge, gradient_gaugeField hq hu0 hn hg (x := c.blowDown) ⟨hc.1.1,
      (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2⟩,
      fieldNorm_zero_turnField hu0 hg]
  have hc (t : ℝ) := (hγ t).gauge hn hg hu0
  rw [hw.coe_eq, LinearEquiv.symm_apply_apply, belowTriple, hv.pairPoint_eq hn hu0 hc,
    h1 (hc t) (hv.mem_gaugeGroup t), h1 (hγ t) hg]

end Gauge

variable [ConnectedSpace Y] {q : Field Y → Field Y} (hq : IsTame e.isFrame u q) (E : Type)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (A : ℝ)
include hu hu0 hq

/-- **Lines over trajectories** of bounded energy, with one bound for all perturbations. -/
theorem exists_isLineOver_of_isTrajectoryOn : ∃ M, 0 ≤ M ∧ ∀ (Q : TameFamily e.isFrame u E)
    (k : ℝ → ℝ) (ε : ℕ → E) (δ : ℕ → ℝ) (q' : ℕ → Field Y → Field Y),
    TendsToPerturbation Q k q ε δ q' → ∀ᶠ n in atTop, ∀ (γ : ℝ → BlownUp Y) (a b t : ℝ),
      IsTrajectoryOn e.isFrame u (fun _ => q' n) (Icc a b) γ →
      ∫ τ in a..b, fieldNorm e.toFun 0 (gradient e.isFrame u (q' n) (γ τ).blowDown) ^ 2 ≤ A →
      t ∈ Icc (a + 1) (b - 1) → ∃ v w : ℝ → FrameFields e.isFrame SpinorPair,
        IsLineOver u (Icc (a + 1) (b - 1)) (fun _ => q' n) v w ∧
        IsFiniteLine u (fun _ => q' n) M (Icc (a + 1) (b - 1)) w ∧ ‖w t‖ ≤ M ∧ ∀ τ,
          rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑(v τ)).2) =
            rate e.isFrame u q (γ τ) ∧
          fieldNorm e.toFun 0 (gradient e.isFrame u (q' n) (extendedSection.symm ⇑(w τ)).2) =
            fieldNorm e.toFun 0 (gradient e.isFrame u (q' n) (γ τ).blowDown) := by
  obtain ⟨B, hB⟩ := exists_isLinearlyBounded E hq
  obtain ⟨M, hM⟩ := exists_isCoulombPath_Icc (e := e) hu hu0 A B
  refine ⟨|M|, abs_nonneg M, fun Q k ε δ q' h => ?_⟩
  filter_upwards [hB Q k ε δ q' h] with n hn γ a b t hγ hA ht
  have hq' := (h.isTameFamily hu hu0 hq).2 n
  obtain ⟨g, hg, θ, v, w, hv, hvw, hw, hwM⟩ :=
    hM (fun _ => q' n) (fun _ => hq') (fun _ => hn) γ a b t hγ hA ht
  exact ⟨v, w, hvw, hw.mono (le_abs_self M), hwM.trans (le_abs_self M), fun τ =>
    ⟨hv.rate_eq hu hu0 hγ.isConfiguration hg hq τ,
      hv.fieldNorm_gradient_eq hu hu0 hγ.isConfiguration hg hq' τ hvw⟩⟩

/-- **The rate does not jump** along trajectories of bounded energy. -/
theorem exists_rate_le_add_of_le_one : ∃ C, ∀ (Q : TameFamily e.isFrame u E)
    (k : ℝ → ℝ) (ε : ℕ → E) (δ : ℕ → ℝ) (q' : ℕ → Field Y → Field Y),
    TendsToPerturbation Q k q ε δ q' → ∀ᶠ n in atTop, ∀ (γ : ℝ → BlownUp Y) (a b s t : ℝ),
      IsTrajectoryOn e.isFrame u (fun _ => q' n) (Icc a b) γ →
      ∫ τ in a..b, fieldNorm e.toFun 0 (gradient e.isFrame u (q' n) (γ τ).blowDown) ^ 2 ≤ A →
      a + 4 ≤ s → s ≤ t → t ≤ s + 1 → t + 4 ≤ b →
        rate e.isFrame u q (γ t) ≤ rate e.isFrame u q (γ s) + C := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  obtain ⟨M, hM0, hM⟩ := exists_isLineOver_of_isTrajectoryOn hu hu0 hq E A
  obtain ⟨K, hK, H⟩ := exists_isCompact_values hu hu0 hq E (3 * M) (hT := hT)
  obtain ⟨C, hC⟩ := exists_rate_le_add hu hu0 hq E hK (hT := hT)
  refine ⟨2 * |C|, fun Q k ε δ q' h => ?_⟩
  obtain ⟨r, hr, hC⟩ := hC Q
  filter_upwards [hM Q k ε δ q' h, H Q k ε δ q' h r hr,
    h.tendsto_parameter.norm.eventually_le_const (by simpa using hr)]
    with n hM H hε γ a b s t hγ hA has hst hts htb
  obtain ⟨v, w, hvw, hw, hws, h1⟩ := hM γ a b s hγ hA ⟨by linarith, by linarith⟩
  rw [h.eq_add n] at hvw
  have h2 := hC (ε n) _ _ v w hε (h.contDiff.comp (contDiff_id.div_const _)) hvw s t hst
    (Icc_subset_Icc (by linarith) (by linarith)) fun τ hτ => ?_
  · rw [(h1 s).1, (h1 t).1] at h2
    nlinarith [le_abs_self C, abs_nonneg C]
  · have h2 := hw.norm_le_add s τ ⟨by linarith, by linarith⟩
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    rw [abs_of_nonneg (sub_nonneg.2 hτ.1)] at h2
    simpa using H (fun σ => w (σ + τ)) ((hw.comp_add_right τ fun σ hσ =>
      ⟨by linarith [hσ.1, hτ.1], by linarith [hσ.2, hτ.2]⟩).mono (by linarith)) (by
        rw [zero_add]
        nlinarith [hτ.2])

end MonopoleFloer
