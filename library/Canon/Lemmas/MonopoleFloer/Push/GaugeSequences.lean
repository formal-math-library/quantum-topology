/-
Gauge transformations between converging points.
-/
import Canon.Lemmas.MonopoleFloer.Push.PointLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearGauge

/-!
# Gauge transformations between converging points

If points of the blow-up converge, and their gauge transforms do so too, then the gauge
transformations converge on a subsequence.  If both limits are the same, then the gauge
transformations tend to one, since none of them fixes a point.  So they are of the form `exp (i κ)`
with functions `κ` that tend to zero with all derivatives.

## Main results

* `MonopoleFloer.TendsToPair.gauge_of_isSupClose`: transforms of converging points.
* `MonopoleFloer.TendsToPair.exists_subseq_isSupClose`: the gauge transformations converge.
* `MonopoleFloer.TendsToPair.isSupClose_one`: they tend to one.
* `MonopoleFloer.exists_phase_of_isSupClose`: their phases.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter FurtherProofs.MonopoleKnot SmoothConvergence
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

omit [CompactSpace Y] [T2Space Y] hu hu0 in
/-- A subsequence has the same limit. -/
theorem TendsToPair.comp {c : ℕ → BlownUp Y} {c₀ : BlownUp Y} (h : TendsToPair e c c₀) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : TendsToPair e (fun n => c (φ n)) c₀ :=
  ⟨fun m => (h.tendsto_fieldNorm m).comp hφ, h.tendsto_radius.comp hφ⟩

omit hu hu0 in
include he in
/-- Limits are unique. -/
theorem TendsToPair.unique {c : ℕ → BlownUp Y} {c₀ c₁ : BlownUp Y} (h : TendsToPair e c c₀)
    (h' : TendsToPair e c c₁) (hc : ∀ n, IsSmoothField ((c n).form, (c n).spinor))
    (hc₀ : IsSmoothField (c₀.form, c₀.spinor)) (hc₁ : IsSmoothField (c₁.form, c₁.spinor)) :
    c₀ = c₁ := by
  have h1 {c₀ : BlownUp Y} (h : TendsToPair e c c₀) (hc₀ : IsSmoothField (c₀.form, c₀.spinor)) :=
    tendsToPath_const he (y := fun n => ((c n).form, (c n).spinor)) hc hc₀ h.tendsto_fieldNorm
      (Icc 0 1)
  have h2 := TendsToPath.eq he (h1 h hc₀) (h1 h' hc₁) (fun n => isSmoothFamily_const (hc n))
    (isSmoothFamily_const hc₀) (isSmoothFamily_const hc₁) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) zero_lt_one (left_mem_Icc.2 zero_le_one)
  exact BlownUp.ext (congrArg Prod.fst h2) (tendsto_nhds_unique h.tendsto_radius h'.tendsto_radius)
    (congrArg Prod.snd h2)

/-- Converging gauge transformations of converging points. -/
theorem TendsToPair.gauge_of_isSupClose {c : ℕ → BlownUp Y} {c₀ : BlownUp Y}
    (h : TendsToPair e c c₀) (hc : ∀ n, IsSmoothField ((c n).form, (c n).spinor))
    (hc₀ : IsSmoothField (c₀.form, c₀.spinor)) {g : ℕ → Y → ℂ} {k : Y → ℂ}
    (hg : ∀ n, g n ∈ gaugeGroup Y) (hk : k ∈ gaugeGroup Y)
    (hgk : ∀ j, IsSupClose e univ j atTop g fun _ => k) :
    TendsToPair e (fun n => (c n).gauge (e := e) he u (g n)) (c₀.gauge (e := e) he u k) := by
  refine ⟨fun m => tendsto_fieldNorm_zero fun ε hε => ?_, h.tendsto_radius⟩
  have hn := contMDiff_direction he u hu hu0
  have h1 := tendsToPath_const he (y := fun n => ((c n).form, (c n).spinor)) hc hc₀
    h.tendsto_fieldNorm (Icc 0 1)
  have h2 := tendsToPath_gaugeField he hu hu0 hg hk hgk (fun n => isSmoothFamily_const (hc n))
    (isSmoothFamily_const hc₀) h1
  exact (h2.eventually_fieldNorm_le he (fun n => isSmoothFamily_const
    (isSmoothField_gaugeField hn (hg n) (hc n))) (isSmoothFamily_const
      (isSmoothField_gaugeField hn hk hc₀)) (left_mem_Icc.2 zero_le_one)
        (right_mem_Icc.2 zero_le_one) (zero_add 1).le m hε).mono fun n h =>
          h 0 (left_mem_Icc.2 zero_le_one)

/-- **Gauge transformations between converging points** converge on a subsequence. -/
theorem TendsToPair.exists_subseq_isSupClose {c : ℕ → BlownUp Y} {c₀ c₁ : BlownUp Y}
    {g : ℕ → Y → ℂ} (h : TendsToPair e c c₀)
    (h' : TendsToPair e (fun n => (c n).gauge (e := e) he u (g n)) c₁)
    (hc : ∀ n, IsSmoothField ((c n).form, (c n).spinor))
    (hc₀ : IsSmoothField (c₀.form, c₀.spinor)) (hc₁ : IsSmoothField (c₁.form, c₁.spinor))
    (hg : ∀ n, g n ∈ gaugeGroup Y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ k ∈ gaugeGroup Y,
      (∀ j, IsSupClose e univ j atTop (fun n => g (φ n)) fun _ => k) ∧
        c₀.gauge (e := e) he u k = c₁ := by
  have hn := contMDiff_direction he u hu hu0
  have h1 := tendsToPath_const he (y := fun n => ((c n).form, (c n).spinor)) hc hc₀
    h.tendsto_fieldNorm (Icc 0 1)
  have h2 := tendsToPath_const he (fun n => isSmoothField_gaugeField hn (hg n) (hc n)) hc₁
    h'.tendsto_fieldNorm (Icc 0 1)
  obtain ⟨φ, hφ, k, hk, h3⟩ := FurtherProofs.MonopoleKnot.exists_subseq_isSupClose he hu hu0
    zero_lt_one (fun n => isSmoothFamily_const (hc n)) (isSmoothFamily_const hc₀)
    (isSmoothFamily_const hc₁) hg h1 h2
  have h4 := (h.comp hφ.tendsto_atTop).gauge_of_isSupClose (he := he) hu hu0 (fun n => hc _) hc₀
    (fun n => hg (φ n)) hk h3
  exact ⟨φ, hφ, k, hk, h3, h4.unique (he := he) (h'.comp hφ.tendsto_atTop)
    (fun n => isSmoothField_gaugeField hn (hg _) (hc _)) (isSmoothField_gaugeField hn hk hc₀) hc₁⟩

variable [PreconnectedSpace Y]

/-- **Gauge transformations between points with the same limit** tend to one. -/
theorem TendsToPair.isSupClose_one {c : ℕ → BlownUp Y} {c₀ : BlownUp Y} {g : ℕ → Y → ℂ}
    (h : TendsToPair e c c₀) (h' : TendsToPair e (fun n => (c n).gauge (e := e) he u (g n)) c₀)
    (hc₀ : IsConfiguration e c₀)
    (hc : ∀ᶠ n in atTop, IsSmoothField ((c n).form, (c n).spinor) ∧ g n ∈ gaugeGroup Y) (j : ℕ) :
    IsSupClose e univ j atTop g fun _ _ => 1 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  refine (tendsto_add_atTop_iff_nat N).1 (tendsto_of_subseq_tendsto fun ns hns => ?_)
  have h1 := (tendsto_add_atTop_nat N).comp hns
  obtain ⟨φ, hφ, k, hk, h2, h3⟩ := (h.comp h1).exists_subseq_isSupClose (he := he) hu hu0
    (h'.comp h1) (fun n => (hN _ le_add_self).1) hc₀.1 hc₀.1 fun n => (hN _ le_add_self).2
  refine ⟨φ, ?_⟩
  have h4 := eq_one_of_gaugeField_eq (he := he) (u := u) (x := (c₀.form, c₀.spinor)) hk
    (spinor_ne_zero hc₀) (Prod.ext (congrArg BlownUp.form h3) (congrArg BlownUp.spinor h3))
  exact h4 ▸ h2 j

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [PreconnectedSpace Y] hu hu0 in
include he in
/-- Gauge transformations which tend to one have phases which tend to zero. -/
theorem exists_phase_of_isSupClose {g : ℕ → Y → ℂ} (hg : ∀ᶠ n in atTop, g n ∈ gaugeGroup Y)
    (h : ∀ j, IsSupClose e univ j atTop g fun _ _ => 1) :
    ∃ κ : ℕ → Y → ℝ, (∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (κ n)) ∧
      (∀ j, IsSupClose e univ j atTop κ fun _ _ => 0) ∧
        ∀ᶠ n in atTop, ∀ y, Complex.exp (κ n y * Complex.I) = g n y := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hg
  have h1 (n : ℕ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (g (n + N)) := (hN _ le_add_self).1
  have h2 (j : ℕ) : IsSupClose e univ j atTop (fun n => g (n + N)) fun _ _ => 1 :=
    (h j).comp (tendsto_add_atTop_nat N)
  have h7 : ∀ᶠ n in atTop, ∀ p, g (n + N) p ∈ Complex.slitPlane := by
    filter_upwards [(h2 0).eventually_lt_const one_pos] with n hn p
    have h8 : ‖g (n + N) p - 1‖ₑ < 1 := (enorm_le_supSize (mem_univ p)).trans_lt hn
    rw [← ofReal_norm, ENNReal.ofReal_lt_one] at h8
    simpa using Complex.mem_slitPlane_of_norm_lt_one h8
  have hlog : ContDiffOn ℝ ∞ (fun z : ℂ => (Complex.log z).im) Complex.slitPlane := fun z hz =>
    (Complex.imCLM.contDiff.contDiffAt.comp z
      ((Complex.contDiffAt_log hz).restrict_scalars ℝ)).contDiffWithinAt
  classical
  set f : ℕ → Y → ℝ := fun n => if g n ∈ gaugeGroup Y ∧ ∀ p, g n p ∈ Complex.slitPlane then
    fun p => (Complex.log (g n p)).im else fun _ => 0
  have hf (n : ℕ) (h : ∀ p, g (n + N) p ∈ Complex.slitPlane) :
      f (n + N) = fun p => (Complex.log (g (n + N) p)).im := if_pos ⟨hN _ le_add_self, h⟩
  refine ⟨f, fun n => ?_, fun j => (tendsto_add_atTop_iff_nat N).1
    (isSupClose_of_tendstoNearM he isCompact_univ (fun p _ => ?_) j), ?_⟩
  · by_cases h : g n ∈ gaugeGroup Y ∧ ∀ p, g n p ∈ Complex.slitPlane
    · rw [show f n = _ from if_pos h]
      exact fun p =>
        (hlog.contDiffAt (Complex.isOpen_slitPlane.mem_nhds (h.2 p))).contMDiffAt.comp p (h.1.1 p)
    · rw [show f n = fun _ => 0 from if_neg h]
      exact contMDiff_const
  · refine ((tendstoNearM_of_isSupClose he h1 contMDiff_const univ_mem h2).comp
      Complex.isOpen_slitPlane hlog Complex.one_mem_slitPlane).congr univ_mem
        (h7.mono fun n hn p _ => congrFun (hf n hn) p) fun p _ => ?_
    simp
  · rw [← map_add_atTop_eq_nat N, eventually_map]
    filter_upwards [h7] with n h8 p
    simpa [hf n h8, (hN _ le_add_self).2 p, Complex.log_im] using
      Complex.norm_mul_exp_arg_mul_I (g (n + N) p)

end MonopoleFloer
