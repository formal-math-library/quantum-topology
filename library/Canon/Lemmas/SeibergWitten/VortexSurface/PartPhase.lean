/-
Gauge transformations over a part of a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.LargeField.SameStructure
import Canon.Lemmas.SeibergWitten.VortexPosition.PhaseCover
import Canon.Lemmas.SeibergWitten.VortexPosition.ScaledPhase
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyLine
import Canon.Lemmas.SeibergWitten.VortexSurface.PartEstimate

/-!
# Gauge transformations over a part of a three-manifold

Over a part of a framed three-manifold let a pair differ by phases from a static solution near an
approximate solution. There a gauge transformation moves it near the approximate solution. The
transform solves the Seiberg-Witten equations if the pair does, and its spinor is large where that
of the pair is.

## Main results

* `SeibergWitten.VortexSurface.imQ_gaugeField_mul_exp`: two gauge transformations near a point.
* `SeibergWitten.VortexSurface.pathError_gaugeField_eq_zero`: solutions near a point.
* `SeibergWitten.VortexSurface.exists_gauge_of_hasPhaseNear`: the gauge transformation over a part.
-/

open Complex Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open MonopoleFloer (gaugeField)
open SeibergWitten.LargeField (IsSameOn)
open SeibergWitten.VortexPosition (HasPhaseNear exists_phase_of_hasPhaseNear)
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

section

variable {e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (y : Y) → TangentSpace (𝓡 3) y} {w w' : Y → Fin 3 → ℝ} {O : Set Y}
  (h : IsSameOn he he' u u' w w' O) {y : Y} (hy : y ∈ O) (A φ : ℝ → Y → ℍ[ℝ]) (t : ℝ)

include h hy

/-- The error for two frames that agree over an open set. -/
theorem pathError_eq_of_isSameOn :
    pathError he u (fun _ => w) A φ t y = pathError he' u' (fun _ => w') A φ t y := by
  simp only [pathError, pathCurvature, pathDirac, h.direction_eq y hy,
    h.starCurvature_eq hy, h.dirac_eq hy, h.frameDeriv_eq hy _ fun _ _ => rfl, h.field_eq y hy]

/-- The covariant derivatives for two frames that agree over an open set. -/
theorem spinorDeriv_eq_of_isSameOn (q : ℍ[ℝ]) :
    spinorDeriv he u A φ t y q = spinorDeriv he' u' A φ t y q := by
  simp only [spinorDeriv, pathDeriv, h.direction_eq y hy, h.frameDeriv_eq hy _ fun _ _ => rfl]

end

variable [T2Space Y] [CompactSpace Y]

/-- A phase near a point is that of a smooth function. -/
private theorem exists_exp_eventuallyEq {g : Y → ℂ} {y : Y} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g)
    (h1 : ∀ᶠ z in 𝓝 y, ‖g z‖ = 1) : ∃ θ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ ∧
      ∀ᶠ z in 𝓝 y, exp (θ z * I) = g z := by
  have h0 : g y ≠ 0 := norm_pos_iff.1 (h1.self_of_nhds ▸ one_pos)
  have h2 : ∀ᶠ z in 𝓝 y, g z / g y ∈ slitPlane := by
    refine (hg.continuous.div_const (g y)).continuousAt.eventually_mem
      (isOpen_slitPlane.mem_nhds ?_)
    rw [div_self h0]
    exact one_mem_slitPlane
  obtain ⟨θ, hθ, h3⟩ := exists_contMDiff_eventuallyEq (I := 𝓡 3) (x := y)
    (f := fun z => (log (g z / g y)).im + (log (g y)).im) (by
      filter_upwards [h2] with z hz
      have h4 : ContDiffAt ℝ ∞ (fun w : ℂ => (log (w / g y)).im + (log (g y)).im) (g z) :=
        (imCLM.contDiff.contDiffAt.comp _ (((contDiffAt_log hz).restrict_scalars ℝ).comp
          (f := fun w : ℂ => w / g y) _ (contDiff_id.div_const _).contDiffAt)).add contDiffAt_const
      exact h4.contMDiffAt.comp z hg.contMDiffAt)
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [h1, h3] with z h4 h5
  have h6 (w : ℂ) (hw : ‖w‖ = 1) : exp ((log w).im * I) = w := by
    have h7 := norm_mul_exp_arg_mul_I w
    rwa [hw, ofReal_one, one_mul, ← log_im] at h7
  rw [h5, ofReal_add, add_mul, exp_add,
    h6 _ (by rw [norm_div, h4, h1.self_of_nhds, div_one]), h6 _ h1.self_of_nhds,
    div_mul_cancel₀ _ h0]

omit [T2Space Y] [CompactSpace Y] in
/-- The form of a gauge transform by a phase near a point. -/
private theorem imQ_gaugeField_eq {g : Y → ℂ} {θ : Y → ℝ} {y : Y}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (h : ∀ᶠ p in 𝓝 y, exp (θ p * I) = g p)
    (z : MonopoleFloer.Field Y) (t : ℝ) :
    imQ ((gaugeField he u g z).1 y) = imQ (z.1 y) - 2 * pathGradient e (fun _ => θ) t y := by
  have h3 (k : Fin 3) : frameDeriv e k g y = frameDeriv e k (fun p => exp (θ p * I)) y :=
    (frameDeriv_eq_of_eventuallyEq h k).symm
  have h4 : (gaugeField he u g z).1 y = fun k => z.1 y k - 2 * frameDeriv e k θ y := by
    rw [← congrFun (MonopoleFloer.gaugeField_exp_fst (he := he) (u := u) hθ z) y]
    funext k
    simp only [gaugeField, h3, h.self_of_nhds]
  have h5 : deriv (fun _ : ℝ => θ y) t = 0 := deriv_const _ _
  rw [h4, pathGradient_eq, h5, two_mul]
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, two_mul]

variable (he u) in
/-- **Gauge transforms near a point** are those by the phase of a smooth function. -/
theorem exists_gaugeField_eq {g : Y → ℂ} {y : Y} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g)
    (h1 : ∀ᶠ p in 𝓝 y, ‖g p‖ = 1) (z : MonopoleFloer.Field Y) : ∃ θ : Y → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ ∧ ∀ᶠ p in 𝓝 y, exp (θ p * I) = g p ∧ ∀ t,
        imQ ((gaugeField he u g z).1 p) = imQ (z.1 p) - 2 * pathGradient e (fun _ => θ) t p := by
  obtain ⟨θ, hθ, h2⟩ := exists_exp_eventuallyEq hg h1
  exact ⟨θ, hθ, h2.eventually_nhds.mono fun p hp => ⟨hp.self_of_nhds, imQ_gaugeField_eq hθ hp z⟩⟩

/-- **Two gauge transformations near a point**, the second by a phase. -/
theorem imQ_gaugeField_mul_exp {g : Y → ℂ} {y : Y} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g)
    (h1 : ∀ᶠ p in 𝓝 y, ‖g p‖ = 1) {θ : Y → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ)
    (z : MonopoleFloer.Field Y) (t : ℝ) :
    imQ ((gaugeField he u (fun p => exp (θ p * I) * g p) z).1 y) =
      imQ ((gaugeField he u g z).1 y) - 2 * pathGradient e (fun _ => θ) t y := by
  obtain ⟨θ', hθ', h2⟩ := exists_exp_eventuallyEq hg h1
  have h3 := pathGradient_add (e := e) (t := t) (y := y) (f := fun _ => θ) (g := fun _ => θ')
    ((hθ.comp contMDiff_snd).mdifferentiableAt (by simp))
    ((hθ'.comp contMDiff_snd).mdifferentiableAt (by simp))
  rw [imQ_gaugeField_eq (θ := fun p => θ p + θ' p) (hθ.add hθ') (h2.mono fun p hp => by
    rw [← hp, ofReal_add, add_mul, exp_add]) z t, imQ_gaugeField_eq hθ' h2 z t, h3, mul_add]
  abel

/-- Gauge transforms near a point are smooth there. -/
theorem contMDiffAt_gaugeField {g : Y → ℂ} {y : Y} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g)
    (h1 : ∀ᶠ p in 𝓝 y, ‖g p‖ = 1) {z : MonopoleFloer.Field Y}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hz : MonopoleFloer.IsSmoothField z)
    (t : ℝ) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun p : ℝ × Y => imQ ((gaugeField he u g z).1 p.2)) (t, y) ∧
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun p : ℝ × Y => (gaugeField he u g z).2 p.2) (t, y) := by
  obtain ⟨θ, hθ, h2⟩ := exists_gaugeField_eq he u hg h1 z
  have h3 := (continuous_snd.tendsto (t, y)).eventually h2
  have h4 := contMDiff_pathGradient he (c := fun _ => θ) (hθ.comp contMDiff_snd)
  constructor
  · refine ((((imQCLM.contMDiff.comp hz.1).comp contMDiff_snd).sub
      (h4.add h4)).contMDiffAt (x := (t, y))).congr_of_eventuallyEq (h3.mono fun p hp => ?_)
    exact (hp.2 p.1).trans (congrArg _ (two_mul _))
  · exact (contDiff_spinorSMul.comp_contMDiff ((hn.prodMk_space (hg.prodMk_space hz.2)).comp
      contMDiff_snd)).contMDiffAt

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- Solutions after a gauge transformation near a point. -/
theorem pathError_gaugeField_eq_zero {g : Y → ℂ} {y : Y} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g)
    (h1 : ∀ᶠ p in 𝓝 y, ‖g p‖ = 1) {z : MonopoleFloer.Field Y} (hz : MonopoleFloer.IsSmoothField z)
    {w : ℝ → Y → Fin 3 → ℝ} {t : ℝ}
    (h0 : pathError he u w (fun _ p => imQ (z.1 p)) (fun _ => z.2) t y = 0) :
    pathError he u w (fun _ p => imQ ((gaugeField he u g z).1 p))
      (fun _ => (gaugeField he u g z).2) t y = 0 := by
  obtain ⟨θ, hθ, h2⟩ := exists_gaugeField_eq he u hg h1 z
  have h3 := (continuous_snd.tendsto (t, y)).eventually h2
  rw [pathError_congr (A' := fun t p => imQ (z.1 p) - 2 * pathGradient e (fun _ => θ) t p)
    (φ' := fun _ p => spinorSMul (direction he u p) (exp (θ p * I)) (z.2 p))
    (h3.mono fun p hp => hp.2 p.1) (h3.mono fun p hp => by rw [hp.1]; rfl),
    pathError_gauge (θ := fun _ => θ) hu hu0 w (A := fun _ p => imQ (z.1 p)) (φ := fun _ => z.2)
      ((imQCLM.contMDiff.comp hz.1).comp contMDiff_snd) (hz.2.comp contMDiff_snd)
      (hθ.comp contMDiff_snd), h0]
  simp [spinorSMul]

/-- **The spinor stays large** after a gauge transformation near a point. -/
theorem exists_le_norm_gaugeField_sq (K : ℝ) {c : ℝ} (hc : 0 < c) : ∃ ρ₀ : ℝ, ∀ {g : Y → ℂ} {y : Y}
    {z : MonopoleFloer.Field Y} {ρ : ℝ}, ρ₀ ≤ ρ → ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g →
      (∀ᶠ p in 𝓝 y, ‖g p‖ = 1) → MonopoleFloer.IsSmoothField z → ∀ t, ‖z.2 y‖ ≤ K * ρ →
      c * ρ ^ 2 + ∑ k, ‖spinorDeriv he u (fun _ p => imQ (z.1 p)) (fun _ => z.2) t y (unit k)‖ ≤
        ‖z.2 y‖ ^ 2 →
      ‖(gaugeField he u g z).2 y‖ ≤ K * ρ ∧ c / 2 * ρ ^ 2 + ∑ k, ‖spinorDeriv he u
        (fun _ p => imQ ((gaugeField he u g z).1 p)) (fun _ => (gaugeField he u g z).2) t y
          (unit k)‖ ≤ ‖(gaugeField he u g z).2 y‖ ^ 2 := by
  obtain ⟨C, hC⟩ := exists_norm_spinorDeriv_gauge_le (he := he) hu hu0
  refine ⟨max 0 (8 * |C| * |K| / c), fun {g y z ρ} hρ hg h1 hz t hK h => ?_⟩
  obtain ⟨hρ0, hρc⟩ := max_le_iff.1 hρ
  have hz1 : ‖(gaugeField he u g z).2 y‖ = ‖z.2 y‖ :=
    norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) h1.self_of_nhds _
  obtain ⟨θ, hθ, h2⟩ := exists_gaugeField_eq he u hg h1 z
  have h3 := pathDeriv_congr (e := e) (t := t) (y := y)
    (f := fun _ => (gaugeField he u g z).2)
    (g := fun _ p => spinorSMul (direction he u p) (exp (θ p * I)) (z.2 p))
    (((continuous_snd.tendsto (t, y)).eventually h2).mono fun p hp => by rw [hp.1]; rfl)
  have h4 (k : Fin 4) : ‖spinorDeriv he u (fun _ p => imQ ((gaugeField he u g z).1 p))
      (fun _ => (gaugeField he u g z).2) t y (unit k)‖ ≤ ‖spinorDeriv he u
        (fun _ p => imQ (z.1 p)) (fun _ => z.2) t y (unit k)‖ + C * ‖z.2 y‖ := by
    have h4 := hC (fun _ p => imQ (z.1 p)) (fun _ => z.2) (fun _ => θ) t y
      ((hθ.comp contMDiff_snd).mdifferentiableAt (by simp))
        ((hz.2.comp contMDiff_snd).mdifferentiableAt (by simp)) k
    rw [spinorDeriv, ← h3, ← h2.self_of_nhds.2 t, h2.self_of_nhds.1] at h4
    exact h4
  have h5 := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin 4))) => h4 k
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h5
  have h6 : C * ‖z.2 y‖ ≤ |C| * (|K| * ρ) :=
    mul_le_mul (le_abs_self C) (hK.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hρ0))
      (norm_nonneg _) (abs_nonneg _)
  have h7 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).1 hρc) hρ0
  rw [hz1]
  push_cast at h5
  exact ⟨hK, by linarith⟩

omit hu in
/-- **The gauge transformation over a part.** If a pair differs by phases from a solution near a
start over `Q`, then a gauge transform of the pair is near the start over the smaller set `B`. -/
theorem exists_gauge_of_hasPhaseNear [MeasurableSpace Y] [BorelSpace Y] (K K₁ : ℝ) {ε : ℝ}
    (hε : 0 < ε) {B Q : Set Y} (hB : IsClosed B) (hBQ : B ⊆ interior Q) :
    ∃ X δ ρ₀ : ℝ, 0 < X ∧ 0 < δ ∧ ∀ (ρ τ : ℝ) (w : Y → Fin 3 → ℝ) (v n : ℝ → Y → Fin 3 → ℝ)
        (χ : ℝ → Y → ℝ) {k : ℕ} (W : Fin k → ℝ → Y → SpinorPair) (A φ : Y → ℍ[ℝ])
        (V : Y → SpinorPair) (x z : MonopoleFloer.Field Y), ρ₀ ≤ ρ →
      IsMovingStart he u (fun _ => w) v n K τ ρ χ W (fun _ => A) (fun _ => φ) →
      IsNearbyEnd e (1 / 16) ρ A φ V x →
      (∀ t, ∀ y ∈ Q, HasPhaseNear he u K₁ X δ (localScale (fun _ => w) (ρ ^ 2) t y) (fun _ => z)
        (fun _ => x) (t, y)) →
      ∃ g : Y → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g ∧ ∀ y ∈ B, (∀ᶠ p in 𝓝 y, ‖g p‖ = 1) ∧ ∀ t,
        ‖imQ ((gaugeField he u g z).1 y) - A y‖ ≤ ε * localScale (fun _ => w) (ρ ^ 2) t y ∧
        ‖(gaugeField he u g z).2 y - φ y‖ ≤ ε * localScale (fun _ => w) (ρ ^ 2) t y := by
  obtain ⟨ψ, -, hψ, hψ1, hψQ, -, -⟩ := exists_cutoff he hB isOpen_interior hBQ
  obtain ⟨ρ₂, H2⟩ := eventually_atTop.1 ((tendsto_rpow_atTop
    (y := 5 / 48) (by norm_num)).eventually_ge_atTop (4 / ε))
  have hn := fun y : Y => dotProduct_direction_self he u (hu0 y)
  obtain ⟨X, δ, C, hδ, H1⟩ := exists_phase_of_hasPhaseNear (he := he)
    hn (K := max |K₁| (4 * K)) (ε := ε / 8)
    (by positivity) (by positivity)
  refine ⟨max X 1, δ, max (max 1 C) ρ₂, by positivity, hδ,
    fun ρ τ w v n χ k W A φ V x z hρ h hx hph => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρC⟩, hρ₂⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hΛ (t : ℝ) (y : Y) : 0 < localScale (fun _ => w) (ρ ^ 2) t y :=
    localScale_pos (by positivity)
  obtain ⟨γ, hγ⟩ := H1 (r := ρ ^ 2) (W := fun _ => w) (z := fun _ => z) (z' := fun _ => x) (B := Q)
    (hρC.trans (le_self_pow₀ hρ1 two_ne_zero)) h.contMDiff_perturbation
    (fun t y k => (norm_pathDeriv_le (h.norm_pathDeriv_le t y) k).trans (by
      rw [← mul_assoc]
      gcongr
      exact le_max_right _ _))
    fun t y hy => (hph t y hy).mono (hΛ t y).le ((le_abs_self K₁).trans (le_max_left _ _))
      (le_max_left _ _)
  obtain ⟨g, hg⟩ : ∃ g : Y → ℂ, g = fun y => ψ y • γ (0, y) := ⟨_, rfl⟩
  have hgs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g := fun y => by
    rw [hg]
    by_cases hy : y ∈ tsupport ψ
    · exact (hψ y).smul ((hγ 0 y (hψQ hy)).1.comp y (contMDiffAt_const.prodMk contMDiffAt_id))
    · exact (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.1 hy).mono fun p hp => (congrArg (· • _) hp).trans
          (zero_smul ℝ _))
  refine ⟨g, hgs, fun y hy => ?_⟩
  have hgγ : g =ᶠ[𝓝 y] fun p => γ (0, p) :=
    (eventually_nhdsSet_iff_forall.1 hψ1 y hy).mono fun p hp => by simp only [hg, hp, one_smul]
  refine ⟨?_, fun t => ?_⟩
  · filter_upwards [hgγ, isOpen_interior.mem_nhds (hBQ hy)] with p hp hpQ
    rw [hp]
    exact (hγ 0 p hpQ).2.1
  have h5 : (gaugeField he u g z).1 y = (gaugeField he u (fun q => γ (0, q)) z).1 y := by
    funext k
    simp only [gaugeField, frameDeriv_eq_of_eventuallyEq hgγ, hgγ.self_of_nhds]
  have h6 : (gaugeField he u g z).2 y = (gaugeField he u (fun q => γ (0, q)) z).2 y := by
    simp only [gaugeField, hgγ.self_of_nhds]
  obtain ⟨h3, h4⟩ : ‖(gaugeField he u g z).1 y - x.1 y‖ ≤
      ε / 8 * localScale (fun _ => w) (ρ ^ 2) t y ∧ ‖(gaugeField he u g z).2 y - x.2 y‖ ≤
        ε / 8 * localScale (fun _ => w) (ρ ^ 2) t y := by
    rw [h5, h6]
    exact (hγ 0 y (hBQ hy)).2.2.2
  have h7 : 4 * ‖V y‖ ≤ ε * localScale (fun _ => w) (ρ ^ 2) t y := by
    have h8 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).1 (H2 ρ hρ₂))
      (by positivity : 0 ≤ ρ ^ (1 / 2 + 1 / 16 : ℝ))
    rw [mul_right_comm, ← Real.rpow_add hρ0] at h8
    have h9 := mul_le_mul_of_nonneg_left
      (rpow_le_localScale_sq (w := fun _ => w) (t := t) (y := y) hρ0.le) hε.le
    norm_num at h8
    have h10 := hx.norm_le y
    norm_num at h10
    linarith
  have h12 := mul_pos hε (hΛ t y)
  constructor
  · have h8 : imQ ((gaugeField he u g z).1 y) - A y =
        imQ ((gaugeField he u g z).1 y - x.1 y) - 2 * star (V y).fst := by
      have h9 : imQ ((gaugeField he u g z).1 y - x.1 y) = imQ _ - imQ _ := imQCLM.map_sub _ _
      rw [h9, sub_sub, sub_right_inj]
      exact sub_eq_iff_eq_add.1 (hx.form_eq y)
    have h9 : ‖2 * star (V y).fst‖ ≤ 2 * ‖V y‖ := by
      rw [two_mul, two_mul]
      exact (norm_add_le _ _).trans (by
        rw [norm_star]
        exact add_le_add (WithLp.norm_fst_le _ _) (WithLp.norm_fst_le _ _))
    rw [h8]
    have h10 := norm_sub_le (imQ ((gaugeField he u g z).1 y - x.1 y)) (2 * star (V y).fst)
    have h11 := VortexLine.norm_imQ_le (a := (gaugeField he u g z).1 y - x.1 y)
    linarith
  · have h8 := norm_sub_le_norm_sub_add_norm_sub ((gaugeField he u g z).2 y) (x.2 y) (φ y)
    have h9 : ‖x.2 y - φ y‖ ≤ ‖V y‖ := by
      rw [← hx.spinor_eq, add_sub_cancel_left]
      exact WithLp.norm_snd_le _ _
    linarith

end SeibergWitten.VortexSurface
