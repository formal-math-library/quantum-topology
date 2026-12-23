import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.AxisChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-!
# A transversal first hit of a curve above an axis

A regular level curve in a square, off the horizontal axis and through a point above the centre,
is the graph of a positive function over some short interval, with nothing of it between the axis
and the graph. A chart of the plane straightens that graph to the line `y = 1`.

## Main results

* `Canon.Floer.Heegaard.exists_graph_firstHit`;
* `Canon.Floer.Heegaard.exists_graphChart`.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.Floer.Heegaard

open Examples (E2)

/-- A point of a level curve that minimises `y + M x²` has a tangent that is not vertical. -/
theorem fderiv_vertical_ne_zero {M : ℝ} {h : E2 → ℝ} {p : E2} (hh : ContDiffAt ℝ ∞ h p)
    (hp : fderiv ℝ h p ≠ 0)
    (hmin : ∀ᶠ w in 𝓝 p, h w = h p → p 1 + M * p 0 ^ 2 ≤ w 1 + M * w 0 ^ 2) :
    fderiv ℝ h p !₂[0, 1] ≠ 0 := by
  intro hz
  set φ : E2 → ℝ := fun w => w 1 + M * w 0 ^ 2
  have hext : IsLocalExtrOn φ {w | h w = h p} p := by
    refine Or.inl ?_
    show ∀ᶠ w in 𝓝[{w | h w = h p}] p, φ p ≤ φ w
    filter_upwards [nhdsWithin_le_nhds hmin, self_mem_nhdsWithin] with w h1 h2
    exact h1 h2
  have hφd : ContDiff ℝ ∞ φ := (contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))).add
    (contDiff_const.mul ((contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))).pow 2))
  obtain ⟨a, b, hab, hsum⟩ := hext.exists_multipliers_of_hasStrictFDerivAt_1d
    (hh.hasStrictFDerivAt (by simp)) (hφd.contDiffAt.hasStrictFDerivAt (by simp))
  have hφe : fderiv ℝ φ p !₂[0, 1] = 1 := by
    have h : HasFDerivAt φ _ p := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p (1 : Fin 2)).add
      (((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p (0 : Fin 2)).pow 2).const_mul M)
    rw [h.fderiv]
    simp
  obtain rfl : b = 0 := by simpa [hz, hφe] using DFunLike.congr_fun hsum !₂[0, 1]
  have ha : a ≠ 0 := fun h => hab (by simp [h])
  exact hp ((smul_eq_zero.1 (by simpa using hsum)).resolve_left ha)

/-- Near a point where its tangent is not vertical a level curve is a smooth graph. -/
theorem exists_local_graph {O : Set E2} (hO : IsOpen O) {h : E2 → ℝ} (hh : ContDiffOn ℝ ∞ h O)
    {p : E2} (hp : p ∈ O) (hph : h p = 0) (hv : fderiv ℝ h p !₂[0, 1] ≠ 0) :
    ∃ (k : ℝ → ℝ) (δ : ℝ) (N : Set E2), 0 < δ ∧ IsOpen N ∧ p ∈ N ∧
      ContDiffOn ℝ ∞ k (Ioo (p 0 - δ) (p 0 + δ)) ∧ k (p 0) = p 1 ∧
      (∀ w ∈ N, h w = 0 → w 1 = k (w 0)) ∧
      ∀ x ∈ Ioo (p 0 - δ) (p 0 + δ), !₂[x, k x] ∈ O ∧ h !₂[x, k x] = 0 := by
  set e₁ : E2 := !₂[0, 1] with he₁
  set O' : Set E2 := O ∩ (fun w => fderiv ℝ h w e₁) ⁻¹' {0}ᶜ
  have hO' : IsOpen O' :=
    ((hh.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply
      continuousOn_const).isOpen_inter_preimage hO isOpen_compl_singleton
  set Ψ : E2 → E2 := fun w => !₂[w 0, h w] with hΨ
  have hΨs : ContDiffOn ℝ ∞ Ψ O := by
    refine (contDiffOn_piLp (p := 2)).2 fun i => ?_
    fin_cases i
    · simpa [hΨ] using (contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))).contDiffOn
    · simpa [hΨ] using hh
  have hΨd : ∀ w ∈ O', ∃ D : E2 ≃L[ℝ] E2, HasFDerivAt Ψ (D : E2 →L[ℝ] E2) w := fun w hw => by
    have hd := ((hΨs.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hw.1)).hasFDerivAt
    have hdh := ((hh.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hw.1)).hasFDerivAt
    have h0 : ∀ u, fderiv ℝ Ψ w u 0 = u 0 := fun u => by
      have h := ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (Ψ w) (0 : Fin 2)).comp w hd).unique
        (show HasFDerivAt (fun v => Ψ v 0) _ w by
          simpa [hΨ] using PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 w (0 : Fin 2))
      simpa using DFunLike.congr_fun h u
    have h1 : ∀ u, fderiv ℝ Ψ w u 1 = fderiv ℝ h w u := fun u => by
      have h := ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (Ψ w) (1 : Fin 2)).comp w hd).unique
        (show HasFDerivAt (fun v => Ψ v 1) _ w by simpa [hΨ] using hdh)
      simpa using DFunLike.congr_fun h u
    have hinj : Injective (fderiv ℝ Ψ w).toLinearMap :=
      (injective_iff_map_eq_zero _).2 fun u hu => by
        replace hu : fderiv ℝ Ψ w u = 0 := hu
        have hu0 : u 0 = 0 := by simpa [hu] using (h0 u).symm
        have hue : u = u 1 • e₁ := by ext i; fin_cases i <;> simp [he₁, hu0]
        have : u 1 * fderiv ℝ h w e₁ = 0 := by
          have h2 : fderiv ℝ h w u = 0 := by simpa [hu] using (h1 u).symm
          rwa [hue, map_smul, smul_eq_mul] at h2
        rw [hue, (mul_eq_zero.1 this).resolve_right hw.2, zero_smul]
    exact ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv,
      hd.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)⟩
  obtain ⟨D, hD⟩ := hΨd p ⟨hp, hv⟩
  set e := ((hΨs.contDiffAt (hO.mem_nhds hp)).toOpenPartialHomeomorph Ψ hD (by simp)).restrOpen
    O' hO' with he
  have hpe : p ∈ e.source := ⟨(hΨs.contDiffAt
    (hO.mem_nhds hp)).mem_toOpenPartialHomeomorph_source hD (by simp), hp, hv⟩
  have hes : ∀ w ∈ e.source, w ∈ O' := fun w hw => hw.2
  have heq : ∀ w, e w = !₂[w 0, h w] := fun w => rfl
  have hsec : ContDiff ℝ ∞ fun x : ℝ => (!₂[x, 0] : E2) := by
    refine (contDiff_piLp (p := 2)).2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  set k : ℝ → ℝ := fun x => e.symm !₂[x, 0] 1 with hk
  have hpt : (!₂[p 0, (0 : ℝ)] : E2) = e p := by rw [heq, hph]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hsec.continuous.continuousAt.eventually_mem
      (e.open_target.mem_nhds (hpt ▸ e.map_source hpe : (!₂[p 0, (0 : ℝ)] : E2) ∈ e.target)))
  have hI : ∀ x ∈ Ioo (p 0 - δ) (p 0 + δ), (!₂[x, 0] : E2) ∈ e.target := fun x hx =>
    hball (show dist x (p 0) < δ by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  refine ⟨k, δ, e.source, hδ, e.open_source, hpe, fun x hx => ?_, ?_, fun w hw h0 => ?_,
    fun x hx => ?_⟩
  · obtain ⟨D', hD'⟩ := hΨd _ (hes _ (e.map_target (hI x hx)))
    have hsym : ContDiffAt ℝ ∞ e.symm (!₂[x, 0] : E2) := e.contDiffAt_symm (hI x hx) hD'
      (hΨs.contDiffAt (hO.mem_nhds (hes _ (e.map_target (hI x hx))).1))
    exact ((contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))).contDiffAt.comp x
      (hsym.comp x hsec.contDiffAt)).contDiffWithinAt
  · show e.symm !₂[p 0, 0] 1 = p 1
    rw [hpt, e.left_inv hpe]
  · show w 1 = e.symm !₂[w 0, 0] 1
    rw [show (!₂[w 0, (0 : ℝ)] : E2) = e w by rw [heq, h0], e.left_inv hw]
  · have hr := e.right_inv (hI x hx)
    rw [heq] at hr
    have h0 := congrArg (fun v : E2 => v 0) hr
    have h1 := congrArg (fun v : E2 => v 1) hr
    simp at h0 h1
    rw [show (!₂[x, k x] : E2) = e.symm !₂[x, 0] by
      ext i; fin_cases i <;> simp [hk, h0]]
    exact ⟨(hes _ (e.map_target (hI x hx))).1, h1⟩

/-- Above the axis a regular level curve in the square has a first hit that is a graph. -/
theorem exists_graph_firstHit {ε : ℝ} (hε : 0 < ε) {O : Set E2} (hO : IsOpen O) {h : E2 → ℝ}
    (hh : ContDiffOn ℝ ∞ h O) (hreg : ∀ w ∈ O, h w = 0 → fderiv ℝ h w ≠ 0)
    {Γ : Set E2} (hΓ : ∀ w, w ∈ Γ ↔ (w ∈ O ∧ h w = 0) ∧ |w 0| < ε ∧ |w 1| < ε)
    (hclosed : ∀ w ∈ closure Γ, |w 0| < ε → |w 1| < ε → w ∈ Γ)
    (haxis : ∀ x, !₂[x, 0] ∉ Γ) (hmid : !₂[0, ε / 2] ∈ Γ) :
    ∃ (x₀ δ θ : ℝ) (k : ℝ → ℝ), 0 < δ ∧ 0 < θ ∧ ContDiffOn ℝ ∞ k (Ioo (x₀ - δ) (x₀ + δ)) ∧
      (∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), 0 < k x) ∧
      ∀ w : E2, w 0 ∈ Ioo (x₀ - δ) (x₀ + δ) → -θ * k (w 0) < w 1 →
        w 1 < (1 + θ) * k (w 0) →
        (|w 0| < ε ∧ |w 1| < ε) ∧ (w ∈ Γ ↔ w 1 = k (w 0)) := by
  set M : ℝ := 4 / ε
  have hM : 0 < M := by positivity
  set K : Set E2 := {w | |w 0| ≤ ε / 2 ∧ 0 ≤ w 1 ∧ w 1 ≤ ε / 2}
  have hKB : ∀ w ∈ K, |w 0| < ε ∧ |w 1| < ε := fun w ⟨h1, h2, h3⟩ =>
    ⟨by linarith, by rw [abs_of_nonneg h2]; linarith⟩
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_
      ((isBounded_closedBall (x := (0 : E2)) (r := ε)).subset fun w hw => ?_)
    · exact (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
        ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)).inter
          (isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const))
    · obtain ⟨h1, h2, h3⟩ := hw
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sqrt_le_left hε.le, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2]
      nlinarith [abs_nonneg (w 0)]
  set φ : E2 → ℝ := fun w => w 1 + M * w 0 ^ 2 with hφ
  have hmidK : !₂[0, ε / 2] ∈ K := by
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith
  obtain ⟨p, ⟨hpK, hpcl⟩, hmin⟩ := (hK.inter_right isClosed_closure).exists_isMinOn
    ⟨_, hmidK, subset_closure hmid⟩ (show Continuous φ by fun_prop).continuousOn
  have hpΓ : p ∈ Γ := hclosed p hpcl (hKB p hpK).1 (hKB p hpK).2
  have hmin' : ∀ w ∈ K, w ∈ Γ → φ p ≤ φ w := fun w hw hwΓ => hmin ⟨hw, subset_closure hwΓ⟩
  have hφp : φ p ≤ ε / 2 := (hmin' _ hmidK hmid).trans_eq (by simp [hφ])
  have hp1 : 0 < p 1 := by
    refine lt_of_le_of_ne hpK.2.1 fun h0 => haxis (p 0) ?_
    rwa [show (!₂[p 0, 0] : E2) = p by ext i; fin_cases i <;> simp [h0]]
  have hp0 : |p 0| < ε / 2 := by
    refine abs_lt_of_sq_lt_sq ?_ (by linarith)
    have h1 : M * p 0 ^ 2 < M * (ε / 2) ^ 2 := by
      have : M * (ε / 2) ^ 2 = ε := by simp only [M]; field_simp; ring
      rw [this]
      simp only [hφ] at hφp
      linarith
    exact lt_of_mul_lt_mul_left h1 hM.le
  obtain ⟨⟨hpO, hph⟩, hpB⟩ := (hΓ p).1 hpΓ
  have hloc : ∀ᶠ w in 𝓝 p, h w = h p → p 1 + M * p 0 ^ 2 ≤ w 1 + M * w 0 ^ 2 := by
    filter_upwards [hO.eventually_mem hpO, (continuous_abs.comp
        (PiLp.continuous_apply 2 _ 0)).continuousAt.eventually_lt continuousAt_const hp0,
      continuousAt_const.eventually_lt (PiLp.continuous_apply 2 _ 1).continuousAt hp1,
      (PiLp.continuous_apply 2 _ 1).continuousAt.eventually_lt continuousAt_const
        (abs_lt.1 hpB.2).2] with w hwO h0 h1 h2 hw
    by_cases h3 : w 1 ≤ ε / 2
    · exact hmin' w ⟨h0.le, h1.le, h3⟩ ((hΓ w).2 ⟨⟨hwO, hw.trans hph⟩,
        h0.trans (by linarith), by rw [abs_of_pos h1]; exact h2⟩)
    · simp only [hφ] at hφp
      nlinarith [sq_nonneg (w 0)]
  obtain ⟨k, δ₁, N₀, hδ₁, hN₀, hpN₀, hks, hkp, hgraph, hon⟩ := exists_local_graph hO hh hpO hph
    (fderiv_vertical_ne_zero (hh.contDiffAt (hO.mem_nhds hpO)) (hreg p hpO hph) hloc)
  have hBo : IsOpen {w : E2 | |w 0| < ε ∧ |w 1| < ε} :=
    (isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 1)) continuous_const)
  set G : Set E2 := (N₀ ∩ {w | |w 0| < ε ∧ |w 1| < ε}) ∪
    ({w | |w 0| < ε ∧ |w 1| < ε} \ closure Γ)
  set Sg : Set E2 := (fun y => !₂[p 0, y]) '' Icc 0 (p 1)
  have hSgG : Sg ⊆ G := by
    rintro _ ⟨y, ⟨hy0, hy1⟩, rfl⟩
    show !₂[p 0, y] ∈ G
    rcases eq_or_lt_of_le hy1 with rfl | hy
    · rw [show (!₂[p 0, p 1] : E2) = p by ext i; fin_cases i <;> simp]
      exact Or.inl ⟨hpN₀, hpB⟩
    · have hyK : !₂[p 0, y] ∈ K :=
        ⟨by simpa using hp0.le, by simpa using hy0, by simpa using (hy1.trans hpK.2.2)⟩
      refine Or.inr ⟨hKB _ hyK, fun hc => ?_⟩
      have hle : φ p ≤ φ !₂[p 0, y] := hmin ⟨hyK, hc⟩
      simp [hφ] at hle
      linarith
  obtain ⟨r, hr, hrG⟩ := (isCompact_Icc.image (by fun_prop) :
    IsCompact Sg).exists_thickening_subset_open
    ((hN₀.inter hBo).union (hBo.sdiff isClosed_closure)) hSgG
  set η : ℝ := min (r / 4) (p 1 / 2)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  obtain ⟨δ₀, hδ₀, hδ₀s⟩ := Metric.eventually_nhds_iff.1
    ((hks.continuousOn.continuousAt (isOpen_Ioo.mem_nhds
      (show p 0 ∈ Ioo (p 0 - δ₁) (p 0 + δ₁) by constructor <;> linarith))).eventually
        (Metric.ball_mem_nhds (k (p 0)) hη))
  set δ := min (min δ₀ δ₁) (r / 4)
  have hI : ∀ x ∈ Ioo (p 0 - δ) (p 0 + δ),
      |x - p 0| < r / 4 ∧ x ∈ Ioo (p 0 - δ₁) (p 0 + δ₁) ∧ |k x - p 1| < η := fun x hx => by
    have hd : |x - p 0| < δ := by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have h2 : dist (k x) (k (p 0)) < η := hδ₀s (show dist x (p 0) < δ₀ from
      hd.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    rw [Real.dist_eq, hkp] at h2
    have hd1 := abs_lt.1 (hd.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    exact ⟨hd.trans_le (min_le_right _ _), ⟨by linarith, by linarith⟩, h2⟩
  have hpos : ∀ x ∈ Ioo (p 0 - δ) (p 0 + δ), 0 < k x := fun x hx => by
    linarith [(abs_lt.1 (hI x hx).2.2).1, min_le_right (r / 4) (p 1 / 2)]
  set θ : ℝ := r / (8 * p 1)
  have hθ : 0 < θ := by positivity
  refine ⟨p 0, δ, θ, k, lt_min (lt_min hδ₀ hδ₁) (by linarith), hθ,
    hks.mono fun x hx => (hI x hx).2.1, hpos, fun w hw0 hlo hhi => ?_⟩
  obtain ⟨hdx, hxI, hdk⟩ := hI _ hw0
  rw [abs_lt] at hdk
  have hθk : θ * k (w 0) ≤ r / 4 :=
    calc θ * k (w 0) ≤ θ * (2 * p 1) :=
          mul_le_mul_of_nonneg_left (by linarith [min_le_right (r / 4) (p 1 / 2)]) hθ.le
      _ = r / 4 := by simp only [θ]; field_simp; ring
  have hwG : w ∈ G := by
    refine hrG (mem_thickening_iff.2 ⟨!₂[p 0, max 0 (min (p 1) (w 1))],
      ⟨_, ⟨le_max_left _ _, max_le hp1.le (min_le_left _ _)⟩, rfl⟩, ?_⟩)
    have hy : |w 1 - max 0 (min (p 1) (w 1))| ≤ r / 2 := by
      rw [abs_le]
      have := min_le_left (r / 4) (p 1 / 2)
      constructor <;> rcases max_cases 0 (min (p 1) (w 1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases min_cases (p 1) (w 1) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' hr]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs]
    nlinarith [abs_nonneg (w 0 - p 0), abs_nonneg (w 1 - max 0 (min (p 1) (w 1)))]
  have hwB : |w 0| < ε ∧ |w 1| < ε := hwG.elim (fun h => h.2) fun h => h.1
  refine ⟨hwB, fun hwΓ => ?_, fun hw => (hΓ w).2 ⟨?_, hwB⟩⟩
  · rcases hwG with h | h
    · exact hgraph w h.1 ((hΓ w).1 hwΓ).1.2
    · exact absurd (subset_closure hwΓ) h.2
  · have := hon _ hxI
    rwa [show (!₂[w 0, k (w 0)] : E2) = w by ext i; fin_cases i <;> simp [hw]] at this

/-- The interval `(-θ, 1 + θ)` stretched increasingly onto the line, keeping zero and one. -/
theorem exists_unitStretch {θ : ℝ} (hθ : 0 < θ) : ∃ m : OpenPartialHomeomorph ℝ ℝ,
    m.source = Ioo (-θ) (1 + θ) ∧ m.target = univ ∧ m 0 = 0 ∧ m 1 = 1 ∧
      ContDiffOn ℝ ∞ m m.source ∧ ContDiff ℝ ∞ m.symm ∧ StrictMonoOn m m.source ∧
      ∀ t ∈ m.source, ∃ a, 0 < a ∧ HasDerivAt m a t := by
  have hr : 0 < 1 / 2 + θ := by positivity
  set I := intervalStretch (1 / 2 + θ) hr
  set c := I (1 / 2)
  have hsrc : ∀ t, t ∈ I.source ↔ |t| < 1 / 2 + θ := fun t => mem_source_intervalStretch
  have hI0 : I 0 = 0 := by simp [I, intervalStretch, Examples.lineChart_apply]
  have hodd : I (-(1 / 2)) = -c := by
    simp only [c, I, intervalStretch, OpenPartialHomeomorph.coe_trans, comp_apply,
      Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_mulLeft₀,
      Examples.lineChart_apply, Nat.cast_zero, sub_zero, mul_neg, Real.tan_neg]
  have hder : ∀ t ∈ I.source, ∃ a, 0 < a ∧ HasDerivAt I a t := fun t ht => by
    obtain ⟨a, ha, hd⟩ := Examples.hasDerivAt_lineChart ht.2
    exact ⟨a * ((1 / 2 + θ)⁻¹ * 1), by positivity,
      hd.comp t ((hasDerivAt_id t).const_mul (1 / 2 + θ)⁻¹)⟩
  have hmono : StrictMonoOn I I.source := by
    have hconv : I.source = Ioo (-(1 / 2 + θ)) (1 / 2 + θ) := by
      ext t; rw [hsrc, abs_lt]; rfl
    refine hconv.symm ▸ strictMonoOn_of_deriv_pos (convex_Ioo _ _) (hconv ▸ I.continuousOn)
      fun t ht => ?_
    rw [interior_Ioo, ← hconv] at ht
    obtain ⟨a, ha, hd⟩ := hder t ht
    rwa [hd.deriv]
  have hc : 0 < c := by
    rw [← hI0]
    refine hmono ((hsrc 0).2 ?_) ((hsrc _).2 ?_) (by norm_num) <;>
      rw [abs_lt] <;> constructor <;> linarith
  let A : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ (2 * c)⁻¹ (by positivity)).trans
    (Homeomorph.addRight (1 / 2))
  have hA : ∀ s, A s = (2 * c)⁻¹ * s + 1 / 2 := fun s => rfl
  have hAs : ∀ s, A.symm s = 2 * c * (s - 1 / 2) := fun s => by
    apply A.injective
    rw [A.apply_symm_apply, hA]
    field_simp
    ring
  let m : OpenPartialHomeomorph ℝ ℝ :=
    ((Homeomorph.subRight (1 / 2 : ℝ)).toOpenPartialHomeomorph ≫ₕ I) ≫ₕ A.toOpenPartialHomeomorph
  have hms : ∀ t, t ∈ m.source ↔ t ∈ Ioo (-θ) (1 + θ) := fun t => by
    show (((True ∧ t - 1 / 2 ∈ I.source) ∧ True) : Prop) ↔ _
    rw [hsrc, abs_lt, mem_Ioo]
    constructor
    · rintro ⟨⟨-, h1, h2⟩, -⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; exact ⟨⟨trivial, by linarith, by linarith⟩, trivial⟩
  have hm : ∀ t, m t = (2 * c)⁻¹ * I (t - 1 / 2) + 1 / 2 := fun t => rfl
  have hmsym : ∀ s, m.symm s = I.symm (2 * c * (s - 1 / 2)) + 1 / 2 := fun s => by
    show I.symm (A.symm s) + 1 / 2 = _
    rw [hAs]
  refine ⟨m, Set.ext hms, eq_univ_of_forall fun s => ⟨trivial, ⟨trivial, trivial⟩, trivial⟩,
    ?_, ?_, ?_, ?_,
    fun x hx y hy hxy => ?_, fun t ht => ?_⟩
  · rw [hm, zero_sub, hodd]; field_simp; ring
  · rw [hm, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show I (1 / 2) = c from rfl]; field_simp; ring
  · refine ((contDiff_const.mul contDiff_id).add contDiff_const).comp_contDiffOn
      (g := fun s => (2 * c)⁻¹ * s + 1 / 2) (f := fun t => I (t - 1 / 2)) ?_
        |>.congr fun t _ => hm t
    refine ((Examples.contDiffOn_lineChart 0).comp (contDiff_const.mul contDiff_id).contDiffOn
      fun _ h => h.2 : ContDiffOn ℝ ∞ I I.source).comp (contDiff_id.sub contDiff_const).contDiffOn
        fun t ht => ht.1.2
  · have hIs : ContDiff ℝ ∞ I.symm := by
      refine (contDiff_const.mul contDiff_id).comp ?_
      rw [← contDiffOn_univ]
      exact Examples.contDiffOn_lineChart_symm 0
    rw [show (m.symm : ℝ → ℝ) = fun s => I.symm (2 * c * (s - 1 / 2)) + 1 / 2 from funext hmsym]
    exact (hIs.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).add contDiff_const
  · rw [hm, hm]
    have : I (x - 1 / 2) < I (y - 1 / 2) :=
      hmono hx.1.2 hy.1.2 (show x - 1 / 2 < y - 1 / 2 by linarith)
    gcongr
  · obtain ⟨a, ha, hd⟩ := hder _ ht.1.2
    exact ⟨(2 * c)⁻¹ * (a * 1), by positivity,
      (((hd.comp t ((hasDerivAt_id t).sub_const (1 / 2))).const_mul (2 * c)⁻¹).add_const
        (1 / 2)).congr_of_eventuallyEq (Eventually.of_forall hm)⟩

/-- The part of the plane between slightly below the axis and slightly above a positive graph,
straightened onto the plane with the axis kept and the graph sent to `y = 1`. -/
theorem exists_graphChart {x₀ δ θ : ℝ} (hδ : 0 < δ) (hθ : 0 < θ) {k : ℝ → ℝ}
    (hk : ContDiffOn ℝ ∞ k (Ioo (x₀ - δ) (x₀ + δ)))
    (hpos : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), 0 < k x) :
    ∃ N : OpenPartialHomeomorph E2 E2, IsPositiveChart (standardOrientation 2) N ∧
      N.source = {w | w 0 ∈ Ioo (x₀ - δ) (x₀ + δ) ∧ -θ * k (w 0) < w 1 ∧
        w 1 < (1 + θ) * k (w 0)} ∧ N.target = univ ∧
      (∀ w ∈ N.source, (N w 1 = 0 ↔ w 1 = 0) ∧ (N w 1 = 1 ↔ w 1 = k (w 0)) ∧
        (0 < N w 1 ↔ 0 < w 1) ∧ (N w 1 < 1 ↔ w 1 < k (w 0))) ∧
      ∀ t, N.symm !₂[0, t] 0 = x₀ := by
  obtain ⟨m, hms, hmt, hm0, hm1, hmd, hmd', hmono, hmder⟩ := exists_unitStretch hθ
  set I := intervalStretch δ hδ
  have hIs : ∀ {x}, x ∈ Ioo (x₀ - δ) (x₀ + δ) → x - x₀ ∈ I.source := fun {x} hx => by
    rw [mem_source_intervalStretch, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  have hIt : ∀ s, x₀ + I.symm s ∈ Ioo (x₀ - δ) (x₀ + δ) := fun s => by
    have h := I.map_target (x := s) ⟨trivial, trivial⟩
    rw [mem_source_intervalStretch, abs_lt] at h
    constructor <;> linarith
  have hI0 : I 0 = 0 := by simp [I, intervalStretch, Examples.lineChart_apply]
  have hI0' : I.symm 0 = 0 := by
    conv_lhs => rw [← hI0]
    exact I.left_inv (mem_source_intervalStretch.2 (by simpa using hδ))
  set A : Set E2 := {w | w 0 ∈ Ioo (x₀ - δ) (x₀ + δ) ∧ -θ * k (w 0) < w 1 ∧
    w 1 < (1 + θ) * k (w 0)}
  have hAs : ∀ w ∈ A, w 1 / k (w 0) ∈ m.source := fun w ⟨h0, h1, h2⟩ => by
    rw [hms, mem_Ioo, lt_div_iff₀ (hpos _ h0), div_lt_iff₀ (hpos _ h0)]
    exact ⟨h1, h2⟩
  set back : E2 → E2 := fun v => !₂[x₀ + I.symm (v 0), k (x₀ + I.symm (v 0)) * m.symm (v 1)]
  have hback : ∀ v, back v ∈ A := fun v => by
    have hp := hpos _ (hIt (v 0))
    have h := m.map_target (x := v 1) (hmt ▸ trivial)
    rw [hms] at h
    simp only [A, back, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    refine ⟨hIt _, ?_, ?_⟩ <;> nlinarith [h.1, h.2]
  have hAo : IsOpen A := by
    have h0 := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)
    have hc : ContinuousOn (fun w : E2 => k (w 0))
        ((fun w : E2 => w 0) ⁻¹' Ioo (x₀ - δ) (x₀ + δ)) :=
      hk.continuousOn.comp h0.continuousOn fun _ h => h
    have e1 := (((continuousOn_const (c := -θ)).mul hc).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).continuousOn).isOpen_inter_preimage
      (isOpen_Ioo.preimage h0) (isOpen_lt continuous_fst continuous_snd)
    have e2 := ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).continuousOn.prodMk
      ((continuousOn_const (c := 1 + θ)).mul hc)).isOpen_inter_preimage
      (isOpen_Ioo.preimage h0) (isOpen_lt continuous_fst continuous_snd)
    convert e1.inter e2 using 1
    ext w
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, a, c⟩, fun ⟨⟨a, b⟩, _, c⟩ => ⟨a, b, c⟩⟩
  have h0s : ContDiff ℝ ∞ fun w : E2 => w 0 := contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))
  have h1s : ContDiff ℝ ∞ fun w : E2 => w 1 := contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))
  have hId : ContDiffOn ℝ ∞ I I.source :=
    (Examples.contDiffOn_lineChart 0).comp (contDiff_const.mul contDiff_id).contDiffOn
      fun _ h => h.2
  have hId' : ContDiff ℝ ∞ I.symm := by
    refine (contDiff_const.mul contDiff_id).comp ?_
    rw [← contDiffOn_univ]
    exact Examples.contDiffOn_lineChart_symm 0
  have hkA : ContDiffOn ℝ ∞ (fun w : E2 => k (w 0)) A := hk.comp h0s.contDiffOn fun w hw => hw.1
  set fwd : E2 → E2 := fun w => !₂[I (w 0 - x₀), m (w 1 / k (w 0))]
  have hfwd : ContDiffOn ℝ ∞ fwd A := by
    refine (contDiffOn_piLp (p := 2)).2 fun i => ?_
    fin_cases i
    · simpa [fwd, comp_def] using hId.comp (h0s.sub contDiff_const).contDiffOn fun w hw => hIs hw.1
    · simpa [fwd, comp_def] using hmd.comp
        (h1s.contDiffOn.div hkA fun w hw => (hpos _ hw.1).ne') hAs
  have hback' : ContDiff ℝ ∞ back := by
    have hk' : ContDiff ℝ ∞ fun v : E2 => k (x₀ + I.symm (v 0)) := contDiffOn_univ.1
      (hk.comp (contDiff_const.add (hId'.comp h0s)).contDiffOn fun v _ => hIt (v 0))
    refine (contDiff_piLp (p := 2)).2 fun i => ?_
    fin_cases i
    · simpa [back] using contDiff_const.add (hId'.comp h0s)
    · simpa [back] using hk'.mul (hmd'.comp h1s)
  let N : OpenPartialHomeomorph E2 E2 :=
    { toFun := fwd
      invFun := back
      source := A
      target := univ
      map_source' := fun _ _ => trivial
      map_target' := fun v _ => hback v
      left_inv' := fun w hw => by
        ext i; fin_cases i
        · simp [fwd, back, I.left_inv (hIs hw.1)]
        · simp [fwd, back, I.left_inv (hIs hw.1), m.left_inv (hAs w hw),
            mul_div_cancel₀ _ (hpos _ hw.1).ne']
      right_inv' := fun v _ => by
        have hp := (hpos _ (hIt (v 0))).ne'
        ext i; fin_cases i
        · simp [fwd, back, I.right_inv (x := v 0) ⟨trivial, trivial⟩]
        · simp [fwd, back, mul_div_cancel_left₀ _ hp, m.right_inv (x := v 1) (hmt ▸ trivial)]
      open_source := hAo
      open_target := isOpen_univ
      continuousOn_toFun := hfwd.continuousOn
      continuousOn_invFun := hback'.continuous.continuousOn }
  refine ⟨N, isPositiveChart_of_det_pos hfwd hback'.contDiffOn fun w hw => ?_, rfl, rfl,
    fun w hw => ?_, ?_⟩
  · have hd := ((hfwd.differentiableOn (by simp)).differentiableAt (hAo.mem_nhds hw)).hasFDerivAt
    obtain ⟨a, ha, hIa⟩ : ∃ a, 0 < a ∧ HasDerivAt I a (w 0 - x₀) := by
      obtain ⟨a, ha, hd⟩ := Examples.hasDerivAt_lineChart (hIs hw.1).2
      exact ⟨a * (δ⁻¹ * 1), by positivity, hd.comp _ ((hasDerivAt_id _).const_mul δ⁻¹)⟩
    obtain ⟨b, hb, hmb⟩ := hmder _ (hAs w hw)
    have hp0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 w (0 : Fin 2)
    have hp1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 w (1 : Fin 2)
    set D := fderiv ℝ fwd w
    have hkd : HasDerivAt k (deriv k (w 0)) (w 0) :=
      ((hk.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds hw.1)).hasDerivAt
    have hD0 : ∀ u, D u 0 = a * u 0 := fun u => by
      have h := ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (fwd w) (0 : Fin 2)).comp w hd).unique
        (show HasFDerivAt (fun v => fwd v 0) _ w by
          simpa [fwd, comp_def] using hIa.comp_hasFDerivAt w (hp0.sub_const x₀))
      simpa using DFunLike.congr_fun h u
    have hD1 : D !₂[0, 1] 1 = b * (k (w 0))⁻¹ := by
      have hq := hp1.mul ((hasDerivAt_inv (hpos _ hw.1).ne').comp_hasFDerivAt w
        (hkd.comp_hasFDerivAt w hp0))
      have h := ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (fwd w) (1 : Fin 2)).comp w hd).unique
        (show HasFDerivAt (fun v => fwd v 1) _ w by
          simpa [fwd, div_eq_mul_inv, comp_def] using HasDerivAt.comp_hasFDerivAt w
            (h₂ := m) (f := fun v : E2 => v 1 * (k (v 0))⁻¹)
            (by simpa [div_eq_mul_inv] using hmb) hq)
      simpa [mul_comm] using DFunLike.congr_fun h !₂[0, 1]
    rw [show (fderiv ℝ (N : E2 → E2) w) = D from rfl, ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    have hs : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : E2) = !₂[0, 1] := by
      ext i; fin_cases i <;> simp
    simp [LinearMap.toMatrix_apply, hD0, hs, hD1]
    exact mul_pos ha (mul_pos hb (inv_pos.2 (hpos _ hw.1)))
  · have hp := hpos _ hw.1
    have h0 : (0 : ℝ) ∈ m.source := by rw [hms]; constructor <;> linarith
    have h1 : (1 : ℝ) ∈ m.source := by rw [hms]; constructor <;> linarith
    have e : N w 1 = m (w 1 / k (w 0)) := by simp [N, fwd]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e, ← hm0, m.injOn.eq_iff (hAs w hw) h0, hm0, div_eq_zero_iff, or_iff_left hp.ne']
    · rw [e, ← hm1, m.injOn.eq_iff (hAs w hw) h1, div_eq_one_iff_eq hp.ne']
    · rw [e, ← hm0, hmono.lt_iff_lt h0 (hAs w hw), hm0, div_pos_iff_of_pos_right hp]
    · rw [e, ← hm1, hmono.lt_iff_lt (hAs w hw) h1, div_lt_one hp]
  · intro t
    show back _ 0 = _
    simp [back, hI0']

end Canon.Floer.Heegaard

end
