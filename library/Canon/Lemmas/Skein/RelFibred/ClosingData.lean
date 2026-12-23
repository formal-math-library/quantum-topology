/-
Closing data for a family of relative band germs over a chart disc.
-/
import Canon.Lemmas.Skein.RelFibred.ClosingGlue
import Canon.Lemmas.Skein.RelFibred.Strands
import Canon.Lemmas.Skein.RelFibred.ClosingArcs
import Canon.Lemmas.Skein.Wall.ChartPush

/-!
# Closing data exist

Let `(B u, A u)` be a family of relative band germs whose germ at the time `0` has regular
shadows, and let the shadows of the ends of its arcs lie outside the domain of the base chart
`e` of a fibre chart `ψ`.  This file produces closing data (`Skein.RelFibred.IsClosing`) for the
family over the disc of a radius `ρ > 1` of the chart.

## Main definitions and results

* `Skein.Fibred.portGerm`: a band read in a fibre chart near a parameter of its centre line,
  the first parameter being rescaled; it is smooth near `(0, 0)`, immersed there if the band is,
  and `Skein.Fibred.IsFibreChart.inner_shadowL_portGerm` tells whether its centre line crosses
  the circle through its shadow outwards.
* `Skein.RelFibred.exists_halfPeriod_cutoff`: a smooth cut-off on a half period.
* `Skein.RelFibred.exists_isClosing`: closing data exist.

The strands are those of the germ at the time `0` over the disc of a wall radius `ρ₁ > ρ`
(`Skein.RelFibred.exists_strands`), and the closing bands join the exit of each strand to its
entry outside the wall (`Skein.RelFibred.exists_closing_bands`).
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter Function

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] {o : Manifold.Orientation I W} {p : W → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → W}
  {f : ℝ × ℝ → W} {σ₀ : ℝ}

/-! ### A band read in a fibre chart near a point of its centre line -/

/-- The **port germ** of a band `f` at the parameter `σ₀` of its centre line, with the speed
`c₀`: the band read in the fibre chart `ψ`, the point of parameter `(s, t)` being the point
`(σ₀ + c₀ * s, t)` of the band.  Its centre line passes through the point of parameter `σ₀` of
the centre line of `f` at `s = 0`, forwards if `c₀ > 0` and backwards if `c₀ < 0`. -/
def portGerm (ψ : EuclideanSpace ℝ (Fin 3) → W) (f : ℝ × ℝ → W) (σ₀ c₀ : ℝ) (q : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  fibreInv ψ (f (σ₀ + c₀ * q.1, q.2))

/-- Near `(0, 0)` the port germ of a band which is smooth near the point `(σ₀, 0)`, a point of
the fibre chart, is smooth, and the points of the band which it reads lie in the chart. -/
theorem IsFibreChart.eventually_contDiffAt_portGerm (hψ : IsFibreChart o p e ψ)
    (hf : ∀ᶠ q in 𝓝 ((σ₀, 0) : ℝ × ℝ), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ f q)
    (hx : f (σ₀, 0) ∈ range ψ) (c₀ : ℝ) :
    ∀ᶠ q in 𝓝 ((0, 0) : ℝ × ℝ), ContDiffAt ℝ ∞ (portGerm ψ f σ₀ c₀) q ∧
      f (σ₀ + c₀ * q.1, q.2) ∈ range ψ := by
  have hA : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((σ₀ + c₀ * q.1, q.2) : ℝ × ℝ) := by fun_prop
  have hr : ∀ᶠ q in 𝓝 ((σ₀, 0) : ℝ × ℝ), f q ∈ range ψ :=
    hf.self_of_nhds.continuousAt.eventually (hψ.isOpen_range.mem_nhds hx)
  have hA0 : Tendsto (fun q : ℝ × ℝ => ((σ₀ + c₀ * q.1, q.2) : ℝ × ℝ)) (𝓝 (0, 0))
      (𝓝 (σ₀, 0)) := by
    have h := hA.continuous.continuousAt (x := ((0, 0) : ℝ × ℝ))
    simpa [ContinuousAt] using h
  filter_upwards [hA0.eventually (hf.and hr)] with q hq
  refine ⟨contMDiffAt_iff_contDiffAt.1 ?_, hq.2⟩
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ => f (σ₀ + c₀ * q.1, q.2)) q :=
    ContMDiffAt.comp q (g := f) hq.1 hA.contMDiff.contMDiffAt
  exact (hψ.contMDiffAt_fibreInv hq.2).comp q h1

/-- The horizontal part of the point `(0, 0)` of a port germ is the shadow, read in the base
chart, of the point of the centre line of the band. -/
theorem IsFibreChart.shadowL_portGerm_zero (hψ : IsFibreChart o p e ψ)
    (hx : f (σ₀, 0) ∈ range ψ) (c₀ : ℝ) :
    Reidemeister.shadowL (portGerm ψ f σ₀ c₀ (0, 0)) = e (p (f (σ₀, 0))) := by
  simp only [portGerm, mul_zero, add_zero]
  exact (hψ.chart_proj_fibreInv hx).symm

/-- The derivative of a port germ at `(0, 0)`: the derivative of the band read in the chart at
`(σ₀, 0)`, the first parameter being rescaled. -/
theorem IsFibreChart.hasFDerivAt_portGerm (hψ : IsFibreChart o p e ψ)
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ f (σ₀, 0)) (hx : f (σ₀, 0) ∈ range ψ) (c₀ : ℝ) :
    HasFDerivAt (portGerm ψ f σ₀ c₀)
      ((fderiv ℝ (fun q => fibreInv ψ (f q)) (σ₀, 0)).comp
        ((c₀ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) (0, 0) := by
  have hΦ : ContDiffAt ℝ ∞ (fun q => fibreInv ψ (f q)) (σ₀, 0) :=
    contMDiffAt_iff_contDiffAt.1 ((hψ.contMDiffAt_fibreInv hx).comp _ hf)
  have hL : HasFDerivAt (fun q => fibreInv ψ (f q))
      (fderiv ℝ (fun q => fibreInv ψ (f q)) (σ₀, 0)) (σ₀, 0) :=
    (hΦ.differentiableAt (by simp)).hasFDerivAt
  have hA : HasFDerivAt (fun q : ℝ × ℝ => ((σ₀ + c₀ * q.1, q.2) : ℝ × ℝ))
      ((c₀ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => σ₀ + c₀ * q.1) (c₀ • ContinuousLinearMap.fst ℝ ℝ ℝ)
        ((0, 0) : ℝ × ℝ) := (hasFDerivAt_fst.const_mul c₀).const_add σ₀
    exact h1.prodMk hasFDerivAt_snd
  have hL' : HasFDerivAt (fun q => fibreInv ψ (f q))
      (fderiv ℝ (fun q => fibreInv ψ (f q)) (σ₀, 0))
      ((fun q : ℝ × ℝ => ((σ₀ + c₀ * q.1, q.2) : ℝ × ℝ)) (0, 0)) := by
    simpa using hL
  exact HasFDerivAt.comp (0, 0) hL' hA

/-- A port germ with nonzero speed is immersed at `(0, 0)` if the band is immersed at
`(σ₀, 0)`. -/
theorem IsFibreChart.injective_fderiv_portGerm (hψ : IsFibreChart o p e ψ)
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ f (σ₀, 0)) (hx : f (σ₀, 0) ∈ range ψ)
    (hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (σ₀, 0))) {c₀ : ℝ} (hc : c₀ ≠ 0) :
    Injective (fderiv ℝ (portGerm ψ f σ₀ c₀) (0, 0)) := by
  rw [(hψ.hasFDerivAt_portGerm hf hx c₀).fderiv]
  refine (hψ.injective_fderiv_fibreInv_comp_of_contMDiffAt hf hx hinj).comp ?_
  intro v w hvw
  have h1 : c₀ * v.1 = c₀ * w.1 := by simpa using congrArg Prod.fst hvw
  have h2 : v.2 = w.2 := by simpa using congrArg Prod.snd hvw
  exact Prod.ext (mul_left_cancel₀ hc h1) h2

/-- Twice the inner product of the horizontal part of the point `(0, 0)` of a port germ with
the horizontal part of the velocity of its centre line is the speed times the derivative of the
square of the norm of the shadow of the centre line of the band, read in the base chart. -/
theorem IsFibreChart.inner_shadowL_portGerm (hψ : IsFibreChart o p e ψ)
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ f (σ₀, 0)) (hx : f (σ₀, 0) ∈ range ψ) (c₀ : ℝ) :
    2 * ⟪Reidemeister.shadowL (portGerm ψ f σ₀ c₀ (0, 0)),
        Reidemeister.shadowL (fderiv ℝ (portGerm ψ f σ₀ c₀) (0, 0) (1, 0))⟫_ℝ =
      c₀ * deriv (fun σ => ‖e (p (f (σ, 0)))‖ ^ 2) σ₀ := by
  set L := fderiv ℝ (fun q => fibreInv ψ (f q)) (σ₀, 0) with hLdef
  have hΦ : ContDiffAt ℝ ∞ (fun q => fibreInv ψ (f q)) (σ₀, 0) :=
    contMDiffAt_iff_contDiffAt.1 ((hψ.contMDiffAt_fibreInv hx).comp _ hf)
  have hL : HasFDerivAt (fun q => fibreInv ψ (f q)) L (σ₀, 0) :=
    (hΦ.differentiableAt (by simp)).hasFDerivAt
  have hι : HasDerivAt (fun σ : ℝ => ((σ, 0) : ℝ × ℝ)) (1, 0) σ₀ :=
    (hasDerivAt_id σ₀).prodMk (hasDerivAt_const σ₀ (0 : ℝ))
  have hΓ : HasDerivAt (fun σ : ℝ => fibreInv ψ (f (σ, 0))) (L (1, 0)) σ₀ :=
    HasFDerivAt.comp_hasDerivAt (f := fun σ : ℝ => ((σ, 0) : ℝ × ℝ)) σ₀ hL hι
  have hsh : HasDerivAt (fun σ : ℝ => Reidemeister.shadowL (fibreInv ψ (f (σ, 0))))
      (Reidemeister.shadowL (L (1, 0))) σ₀ :=
    Reidemeister.shadowL.hasFDerivAt.comp_hasDerivAt σ₀ hΓ
  have hev : (fun σ => ‖e (p (f (σ, 0)))‖ ^ 2) =ᶠ[𝓝 σ₀]
      fun σ => ‖Reidemeister.shadowL (fibreInv ψ (f (σ, 0)))‖ ^ 2 := by
    have hc : ContinuousAt (fun σ : ℝ => f (σ, 0)) σ₀ :=
      ContinuousAt.comp (f := fun σ : ℝ => ((σ, 0) : ℝ × ℝ)) hf.continuousAt
        hι.continuousAt
    filter_upwards [hc.eventually (hψ.isOpen_range.mem_nhds hx)] with σ hσ
    rw [hψ.chart_proj_fibreInv hσ]
  rw [hev.deriv_eq, hsh.norm_sq.deriv, (hψ.hasFDerivAt_portGerm hf hx c₀).fderiv]
  have h1 : ((c₀ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
      ((1, 0) : ℝ × ℝ) = c₀ • ((1, 0) : ℝ × ℝ) := by
    ext <;> simp
  rw [ContinuousLinearMap.comp_apply, h1, map_smul, map_smul, inner_smul_right]
  simp only [portGerm, mul_zero, add_zero]
  ring

end Skein.Fibred

namespace Skein.RelFibred

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [T2Space F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → W}
  {δ : ℝ} {n m : ℕ} {B : ℝ → Fin n → ℝ × ℝ → W} {A : ℝ → Fin m → ℝ × ℝ → W}

/-! ### Cut-offs on a half period -/

/-- For `0 < η < d` there is a smooth function on the line with values in the unit interval
which vanishes on `(-∞, η]` and on `[1 / 2 - η, ∞)` and is `1` on `[d, 1 / 2 - d]`. -/
theorem exists_halfPeriod_cutoff {η d : ℝ} (hηd : η < d) :
    ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ (∀ s, μ s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s, s ≤ η ∨ 1 / 2 - η ≤ s → μ s = 0) ∧ ∀ s ∈ Icc d (1 / 2 - d), μ s = 1 := by
  have hd : 0 < d - η := sub_pos.2 hηd
  refine ⟨fun s => Real.smoothTransition ((s - η) / (d - η)) *
    Real.smoothTransition ((1 / 2 - η - s) / (d - η)), ?_, fun s => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  · rintro s (hs | hs)
    · dsimp only
      rw [Real.smoothTransition.zero_of_nonpos (x := (s - η) / (d - η))
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le), zero_mul]
    · dsimp only
      rw [Real.smoothTransition.zero_of_nonpos (x := (1 / 2 - η - s) / (d - η))
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le), mul_zero]
  · intro s hs
    dsimp only
    rw [Real.smoothTransition.one_of_one_le (x := (s - η) / (d - η))
        ((one_le_div hd).2 (by linarith [hs.1])),
      Real.smoothTransition.one_of_one_le (x := (1 / 2 - η - s) / (d - η))
        ((one_le_div hd).2 (by linarith [hs.2])), mul_one]

/-! ### Closing data -/

/-- **Closing data exist.**  Let `(B u, A u)` be a family of relative band germs whose germ at
the time `0` is regular, and let the shadows of the ends of its arcs lie outside the domain of
the base chart `e` of a fibre chart `ψ`.  Then for every radius `ρ > 1` the family has closing
data over the disc of radius `ρ` of the chart: a wall radius, the strands of the germ of the
time `0` inside the wall, bands outside the wall which join the exit of each strand to its
entry, a truncation of the transverse parameter and a cut-off in the parameter of the
strands. -/
theorem exists_isClosing (hpc : Continuous p) (hψ : IsFibreChart o p e ψ)
    (hG : IsRelGermFamily I s χ δ B A)
    (hr0 : IsRegularGermOn o p (relGerm (B 0) (A 0)) (relPer n m))
    (hend : ∀ j, p (A 0 j (0, 0)) ∉ e.source ∧ p (A 0 j (1, 0)) ∉ e.source) {ρ : ℝ}
    (hρ : 1 < ρ) :
    ∃ (ρ₁ : ℝ) (K : ℕ) (x : Fin K → Fin (n + m)) (α β : Fin K → ℝ)
      (C : Fin K → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (μ T : ℝ → ℝ) (η d : ℝ),
      IsClosing p e ψ B A ρ ρ₁ x α β C μ T η d := by
  have hba : IsRelBandGerm I s χ δ (B 0) (A 0) := hG.2.2 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨ρ₁, hρ₁, K, x, α, β, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_strands hpc hψ hba hr0.1 hend (zero_lt_one.trans hρ) (lt_add_one ρ)
  have hρ₁0 : 0 < ρ₁ := (zero_lt_one.trans hρ).trans hρ₁.1
  -- the ports: the exit `β κ` forwards and the entry `α κ` backwards
  set σ₀ : Fin K → Bool → ℝ := fun κ β' => if β' then α κ else β κ with hσ₀
  set c₀ : Fin K → Bool → ℝ := fun κ β' => if β' then -(β κ - α κ) else β κ - α κ with hc₀
  have hl : ∀ κ, 0 < β κ - α κ := fun κ => sub_pos.2 (h1 κ).1
  have hw : ∀ κ, ∀ σ ∈ Icc (α κ) (β κ), window (relPer n m) (x κ) ∈ 𝓝 σ := by
    intro κ σ hσ
    rw [window_mem_nhds_iff]
    cases hx : relPer n m (x κ)
    · exact Or.inr ⟨((h1 κ).2.2 hx).1.trans_le hσ.1, hσ.2.trans_lt ((h1 κ).2.2 hx).2⟩
    · exact Or.inl rfl
  have hσ₀mem : ∀ κ β', σ₀ κ β' ∈ Icc (α κ) (β κ) := by
    intro κ β'
    cases β'
    · exact ⟨(h1 κ).1.le, le_rfl⟩
    · exact ⟨le_rfl, (h1 κ).1.le⟩
  have hsrc : ∀ κ β', p (relGerm (B 0) (A 0) (x κ) (σ₀ κ β', 0)) ∈ e.source := by
    intro κ β'
    cases β'
    · exact (h4 κ).1
    · exact (h3 κ).1
  have hnorm : ∀ κ β', ‖e (p (relGerm (B 0) (A 0) (x κ) (σ₀ κ β', 0)))‖ = ρ₁ := by
    intro κ β'
    cases β'
    · exact (h4 κ).2.1
    · exact (h3 κ).2.1
  have hsign : ∀ κ β', 0 < c₀ κ β' *
      deriv (fun σ => ‖e (p (relGerm (B 0) (A 0) (x κ) (σ, 0)))‖ ^ 2) (σ₀ κ β') := by
    intro κ β'
    cases β'
    · exact mul_pos (hl κ) (h4 κ).2.2
    · exact mul_pos_of_neg_of_neg (neg_neg_of_pos (hl κ)) (h3 κ).2.2
  have hc₀ne : ∀ κ β', c₀ κ β' ≠ 0 := by
    intro κ β'
    cases β'
    · exact (hl κ).ne'
    · exact (neg_neg_of_pos (hl κ)).ne
  have hrange : ∀ κ β', relGerm (B 0) (A 0) (x κ) (σ₀ κ β', 0) ∈ range ψ := fun κ β' =>
    hψ.mem_range _ (hba.isInteriorPoint_relGerm (hw κ _ (hσ₀mem κ β'))) (hsrc κ β')
  have hsmooth : ∀ κ β', ∀ᶠ q in 𝓝 ((σ₀ κ β', 0) : ℝ × ℝ),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (relGerm (B 0) (A 0) (x κ)) q := fun κ β' =>
    hba.eventually_contMDiffAt_relGerm (hw κ _ (hσ₀mem κ β'))
  set h : Fin K → Bool → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun κ β' =>
    portGerm ψ (relGerm (B 0) (A 0) (x κ)) (σ₀ κ β') (c₀ κ β') with hh
  -- one square on which all port germs are smooth and read points of the chart
  obtain ⟨ε, hε, hεP⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ κ β', ∀ q ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε,
      ContDiffAt ℝ ∞ (h κ β') q ∧
        relGerm (B 0) (A 0) (x κ) (σ₀ κ β' + c₀ κ β' * q.1, q.2) ∈ range ψ := by
    have key : ∀ κ β', ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε,
        ContDiffAt ℝ ∞ (h κ β') q ∧
          relGerm (B 0) (A 0) (x κ) (σ₀ κ β' + c₀ κ β' * q.1, q.2) ∈ range ψ := by
      intro κ β'
      obtain ⟨r, hr, hrP⟩ := Metric.eventually_nhds_iff.1
        (hψ.eventually_contDiffAt_portGerm (hsmooth κ β') (hrange κ β') (c₀ κ β'))
      filter_upwards [Ioo_mem_nhdsGT hr] with ε hε q hq
      apply hrP
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_lt,
        abs_lt]
      exact ⟨⟨by linarith [hq.1.1, hε.2], by linarith [hq.1.2, hε.2]⟩,
        ⟨by linarith [hq.2.1, hε.2], by linarith [hq.2.2, hε.2]⟩⟩
    obtain ⟨ε, hεP, hε0⟩ := ((eventually_all.2 fun κ => eventually_all.2 (key κ)).and
      self_mem_nhdsWithin).exists
    exact ⟨ε, hε0, hεP⟩
  have hsh : ∀ q : EuclideanSpace ℝ (Fin 3),
      (!₂[q 0, q 1] : EuclideanSpace ℝ (Fin 2)) = Reidemeister.shadowL q := fun q => rfl
  have hcm : ∀ κ β', ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (relGerm (B 0) (A 0) (x κ))
      (σ₀ κ β', 0) := fun κ β' => (hsmooth κ β').self_of_nhds
  obtain ⟨C, η₀, hη₀, hη₀ε, hCsm, hC0, hC1, hCimm, hCinj, hCout⟩ :=
    exists_closing_bands hρ₁0 hε h (fun κ β' q hq => (hεP κ β' q hq).1.contDiffWithinAt)
      (fun κ β' => by
        rw [hsh, hψ.shadowL_portGerm_zero (hrange κ β')]
        exact hnorm κ β')
      (fun κ β' => by
        rw [hsh, hsh]
        have h0 := hψ.inner_shadowL_portGerm (hcm κ β') (hrange κ β') (c₀ κ β')
        have h0' := hsign κ β'
        rw [← h0] at h0'
        linarith)
      (fun κ β' => hψ.injective_fderiv_portGerm (hcm κ β') (hrange κ β')
        (hba.injective_mfderiv_relGerm (hw κ _ (hσ₀mem κ β'))) (hc₀ne κ β'))
      (fun κ β' κ' β'' heq => by
        rw [hsh, hsh, hψ.shadowL_portGerm_zero (hrange κ β'),
          hψ.shadowL_portGerm_zero (hrange κ' β'')] at heq
        have h0 := h5 (a₁ := (κ, β')) (a₂ := (κ', β''))
          (e.injOn (hsrc κ β') (hsrc κ' β'') heq)
        exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩)
  -- the margin of the strands over the disc of radius `ρ`
  have hcl : IsClosed (e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ) :=
    (hψ.isCompact_symm_image (isCompact_closedBall 0 ρ)).isClosed
  have hnot : ∀ κ β', p (relGerm (B 0) (A 0) (x κ) (σ₀ κ β', 0)) ∉
      e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
    intro κ β' hmem
    have h0 := (hψ.mem_symm_image_iff.1 hmem).2
    rw [mem_closedBall_zero_iff, hnorm κ β'] at h0
    exact absurd hρ₁.1 (not_lt.2 h0)
  obtain ⟨d, hd, hdP⟩ : ∃ d : ℝ, 0 < d ∧ ∀ κ, ∀ s : ℝ, |s| ≤ d ∨ |s - 1 / 2| ≤ d →
      p (relGerm (B 0) (A 0) (x κ) (α κ + 2 * (β κ - α κ) * s, 0)) ∉
        e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
    have key : ∀ κ, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ s : ℝ, |s| ≤ d ∨ |s - 1 / 2| ≤ d →
        p (relGerm (B 0) (A 0) (x κ) (α κ + 2 * (β κ - α κ) * s, 0)) ∉
          e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
      intro κ
      have hcont : ∀ s₀ : ℝ, α κ + 2 * (β κ - α κ) * s₀ ∈ Icc (α κ) (β κ) →
          ContinuousAt (fun s : ℝ =>
            p (relGerm (B 0) (A 0) (x κ) (α κ + 2 * (β κ - α κ) * s, 0))) s₀ := by
        intro s₀ hs₀
        exact ContinuousAt.comp (f := fun s : ℝ => α κ + 2 * (β κ - α κ) * s)
          (g := fun σ : ℝ => p (relGerm (B 0) (A 0) (x κ) (σ, 0)))
          (hba.continuousAt_shadow hpc (hw κ _ hs₀)) (by fun_prop)
      have e0 : α κ + 2 * (β κ - α κ) * 0 = σ₀ κ true := by
        change _ = α κ
        ring
      have e1 : α κ + 2 * (β κ - α κ) * (1 / 2) = σ₀ κ false := by
        change _ = β κ
        ring
      have hev0 := (hcont 0 (by rw [e0]; exact hσ₀mem κ true)).eventually
        (hcl.isOpen_compl.mem_nhds (by
          change p (relGerm (B 0) (A 0) (x κ) (α κ + 2 * (β κ - α κ) * 0, 0)) ∉ _
          rw [e0]
          exact hnot κ true))
      have hev1 := (hcont (1 / 2) (by rw [e1]; exact hσ₀mem κ false)).eventually
        (hcl.isOpen_compl.mem_nhds (by
          change p (relGerm (B 0) (A 0) (x κ) (α κ + 2 * (β κ - α κ) * (1 / 2), 0)) ∉ _
          rw [e1]
          exact hnot κ false))
      obtain ⟨r0, hr0, hr0P⟩ := Metric.eventually_nhds_iff.1 hev0
      obtain ⟨r1, hr1, hr1P⟩ := Metric.eventually_nhds_iff.1 hev1
      filter_upwards [Ioo_mem_nhdsGT (lt_min hr0 hr1)] with d hd s hs
      rcases hs with hs | hs
      · exact hr0P (by
          rw [Real.dist_eq, sub_zero]
          exact hs.trans_lt (hd.2.trans_le (min_le_left _ _)))
      · exact hr1P (by
          rw [Real.dist_eq]
          exact hs.trans_lt (hd.2.trans_le (min_le_right _ _)))
    obtain ⟨d, hdP, hd0⟩ := ((eventually_all.2 key).and self_mem_nhdsWithin).exists
    exact ⟨d, hd0, hdP⟩
  -- the size of the junctions, the truncation and the cut-off
  set η : ℝ := min (min (η₀ / 2) (d / 2)) 1 with hη
  have hη0 : 0 < η := lt_min (lt_min (half_pos hη₀) (half_pos hd)) one_pos
  have hηη₀ : η ≤ η₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hηd : η ≤ d / 2 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨T, hT, -, hTid, hTlt⟩ := SmoothReparam.exists_clamp (half_pos hη0) (half_lt_self hη0)
  obtain ⟨μ, hμ, hμmem, hμ0, hμ1⟩ := exists_halfPeriod_cutoff (η := η) (d := d) (by linarith)
  have hmemε : ∀ s t : ℝ, |s| < η₀ → |t| < η₀ → ((s, t) : ℝ × ℝ) ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε :=
    fun s t hs ht => ⟨⟨by linarith [(abs_lt.1 hs).1], by linarith [(abs_lt.1 hs).2]⟩,
      ⟨by linarith [(abs_lt.1 ht).1], by linarith [(abs_lt.1 ht).2]⟩⟩
  refine ⟨ρ₁, K, x, α, β, C, μ, T, η, d, ?_⟩
  refine
    { one_lt := hρ
      lt := hρ₁.1
      lt_lt := fun κ => ⟨(h1 κ).1, (h1 κ).2.1⟩
      mem_Ioo := fun κ => (h1 κ).2.2
      mem_closedBall := ?_
      notMem_ball := ?_
      eq_of_sameParam := h6
      cover := h7
      contDiff := hCsm
      apply_exit := ?_
      apply_entry := ?_
      injective_fderiv := hCimm
      injective := hCinj
      lt_norm := fun κ s hs => by rw [← hsh]; exact hCout κ s hs
      pos := hη0
      le_one := min_le_right _ _
      contDiff_trunc := hT
      abs_trunc_lt := hTlt
      trunc_eq := hTid
      contDiff_cutoff := hμ
      cutoff_mem := hμmem
      cutoff_eq_zero := hμ0
      cutoff_eq_one := hμ1
      mem_Ioo_of_mem := ?_ }
  · intro κ σ hσ
    rcases eq_or_lt_of_le hσ.1 with hα | hα
    · rw [← hα]
      exact hψ.mem_symm_image_iff.2 ⟨(h3 κ).1, mem_closedBall_zero_iff.2 (h3 κ).2.1.le⟩
    · rcases eq_or_lt_of_le hσ.2 with hβ | hβ
      · rw [hβ]
        exact hψ.mem_symm_image_iff.2 ⟨(h4 κ).1, mem_closedBall_zero_iff.2 (h4 κ).2.1.le⟩
      · exact image_mono Metric.ball_subset_closedBall (h2 κ σ ⟨hα, hβ⟩)
  · intro κ hmem
    have h0 := (hψ.mem_symm_image_iff.1 hmem).2
    rw [mem_ball_zero_iff, (h4 κ).2.1] at h0
    exact lt_irrefl _ h0
  · intro κ s' t hs ht
    have hs' : |s'| < η₀ := by linarith
    have ht' : |t| < η₀ := by linarith
    rw [hC0 κ s' t hs' ht']
    exact hψ.apply_fibreInv (hεP κ false (s', t) (hmemε s' t hs' ht')).2
  · intro κ s' t hs ht
    have hs' : |s' - 1| < η₀ := by linarith
    have hs'' : |1 - s'| < η₀ := by rwa [abs_sub_comm]
    have ht' : |t| < η₀ := by linarith
    rw [hC1 κ s' t hs' ht']
    have h0 : ψ (fibreInv ψ (relGerm (B 0) (A 0) (x κ)
        (α κ + -(β κ - α κ) * (1 - s'), t))) =
        relGerm (B 0) (A 0) (x κ) (α κ + -(β κ - α κ) * (1 - s'), t) :=
      hψ.apply_fibreInv (hεP κ true (1 - s', t) (hmemε (1 - s') t hs'' ht')).2
    have e2 : α κ - (β κ - α κ) * (1 - s') = α κ + -(β κ - α κ) * (1 - s') := by ring
    rw [e2]
    exact h0
  · intro κ s' hs hmem
    by_contra hcon
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hcon
    refine hdP κ s' ?_ hmem
    rcases hcon with hcon | hcon
    · exact Or.inl (by rw [abs_of_nonneg hs.1]; exact hcon)
    · exact Or.inr (by rw [abs_of_nonpos (by linarith [hs.2])]; linarith)

end Skein.RelFibred
