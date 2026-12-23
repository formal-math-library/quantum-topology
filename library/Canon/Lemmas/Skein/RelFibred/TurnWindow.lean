/-
Turning a rectangle of a collared relative framed link about its centre line, away from the
collars: the window.
-/
import Canon.Lemmas.Skein.Fibred.ShearAt
import Canon.Lemmas.Skein.RelFibred.Hybrid
import Canon.Lemmas.Skein.RelFibred.SameGermsRel
import Canon.Lemmas.Skein.RelFibred.CollarRegular
import Canon.Lemmas.Skein.RelFibred.TurnInverse

/-!
# Turning a rectangle about its centre line: the window

Let `b`, `a` parametrise a relative framed link in a fibred three-manifold over a surface, with
ends in standard position and collars of size `δ₀`, whose centre lines have regular shadows.
The twist function of a rectangle `a j` may have zeros which are not simple.  They are made
simple by turning the rectangle about its centre line, as for closed bands; but a rectangle is
not a closed band, and its collars must not move.

This file turns the rectangle over the *window* `δ₀ / 2 ≤ σ ≤ 1 - δ₀ / 2` of its centre line.
The rectangle composed with the stadium (`Skein.RelFibred.thinGerm`) is a closed band germ
with a thickening `Φ` (`Skein.Fibred.exists_thickening`).  On the first half of its period the
stadium is a straight strip along the axis of the rectangle, so over the window the rectangle
narrowed to a small constant width `ε₁` is the slice `(σ, t) ↦ Φ (ι σ, ϖ (ε₁ t), 0)`, where `ι`
and `ϖ` invert the two changes of parameters of the strip.  The turned rectangle of the time `u`
is the slice `(σ, t) ↦ Φ (ι σ, ϖ (ε₁ t), θ₀ step(u) κ(σ) ϖ (ε₁ t))`, with a cut-off `κ` which
vanishes near the two ends of the window: there the rectangle is a flat collar, whose twist
function has no zero.  For almost every slope `θ₀` the zeros of the twist function of the
turned rectangle of the time `1` are simple
(`Skein.Fibred.exists_null_forall_deriv_twistDet_ne_zero_of_shear`).

## Main result

* `Skein.RelFibred.exists_turn_window`: the turned rectangles over the window, as one smooth
  map of the time and the parameters.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ₀ : ℝ} {n m : ℕ}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **Turning a rectangle over the window.**  Let `b`, `a` parametrise a relative framed link
with ends in standard position and collars of size `δ₀`, whose centre lines have regular
shadows, and let `a j` be one of its rectangles.  Then for every small `ε₁ > 0` there is a
smooth map `Fw` of the time `u` and the parameters `(σ, t)` such that over the window
`δ₀ / 2 ≤ σ ≤ 1 - δ₀ / 2`: for `σ` outside `(3 δ₀ / 4, 1 - 3 δ₀ / 4)`, and for all `σ` at the
time `0`, it is the rectangle narrowed to the width `ε₁`; its centre line is the centre line of
`a j` at all times; it is immersed along the centre line; and at the time `1` the zeros of its
twist function are simple, in every fibre chart. -/
theorem exists_turn_window (hp : IsSmoothlyFibred o p) (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) (h : IsRelLinkParam I univ ξ b a) (hcol : IsCollared s χ δ₀ a)
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ)
    (j : Fin m) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε₁ ∈ Ioc 0 ε₀, ∃ Fw : ℝ × ℝ × ℝ → W,
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Fw ∧
      (∀ u, ∀ σ ∈ Icc (δ₀ / 2) (1 - δ₀ / 2), σ ∉ Ioo (3 * δ₀ / 4) (1 - 3 * δ₀ / 4) →
        ∀ t ∈ Icc (-1 : ℝ) 1, Fw (u, σ, t) = a j (σ, ε₁ * t)) ∧
      (∀ σ ∈ Icc (δ₀ / 2) (1 - δ₀ / 2), ∀ t ∈ Icc (-1 : ℝ) 1, Fw (0, σ, t) = a j (σ, ε₁ * t)) ∧
      (∀ u, ∀ σ ∈ Icc (δ₀ / 2) (1 - δ₀ / 2), Fw (u, σ, 0) = a j (σ, 0)) ∧
      (∀ u, ∀ σ ∈ Ioo (δ₀ / 2) (1 - δ₀ / 2),
        Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => Fw (u, q)) (σ, 0))) ∧
      ∀ e ψ, IsFibreChart o p e ψ → ∀ σ ∈ Ioo (δ₀ / 2) (1 - δ₀ / 2),
        p (a j (σ, 0)) ∈ e.source →
        twistDet p e (fun (_ : Fin 1) (q : ℝ × ℝ) => Fw (1, q)) 0 σ = 0 →
        deriv (twistDet p e (fun (_ : Fin 1) (q : ℝ × ℝ) => Fw (1, q)) 0) σ ≠ 0 := by
  have hba : IsRelBandGerm I s χ δ₀ b a := h.isRelBandGerm hst hcol
  have hδ₀ : 0 < δ₀ := hcol.1
  have hδ₀' : δ₀ < 1 / 2 := hcol.2.1
  obtain ⟨ws, hwsdef⟩ : ∃ ws : ℝ, ws = δ₀ / 4 := ⟨_, rfl⟩
  have hws0 : 0 < ws := by rw [hwsdef]; positivity
  -- the closed band inside the rectangle
  have hband : IsBandGerm I (thinGerm δ₀ ws b a) :=
    isBandGerm_thinGerm h hδ₀ hδ₀' hws0 hwsdef.le
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ × ℝ → W, β = fun q => a j (Real.stadium δ₀ ws q) := ⟨_, rfl⟩
  have hβeq : thinGerm δ₀ ws b a (Fin.natAdd n j) = β := by
    rw [thinGerm_natAdd, hβdef]
  have hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β := by
    rw [← hβeq]
    exact hband.1 _
  have hβper : ∀ s t, β (s + 1, t) = β (s, t) := by
    rw [← hβeq]
    exact hband.2.1 _
  have hβinj : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I β (s, 0)) := by
    rw [← hβeq]
    exact hband.2.2.1 _
  have hβint : ∀ s, I.IsInteriorPoint (β (s, 0)) := by
    rw [← hβeq]
    exact hband.2.2.2.2 _
  have hβstrip : ∀ s ∈ Icc (0 : ℝ) (1 / 2), ∀ t,
      β (s, t) = a j (Real.stadiumLam δ₀ s, ws * t / (1 + t ^ 2)) := by
    intro s hs t
    rw [hβdef]
    simp only
    rw [Real.stadium_of_mem_Icc hδ₀ hδ₀' ws hs]
  obtain ⟨Φ, δΦ, hδΦ, hΦsm, -, hΦzero, hΦdet⟩ := exists_thickening hp.1 hβ hβper hβinj hβint
  obtain ⟨τ, hτ, hτlt, hτid⟩ := Skein.exists_contDiff_retract_ball (P := ℝ) hδΦ
  obtain ⟨ι, hι, hιinv⟩ := Real.exists_contDiff_leftInverse_stadiumLam hδ₀ hδ₀'
  obtain ⟨ϖ, ε₀, hϖ, hε₀, hϖ0, hϖd, hϖinv⟩ :=
    Real.exists_leftInverse_mul_div_one_add_sq hws0 (by positivity : 0 < δΦ / 3)
  obtain ⟨κ, hκ, hκ0, hκ1, hκone, hκl, hκr⟩ := exists_contDiff_cutoff
    (a₁ := 3 * δ₀ / 4) (a₂ := 7 * δ₀ / 8) (b₂ := 1 - 7 * δ₀ / 8) (b₁ := 1 - 3 * δ₀ / 4)
    (by linarith) (by linarith)
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ → ℝ, lam = fun s => κ (Real.stadiumLam δ₀ s) := ⟨_, rfl⟩
  have hlam : ContDiff ℝ ∞ lam := by
    rw [hlamdef]
    exact hκ.comp (Real.contDiff_stadiumLam δ₀)
  have hlam0 : ∀ s, 0 ≤ lam s := fun s => by
    rw [hlamdef]
    exact hκ0 _
  have hlam1 : ∀ s, lam s ≤ 1 := fun s => by
    rw [hlamdef]
    exact hκ1 _
  have h0δ : |(0 : ℝ)| < δΦ := by simpa using hδΦ
  obtain ⟨N, hN0, hN⟩ := exists_null_forall_deriv_twistDet_ne_zero_of_shear hp.1 hβ hβint hδΦ
    (fun s => hΦsm (s, 0, 0) h0δ h0δ) hΦzero hΦdet hlam hlam0
  obtain ⟨θ₀, hθ₀, hθ₀N⟩ : ∃ θ₀ ∈ Icc (0 : ℝ) 1, θ₀ ∉ N := by
    by_contra hcon
    push Not at hcon
    have h1 : MeasureTheory.volume (Icc (0 : ℝ) 1) ≤ 0 := by
      rw [← hN0]
      exact MeasureTheory.measure_mono fun x hx => hcon x hx
    simp at h1
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ => ?_⟩
  -- the retraction, the inverses and the cut-offs
  have hτabs : ∀ t, |τ t| < δΦ := fun t => by
    have := hτlt t
    rwa [Real.norm_eq_abs] at this
  have hτid' : ∀ t : ℝ, |t| ≤ δΦ / 3 → τ t = t := fun t ht =>
    hτid t (by rwa [Real.norm_eq_abs])
  have hτ0 : τ 0 = 0 := hτid' 0 (by simpa using (by positivity : 0 ≤ δΦ / 3))
  have hℓ0 : ∀ u, 0 ≤ Real.smoothTransition u := Real.smoothTransition.nonneg
  have hℓ1 : ∀ u, Real.smoothTransition u ≤ 1 := Real.smoothTransition.le_one
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℝ → ℝ, φ = fun t => ϖ (ε₁ * t) := ⟨_, rfl⟩
  have hφsm : ContDiff ℝ ∞ φ := by
    rw [hφdef]
    exact hϖ.comp (contDiff_const.mul contDiff_id)
  have hφ0 : φ 0 = 0 := by
    rw [hφdef]
    simp only [mul_zero, hϖ0]
  have hφd : deriv φ 0 ≠ 0 := by
    rw [hφdef, deriv_comp_mul_left, mul_zero, smul_eq_mul]
    exact mul_ne_zero hε₁.1.ne' hϖd
  have hφsmall : ∀ t ∈ Icc (-1 : ℝ) 1, |ε₁ * t| ≤ ε₀ := by
    intro t ht
    rw [abs_mul, abs_of_pos hε₁.1]
    have h1 : |t| ≤ 1 := abs_le.2 ht
    nlinarith [hε₁.1, hε₁.2, abs_nonneg t]
  have hcoef : ∀ u σ x : ℝ, |θ₀ * Real.smoothTransition u * κ σ * x| ≤ |x| := by
    intro u σ x
    have h1 : 0 ≤ θ₀ * Real.smoothTransition u * κ σ :=
      mul_nonneg (mul_nonneg hθ₀.1 (hℓ0 u)) (hκ0 σ)
    have h2 : θ₀ * Real.smoothTransition u * κ σ ≤ 1 :=
      mul_le_one₀ (mul_le_one₀ hθ₀.2 (hℓ0 u) (hℓ1 u)) (hκ0 σ) (hκ1 σ)
    rw [abs_mul, abs_of_nonneg h1]
    exact mul_le_of_le_one_left (abs_nonneg x) h2
  have hlamι : ∀ σ ∈ Icc (δ₀ / 2) (1 - δ₀ / 2), lam (ι σ) = κ σ := by
    intro σ hσ
    obtain ⟨s₀, hs₀, rfl⟩ := Real.exists_mem_Icc_stadiumLam_eq δ₀ hσ
    rw [hιinv s₀ hs₀, hlamdef]
  -- the narrow rectangle is a slice of the thickening
  have hkey : ∀ σ ∈ Icc (δ₀ / 2) (1 - δ₀ / 2), ∀ y : ℝ, |y| ≤ ε₀ →
      Φ (ι σ, τ (ϖ y), 0) = a j (σ, y) := by
    intro σ hσ y hy
    obtain ⟨s₀, hs₀, rfl⟩ := Real.exists_mem_Icc_stadiumLam_eq δ₀ hσ
    obtain ⟨hr, hy'⟩ := hϖinv y hy
    rw [hιinv s₀ hs₀, hτid' _ hr, hΦzero s₀ (ϖ y) (lt_of_le_of_lt hr (by linarith)),
      hβstrip s₀ hs₀, hy']
  -- the turned rectangles over the window and the turned closed bands
  obtain ⟨Fw, hFwdef⟩ : ∃ Fw : ℝ × ℝ × ℝ → W, Fw = fun x =>
      Φ (ι x.2.1, τ (φ x.2.2), θ₀ * Real.smoothTransition x.1 * κ x.2.1 * τ (φ x.2.2)) :=
    ⟨_, rfl⟩
  have hFw : ∀ u σ t, Fw (u, σ, t) =
      Φ (ι σ, τ (φ t), θ₀ * Real.smoothTransition u * κ σ * τ (φ t)) := fun u σ t => by
    rw [hFwdef]
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℝ × ℝ → W, G = fun u q =>
      Φ (q.1, τ q.2, θ₀ * Real.smoothTransition u * lam q.1 * τ q.2) := ⟨_, rfl⟩
  have hG : ∀ u q, G u q = Φ (q.1, τ q.2, θ₀ * Real.smoothTransition u * lam q.1 * τ q.2) :=
    fun u q => by rw [hGdef]
  have hFwG : ∀ u, ∀ σ ∈ Icc (δ₀ / 2) (1 - δ₀ / 2), ∀ t, Fw (u, σ, t) = G u (ι σ, φ t) := by
    intro u σ hσ t
    rw [hFw, hG, hlamι σ hσ]
  have hGsm : ∀ u, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (G u) := by
    intro u q
    have hΨ : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
        ((q.1, τ q.2, θ₀ * Real.smoothTransition u * lam q.1 * τ q.2) : ℝ × ℝ × ℝ) :=
      contDiff_fst.prodMk ((hτ.comp contDiff_snd).prodMk
        ((contDiff_const.mul (hlam.comp contDiff_fst)).mul (hτ.comp contDiff_snd)))
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ
        (q.1, τ q.2, θ₀ * Real.smoothTransition u * lam q.1 * τ q.2) := by
      refine hΦsm _ (hτabs _) ?_
      rw [hlamdef]
      exact lt_of_le_of_lt (hcoef u _ _) (hτabs _)
    rw [hGdef]
    exact h1.comp q hΨ.contMDiff.contMDiffAt
  have hGs : ∀ u s, G u =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] fun q =>
      Φ (q.1, q.2, θ₀ * Real.smoothTransition u * lam q.1 * q.2) := by
    intro u s
    have hmem : {q : ℝ × ℝ | |q.2| < δΦ / 3} ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
        (by simpa using (by positivity : 0 < δΦ / 3))
    filter_upwards [hmem] with q hq
    rw [hG, hτid' q.2 (le_of_lt hq)]
  have hιd : ∀ s₀ ∈ Ioo (0 : ℝ) (1 / 2), deriv ι (Real.stadiumLam δ₀ s₀) ≠ 0 := by
    intro s₀ hs₀ hd0
    have h1 : HasDerivAt ι (deriv ι (Real.stadiumLam δ₀ s₀)) (Real.stadiumLam δ₀ s₀) :=
      (hι.differentiable (by simp) _).hasDerivAt
    have h2 := h1.comp s₀ (Real.hasDerivAt_stadiumLam δ₀ s₀)
    have h3 : (ι ∘ Real.stadiumLam δ₀) =ᶠ[𝓝 s₀] id := by
      filter_upwards [Icc_mem_nhds hs₀.1 hs₀.2] with t ht
      exact hιinv t ht
    have h4 := (h2.congr_of_eventuallyEq h3.symm).unique (hasDerivAt_id s₀)
    rw [hd0, zero_mul] at h4
    exact zero_ne_one h4
  refine ⟨Fw, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- smoothness
    intro x
    have hΨ2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => τ (φ x.2.2) :=
      hτ.comp (hφsm.comp (contDiff_snd.comp contDiff_snd))
    have hΨ : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => ((ι x.2.1, τ (φ x.2.2),
        θ₀ * Real.smoothTransition x.1 * κ x.2.1 * τ (φ x.2.2)) : ℝ × ℝ × ℝ) :=
      (hι.comp (contDiff_fst.comp contDiff_snd)).prodMk (hΨ2.prodMk
        (((contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
          (hκ.comp (contDiff_fst.comp contDiff_snd))).mul hΨ2))
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ (ι x.2.1, τ (φ x.2.2),
        θ₀ * Real.smoothTransition x.1 * κ x.2.1 * τ (φ x.2.2)) :=
      hΦsm _ (hτabs _) (lt_of_le_of_lt (hcoef _ _ _) (hτabs _))
    rw [hFwdef]
    exact h1.comp x hΨ.contMDiff.contMDiffAt
  · -- off the support of the cut-off the rectangles are narrow
    intro u σ hσ hσ' t ht
    have hκσ : κ σ = 0 := by
      by_cases hc : σ ≤ 3 * δ₀ / 4
      · exact hκl σ hc
      · refine hκr σ ?_
        by_contra hc'
        exact hσ' ⟨lt_of_not_ge hc, lt_of_not_ge hc'⟩
    rw [hFw, hκσ, mul_zero, zero_mul, hφdef]
    exact hkey σ hσ _ (hφsmall t ht)
  · -- at the time `0` the rectangles are narrow
    intro σ hσ t ht
    rw [hFw, Real.smoothTransition.zero, mul_zero, zero_mul, zero_mul, hφdef]
    exact hkey σ hσ _ (hφsmall t ht)
  · -- the centre line
    intro u σ hσ
    rw [hFw, hφ0, hτ0, mul_zero]
    have := hkey σ hσ 0 (by simpa using hε₀.le)
    rwa [hϖ0, hτ0] at this
  · -- immersion along the centre line
    intro u σ hσ
    obtain ⟨s₀, hs₀, rfl⟩ := Real.exists_mem_Ioo_stadiumLam_eq δ₀ hσ
    have hs₀' := Ioo_subset_Icc_self hs₀
    have hev : (fun q : ℝ × ℝ => Fw (u, q)) =ᶠ[𝓝 ((Real.stadiumLam δ₀ s₀, 0) : ℝ × ℝ)]
        (G u) ∘ (Prod.map ι φ) := by
      have hmem : {q : ℝ × ℝ | q.1 ∈ Icc (δ₀ / 2) (1 - δ₀ / 2)} ∈
          𝓝 ((Real.stadiumLam δ₀ s₀, 0) : ℝ × ℝ) :=
        continuous_fst.continuousAt.preimage_mem_nhds (Icc_mem_nhds hσ.1 hσ.2)
      filter_upwards [hmem] with q hq
      exact hFwG u q.1 hq q.2
    have hR : HasFDerivAt (Prod.map ι φ)
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv ι (Real.stadiumLam δ₀ s₀))).prodMap
          (ContinuousLinearMap.toSpanSingleton ℝ (deriv φ 0)))
        ((Real.stadiumLam δ₀ s₀, 0) : ℝ × ℝ) :=
      HasFDerivAt.prodMap (Real.stadiumLam δ₀ s₀, 0)
        (hι.differentiable (by simp) _).hasDerivAt.hasFDerivAt
        (hφsm.differentiable (by simp) 0).hasDerivAt.hasFDerivAt
    have hpt : Prod.map ι φ ((Real.stadiumLam δ₀ s₀, 0) : ℝ × ℝ) = (s₀, 0) := by
      rw [Prod.map_apply, hιinv s₀ hs₀', hφ0]
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I)
      ((Real.stadiumLam δ₀ s₀, 0) : ℝ × ℝ) (g := G u) (f := Prod.map ι φ)
      ((hGsm u _).mdifferentiableAt (by simp)) hR.differentiableAt.mdifferentiableAt
    rw [hev.mfderiv_eq, hcomp, mfderiv_eq_fderiv, hR.fderiv, hpt]
    obtain ⟨e, ψ, hch, hsrc⟩ := hp.1 (β (s₀, 0)) (hβint s₀)
    have hrange : β (s₀, 0) ∈ range ψ := hch.mem_range _ (hβint s₀) hsrc
    have hΦcore : Φ (s₀, 0, 0) = β (s₀, 0) := hΦzero s₀ 0 h0δ
    have hGinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (G u) (s₀, 0)) :=
      hch.injective_mfderiv_of_shear (hΦsm (s₀, 0, 0) h0δ h0δ) (by rw [hΦcore]; exact hrange)
        (hΦdet s₀ e ψ hch hrange).ne' (ϑ := fun s => θ₀ * Real.smoothTransition u * lam s)
        ((hlam.differentiable (by simp) s₀).const_mul _) (hGsm u _) (hGs u s₀)
    have hRinj : Injective
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv ι (Real.stadiumLam δ₀ s₀))).prodMap
          (ContinuousLinearMap.toSpanSingleton ℝ (deriv φ 0))) := by
      rw [ContinuousLinearMap.coe_prodMap']
      refine Injective.prodMap (fun x y hxy => ?_) (fun x y hxy => ?_)
      · simpa [ContinuousLinearMap.toSpanSingleton_apply, hιd s₀ hs₀] using hxy
      · simpa [ContinuousLinearMap.toSpanSingleton_apply, hφd] using hxy
    exact hGinj.comp hRinj
  · -- the zeros of the twist function
    intro e ψ hch σ hσ hsrc h0
    obtain ⟨s₀, hs₀, rfl⟩ := Real.exists_mem_Ioo_stadiumLam_eq δ₀ hσ
    have hs₀' := Ioo_subset_Icc_self hs₀
    have hσwin : Real.stadiumLam δ₀ s₀ ∈ window (relPer n m) (Fin.natAdd n j) := by
      rw [window_eq_Icc (relPer_natAdd j)]
      exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hιs : ι (Real.stadiumLam δ₀ s₀) = s₀ := hιinv s₀ hs₀'
    -- the turned rectangle is the turned closed band run through with other parameters
    have hev : ∀ᶠ s in 𝓝 (Real.stadiumLam δ₀ s₀), ∀ᶠ t in 𝓝 (0 : ℝ),
        (fun (_ : Fin 1) (q : ℝ × ℝ) => Fw (1, q)) 0 (s, t) =
          (fun _ : Fin 1 => G 1) 0 (ι s, φ t) := by
      filter_upwards [Icc_mem_nhds hσ.1 hσ.2] with s hs
      exact Eventually.of_forall fun t => hFwG 1 s hs t
    have hιstrict : HasStrictDerivAt ι (deriv ι (Real.stadiumLam δ₀ s₀))
        (Real.stadiumLam δ₀ s₀) := hι.contDiffAt.hasStrictDerivAt (by simp)
    have hφstrict : HasStrictDerivAt φ (deriv φ 0) 0 :=
      hφsm.contDiffAt.hasStrictDerivAt (by simp)
    have htw := twistDet_eq_of_eventually_eq_comp (p := p) (e := e)
      (g := fun (_ : Fin 1) (q : ℝ × ℝ) => Fw (1, q)) (x := 0) (g' := fun _ : Fin 1 => G 1)
      (x' := 0) hιstrict (hιd s₀ hs₀) hφstrict hφd hφ0 hev
    rw [htw, hιs] at h0
    have hG0 : twistDet p e (fun _ : Fin 1 => G 1) 0 s₀ = 0 := by
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact absurd h1 (mul_ne_zero (hιd s₀ hs₀) hφd)
      · exact h1
    rw [deriv_twistDet_eq_of_eventually_eq_comp (p := p) (e := e)
      (g := fun (_ : Fin 1) (q : ℝ × ℝ) => Fw (1, q)) (x := 0) (g' := fun _ : Fin 1 => G 1)
      (x' := 0) hι.contDiffAt (hιd s₀ hs₀) hφstrict hφd hφ0 hev (by rw [hιs]; exact hG0), hιs]
    refine mul_ne_zero (mul_ne_zero (hιd s₀ hs₀) hφd) (mul_ne_zero (hιd s₀ hs₀) ?_)
    -- the closed band is the rectangle run through with other parameters
    have hevβ : ∀ᶠ s in 𝓝 s₀, ∀ᶠ t in 𝓝 (0 : ℝ), (fun _ : Fin 1 => β) 0 (s, t) =
        relGerm b a (Fin.natAdd n j)
          (Real.stadiumLam δ₀ s, (fun t : ℝ => ws * t / (1 + t ^ 2)) t) := by
      filter_upwards [Icc_mem_nhds hs₀.1 hs₀.2] with s hs
      refine Eventually.of_forall fun t => ?_
      rw [relGerm_natAdd]
      exact hβstrip s hs t
    have hlstrict : HasStrictDerivAt (Real.stadiumLam δ₀) (deriv (Real.stadiumLam δ₀) s₀) s₀ :=
      (Real.contDiff_stadiumLam δ₀).contDiffAt.hasStrictDerivAt (by simp)
    have hlne : deriv (Real.stadiumLam δ₀) s₀ ≠ 0 :=
      (Real.deriv_stadiumLam_pos hδ₀ hδ₀' hs₀').ne'
    have hωstrict : HasStrictDerivAt (fun t : ℝ => ws * t / (1 + t ^ 2))
        (deriv (fun t : ℝ => ws * t / (1 + t ^ 2)) 0) 0 :=
      (Real.contDiff_mul_div_one_add_sq ws).contDiffAt.hasStrictDerivAt (by simp)
    have hωd : deriv (fun t : ℝ => ws * t / (1 + t ^ 2)) 0 ≠ 0 := by
      rw [(Real.hasDerivAt_mul_div_one_add_sq ws).deriv]
      exact hws0.ne'
    have hω0 : (fun t : ℝ => ws * t / (1 + t ^ 2)) 0 = 0 := by simp
    have hβcore : β (s₀, 0) = a j (Real.stadiumLam δ₀ s₀, 0) := by
      rw [hβstrip s₀ hs₀' 0]
      simp
    refine hN θ₀ hθ₀N (G 1) (hGsm 1) (fun s => ?_) s₀ ?_ ?_ e ψ hch
      (by rw [hβcore]; exact hsrc) hG0
    · -- the turned closed band along its core
      have := hGs 1 s
      simpa only [Real.smoothTransition.one, mul_one] using this
    · -- the shadow of the core has nonzero velocity
      intro e' ψ' hch' hsrc'
      rw [hβcore] at hsrc'
      have h1 := deriv_core_eq_of_eventually_eq_comp (p := p) (e := e')
        (g := fun _ : Fin 1 => β) (x := 0) (g' := relGerm b a) (x' := Fin.natAdd n j)
        hlstrict hlne hω0 hevβ
      rw [h1]
      refine smul_ne_zero hlne ?_
      have hsrc'' : p (relGerm b a (Fin.natAdd n j) (Real.stadiumLam δ₀ s₀, 0)) ∈ e'.source := by
        rw [relGerm_natAdd]
        exact hsrc'
      exact hreg.1 e' ψ' hch' (Fin.natAdd n j) _ hσwin (mem_univ _) hsrc''
    · -- where the cut-off vanishes the rectangle is a flat collar
      intro hlam0' e' ψ' hch' hsrc' h0'
      exfalso
      rw [hβcore] at hsrc'
      have hκσ : κ (Real.stadiumLam δ₀ s₀) = 0 := by
        rw [hlamdef] at hlam0'
        exact hlam0'
      have hcollar : Real.stadiumLam δ₀ s₀ ∈ Icc 0 δ₀ ∪ Icc (1 - δ₀) 1 := by
        by_contra hc
        rw [mem_union, not_or] at hc
        have h1 : δ₀ < Real.stadiumLam δ₀ s₀ := by
          by_contra h1
          exact hc.1 ⟨by linarith [hσ.1], le_of_not_gt h1⟩
        have h2 : Real.stadiumLam δ₀ s₀ < 1 - δ₀ := by
          by_contra h2
          exact hc.2 ⟨le_of_not_gt h2, by linarith [hσ.2]⟩
        have h3 := hκone (Real.stadiumLam δ₀ s₀) (by linarith) (by linarith)
        rw [hκσ] at h3
        exact zero_ne_one h3
      have h2 := twistDet_eq_of_eventually_eq_comp (p := p) (e := e')
        (g := fun _ : Fin 1 => β) (x := 0) (g' := relGerm b a) (x' := Fin.natAdd n j)
        hlstrict hlne hωstrict hωd hω0 hevβ
      rw [h2] at h0'
      have h3 := (hba.deriv_ne_zero_and_twistDet_ne_zero_of_mem_collar hp hps hst hch'
        (relPer_natAdd j) hcollar (by rw [relGerm_natAdd]; exact hsrc')).2
      exact mul_ne_zero (mul_ne_zero hlne hωd) h3 h0'

end Skein.RelFibred
