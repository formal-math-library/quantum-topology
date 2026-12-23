/-
Bands over simple closed curves of a surface, tilted inside a crossing chart.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.Loop
import Canon.Lemmas.Skein.ThreadFamily
import Canon.Lemmas.Skein.ThickenedImages

/-!
# Bands tilted inside a crossing chart

Let `γ` be a simple closed curve of a surface `S` and `ψ` a chart of `S` in which an arc of `γ`
is a piece of the first coordinate axis.  The band `Skein.KCF.chartBand γ ψ t₀ w v H` over `γ`
in the thickened surface `S × ℝ` has the core `t ↦ (γ t, H t)`, and its cross-section at the
parameter `t` is the segment `s ↦ (w t * s, v t * s)` of the plane spanned by the transversal
direction of the chart and the height.  Where `w = 0` the band is vertical; where `v = 0` it
lies flat in the surface.  Two such bands over two curves which cross in the chart form a family
of bands as long as they are kept apart, and threading along them does not change when the
tilts and the heights move.

## Main definitions

* `Skein.KCF.arcCoord t₀ t`: the coordinate of the parameter `t` on the arc round `t₀`.
* `Skein.KCF.chartBand γ ψ t₀ w v H`: the band over `γ` tilted inside the chart `ψ`.

## Main results

* `Skein.KCF.chartBand_zero`: without tilt the band is a vertical band.
* `Skein.KCF.chartBand_of_abs_le`: the band along the arc of the chart.
* `Skein.KCF.isBandFamily_chartBand_pair`: two tilted bands over two curves crossing in a chart
  form a family of bands.
* `Skein.KCF.thread_chartBand_eq_of_family`: threading is constant along a smooth family of such
  pairs of bands.
-/

open scoped Manifold ContDiff Topology
open Set Polynomial

noncomputable section

namespace Skein.KCF

/-- The coordinate of the parameter `t` on the arc round `t₀`: the difference of `t` and the
nearest point of `t₀ + ℤ`.  It has period `1` and absolute value at most `1 / 2`. -/
def arcCoord (t₀ t : ℝ) : ℝ :=
  t - t₀ - round (t - t₀)

/-- The coordinate on the arc has period `1`. -/
theorem arcCoord_add_one (t₀ t : ℝ) : arcCoord t₀ (t + 1) = arcCoord t₀ t := by
  unfold arcCoord
  rw [show t + 1 - t₀ = t - t₀ + 1 by ring, round_add_one]
  push_cast
  ring

/-- Within distance less than `1 / 2` of the point `t₀ + k`, the coordinate on the arc is the
difference to this point. -/
theorem arcCoord_eq_of_abs_lt {t₀ t : ℝ} {k : ℤ} (h : |t - t₀ - k| < 1 / 2) :
    arcCoord t₀ t = t - t₀ - k := by
  have h0 : round (t - t₀ - k) = 0 := by
    rw [round_eq_zero_iff]
    rw [abs_lt] at h
    exact ⟨by linarith [h.1], h.2⟩
  have h1 : round (t - t₀) = k := by
    have := round_add_intCast (t - t₀ - k) k
    rw [sub_add_cancel, h0, zero_add] at this
    exact this
  rw [arcCoord, h1]

/-- The band over the curve `γ` with core height `H` whose cross-section at the parameter `t` is
the segment `s ↦ (w t * s, v t * s)` of the plane spanned by the transversal direction of the
chart `ψ` and the height: the point `(t, s)` goes to `(ψ (x, w t * s), H t + v t * s)`, where `x`
is the coordinate of `t` on the arc of `γ` in the chart, and to `(γ t, H t + v t * s)` where
`w t = 0`.  For `w = 0` and `v` constant this is `Skein.verticalBand γ H v`. -/
def chartBand {S : Type*} (γ : ℝ → S) (ψ : ℝ × ℝ → S) (t₀ : ℝ) (w v H : ℝ → ℝ) (p : ℝ × ℝ) :
    S × ℝ :=
  (if w p.1 = 0 then γ p.1 else ψ (arcCoord t₀ p.1, w p.1 * p.2), H p.1 + v p.1 * p.2)

/-- A band which is nowhere tilted is a vertical band. -/
theorem chartBand_zero {S : Type*} (γ : ℝ → S) (ψ : ℝ × ℝ → S) (t₀ r : ℝ) (h : ℝ → ℝ) :
    chartBand γ ψ t₀ (fun _ => 0) (fun _ => r) h = verticalBand γ h r := by
  funext p
  simp [chartBand, verticalBand]

/-- A tilted band over a curve of period `1`, with tilt and height of period `1`, has period `1`
in its first variable. -/
theorem chartBand_add_one {S : Type*} {γ : ℝ → S} (ψ : ℝ × ℝ → S) (t₀ : ℝ) {w v H : ℝ → ℝ}
    (hγ : Function.Periodic γ 1) (hw : Function.Periodic w 1) (hv : Function.Periodic v 1)
    (hH : Function.Periodic H 1) (t s : ℝ) :
    chartBand γ ψ t₀ w v H (t + 1, s) = chartBand γ ψ t₀ w v H (t, s) := by
  simp only [chartBand, hγ t, hw t, hv t, hH t, arcCoord_add_one]

/-- Where the tilt vanishes the band is the vertical segment over the point of the curve. -/
theorem chartBand_of_eq_zero {S : Type*} (γ : ℝ → S) (ψ : ℝ × ℝ → S) (t₀ : ℝ) {w : ℝ → ℝ}
    (v H : ℝ → ℝ) {t : ℝ} (ht : w t = 0) (s : ℝ) :
    chartBand γ ψ t₀ w v H (t, s) = (γ t, H t + v t * s) := by
  simp [chartBand, ht]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Along the arc of the chart the band is given by the chart: at a parameter `t` within `a` of
`t₀ + k` the point `(t, s)` goes to `(ψ (t - t₀ - k, w t * s), H t + v t * s)`. -/
theorem chartBand_of_abs_le {γ c : ℝ → S} {ψ : ℝ × ℝ → S} {t₀ t₁ a : ℝ}
    (hγ : Function.Periodic γ 1) (hψ : IsCrossingChart I γ c ψ t₀ t₁ a) (w v h : ℝ → ℝ) {t : ℝ}
    {k : ℤ} (hk : |t - t₀ - k| ≤ a) (s : ℝ) :
    chartBand γ ψ t₀ w v h (t, s) = (ψ (t - t₀ - k, w t * s), h t + v t * s) := by
  have hd : arcCoord t₀ t = t - t₀ - k := arcCoord_eq_of_abs_lt (lt_of_le_of_lt hk hψ.lt)
  unfold chartBand
  simp only
  split_ifs with hw
  · rw [hw, zero_mul, hψ.map_left _ hk]
    have e : t₀ + (t - t₀ - k) = t - k * 1 := by ring
    rw [e, hγ.sub_int_mul_eq k]
  · rw [hd]

/-! ### Differentials of the two local formulas -/

/-- The differential of a function of the plane of the form `(t, s) ↦ A t + B t * s`. -/
theorem hasFDerivAt_add_mul_snd {A B : ℝ → ℝ} {p : ℝ × ℝ} (hA : DifferentiableAt ℝ A p.1)
    (hB : DifferentiableAt ℝ B p.1) :
    HasFDerivAt (fun q : ℝ × ℝ => A q.1 + B q.1 * q.2)
      ((deriv A p.1 + p.2 * deriv B p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        B p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have e1 : HasFDerivAt (fun q : ℝ × ℝ => A q.1) (deriv A p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hA.hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have e2 : HasFDerivAt (fun q : ℝ × ℝ => B q.1) (deriv B p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hB.hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have e3 := e1.add (e2.mul (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)))
  refine e3.congr_fderiv ?_
  ext <;> simp

/-- The differential of `q ↦ (ψ (f q), g q)` is injective where that of `ψ` is and the
differentials of `f` and `g` have no common kernel. -/
theorem injective_mfderiv_prodMk_comp {ψ : ℝ × ℝ → S} {f : ℝ × ℝ → ℝ × ℝ} {g : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hψ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I ψ (f p)) (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ (f p)))
    (hker : ∀ z : ℝ × ℝ, fderiv ℝ f p z = 0 → fderiv ℝ g p z = 0 → z = 0) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q : ℝ × ℝ => (ψ (f q), g q)) p) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => ψ (f q)) p :=
    hψ.comp p hf.mdifferentiableAt
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) g p := hg.mdifferentiableAt
  have key : mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q : ℝ × ℝ => (ψ (f q), g q)) p = _ :=
    mfderiv_prodMk h1 h2
  have e1 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => ψ (f q)) p =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ (f p)).comp (fderiv ℝ f p) := by
    have := mfderiv_comp p hψ (hf.mdifferentiableAt : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)
    rw [mfderiv_eq_fderiv] at this
    exact this
  have e2 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) g p = fderiv ℝ g p := mfderiv_eq_fderiv
  rw [key, e1, e2]
  intro (z : ℝ × ℝ) (z' : ℝ × ℝ) hzz'
  have hz1 : mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ (f p) (fderiv ℝ f p z) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ (f p) (fderiv ℝ f p z') := congrArg Prod.fst hzz'
  have hz2 : fderiv ℝ g p z = fderiv ℝ g p z' := congrArg Prod.snd hzz'
  have hz3 : fderiv ℝ f p z = fderiv ℝ f p z' := hinj hz1
  have hz4 : z - z' = 0 :=
    hker _ (by rw [map_sub, hz3, sub_self]) (by rw [map_sub, hz2, sub_self])
  exact sub_eq_zero.1 hz4

/-- The differential of the chart formula of a tilted band is injective as soon as the
cross-section is not degenerate. -/
theorem injective_mfderiv_chartFormula {ψ : ℝ × ℝ → S} {w v h : ℝ → ℝ} (c₀ : ℝ) {p : ℝ × ℝ}
    (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ ψ)
    (hinj : ∀ q, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ q))
    (hw : DifferentiableAt ℝ w p.1) (hv : DifferentiableAt ℝ v p.1)
    (hh : DifferentiableAt ℝ h p.1) (hnz : w p.1 = 0 → v p.1 ≠ 0) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
      (fun q : ℝ × ℝ => (ψ (q.1 - c₀, w q.1 * q.2), h q.1 + v q.1 * q.2)) p) := by
  have hf1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 - c₀) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).sub_const c₀
  have hf2 := hasFDerivAt_add_mul_snd (A := fun _ => 0) (B := w) (p := p)
    (differentiableAt_const _) hw
  simp only [zero_add] at hf2
  have hf := hf1.prodMk hf2
  have hg := hasFDerivAt_add_mul_snd (p := p) hh hv
  refine injective_mfderiv_prodMk_comp (f := fun q : ℝ × ℝ => (q.1 - c₀, w q.1 * q.2))
    (hψ.mdifferentiableAt (by simp)) hf.differentiableAt hg.differentiableAt (hinj _) ?_
  intro z hz1 hz2
  rw [hf.fderiv] at hz1
  rw [hg.fderiv] at hz2
  have h1 : z.1 = 0 := by simpa using congrArg Prod.fst hz1
  have h2 : w p.1 * z.2 = 0 := by simpa [h1] using congrArg Prod.snd hz1
  have h3 : v p.1 * z.2 = 0 := by simpa [h1] using hz2
  have h4 : z.2 = 0 := by
    by_cases hw0 : w p.1 = 0
    · exact (mul_eq_zero.1 h3).resolve_left (hnz hw0)
    · exact (mul_eq_zero.1 h2).resolve_left hw0
  exact Prod.ext h1 h4

/-- The differential of `q ↦ (γ q.1, h q.1 + v q.1 * q.2)` is injective where the curve `γ` is
immersed and `v` does not vanish. -/
theorem injective_mfderiv_curveFormula {γ : ℝ → S} {v h : ℝ → ℝ} {p : ℝ × ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ p.1) (hp : mfderiv 𝓘(ℝ, ℝ) I γ p.1 ≠ 0)
    (hv : DifferentiableAt ℝ v p.1) (hh : DifferentiableAt ℝ h p.1) (hnz : v p.1 ≠ 0) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
      (fun q : ℝ × ℝ => (γ q.1, h q.1 + v q.1 * q.2)) p) := by
  have hfst : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) p :=
    (contMDiff_iff_contDiff.2 contDiff_fst).mdifferentiableAt (n := ∞) (by simp)
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => γ q.1) p := hγ.comp p hfst
  have hg := hasFDerivAt_add_mul_snd (p := p) hh hv
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ => h q.1 + v q.1 * q.2) p :=
    hg.differentiableAt.mdifferentiableAt
  have key : mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
      (fun q : ℝ × ℝ => (γ q.1, h q.1 + v q.1 * q.2)) p = _ := mfderiv_prodMk h1 h2
  have e1 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => γ q.1) p =
      (mfderiv 𝓘(ℝ, ℝ) I γ p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    have := mfderiv_comp p hγ hfst
    rw [mfderiv_eq_fderiv, fderiv_fst] at this
    exact this
  have e2 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ => h q.1 + v q.1 * q.2) p =
      (deriv h p.1 + p.2 * deriv v p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        v p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    exact hg.fderiv
  rw [key, e1, e2]
  exact injective_prod_comp_fst_add_smul_snd (E' := E) hp _ hnz

/-! ### Crossing charts -/

/-- A crossing chart of `γ` and `c` with its two coordinates exchanged is a crossing chart of
`c` and `γ`. -/
theorem IsCrossingChart.swap {γ c : ℝ → S} {ψ : ℝ × ℝ → S} {t₀ t₁ a : ℝ}
    (hψ : IsCrossingChart I γ c ψ t₀ t₁ a) : IsCrossingChart I c γ (ψ ∘ Prod.swap) t₁ t₀ a where
  pos := hψ.pos
  lt := hψ.lt
  contMDiff := hψ.contMDiff.comp (contMDiff_iff_contDiff.2 (contDiff_snd.prodMk contDiff_fst))
  mfderiv_injective p := by
    let Λ : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have hΛ : ∀ q : ℝ × ℝ, Λ q = q.swap := fun q => rfl
    have hfun : ψ ∘ Prod.swap = fun q : ℝ × ℝ => ψ (Λ q) := rfl
    have e1 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => ψ (Λ q)) p =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ (Λ p)).comp Λ := by
      have := mfderiv_comp p
        (hψ.contMDiff.mdifferentiableAt (by simp) : MDifferentiableAt _ _ ψ (Λ p))
        (Λ.differentiableAt.mdifferentiableAt : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Λ p)
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at this
      exact this
    rw [hfun, e1]
    intro (z : ℝ × ℝ) (z' : ℝ × ℝ) hzz'
    have h1 : Λ z = Λ z' := hψ.mfderiv_injective (Λ p) hzz'
    rw [hΛ, hΛ] at h1
    exact Prod.swap_injective h1
  injective := hψ.injective.comp Prod.swap_injective
  isInteriorPoint p := hψ.isInteriorPoint _
  map_left x hx := hψ.map_right x hx
  map_right y hy := hψ.map_left y hy
  left_mem t ht := by
    obtain ⟨q, hq, he⟩ := ht
    exact hψ.right_mem t ⟨q.swap, ⟨hq.2, hq.1⟩, he⟩
  right_mem t ht := by
    obtain ⟨q, hq, he⟩ := ht
    exact hψ.left_mem t ⟨q.swap, ⟨hq.2, hq.1⟩, he⟩

/-- A function of period `1` is invariant under integer translations. -/
theorem apply_add_intCast_of_periodic {α : Type*} {f : ℝ → α} (hf : Function.Periodic f 1)
    (t : ℝ) (k : ℤ) : f (t + k) = f t := by
  simpa using hf.int_mul k t

/-! ### One tilted band -/

section One

variable {γ c : ℝ → S} {ψ : ℝ × ℝ → S} {t₀ t₁ a : ℝ}

/-- Off the arcs of the chart the tilt vanishes: there the band is vertical. -/
theorem chartBand_of_forall_lt (hψ : IsCrossingChart I γ c ψ t₀ t₁ a) {w : ℝ → ℝ} (v h : ℝ → ℝ)
    (hsupp : ∀ t, (∀ k : ℤ, 3 * a / 4 < |t - t₀ - k|) → w t = 0) {t : ℝ}
    (ht : ∀ k : ℤ, a < |t - t₀ - k|) (s : ℝ) :
    chartBand γ ψ t₀ w v h (t, s) = (γ t, h t + v t * s) :=
  chartBand_of_eq_zero γ ψ t₀ v h (hsupp t fun k => by linarith [ht k, hψ.pos]) s

/-- A family of tilted bands over one curve whose tilts, cross-sections and heights depend
smoothly on a parameter `u`, the tilts being supported on the arcs of the chart, is jointly
smooth in `u` and the point of the plane. -/
theorem contMDiff_chartBand_family (hγ : IsLoop I γ)
    (hψ : IsCrossingChart I γ c ψ t₀ t₁ a) {w v h : ℝ → ℝ → ℝ}
    (hw : ContDiff ℝ ∞ fun q : ℝ × ℝ => w q.1 q.2) (hv : ContDiff ℝ ∞ fun q : ℝ × ℝ => v q.1 q.2)
    (hh : ContDiff ℝ ∞ fun q : ℝ × ℝ => h q.1 q.2)
    (hsupp : ∀ u t, (∀ k : ℤ, 3 * a / 4 < |t - t₀ - k|) → w u t = 0) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ × ℝ => chartBand γ ψ t₀ (w q.1) (v q.1) (h q.1) q.2 := by
  have hproj : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1) := by fun_prop
  have hw3 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => w q.1 q.2.1 := hw.comp hproj
  have hv3 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => v q.1 q.2.1 := hv.comp hproj
  have hh3 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => h q.1 q.2.1 := hh.comp hproj
  have hs3 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := by fun_prop
  have hsnd : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => h q.1 q.2.1 + v q.1 q.2.1 * q.2.2 :=
    hh3.add (hv3.mul hs3)
  intro q
  by_cases hq : ∃ k : ℤ, |q.2.1 - t₀ - k| < a
  · obtain ⟨k, hk⟩ := hq
    have hev : (fun q : ℝ × ℝ × ℝ => chartBand γ ψ t₀ (w q.1) (v q.1) (h q.1) q.2) =ᶠ[𝓝 q]
        fun q => (ψ (q.2.1 - t₀ - k, w q.1 q.2.1 * q.2.2), h q.1 q.2.1 + v q.1 q.2.1 * q.2.2) := by
      have hopen : IsOpen {q : ℝ × ℝ × ℝ | |q.2.1 - t₀ - k| < a} :=
        isOpen_lt (by fun_prop) continuous_const
      filter_upwards [hopen.mem_nhds hk] with q' hq'
      exact chartBand_of_abs_le hγ.periodic hψ _ _ _ (le_of_lt hq') _
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.2.1 - t₀ - k, w q.1 q.2.1 * q.2.2) :=
      ((contDiff_fst.comp contDiff_snd).sub contDiff_const |>.sub contDiff_const).prodMk
        (hw3.mul hs3)
    exact (ContMDiff.prodMk (hψ.contMDiff.comp (contMDiff_iff_contDiff.2 hf))
      (contMDiff_iff_contDiff.2 hsnd)).contMDiffAt
  · rw [not_exists] at hq
    have hev : (fun q : ℝ × ℝ × ℝ => chartBand γ ψ t₀ (w q.1) (v q.1) (h q.1) q.2) =ᶠ[𝓝 q]
        fun q => (γ q.2.1, h q.1 q.2.1 + v q.1 q.2.1 * q.2.2) := by
      have hopen : IsOpen {q' : ℝ × ℝ × ℝ | |q'.2.1 - q.2.1| < a / 8} :=
        isOpen_lt (by fun_prop) continuous_const
      have hmem : q ∈ {q' : ℝ × ℝ × ℝ | |q'.2.1 - q.2.1| < a / 8} := by
        simp only [mem_ofPred_eq, sub_self, abs_zero]
        linarith [hψ.pos]
      filter_upwards [hopen.mem_nhds hmem] with q' hq'
      refine chartBand_of_eq_zero γ ψ t₀ _ _ (hsupp _ _ fun k => ?_) _
      have h1 := not_lt.1 (hq k)
      have h2 := abs_sub_abs_le_abs_sub (q.2.1 - t₀ - k) (q'.2.1 - t₀ - k)
      have h3 : q.2.1 - t₀ - k - (q'.2.1 - t₀ - k) = -(q'.2.1 - q.2.1) := by ring
      rw [h3, abs_neg] at h2
      have h4 : |q'.2.1 - q.2.1| < a / 8 := hq'
      linarith [hψ.pos]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    exact (ContMDiff.prodMk
      (hγ.contMDiff.comp (contMDiff_iff_contDiff.2 (contDiff_fst.comp contDiff_snd)))
      (contMDiff_iff_contDiff.2 hsnd)).contMDiffAt

/-- A tilted band over a simple closed curve, with smooth tilt, cross-section and height, the
tilt supported on the arcs of the chart, is smooth. -/
theorem contMDiff_chartBand (hγ : IsLoop I γ) (hψ : IsCrossingChart I γ c ψ t₀ t₁ a)
    {w v h : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hv : ContDiff ℝ ∞ v) (hh : ContDiff ℝ ∞ h)
    (hsupp : ∀ t, (∀ k : ℤ, 3 * a / 4 < |t - t₀ - k|) → w t = 0) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (chartBand γ ψ t₀ w v h) :=
  (contMDiff_chartBand_family hγ hψ (w := fun _ => w) (v := fun _ => v) (h := fun _ => h)
    (hw.comp contDiff_snd) (hv.comp contDiff_snd) (hh.comp contDiff_snd) fun _ => hsupp).comp
    (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id) :
      ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun p : ℝ × ℝ => ((0 : ℝ), p))

/-- The differential of a tilted band is injective everywhere, as soon as no cross-section is
degenerate. -/
theorem injective_mfderiv_chartBand (hγ : IsLoop I γ) (hψ : IsCrossingChart I γ c ψ t₀ t₁ a)
    {w v h : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hv : ContDiff ℝ ∞ v) (hh : ContDiff ℝ ∞ h)
    (hsupp : ∀ t, (∀ k : ℤ, 3 * a / 4 < |t - t₀ - k|) → w t = 0)
    (hnz : ∀ t, w t = 0 → v t ≠ 0) (p : ℝ × ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (chartBand γ ψ t₀ w v h) p) := by
  have hwd : DifferentiableAt ℝ w p.1 := hw.differentiable (by simp) _
  have hvd : DifferentiableAt ℝ v p.1 := hv.differentiable (by simp) _
  have hhd : DifferentiableAt ℝ h p.1 := hh.differentiable (by simp) _
  by_cases hp : ∃ k : ℤ, |p.1 - t₀ - k| < a
  · obtain ⟨k, hk⟩ := hp
    have hev : chartBand γ ψ t₀ w v h =ᶠ[𝓝 p]
        fun q : ℝ × ℝ => (ψ (q.1 - (t₀ + k), w q.1 * q.2), h q.1 + v q.1 * q.2) := by
      have hopen : IsOpen {q : ℝ × ℝ | |q.1 - t₀ - k| < a} :=
        isOpen_lt (by fun_prop) continuous_const
      filter_upwards [hopen.mem_nhds hk] with q hq
      rw [← sub_sub]
      exact chartBand_of_abs_le hγ.periodic hψ _ _ _ (le_of_lt hq) _
    rw [hev.mfderiv_eq]
    exact injective_mfderiv_chartFormula (t₀ + k) hψ.contMDiff hψ.mfderiv_injective hwd hvd hhd
      (hnz p.1)
  · rw [not_exists] at hp
    have hw0 : ∀ q : ℝ × ℝ, |q.1 - p.1| < a / 8 → w q.1 = 0 := by
      intro q hq
      refine hsupp _ fun k => ?_
      have h1 := not_lt.1 (hp k)
      have h2 := abs_sub_abs_le_abs_sub (p.1 - t₀ - k) (q.1 - t₀ - k)
      have h3 : p.1 - t₀ - k - (q.1 - t₀ - k) = -(q.1 - p.1) := by ring
      rw [h3, abs_neg] at h2
      linarith [hψ.pos]
    have hev : chartBand γ ψ t₀ w v h =ᶠ[𝓝 p]
        fun q : ℝ × ℝ => (γ q.1, h q.1 + v q.1 * q.2) := by
      have hopen : IsOpen {q : ℝ × ℝ | |q.1 - p.1| < a / 8} :=
        isOpen_lt (by fun_prop) continuous_const
      have hmem : p ∈ {q : ℝ × ℝ | |q.1 - p.1| < a / 8} := by
        simp only [mem_ofPred_eq, sub_self, abs_zero]
        linarith [hψ.pos]
      filter_upwards [hopen.mem_nhds hmem] with q hq
      exact chartBand_of_eq_zero γ ψ t₀ _ _ (hw0 q hq) _
    rw [hev.mfderiv_eq]
    have hp0 : w p.1 = 0 := hw0 p (by simp only [sub_self, abs_zero]; linarith [hψ.pos])
    exact injective_mfderiv_curveFormula (hγ.contMDiff.mdifferentiableAt (by simp))
      (hγ.mfderiv_ne_zero p.1) hvd hhd (hnz p.1 hp0)

/-- Along the arc of the chart, the points of a tilted band lie over the image of the square of
the chart. -/
theorem fst_chartBand_mem_image (hγ : IsLoop I γ) (hψ : IsCrossingChart I γ c ψ t₀ t₁ a)
    {w : ℝ → ℝ} (v h : ℝ → ℝ) (hbd : ∀ t, |w t| ≤ a) {t : ℝ} {k : ℤ} (hk : |t - t₀ - k| ≤ a)
    {s : ℝ} (hs : |s| ≤ 1) :
    (chartBand γ ψ t₀ w v h (t, s)).1 ∈ ψ '' (Icc (-a) a ×ˢ Icc (-a) a) := by
  rw [chartBand_of_abs_le hγ.periodic hψ w v h hk s]
  refine ⟨(t - t₀ - k, w t * s), ⟨abs_le.1 hk, abs_le.1 ?_⟩, rfl⟩
  rw [abs_mul]
  exact (mul_le_mul (hbd t) hs (abs_nonneg _) hψ.pos.le).trans (mul_one a).le

/-- Two points of the strip `ℝ × [-1, 1]` with the same image under a tilted band have the same
second parameter, and their first parameters differ by an integer. -/
theorem chartBand_eq_imp (hγ : IsLoop I γ) (hψ : IsCrossingChart I γ c ψ t₀ t₁ a)
    {w v h : ℝ → ℝ} (hwp : Function.Periodic w 1) (hvp : Function.Periodic v 1)
    (hhp : Function.Periodic h 1)
    (hsupp : ∀ t, (∀ k : ℤ, 3 * a / 4 < |t - t₀ - k|) → w t = 0) (hbd : ∀ t, |w t| ≤ a)
    (hnz : ∀ t, w t = 0 → v t ≠ 0) {t s t' s' : ℝ} (hs : |s| ≤ 1) (hs' : |s'| ≤ 1)
    (heq : chartBand γ ψ t₀ w v h (t, s) = chartBand γ ψ t₀ w v h (t', s')) :
    s = s' ∧ ∃ k : ℤ, t' = t + k := by
  -- the conclusion from `t' = t + m`
  have key : ∀ m : ℤ, t' = t + m → s = s' ∧ ∃ k : ℤ, t' = t + k := by
    intro m hm
    refine ⟨?_, m, hm⟩
    have e := heq
    rw [hm] at e
    by_cases hw0 : w t = 0
    · have hw0' : w (t + m) = 0 := by rw [apply_add_intCast_of_periodic hwp]; exact hw0
      rw [chartBand_of_eq_zero γ ψ t₀ v h hw0, chartBand_of_eq_zero γ ψ t₀ v h hw0'] at e
      have e2 : h t + v t * s = h (t + m) + v (t + m) * s' := congrArg Prod.snd e
      rw [apply_add_intCast_of_periodic hhp, apply_add_intCast_of_periodic hvp] at e2
      exact mul_left_cancel₀ (hnz t hw0) (add_left_cancel e2)
    · by_cases ht : ∃ k : ℤ, |t - t₀ - k| ≤ a
      · obtain ⟨k, hk⟩ := ht
        have hk' : |t + m - t₀ - (k + m : ℤ)| ≤ a := by
          have : t + m - t₀ - ((k + m : ℤ) : ℝ) = t - t₀ - k := by push_cast; ring
          rw [this]
          exact hk
        rw [chartBand_of_abs_le hγ.periodic hψ w v h hk,
          chartBand_of_abs_le hγ.periodic hψ w v h hk'] at e
        have e1 := congrArg Prod.snd (hψ.injective (congrArg Prod.fst e))
        simp only at e1
        rw [apply_add_intCast_of_periodic hwp] at e1
        exact mul_left_cancel₀ hw0 e1
      · rw [not_exists] at ht
        exact absurd (hsupp t fun k => by linarith [not_le.1 (ht k), hψ.pos]) hw0
  by_cases ht : ∃ k : ℤ, |t - t₀ - k| ≤ a
  · obtain ⟨k, hk⟩ := ht
    have hmem := fst_chartBand_mem_image hγ hψ v h hbd hk hs
    by_cases ht' : ∃ k' : ℤ, |t' - t₀ - k'| ≤ a
    · obtain ⟨k', hk'⟩ := ht'
      have e := heq
      rw [chartBand_of_abs_le hγ.periodic hψ w v h hk,
        chartBand_of_abs_le hγ.periodic hψ w v h hk'] at e
      have e1 := congrArg Prod.fst (hψ.injective (congrArg Prod.fst e))
      simp only at e1
      refine key (k' - k) ?_
      push_cast
      linarith
    · rw [not_exists] at ht'
      exfalso
      rw [heq, chartBand_of_forall_lt hψ v h hsupp fun k => not_le.1 (ht' k)] at hmem
      obtain ⟨k', hk'⟩ := hψ.left_mem t' hmem
      exact ht' k' hk'
  · rw [not_exists] at ht
    have hout := chartBand_of_forall_lt hψ v h hsupp (fun k => not_le.1 (ht k)) s
    by_cases ht' : ∃ k' : ℤ, |t' - t₀ - k'| ≤ a
    · obtain ⟨k', hk'⟩ := ht'
      exfalso
      have hmem := fst_chartBand_mem_image hγ hψ v h hbd hk' hs'
      rw [← heq, hout] at hmem
      obtain ⟨k, hk⟩ := hψ.left_mem t hmem
      exact ht k hk
    · rw [not_exists] at ht'
      have e := heq
      rw [hout, chartBand_of_forall_lt hψ v h hsupp fun k => not_le.1 (ht' k)] at e
      obtain ⟨m, hm⟩ := hγ.eq_add_int t t' (congrArg Prod.fst e)
      exact key m hm

/-- The points of a tilted band over a simple closed curve in the interior of the surface are
interior points of the thickened surface. -/
theorem isInteriorPoint_chartBand (hγ : IsLoop I γ) (hψ : IsCrossingChart I γ c ψ t₀ t₁ a)
    (w v h : ℝ → ℝ) (p : ℝ × ℝ) :
    (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (chartBand γ ψ t₀ w v h p) := by
  rw [isInteriorPoint_prod_real_iff]
  unfold chartBand
  simp only
  split_ifs
  · exact hγ.isInteriorPoint _
  · exact hψ.isInteriorPoint _

end One

/-! ### Two tilted bands over two curves which cross in the chart -/

section Pair

variable {γ c : ℝ → S} {ψ : ℝ × ℝ → S} {t₀ t₁ a : ℝ}

/-- A point of a tilted band over `γ` and a point of a tilted band over `c` are different, when
the two bands are apart over the common points of the chart and at the crossings of the two
curves outside the chart. -/
theorem chartBand_ne_chartBand_swap (hγ : IsLoop I γ) (hc : IsLoop I c)
    (hψ : IsCrossingChart I γ c ψ t₀ t₁ a) {w v h w' v' g : ℝ → ℝ}
    (hwp : Function.Periodic w 1) (hvp : Function.Periodic v 1) (hhp : Function.Periodic h 1)
    (hwp' : Function.Periodic w' 1) (hvp' : Function.Periodic v' 1) (hgp : Function.Periodic g 1)
    (hsupp : ∀ t, (∀ k : ℤ, 3 * a / 4 < |t - t₀ - k|) → w t = 0)
    (hsupp' : ∀ t, (∀ k : ℤ, 3 * a / 4 < |t - t₁ - k|) → w' t = 0)
    (hbd : ∀ t, |w t| ≤ a) (hbd' : ∀ t, |w' t| ≤ a)
    (hin : ∀ x y s s', |x| ≤ a → |y| ≤ a → |s| ≤ 1 → |s'| ≤ 1 → x = w' (t₁ + y) * s' →
      y = w (t₀ + x) * s → h (t₀ + x) + v (t₀ + x) * s ≠ g (t₁ + y) + v' (t₁ + y) * s')
    (hout : ∀ t t', γ t = c t' → (∀ k : ℤ, a < |t - t₀ - k|) → |v t| + |v' t'| < |h t - g t'|)
    {t s t' s' : ℝ} (hs : |s| ≤ 1) (hs' : |s'| ≤ 1) :
    chartBand γ ψ t₀ w v h (t, s) ≠ chartBand c (ψ ∘ Prod.swap) t₁ w' v' g (t', s') := by
  intro heq
  have hψ' := hψ.swap
  by_cases ht : ∃ k : ℤ, |t - t₀ - k| ≤ a
  · obtain ⟨k, hk⟩ := ht
    by_cases ht' : ∃ k' : ℤ, |t' - t₁ - k'| ≤ a
    · obtain ⟨k', hk'⟩ := ht'
      have e := heq
      rw [chartBand_of_abs_le hγ.periodic hψ w v h hk,
        chartBand_of_abs_le hc.periodic hψ' w' v' g hk'] at e
      have e1 : (t - t₀ - k, w t * s) = (w' t' * s', t' - t₁ - k') :=
        hψ.injective (congrArg Prod.fst e)
      have ex : t - t₀ - k = w' t' * s' := congrArg Prod.fst e1
      have ey : w t * s = t' - t₁ - k' := congrArg Prod.snd e1
      have e2 : h t + v t * s = g t' + v' t' * s' := congrArg Prod.snd e
      obtain ⟨x, hx⟩ : ∃ x : ℝ, x = t - t₀ - k := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = t' - t₁ - k' := ⟨_, rfl⟩
      have et : t = t₀ + x + k := by rw [hx]; ring
      have et' : t' = t₁ + y + k' := by rw [hy]; ring
      rw [← hx] at hk ex
      rw [← hy] at hk' ey
      rw [et'] at ex
      rw [et] at ey
      rw [et, et'] at e2
      simp only [apply_add_intCast_of_periodic hwp, apply_add_intCast_of_periodic hvp,
        apply_add_intCast_of_periodic hhp, apply_add_intCast_of_periodic hwp',
        apply_add_intCast_of_periodic hvp', apply_add_intCast_of_periodic hgp] at ex ey e2
      exact hin x y s s' hk hk' hs hs' ex ey.symm e2
    · rw [not_exists] at ht'
      have hmem := fst_chartBand_mem_image hγ hψ v h hbd hk hs
      rw [heq, chartBand_of_forall_lt hψ' v' g hsupp' fun k => not_le.1 (ht' k)] at hmem
      obtain ⟨k', hk'⟩ := hψ.right_mem t' hmem
      exact ht' k' hk'
  · rw [not_exists] at ht
    have hout1 := chartBand_of_forall_lt hψ v h hsupp (fun k => not_le.1 (ht k)) s
    by_cases ht' : ∃ k' : ℤ, |t' - t₁ - k'| ≤ a
    · obtain ⟨k', hk'⟩ := ht'
      have hmem := fst_chartBand_mem_image hc hψ' v' g hbd' hk' hs'
      rw [← heq, hout1] at hmem
      obtain ⟨k, hk⟩ := hψ'.right_mem t hmem
      exact ht k hk
    · rw [not_exists] at ht'
      have e := heq
      rw [hout1, chartBand_of_forall_lt hψ' v' g hsupp' fun k => not_le.1 (ht' k)] at e
      have e1 : γ t = c t' := congrArg Prod.fst e
      have e2 : h t + v t * s = g t' + v' t' * s' := congrArg Prod.snd e
      have h3 := hout t t' e1 fun k => not_le.1 (ht k)
      have h4 : h t - g t' = v' t' * s' - v t * s := by linarith
      rw [h4] at h3
      have h5 : |v' t' * s' - v t * s| ≤ |v' t'| + |v t| := by
        calc |v' t' * s' - v t * s| ≤ |v' t' * s'| + |v t * s| := abs_sub _ _
          _ ≤ |v' t'| + |v t| := by
            rw [abs_mul, abs_mul]
            exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hs')
              (mul_le_of_le_one_right (abs_nonneg _) hs)
      linarith

/-- **Two tilted bands form a family of bands.**  Let `γ` and `c` be simple closed curves with a
crossing chart `ψ`.  The bands over `γ` and over `c` tilted inside the chart, with smooth tilts,
cross-sections and heights of period `1`, form a family of bands of the thickened surface,
provided that: the tilts `w`, `w'` vanish at the parameters which are not within `3 a / 4` of the
crossing and are bounded by `a`; no cross-section is degenerate (`v ≠ 0` where `w = 0`); the two
bands are apart over the common points of the chart (`hin`, in the coordinates `x`, `y` of the
chart); and at the crossings of the two curves outside the chart the heights differ by more than
the sum of the half-heights (`hout`). -/
theorem isBandFamily_chartBand_pair (hγ : IsLoop I γ) (hc : IsLoop I c)
    (hψ : IsCrossingChart I γ c ψ t₀ t₁ a) {w v h w' v' g : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hv : ContDiff ℝ ∞ v) (hh : ContDiff ℝ ∞ h)
    (hw' : ContDiff ℝ ∞ w') (hv' : ContDiff ℝ ∞ v') (hg : ContDiff ℝ ∞ g)
    (hwp : Function.Periodic w 1) (hvp : Function.Periodic v 1) (hhp : Function.Periodic h 1)
    (hwp' : Function.Periodic w' 1) (hvp' : Function.Periodic v' 1) (hgp : Function.Periodic g 1)
    (hsupp : ∀ t, (∀ k : ℤ, 3 * a / 4 < |t - t₀ - k|) → w t = 0)
    (hsupp' : ∀ t, (∀ k : ℤ, 3 * a / 4 < |t - t₁ - k|) → w' t = 0)
    (hbd : ∀ t, |w t| ≤ a) (hbd' : ∀ t, |w' t| ≤ a)
    (hnz : ∀ t, w t = 0 → v t ≠ 0) (hnz' : ∀ t, w' t = 0 → v' t ≠ 0)
    (hin : ∀ x y s s', |x| ≤ a → |y| ≤ a → |s| ≤ 1 → |s'| ≤ 1 → x = w' (t₁ + y) * s' →
      y = w (t₀ + x) * s → h (t₀ + x) + v (t₀ + x) * s ≠ g (t₁ + y) + v' (t₁ + y) * s')
    (hout : ∀ t t', γ t = c t' → (∀ k : ℤ, a < |t - t₀ - k|) →
      |v t| + |v' t'| < |h t - g t'|) :
    IsBandFamily (I.prod 𝓘(ℝ, ℝ))
      ![chartBand γ ψ t₀ w v h, chartBand c (ψ ∘ Prod.swap) t₁ w' v' g] := by
  have hψ' := hψ.swap
  have hne : ∀ {t s t' s' : ℝ}, |s| ≤ 1 → |s'| ≤ 1 →
      chartBand γ ψ t₀ w v h (t, s) ≠ chartBand c (ψ ∘ Prod.swap) t₁ w' v' g (t', s') :=
    fun hs hs' => chartBand_ne_chartBand_swap hγ hc hψ hwp hvp hhp hwp' hvp' hgp hsupp hsupp' hbd
      hbd' hin hout hs hs'
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t _ => ?_,
    fun i j s t s' t' ht ht' heq => ?_, fun i s t _ => ?_⟩
  · fin_cases i
    · exact contMDiff_chartBand hγ hψ hw hv hh hsupp
    · exact contMDiff_chartBand hc hψ' hw' hv' hg hsupp'
  · fin_cases i
    · exact chartBand_add_one ψ t₀ hγ.periodic hwp hvp hhp s t
    · exact chartBand_add_one (ψ ∘ Prod.swap) t₁ hc.periodic hwp' hvp' hgp s t
  · fin_cases i
    · exact injective_mfderiv_chartBand hγ hψ hw hv hh hsupp hnz (s, t)
    · exact injective_mfderiv_chartBand hc hψ' hw' hv' hg hsupp' hnz' (s, t)
  · fin_cases i <;> fin_cases j
    · obtain ⟨h1, h2⟩ := chartBand_eq_imp hγ hψ hwp hvp hhp hsupp hbd hnz ht ht' heq
      exact ⟨rfl, h1, h2⟩
    · exact absurd heq (hne ht ht')
    · exact absurd heq.symm (hne ht' ht)
    · obtain ⟨h1, h2⟩ := chartBand_eq_imp hc hψ' hwp' hvp' hgp hsupp' hbd' hnz' ht ht' heq
      exact ⟨rfl, h1, h2⟩
  · fin_cases i
    · exact isInteriorPoint_chartBand hγ hψ w v h (s, t)
    · exact isInteriorPoint_chartBand hc hψ' w' v' g (s, t)

end Pair

/-! ### Threading along a family of pairs of tilted bands -/

section Thread

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {γ c : ℝ → S} {ψ : ℝ × ℝ → S} {t₀ t₁ a : ℝ}

/-- **Threading along tilted bands is constant in families.**  Let `γ` and `c` be simple closed
curves with a crossing chart `ψ`, and let the tilts `w u`, `w' u`, the cross-sections `v u`,
`v' u` and the heights `h u`, `g u` of the two tilted bands depend smoothly on `u`.  If for every
`u` in `[0, 1]` the two bands satisfy the conditions of `Skein.KCF.isBandFamily_chartBand_pair`,
threading polynomials along the pair of bands at `u = 0` and at `u = 1` gives the same element of
the skein module of the thickened surface. -/
theorem thread_chartBand_eq_of_family [T2Space S] (o : Manifold.Orientation I S) {R : Type*}
    [CommRing R]
    (A : Rˣ) (hγ : IsLoop I γ) (hc : IsLoop I c) (hψ : IsCrossingChart I γ c ψ t₀ t₁ a)
    {w v h w' v' g : ℝ → ℝ → ℝ}
    (hw : ContDiff ℝ ∞ fun q : ℝ × ℝ => w q.1 q.2) (hv : ContDiff ℝ ∞ fun q : ℝ × ℝ => v q.1 q.2)
    (hh : ContDiff ℝ ∞ fun q : ℝ × ℝ => h q.1 q.2)
    (hw' : ContDiff ℝ ∞ fun q : ℝ × ℝ => w' q.1 q.2)
    (hv' : ContDiff ℝ ∞ fun q : ℝ × ℝ => v' q.1 q.2)
    (hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => g q.1 q.2)
    (hwp : ∀ u, Function.Periodic (w u) 1) (hvp : ∀ u, Function.Periodic (v u) 1)
    (hhp : ∀ u, Function.Periodic (h u) 1) (hwp' : ∀ u, Function.Periodic (w' u) 1)
    (hvp' : ∀ u, Function.Periodic (v' u) 1) (hgp : ∀ u, Function.Periodic (g u) 1)
    (hsupp : ∀ u t, (∀ k : ℤ, 3 * a / 4 < |t - t₀ - k|) → w u t = 0)
    (hsupp' : ∀ u t, (∀ k : ℤ, 3 * a / 4 < |t - t₁ - k|) → w' u t = 0)
    (hbd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, |w u t| ≤ a) (hbd' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, |w' u t| ≤ a)
    (hnz : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, w u t = 0 → v u t ≠ 0)
    (hnz' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, w' u t = 0 → v' u t ≠ 0)
    (hin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x y s s', |x| ≤ a → |y| ≤ a → |s| ≤ 1 → |s'| ≤ 1 →
      x = w' u (t₁ + y) * s' → y = w u (t₀ + x) * s →
      h u (t₀ + x) + v u (t₀ + x) * s ≠ g u (t₁ + y) + v' u (t₁ + y) * s')
    (hout : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t t', γ t = c t' → (∀ k : ℤ, a < |t - t₀ - k|) →
      |v u t| + |v' u t'| < |h u t - g u t'|) (P : Fin 2 → R[X]) :
    threadFamily (thickenedOrientation o) A P
        ![chartBand γ ψ t₀ (w 0) (v 0) (h 0), chartBand c (ψ ∘ Prod.swap) t₁ (w' 0) (v' 0) (g 0)] =
      threadFamily (thickenedOrientation o) A P
        ![chartBand γ ψ t₀ (w 1) (v 1) (h 1),
          chartBand c (ψ ∘ Prod.swap) t₁ (w' 1) (v' 1) (g 1)] := by
  have hι : ∀ u : ℝ, ContDiff ℝ ∞ fun t : ℝ => (u, t) := fun u =>
    contDiff_const.prodMk contDiff_id
  refine thread_eq_of_family (thickenedOrientation o) A
    (B := fun u => ![chartBand γ ψ t₀ (w u) (v u) (h u),
      chartBand c (ψ ∘ Prod.swap) t₁ (w' u) (v' u) (g u)]) (fun i => ?_) (fun u hu => ?_) P
  · fin_cases i
    · exact contMDiff_chartBand_family hγ hψ hw hv hh hsupp
    · exact contMDiff_chartBand_family hc hψ.swap hw' hv' hg hsupp'
  · exact isBandFamily_chartBand_pair hγ hc hψ (hw.comp (hι u)) (hv.comp (hι u))
      (hh.comp (hι u)) (hw'.comp (hι u)) (hv'.comp (hι u)) (hg.comp (hι u)) (hwp u) (hvp u)
      (hhp u) (hwp' u) (hvp' u) (hgp u) (hsupp u) (hsupp' u) (hbd u hu) (hbd' u hu) (hnz u hu)
      (hnz' u hu) (hin u hu) (hout u hu)

end Thread

end Skein.KCF
