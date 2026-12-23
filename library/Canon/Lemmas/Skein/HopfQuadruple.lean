/-
The Hopf link of the torus chart with the other strand on top.
-/
import Canon.Lemmas.Skein.HopfTriple

/-!
# The fourth link of the Hopf quadruple

`Canon.Lemmas.Skein.HopfTriple` gives three framed links of `ℝ³` in the periodic chart of a
thickened torus: the link `L₊` made of a meridian band and an equator band which cross once, the
meridian passing outside, and its two smoothings.  Here is the link `L₋` with the same two bands
and the equator passing outside: before the chart, its bands are the bands of `L₊` with the first
two coordinates exchanged.  The chart has the same fibres before and after this exchange, so the
facts about `L₋` follow from those about `L₊`.

## Main definitions and results

* `Skein.HopfTriple.swap`: the exchange of the first two coordinates of `ℝ³`.
* `Skein.HopfTriple.minusBands`, `Skein.HopfTriple.minusLink`: the bands of `L₋` and the link.
* `Skein.HopfTriple.bandSet_minusBands_inter`: inside the image of the cube `[-3, 3]³` the link
  `L₋` is the image of the crossing with the other strand on top.
* `Skein.HopfTriple.bandSet_plusBands_diff_eq_minusBands`: outside it `L₋` agrees with `L₊`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.HopfTriple

open Skein.TorusChart

/-- The exchange of the first two coordinates of `ℝ³`. -/
def swap : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 1)).toContinuousLinearEquiv

@[simp] theorem swap_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : swap p 0 = p 1 := by
  simp [swap, LinearIsometryEquiv.piLpCongrLeft_apply]

@[simp] theorem swap_apply_one (p : EuclideanSpace ℝ (Fin 3)) : swap p 1 = p 0 := by
  simp [swap, LinearIsometryEquiv.piLpCongrLeft_apply]

@[simp] theorem swap_apply_two (p : EuclideanSpace ℝ (Fin 3)) : swap p 2 = p 2 := by
  simp [swap, LinearIsometryEquiv.piLpCongrLeft_apply]
  rfl

@[simp] theorem swap_swap (p : EuclideanSpace ℝ (Fin 3)) : swap (swap p) = p := by
  ext k
  fin_cases k <;> simp

/-- The chart has the same fibres before and after the exchange of the first two coordinates. -/
theorem torusChart_swap_eq_iff {p q : EuclideanSpace ℝ (Fin 3)} :
    torusChart (swap p) = torusChart (swap q) ↔ torusChart p = torusChart q := by
  rw [torusChart_eq_iff, torusChart_eq_iff]
  simp only [swap_apply_zero, swap_apply_one, swap_apply_two]
  tauto

/-- The two bands of the link `L₋` before the chart: the bands of `L₊` with the first two
coordinates exchanged.  The first runs along the second coordinate axis at height `hillP`, the
second along the first coordinate axis at height `-hillP`. -/
def minusCores : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun i => swap ∘ plusCores i

/-- The two bands of the link `L₋`: the meridian band and the equator band of `L₊`, with the
equator band pushed outwards where they cross and the meridian band pushed inwards. -/
def minusBands : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun i => torusChart ∘ minusCores i

theorem contDiff_plusCores (i : Fin 2) : ContDiff ℝ ∞ (plusCores i) := by
  fin_cases i
  · exact contDiff_overCore
  · exact contDiff_underCore

theorem injective_fderiv_plusCores (i : Fin 2) (p : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (plusCores i) p) := by
  fin_cases i
  · exact injective_fderiv_overCore p
  · exact injective_fderiv_underCore p

theorem isBandFamily_minusBands : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) minusBands := by
  obtain ⟨-, hper, -, hinj, -⟩ := isBandFamily_plusBands
  refine isBandFamily_torusChart_comp minusCores
    (fun i => swap.contDiff.comp (contDiff_plusCores i))
    (fun i τ s => torusChart_swap_eq_iff.2 (hper i τ s)) (fun i τ s => ?_)
    (fun i j τ s τ' s' hs hs' h => hinj i j τ s τ' s' hs hs' (torusChart_swap_eq_iff.1 h))
  show Function.Injective (fderiv ℝ (swap ∘ plusCores i) (τ, s))
  rw [ContinuousLinearEquiv.comp_fderiv]
  exact swap.injective.comp (injective_fderiv_plusCores i (τ, s))

/-- The periodic picture of the link `L₋` is the periodic picture of `L₊` with the first two
coordinates exchanged. -/
theorem torusChart_mem_bandSet_minusBands {q : EuclideanSpace ℝ (Fin 3)} :
    torusChart q ∈ bandSet minusBands ↔ torusChart (swap q) ∈ bandSet plusBands := by
  constructor
  · rintro ⟨i, τ, s, hs, h⟩
    refine ⟨i, τ, s, hs, torusChart_swap_eq_iff.1 ?_⟩
    rw [swap_swap]
    exact h
  · rintro ⟨i, τ, s, hs, h⟩
    refine ⟨i, τ, s, hs, ?_⟩
    have := torusChart_swap_eq_iff.2 h
    rwa [swap_swap] at this

/-- In the cell `[-5, 5] × [-5, 5] × ℝ` the link `L₋` is the crossing with the other strand on
top. -/
theorem torusChart_mem_minusBands_iff {q : EuclideanSpace ℝ (Fin 3)} (h0 : |q 0| ≤ 5)
    (h1 : |q 1| ≤ 5) :
    torusChart q ∈ bandSet minusBands ↔
      (|q 1| ≤ 1 / 4 ∧ q 2 = -Real.smoothTransition (1 - q 0 * q 0)) ∨
        (|q 0| ≤ 1 / 4 ∧ q 2 = Real.smoothTransition (1 - q 1 * q 1)) := by
  rw [torusChart_mem_bandSet_minusBands,
    torusChart_mem_plusBands_iff (q := swap q) (by simpa using h1) (by simpa using h0)]
  simp only [swap_apply_zero, swap_apply_one, swap_apply_two]
  exact or_comm

/-- In the cell `[-5, 5] × [-5, 5] × ℝ`, outside the cube `[-3, 3]³`, the link `L₋` consists of
the two flat bands around the coordinate axes. -/
theorem torusChart_mem_minusBands_iff_axis {q : EuclideanSpace ℝ (Fin 3)} (h0 : |q 0| ≤ 5)
    (h1 : |q 1| ≤ 5) (hq : ¬∀ k, |q k| ≤ 3) :
    torusChart q ∈ bandSet minusBands ↔ q 2 = 0 ∧ (|q 1| ≤ 1 / 4 ∨ |q 0| ≤ 1 / 4) := by
  have hq' : ¬∀ k, |swap q k| ≤ 3 := by
    rw [forall_abs_le_iff] at hq ⊢
    simpa [and_left_comm] using hq
  rw [torusChart_mem_bandSet_minusBands, torusChart_mem_plusBands_iff_axis (q := swap q)
    (by simpa using h1) (by simpa using h0) hq']
  simp [or_comm]

/-- Inside the image of the cube `[-3, 3]³` the link `L₋` is the image of the crossing with the
other strand on top. -/
theorem bandSet_minusBands_inter :
    bandSet minusBands ∩ torusChart '' {p | ∀ k, |p k| ≤ 3} =
      torusChart '' (({p | |p 1| ≤ 1 / 4 ∧ p 2 = -Real.smoothTransition (1 - p 0 * p 0)} ∪
        {p | |p 0| ≤ 1 / 4 ∧ p 2 = Real.smoothTransition (1 - p 1 * p 1)}) ∩
          {p | ∀ k, |p k| ≤ 3}) := by
  ext x
  constructor
  · rintro ⟨hx, c, hc, rfl⟩
    obtain ⟨hc0, hc1, -⟩ := forall_abs_le_iff.1 hc
    exact ⟨c, ⟨(torusChart_mem_minusBands_iff (by linarith) (by linarith)).1 hx, hc⟩, rfl⟩
  · rintro ⟨c, ⟨hc', hc⟩, rfl⟩
    obtain ⟨hc0, hc1, -⟩ := forall_abs_le_iff.1 hc
    exact ⟨(torusChart_mem_minusBands_iff (by linarith) (by linarith)).2 hc', c, hc, rfl⟩

theorem bandSet_minusBands_subset_range : bandSet minusBands ⊆ Set.range torusChart := by
  rintro x ⟨i, s, t, -, rfl⟩
  exact ⟨minusCores i (s, t), rfl⟩

/-- Outside the image of the cube `[-3, 3]³` the links `L₊` and `L₋` coincide. -/
theorem bandSet_plusBands_diff_eq_minusBands :
    bandSet plusBands \ torusChart '' {p | ∀ k, |p k| ≤ 3} =
      bandSet minusBands \ torusChart '' {p | ∀ k, |p k| ≤ 3} :=
  diff_image_cube_eq bandSet_plusBands_subset_range bandSet_minusBands_subset_range
    fun _ h0 h1 hq => (torusChart_mem_plusBands_iff_axis h0 h1 hq).trans
      (torusChart_mem_minusBands_iff_axis h0 h1 hq).symm

/-- Inside the image of the cube `[-3, 3]³` the upper band of the link `L₋` is the band
`(t, s) ↦ (s / 4, t, hill t)`. -/
theorem minusBands_zero_apply {t : ℝ} (ht : |t| ≤ 5) (s : ℝ) :
    minusBands 0 (t / 10, s) =
      torusChart !₂[s / 4, t, Real.smoothTransition (1 - t * t)] := by
  change torusChart (swap (overCore (t / 10, s))) = _
  congr 1
  ext k
  fin_cases k
  · simp
  · simp only [Fin.mk_one, Fin.isValue, swap_apply_one, overCore_apply_zero]
    rw [mul_div_cancel₀ t (by norm_num : (10 : ℝ) ≠ 0)]
    rfl
  · simp only [Fin.reduceFinMk, Fin.isValue, swap_apply_two, overCore_apply_two]
    rw [hillP_div_ten ht]
    rfl

/-- Inside the image of the cube `[-3, 3]³` the lower band of the link `L₋` is the band
`(t, s) ↦ (t, s / 4, -hill t)`. -/
theorem minusBands_one_apply {t : ℝ} (ht : |t| ≤ 5) (s : ℝ) :
    minusBands 1 (t / 10, s) =
      torusChart !₂[t, s / 4, -Real.smoothTransition (1 - t * t)] := by
  change torusChart (swap (underCore (t / 10, s))) = _
  congr 1
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, swap_apply_zero, underCore_apply_one]
    rw [mul_div_cancel₀ t (by norm_num : (10 : ℝ) ≠ 0)]
    rfl
  · simp
  · simp only [Fin.reduceFinMk, Fin.isValue, swap_apply_two, underCore_apply_two]
    rw [hillP_div_ten ht]
    rfl

/-- The framed link `L₋` in `ℝ³`: a meridian and the outer equator of a torus of revolution,
thickened to bands in the torus, the equator passing outside the meridian at their crossing
point. -/
def minusLink : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨bandSet minusBands, 2, minusBands, isBandFamily_minusBands, rfl⟩

@[simp] theorem coe_minusLink :
    (minusLink : Set (EuclideanSpace ℝ (Fin 3))) = bandSet minusBands :=
  rfl

end Skein.HopfTriple
