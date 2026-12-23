/-
The germ of a ribbon smoothing of a crossing of flat bands.
-/
import Canon.Lemmas.Skein.Bridge.Turn
import Canon.Lemmas.Skein.Bridge.SideLift
import Canon.Lemmas.Skein.SmoothingTransfer
import Canon.Lemmas.Skein.BandGerm

/-!
# The germ of a ribbon smoothing

Let a family of flat bands `b` of a manifold cross in the ball of a chart `φ`, let `g` be the
germ of the turned crossing (the bands of `b`, turned about their cores to upright ribbons in the
box of the ball), and let `b'` be the bands of a flat smoothing of the crossing.  This file
constructs the germ of the ribbon smoothing: a germ of bands with the cores of `b'` whose
transversal over a core point off the box is the transversal of `g` over that point, and over a
core point in the box is the standing segment of the chart.

## Main statements

* `Skein.Bridge.ribbonFibre`: the transversal of the ribbon smoothing over a point.
* `Skein.Bridge.exists_ribbonGerm`: the germ of the ribbon smoothing.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein

open KauffmanSphere

namespace Bridge

/-! ### The standard pictures -/

/-- Two points of Euclidean three-space with the same coordinates are equal. -/
theorem ext3 {p q : EuclideanSpace ℝ (Fin 3)} (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (h2 : p 2 = q 2) : p = q := by
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

/-- A point of an arc of a standard smoothing on the first axis is at distance at least `√2`
from the origin. -/
theorem two_le_of_mem_arcs_of_apply_one {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : C = zeroArcs ∨ C = inftyArcs) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ C)
    (h1 : q 1 = 0) : 2 ≤ q 0 * q 0 := by
  have key : |q 0| = smoothAbs (q 0) := by
    rcases hC with rfl | rfl
    · have h := hq.2
      rwa [h1, zero_sub, abs_neg, add_zero] at h
    · have h := hq.2
      rwa [h1, add_zero, zero_sub, smoothAbs_neg] at h
  have h2 := smoothAbs_mul_self (q 0)
  rw [← key, abs_mul_abs_self] at h2
  have h3 : Real.smoothTransition (2 - q 0 * q 0) = 0 := by linarith
  have h4 := Real.smoothTransition.zero_iff_nonpos.1 h3
  linarith

/-- A point of an arc of a standard smoothing on the second axis is at distance at least `√2`
from the origin. -/
theorem two_le_of_mem_arcs_of_apply_zero {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : C = zeroArcs ∨ C = inftyArcs) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ C)
    (h0 : q 0 = 0) : 2 ≤ q 1 * q 1 := by
  have key : |q 1| = smoothAbs (q 1) := by
    rcases hC with rfl | rfl
    · have h := hq.2
      rwa [h0, sub_zero, zero_add] at h
    · have h := hq.2
      rwa [h0, zero_add, sub_zero] at h
  have h2 := smoothAbs_mul_self (q 1)
  rw [← key, abs_mul_abs_self] at h2
  have h3 : Real.smoothTransition (2 - q 1 * q 1) = 0 := by linarith
  have h4 := Real.smoothTransition.zero_iff_nonpos.1 h3
  linarith

/-- A point of an arc of a standard smoothing lies in the plane of the picture. -/
theorem apply_two_of_mem_arcs {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : C = zeroArcs ∨ C = inftyArcs) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ C) : q 2 = 0 := by
  rcases hC with rfl | rfl
  · exact hq.1
  · exact hq.1

/-- A point of an arc of a standard smoothing in the standard ball and off the box is a point
of the core of the upper or of the lower band of the standard crossing, near an end. -/
theorem eq_strip_of_mem_arcs_of_notMem_crossBox {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : C = zeroArcs ∨ C = inftyArcs) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ C)
    (hball : q ∈ standardBall) (hbox : q ∉ crossBox) :
    ∃ x ∈ Icc (-3 : ℝ) 3, 5 / 2 < |x| ∧ (q = overStrip (x, 0) ∨ q = underStrip (x, 0)) := by
  have h2 : q 2 = 0 := apply_two_of_mem_arcs hC hq
  rcases (mem_arcs_iff_mem_crossArcs_of_notMem_crossBox hC hbox).1 hq with ⟨h1, h3⟩ | ⟨h0, h3⟩
  · refine ⟨q 0, abs_le.1 (hball 0), ?_, Or.inl (ext3 ?_ ?_ ?_)⟩
    · by_contra hcon
      refine hbox fun k => ?_
      fin_cases k
      · exact not_lt.1 hcon
      · simp only [Fin.mk_one, h1, abs_zero]
        norm_num
      · simp only [Fin.reduceFinMk, h2, abs_zero]
        norm_num
    · simp [overStrip]
    · simpa [overStrip] using h1
    · simpa [overStrip] using h3
  · refine ⟨q 1, abs_le.1 (hball 1), ?_, Or.inr (ext3 ?_ ?_ ?_)⟩
    · by_contra hcon
      refine hbox fun k => ?_
      fin_cases k
      · simp only [Fin.zero_eta, h0, abs_zero]
        norm_num
      · exact not_lt.1 hcon
      · simp only [Fin.reduceFinMk, h2, abs_zero]
        norm_num
    · simpa [underStrip] using h0
    · simp [underStrip]
    · simpa [underStrip] using h3

/-! ### The transversal of the ribbon smoothing over a point -/

section Fibre

variable {M : Type*} {n : ℕ} {b g : Fin n → ℝ × ℝ → M} {φ : EuclideanSpace ℝ (Fin 3) → M}

open Classical in
/-- The transversal of the ribbon smoothing over the point `x`, for the flat bands `b`, the germ
`g` of the turned crossing and the chart `φ`: the standing segment `u ↦ φ (q₀, q₁, u / 4)` if
`x = φ q` with `q` in the box, the transversal `u ↦ g j (τ, u)` of the turned crossing if `x`
is the point `b j (τ, 0)` of a core of `b` off the box, and the point `x` otherwise. -/
def ribbonFibre (b g : Fin n → ℝ × ℝ → M) (φ : EuclideanSpace ℝ (Fin 3) → M) (x : M) (u : ℝ) :
    M :=
  if h : ∃ q ∈ crossBox, φ q = x then
    φ !₂[(Classical.choose h) 0, (Classical.choose h) 1, u / 4]
  else if h' : ∃ p : Fin n × ℝ, b p.1 (p.2, 0) = x then
    g (Classical.choose h').1 ((Classical.choose h').2, u)
  else x

/-- Over the image of a point of the box the transversal of the ribbon smoothing is the standing
segment of the chart. -/
theorem ribbonFibre_of_mem (hinj : InjOn φ standardBall) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ crossBox) (u : ℝ) :
    ribbonFibre b g φ (φ q) u = φ !₂[q 0, q 1, u / 4] := by
  have h : ∃ q' ∈ crossBox, φ q' = φ q := ⟨q, hq, rfl⟩
  have hq' : Classical.choose h = q :=
    hinj (crossBox_subset_standardBall (Classical.choose_spec h).1)
      (crossBox_subset_standardBall hq) (Classical.choose_spec h).2
  rw [ribbonFibre, dif_pos h, hq']

end Fibre

/-! ### The transversals over the cores of the flat bands and of the smoothing -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n n' : ℕ} {b g : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}
  {C : Set (EuclideanSpace ℝ (Fin 3))}

/-- Over a point of a core of the flat bands off the box the transversal of the ribbon smoothing
is the transversal of the turned crossing. -/
theorem ribbonFibre_of_notMem (hb : IsBandFamily J b)
    (hper : ∀ i s t, g i (s + 1, t) = g i (s, t)) {j : Fin n} {τ : ℝ}
    (hx : b j (τ, 0) ∉ φ '' crossBox) (u : ℝ) :
    ribbonFibre b g φ (b j (τ, 0)) u = g j (τ, u) := by
  have h : ¬ ∃ q ∈ crossBox, φ q = b j (τ, 0) := fun ⟨q, hq, hqe⟩ => hx ⟨q, hq, hqe⟩
  have h' : ∃ p : Fin n × ℝ, b p.1 (p.2, 0) = b j (τ, 0) := ⟨(j, τ), rfl⟩
  rw [ribbonFibre, dif_neg h, dif_pos h']
  obtain ⟨hj, -, k, hk⟩ := hb.2.2.2.1 _ _ _ _ _ _ (by simp) (by simp) (Classical.choose_spec h')
  rw [hj]
  have hg := apply_add_int_of_periodic (hper j) k (Classical.choose h').2 u
  rw [← hk] at hg
  exact hg.symm

/-- Over the image of a point of an arc of the smoothing in the ball, at distance at most `8 / 3`
from the two coordinate planes through the axes, the transversal of the ribbon smoothing is the
standing segment of the chart: off the box the point lies on a core of the crossing, where the
turned crossing is an upright ribbon. -/
theorem ribbonFibre_of_mem_arcs (hb : IsBandFamily J b) (hinj : InjOn φ standardBall)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hper : ∀ i s t, g i (s + 1, t) = g i (s, t))
    (hgo : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₁ (t₁ + c₁ * x, t) = φ (turnedOver e₁ (x, t)))
    (hgu : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₂ (t₂ + c₂ * y, t) = φ (turnedUnder e₂ (y, t)))
    (hC : C = zeroArcs ∨ C = inftyArcs) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ C)
    (hball : q ∈ standardBall) (h0 : |q 0| ≤ 8 / 3) (h1 : |q 1| ≤ 8 / 3) {u : ℝ}
    (hu : |u| ≤ 1 / 2) :
    ribbonFibre b g φ (φ q) u = φ !₂[q 0, q 1, u / 4] := by
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  by_cases hbox : q ∈ crossBox
  · exact ribbonFibre_of_mem hinj hbox u
  · have hnot : φ q ∉ φ '' crossBox := by
      rintro ⟨q', hq', hq'e⟩
      exact hbox (hinj (crossBox_subset_standardBall hq') hball hq'e ▸ hq')
    obtain ⟨x, hx, hx52, hqx | hqx⟩ := eq_strip_of_mem_arcs_of_notMem_crossBox hC hq hball hbox
    · have h1x : 1 ≤ |x| := by linarith
      have h83 : |x| ≤ 8 / 3 := by simpa [hqx, overStrip] using h0
      have hcore : φ q = b i₁ (t₁ + c₁ * x, 0) := by
        have h := hover x hx 0 hz
        rw [mul_zero] at h
        rw [hqx, h]
      rw [hcore] at hnot ⊢
      rw [ribbonFibre_of_notMem hb hper hnot u, hgo x hx u hu, turnedOver_of_abs_le e₁ h83]
      congr 1
      refine ext3 ?_ ?_ ?_ <;> simp [hqx, overStrip, hill_of_one_le h1x]
    · have h1x : 1 ≤ |x| := by linarith
      have h83 : |x| ≤ 8 / 3 := by simpa [hqx, underStrip] using h1
      have hcore : φ q = b i₂ (t₂ + c₂ * x, 0) := by
        have h := hunder x hx 0 hz
        rw [mul_zero] at h
        rw [hqx, h]
      rw [hcore] at hnot ⊢
      rw [ribbonFibre_of_notMem hb hper hnot u, hgu x hx u hu, turnedUnder_of_abs_le e₂ h83]
      congr 1
      refine ext3 ?_ ?_ ?_ <;> simp [hqx, underStrip, hill_of_one_le h1x]

/-- **The ribbon smoothing near a core point in the box.**  If near the parameter `s₀` the core
of a band of the flat smoothing is `φ ∘ P` for a curve `P` through a point of the box, then the
transversal of the ribbon smoothing over the core point of parameter `s` near `s₀` is the
standing segment over `P s`. -/
theorem eventually_ribbonFibre_eq_standing (hb : IsBandFamily J b) (hinj : InjOn φ standardBall)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hper : ∀ i s t, g i (s + 1, t) = g i (s, t))
    (hgo : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₁ (t₁ + c₁ * x, t) = φ (turnedOver e₁ (x, t)))
    (hgu : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₂ (t₂ + c₂ * y, t) = φ (turnedUnder e₂ (y, t)))
    (hC : C = zeroArcs ∨ C = inftyArcs)
    (hcore : ∀ x, (∃ i s, b' i (s, 0) = x) ↔
      ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall))
    {i : Fin n'} {s₀ : ℝ} {P : ℝ → EuclideanSpace ℝ (Fin 3)} (hP : ContinuousAt P s₀)
    (hP₀ : P s₀ ∈ crossBox) (hev : ∀ᶠ s in 𝓝 s₀, b' i (s, 0) = φ (P s)) :
    ∀ᶠ s in 𝓝 s₀, ∀ u, |u| ≤ 1 / 2 →
      ribbonFibre b g φ (b' i (s, 0)) u = φ (P s + (u / 4) • EuclideanSpace.single 2 (1 : ℝ)) := by
  have hU : IsOpen {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| < 8 / 3} := by
    have h : {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| < 8 / 3} =
        ⋂ k, {p : EuclideanSpace ℝ (Fin 3) | |p k| < 8 / 3} := by
      ext p
      simp
    rw [h]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt (continuous_abs.comp (EuclideanSpace.proj k).continuous) continuous_const
  have hmem : P s₀ ∈ {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| < 8 / 3} := fun k =>
    lt_of_le_of_lt (hP₀ k) (by norm_num)
  filter_upwards [hP.eventually (hU.mem_nhds hmem), hev] with s hsU hs u hu
  have hball : P s ∈ standardBall := fun k => (hsU k).le.trans (by norm_num)
  have hPC : P s ∈ C := by
    rcases (hcore (b' i (s, 0))).1 ⟨i, s, rfl⟩ with ⟨-, hnot⟩ | ⟨p, ⟨hpC, hpB⟩, hpe⟩
    · exact absurd ⟨P s, hball, hs.symm⟩ hnot
    · rwa [hinj hpB hball (hpe.trans hs)] at hpC
  rw [hs, ribbonFibre_of_mem_arcs hb hinj hover hunder hper hgo hgu hC hPC hball (hsU 0).le
    (hsU 1).le hu]
  congr 1
  have h2 : P s 2 = 0 := apply_two_of_mem_arcs hC hPC
  refine ext3 ?_ ?_ ?_ <;> simp [h2]

/-! ### The local forms of the ribbon smoothing -/

/-- The box of the standard pictures is compact. -/
theorem isCompact_crossBox : IsCompact crossBox := by
  have h : crossBox = (EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹'
      (Set.pi univ fun _ => Icc (-(5 / 2)) (5 / 2)) := by
    ext p
    constructor
    · intro h k _
      exact abs_le.mp (h k)
    · intro h k
      exact abs_le.mpr (h k (mem_univ k))
  rw [h]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

omit [TopologicalSpace M] in
/-- A point of the ball whose image is a point of a core of the flat smoothing is a point of an
arc of the standard smoothing. -/
theorem mem_arcs_of_core_eq (hinj : InjOn φ standardBall)
    (hcore : ∀ x, (∃ i s, b' i (s, 0) = x) ↔
      ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall))
    {i : Fin n'} {s : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standardBall)
    (h : b' i (s, 0) = φ q) : q ∈ C := by
  rcases (hcore (b' i (s, 0))).1 ⟨i, s, rfl⟩ with ⟨-, hnot⟩ | ⟨p, ⟨hpC, hpB⟩, hpe⟩
  · exact absurd ⟨q, hq, h.symm⟩ hnot
  · rwa [hinj hpB hq (hpe.trans h)] at hpC

omit [TopologicalSpace M] in
/-- A core of a flat band which runs along a coordinate axis of the chart, read near a parameter
where it is in the box: it is the image of a curve along the axis with nonzero horizontal
velocity. -/
theorem exists_curve_of_axis {k : Fin 3} (hk : k ≠ 2) {i₀ : Fin n} {t c a w x₀ s₀ : ℝ}
    (hc : c ≠ 0) (hw : w ≠ 0) (hx₀ : 1 < |x₀|) (hx₀' : |x₀| ≤ 5 / 2)
    (haxis : ∀ x ∈ Icc (-3 : ℝ) 3, 1 ≤ |x| →
      b i₀ (t + c * x, 0) = φ (x • EuclideanSpace.single k (1 : ℝ)))
    (hper : ∀ s t, b i₀ (s + 1, t) = b i₀ (s, t)) {m : ℤ} (hm : t + c * x₀ = a + w * s₀ + m) :
    ∃ (P : ℝ → EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)),
      ContDiffAt ℝ ∞ P s₀ ∧ HasDerivAt P v s₀ ∧ v ≠ 0 ∧ v 2 = 0 ∧ P s₀ ∈ crossBox ∧
      ∀ᶠ s in 𝓝 s₀, b i₀ (a + w * s, 0) = φ (P s) := by
  have hd : HasDerivAt (fun s : ℝ => x₀ + w / c * (s - s₀)) (w / c) s₀ := by
    have h := (((hasDerivAt_id s₀).sub_const s₀).const_mul (w / c)).const_add x₀
    simpa using h
  have hcont : Continuous fun s : ℝ => x₀ + w / c * (s - s₀) := by fun_prop
  refine ⟨fun s => (x₀ + w / c * (s - s₀)) • EuclideanSpace.single k (1 : ℝ),
    (w / c) • EuclideanSpace.single k (1 : ℝ), ?_, hd.smul_const _, ?_, ?_, ?_, ?_⟩
  · have h : ContDiff ℝ ∞ fun s : ℝ => (x₀ + w / c * (s - s₀)) • EuclideanSpace.single k (1 : ℝ) :=
      (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).smul
        contDiff_const
    exact h.contDiffAt
  · intro h
    have h' := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p k) h
    simp at h'
    exact h'.elim hw hc
  · simp [hk.symm]
  · intro j
    by_cases hj : j = k
    · simpa [hj] using hx₀'
    · simp [hj]
      norm_num
  · have hopen : IsOpen {s : ℝ | 1 < |x₀ + w / c * (s - s₀)| ∧ |x₀ + w / c * (s - s₀)| < 3} :=
      (isOpen_lt continuous_const (continuous_abs.comp hcont)).inter
        (isOpen_lt (continuous_abs.comp hcont) continuous_const)
    have hmem : s₀ ∈ {s : ℝ | 1 < |x₀ + w / c * (s - s₀)| ∧ |x₀ + w / c * (s - s₀)| < 3} := by
      simp only [Set.mem_ofPred_eq, sub_self, mul_zero, add_zero]
      exact ⟨hx₀, by linarith⟩
    filter_upwards [hopen.mem_nhds hmem] with s hs
    have hpar : t + c * (x₀ + w / c * (s - s₀)) = a + w * s + m := by
      have h1 : c * (x₀ + w / c * (s - s₀)) = c * x₀ + w * (s - s₀) := by
        field_simp
      linarith
    rw [← haxis _ (abs_le.1 hs.2.le) hs.1.le, hpar, apply_add_int_of_periodic hper]

/-- **The two local forms of the ribbon smoothing.**  Near every parameter `s₀` of a band of the
flat smoothing, the transversals of the ribbon smoothing over the core are the transversals of
the turned crossing along a core of `b`, or the standing segments over a curve `P` of the chart
through a point of the box, with nonzero horizontal velocity. -/
theorem exists_local_form [T2Space M] (hb : IsBandFamily J b) (hφ : Continuous φ)
    (hinj : InjOn φ standardBall) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (he₁ : |e₁| = 1)
    (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hper : ∀ i s t, g i (s + 1, t) = g i (s, t))
    (hgo : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₁ (t₁ + c₁ * x, t) = φ (turnedOver e₁ (x, t)))
    (hgu : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₂ (t₂ + c₂ * y, t) = φ (turnedUnder e₂ (y, t)))
    (hC : C = zeroArcs ∨ C = inftyArcs)
    (hcore : ∀ x, (∃ i s, b' i (s, 0) = x) ↔
      ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall))
    (hlocal : ∀ i s, (∃ (i₀ : Fin n) (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b' i q = b i₀ (a + w * q.1, e * q.2)) ∨
      ∃ (d d' : Fin 4) (θ : ℝ → ℝ) (e : ℝ), (d' = d + 1 ∨ d' = d + 3) ∧ |e| = 1 ∧
        ContDiffAt ℝ ∞ θ s ∧ deriv θ s ≠ 0 ∧
        smoothingStrip (axis d) (axis d') (θ s, 0) ∈ crossBox ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
          b' i q = φ (smoothingStrip (axis d) (axis d') (θ q.1, e * q.2)))
    (i : Fin n') (s₀ : ℝ) :
    (∃ (i₀ : Fin n) (a w : ℝ), w ≠ 0 ∧
      ∀ᶠ s in 𝓝 s₀, ∀ u, ribbonFibre b g φ (b' i (s, 0)) u = g i₀ (a + w * s, u)) ∨
    ∃ (P : ℝ → EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)),
      ContDiffAt ℝ ∞ P s₀ ∧ HasDerivAt P v s₀ ∧ v ≠ 0 ∧ v 2 = 0 ∧ P s₀ ∈ crossBox ∧
      ∀ᶠ s in 𝓝 s₀, ∀ u, |u| ≤ 1 / 2 →
        ribbonFibre b g φ (b' i (s, 0)) u =
          φ (P s + (u / 4) • EuclideanSpace.single 2 (1 : ℝ)) := by
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hclosed : IsClosed (φ '' crossBox) := (isCompact_crossBox.image hφ).isClosed
  have hslice : ContinuousAt (fun s : ℝ => ((s, 0) : ℝ × ℝ)) s₀ :=
    (Continuous.prodMk continuous_id continuous_const).continuousAt
  rcases hlocal i s₀ with ⟨i₀, a, w, e, hw, -, hev⟩ | ⟨d, d', θ, e, hdd, -, hθ, hθ', hbox, hev⟩
  · have hev0 : ∀ᶠ s in 𝓝 s₀, b' i (s, 0) = b i₀ (a + w * s, 0) := by
      filter_upwards [hslice.eventually hev] with s hs
      simpa using hs
    by_cases hin : b i₀ (a + w * s₀, 0) ∈ φ '' crossBox
    · right
      obtain ⟨q, hqbox, hqe⟩ := hin
      have hqball := crossBox_subset_standardBall hqbox
      have hqC : q ∈ C :=
        mem_arcs_of_core_eq hinj hcore hqball (hev0.self_of_nhds.trans hqe.symm)
      rcases core_mem_ball_cases hb hinj he₁ he₂ hover hunder hinter hqball hqe.symm with
        ⟨rfl, x, hx, m, hm, hq⟩ | ⟨rfl, x, hx, m, hm, hq⟩
      · have hm' : t₁ + c₁ * x = a + w * s₀ + ((-m : ℤ) : ℝ) := by
          push_cast
          linarith
        have hq0 : q 0 = x := by simp [hq, overStrip]
        have hq1 : q 1 = 0 := by simp [hq, overStrip]
        have h2 := two_le_of_mem_arcs_of_apply_one hC hqC hq1
        rw [hq0] at h2
        have hx1 : 1 < |x| := by
          by_contra hcon
          have := abs_le.1 (not_lt.1 hcon)
          nlinarith [this.1, this.2]
        have hx52 : |x| ≤ 5 / 2 := by
          have := hqbox 0
          rwa [hq0] at this
        obtain ⟨P, v, hP, hPd, hv, hv2, hP₀, hPe⟩ := exists_curve_of_axis (φ := φ) (k := 0)
          (by decide) hc₁ hw hx1 hx52 (fun y hy hy1 => by
            have h := hover y hy 0 hz
            rw [mul_zero] at h
            rw [h]
            congr 1
            refine ext3 ?_ ?_ ?_ <;> simp [overStrip, hill_of_one_le hy1]) (hb.2.1 i₀) hm'
        refine ⟨P, v, hP, hPd, hv, hv2, hP₀, eventually_ribbonFibre_eq_standing hb hinj hover
          hunder hper hgo hgu hC hcore hPd.continuousAt hP₀ ?_⟩
        filter_upwards [hev0, hPe] with s hs hs'
        exact hs.trans hs'
      · have hm' : t₂ + c₂ * x = a + w * s₀ + ((-m : ℤ) : ℝ) := by
          push_cast
          linarith
        have hq0 : q 0 = 0 := by simp [hq, underStrip]
        have hq1 : q 1 = x := by simp [hq, underStrip]
        have h2 := two_le_of_mem_arcs_of_apply_zero hC hqC hq0
        rw [hq1] at h2
        have hx1 : 1 < |x| := by
          by_contra hcon
          have := abs_le.1 (not_lt.1 hcon)
          nlinarith [this.1, this.2]
        have hx52 : |x| ≤ 5 / 2 := by
          have := hqbox 1
          rwa [hq1] at this
        obtain ⟨P, v, hP, hPd, hv, hv2, hP₀, hPe⟩ := exists_curve_of_axis (φ := φ) (k := 1)
          (by decide) hc₂ hw hx1 hx52 (fun y hy hy1 => by
            have h := hunder y hy 0 hz
            rw [mul_zero] at h
            rw [h]
            congr 1
            refine ext3 ?_ ?_ ?_ <;> simp [underStrip, hill_of_one_le hy1]) (hb.2.1 i₀) hm'
        refine ⟨P, v, hP, hPd, hv, hv2, hP₀, eventually_ribbonFibre_eq_standing hb hinj hover
          hunder hper hgo hgu hC hcore hPd.continuousAt hP₀ ?_⟩
        filter_upwards [hev0, hPe] with s hs hs'
        exact hs.trans hs'
    · left
      refine ⟨i₀, a, w, hw, ?_⟩
      have hcont : Continuous fun s : ℝ => b i₀ (a + w * s, 0) :=
        (hb.1 i₀).continuous.comp (by fun_prop)
      have hopen : IsOpen {s : ℝ | b i₀ (a + w * s, 0) ∉ φ '' crossBox} :=
        hclosed.isOpen_compl.preimage hcont
      filter_upwards [hev0, hopen.mem_nhds hin] with s hs hs' u
      rw [hs, ribbonFibre_of_notMem hb hper hs']
  · right
    have hstrip := contDiff_smoothingStrip (axis d) (axis d')
    have hθd : HasDerivAt θ (deriv θ s₀) s₀ := (hθ.differentiableAt (by simp)).hasDerivAt
    have hin : HasDerivAt (fun s : ℝ => ((θ s, 0) : ℝ × ℝ)) (deriv θ s₀, 0) s₀ :=
      hθd.prodMk (hasDerivAt_const s₀ (0 : ℝ))
    have hPd : HasDerivAt (fun s : ℝ => smoothingStrip (axis d) (axis d') (θ s, 0))
        (fderiv ℝ (smoothingStrip (axis d) (axis d')) (θ s₀, 0) (deriv θ s₀, 0)) s₀ :=
      ((hstrip.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt s₀ hin
    refine ⟨fun s => smoothingStrip (axis d) (axis d') (θ s, 0), _, ?_, hPd, ?_, ?_, hbox, ?_⟩
    · exact hstrip.contDiffAt.comp s₀ (hθ.prodMk contDiffAt_const)
    · intro h0
      have h1 := injective_fderiv_smoothingStrip hdd (T := θ s₀) (t := 0) (by simp)
        (h0.trans (map_zero _).symm)
      exact hθ' (Prod.ext_iff.1 h1).1
    · have h2 := (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt s₀ hPd
      have hfun : (⇑(EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∘
          fun s : ℝ => smoothingStrip (axis d) (axis d') (θ s, 0)) = fun _ => (0 : ℝ) :=
        funext fun s => smoothingStrip_apply_two (axis d) (axis d') (θ s, 0)
      rw [hfun] at h2
      exact h2.unique (hasDerivAt_const s₀ (0 : ℝ))
    · refine eventually_ribbonFibre_eq_standing hb hinj hover hunder hper hgo hgu hC hcore
        hPd.continuousAt hbox ?_
      filter_upwards [hslice.eventually hev] with s hs
      simpa using hs

/-! ### The germ of the ribbon smoothing -/

/-- A smooth function which is the identity on `[-1 / 4, 1 / 4]` and has its values in
`[-1 / 2, 1 / 2]`. -/
theorem exists_contDiff_clamp :
    ∃ lam : ℝ → ℝ, ContDiff ℝ ∞ lam ∧ (∀ t, |t| ≤ 1 / 4 → lam t = t) ∧ ∀ t, |lam t| ≤ 1 / 2 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  refine ⟨fun t => smoothClamp (2 * t) / 2,
    (contDiff_smoothClamp.comp (contDiff_const.mul contDiff_id)).div_const 2, fun t ht => ?_,
    fun t => ?_⟩
  · have h : |2 * t| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos h2]
      linarith
    simp only [smoothClamp_of_abs_le h]
    ring
  · rw [abs_div, abs_of_pos h2]
    have := abs_smoothClamp_le (2 * t)
    linarith

omit [TopologicalSpace M] in
/-- A point of a core of the flat smoothing off the box is a point of a core of the flat
bands. -/
theorem exists_core_eq_of_notMem
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hC : C = zeroArcs ∨ C = inftyArcs)
    (hcore : ∀ x, (∃ i s, b' i (s, 0) = x) ↔
      ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall))
    {i : Fin n'} {s : ℝ} (h : b' i (s, 0) ∉ φ '' crossBox) : ∃ j τ, b j (τ, 0) = b' i (s, 0) := by
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases (hcore (b' i (s, 0))).1 ⟨i, s, rfl⟩ with ⟨hj, -⟩ | ⟨p, ⟨hpC, hpB⟩, hpe⟩
  · exact hj
  · have hbox : p ∉ crossBox := fun hp => h ⟨p, hp, hpe⟩
    obtain ⟨x, hx, -, hpx | hpx⟩ := eq_strip_of_mem_arcs_of_notMem_crossBox hC hpC hpB hbox
    · refine ⟨i₁, t₁ + c₁ * x, ?_⟩
      have h0 := hover x hx 0 hz
      rw [mul_zero] at h0
      rw [h0, ← hpx, hpe]
    · refine ⟨i₂, t₂ + c₂ * x, ?_⟩
      have h0 := hunder x hx 0 hz
      rw [mul_zero] at h0
      rw [h0, ← hpx, hpe]

/-- The transversal of the ribbon smoothing over a point of a core of the flat smoothing starts
at that point. -/
theorem ribbonFibre_zero (hb : IsBandFamily J b) (hinj : InjOn φ standardBall)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hper : ∀ i s t, g i (s + 1, t) = g i (s, t)) (hcoreg : ∀ i s, g i (s, 0) = b i (s, 0))
    (hC : C = zeroArcs ∨ C = inftyArcs)
    (hcore : ∀ x, (∃ i s, b' i (s, 0) = x) ↔
      ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall))
    (i : Fin n') (s : ℝ) : ribbonFibre b g φ (b' i (s, 0)) 0 = b' i (s, 0) := by
  by_cases h : b' i (s, 0) ∈ φ '' crossBox
  · obtain ⟨q, hq, hqe⟩ := h
    have hqC : q ∈ C :=
      mem_arcs_of_core_eq hinj hcore (crossBox_subset_standardBall hq) hqe.symm
    have h2 : q 2 = 0 := apply_two_of_mem_arcs hC hqC
    rw [← hqe, ribbonFibre_of_mem hinj hq]
    congr 1
    refine ext3 ?_ ?_ ?_ <;> simp [h2]
  · obtain ⟨j, τ, hj⟩ := exists_core_eq_of_notMem hover hunder hC hcore h
    rw [← hj] at h ⊢
    rw [ribbonFibre_of_notMem hb hper h, hcoreg]

/-- The differential of a composite `f ∘ G` is injective at a point where those of `G` and of
`f` are. -/
theorem injective_mfderiv_comp_of_hasFDerivAt {F F' : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : F' → M} {G : F → F'}
    {L : F →L[ℝ] F'} {p : F} (hf : MDifferentiableAt 𝓘(ℝ, F') J f (G p)) (hG : HasFDerivAt G L p)
    (h1 : Injective (mfderiv 𝓘(ℝ, F') J f (G p))) (h2 : Injective L) :
    Injective (mfderiv 𝓘(ℝ, F) J (fun q => f (G q)) p) := by
  have hcomp : mfderiv 𝓘(ℝ, F) J (fun q => f (G q)) p =
      (mfderiv 𝓘(ℝ, F') J f (G p)).comp L := by
    have h := mfderiv_comp p hf hG.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hG.fderiv] at h
    exact h
  rw [hcomp]
  exact h1.comp h2

/-- **The germ of the ribbon smoothing.**  Let the flat bands `b` cross in the ball of the chart
`φ`, let `g` be a germ of bands with the cores of `b` which is the turned crossing in the ball,
and let `b'` be a family of bands whose cores are those of `b` off the ball and the arcs `C` of
a standard smoothing in the ball, each band being locally a reparametrised band of `b` or a
strip of the smoothing.  Then there is a germ of bands `g'` with the cores of `b'` whose
transversal over a core point off the box is the transversal of `g` over that point, and over a
core point in the box is the standing segment of the chart, for the parameters `|t| ≤ 1 / 4`
of the transversals. -/
theorem exists_ribbonGerm [T2Space M] (hb : IsBandFamily J b)
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J ∞ φ) (hinj : InjOn φ standardBall)
    (hder : ∀ p ∈ standardBall, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ p))
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hg : IsBandGerm J g) (hcoreg : ∀ i s, g i (s, 0) = b i (s, 0))
    (hgo : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₁ (t₁ + c₁ * x, t) = φ (turnedOver e₁ (x, t)))
    (hgu : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₂ (t₂ + c₂ * y, t) = φ (turnedUnder e₂ (y, t)))
    (hC : C = zeroArcs ∨ C = inftyArcs) (hb' : IsBandFamily J b')
    (hcore : ∀ x, (∃ i s, b' i (s, 0) = x) ↔
      ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall))
    (hlocal : ∀ i s, (∃ (i₀ : Fin n) (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b' i q = b i₀ (a + w * q.1, e * q.2)) ∨
      ∃ (d d' : Fin 4) (θ : ℝ → ℝ) (e : ℝ), (d' = d + 1 ∨ d' = d + 3) ∧ |e| = 1 ∧
        ContDiffAt ℝ ∞ θ s ∧ deriv θ s ≠ 0 ∧
        smoothingStrip (axis d) (axis d') (θ s, 0) ∈ crossBox ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
          b' i q = φ (smoothingStrip (axis d) (axis d') (θ q.1, e * q.2))) :
    ∃ g' : Fin n' → ℝ × ℝ → M, IsBandGerm J g' ∧ (∀ i s, g' i (s, 0) = b' i (s, 0)) ∧
      (∀ i s, b' i (s, 0) ∉ φ '' crossBox → ∃ j τ, b j (τ, 0) = b' i (s, 0) ∧
        ∀ t, |t| ≤ 1 / 4 → g' i (s, t) = g j (τ, t)) ∧
      ∀ i s, ∀ q ∈ crossBox, φ q = b' i (s, 0) →
        ∀ t, |t| ≤ 1 / 4 → g' i (s, t) = φ !₂[q 0, q 1, t / 4] := by
  obtain ⟨lam, hlam, hlam1, hlam2⟩ := exists_contDiff_clamp
  have hper := hg.2.1
  have hlam0 : lam 0 = 0 := hlam1 0 (by norm_num)
  have hcore' : ∀ i s, ribbonFibre b g φ (b' i (s, 0)) (lam 0) = b' i (s, 0) := fun i s => by
    rw [hlam0, ribbonFibre_zero hb hinj hover hunder hper hcoreg hC hcore]
  have hnear : ∀ s₀ : ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0), lam p.2 = p.2 := fun s₀ => by
    have hopen : IsOpen {p : ℝ × ℝ | |p.2| < 1 / 4} :=
      isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    have hmem : ((s₀, 0) : ℝ × ℝ) ∈ {p : ℝ × ℝ | |p.2| < 1 / 4} := by
      simp only [Set.mem_ofPred_eq, abs_zero]
      norm_num
    filter_upwards [hopen.mem_nhds hmem] with p hp
    exact hlam1 _ hp.le
  have hform := exists_local_form hb hφ.continuous hinj hc₁ hc₂ he₁ he₂ hover hunder hinter hper
    hgo hgu hC hcore hlocal
  set e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (1 : ℝ) with he₂def
  refine ⟨fun i p => ribbonFibre b g φ (b' i (p.1, 0)) (lam p.2), ⟨?_, ?_, ?_, ?_, ?_⟩, hcore',
    ?_, ?_⟩
  · -- smoothness
    rintro i ⟨s₀, t₀⟩
    rcases hform i s₀ with ⟨i₀, a, w, -, hev⟩ | ⟨P, v, hP, -, -, -, -, hev⟩
    · have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((a + w * p.1, lam p.2) : ℝ × ℝ) :=
        (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk (hlam.comp contDiff_snd)
      have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ fun p : ℝ × ℝ => g i₀ (a + w * p.1, lam p.2) :=
        (hg.1 i₀).comp hA.contMDiff
      refine hG.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_fst.eventually hev] with p hp
      exact hp (lam p.2)
    · have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => P p.1) (s₀, t₀) :=
        hP.comp (s₀, t₀) contDiffAt_fst
      have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (lam p.2 / 4) • e₂ :=
        ((hlam.comp contDiff_snd).div_const 4).smul contDiff_const
      have hQ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => P p.1 + (lam p.2 / 4) • e₂) (s₀, t₀) :=
        h1.add h2.contDiffAt
      have hG : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) J ∞
          (fun p : ℝ × ℝ => φ (P p.1 + (lam p.2 / 4) • e₂)) (s₀, t₀) :=
        hφ.contMDiffAt.comp (s₀, t₀) hQ.contMDiffAt
      refine hG.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_fst.eventually hev] with p hp
      exact hp (lam p.2) (hlam2 _)
  · -- periodicity
    intro i s t
    show ribbonFibre b g φ (b' i (s + 1, 0)) (lam t) = ribbonFibre b g φ (b' i (s, 0)) (lam t)
    rw [hb'.2.1 i s 0]
  · -- the differential at the points of the cores
    intro i s₀
    rcases hform i s₀ with ⟨i₀, a, w, hw, hev⟩ | ⟨P, v, hP, hPd, hv, hv2, hP₀, hev⟩
    · have hEq : (fun p : ℝ × ℝ => ribbonFibre b g φ (b' i (p.1, 0)) (lam p.2)) =ᶠ[𝓝 (s₀, 0)]
          fun p : ℝ × ℝ => g i₀ (a + w * p.1, p.2) := by
        filter_upwards [continuousAt_fst.eventually hev, hnear s₀] with p hp hp'
        rw [hp (lam p.2), hp']
      rw [hEq.mfderiv_eq]
      have hA : HasFDerivAt (fun p : ℝ × ℝ => ((a + w * p.1, p.2) : ℝ × ℝ))
          ((w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s₀, 0) :=
        ((hasFDerivAt_fst.const_mul w).const_add a).prodMk hasFDerivAt_snd
      refine injective_mfderiv_comp_of_hasFDerivAt ((hg.1 i₀).mdifferentiableAt (by simp)) hA
        (hg.2.2.1 i₀ (a + w * s₀)) ?_
      rintro ⟨x, y⟩ ⟨x', y'⟩ hxy
      simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.smul_apply, smul_eq_mul,
        Prod.mk.injEq] at hxy
      exact Prod.ext (mul_left_cancel₀ hw hxy.1) hxy.2
    · have hEq : (fun p : ℝ × ℝ => ribbonFibre b g φ (b' i (p.1, 0)) (lam p.2)) =ᶠ[𝓝 (s₀, 0)]
          fun p : ℝ × ℝ => φ (P p.1 + (p.2 / 4) • e₂) := by
        filter_upwards [continuousAt_fst.eventually hev, hnear s₀] with p hp hp'
        rw [hp (lam p.2) (hlam2 _), hp']
      rw [hEq.mfderiv_eq]
      have hQ : HasFDerivAt (fun p : ℝ × ℝ => P p.1 + (p.2 / 4) • e₂)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
            ((4 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e₂) (s₀, 0) := by
        have h1 : HasFDerivAt (fun p : ℝ × ℝ => P p.1)
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v) (s₀, 0) := by
          have h := hPd.hasFDerivAt.comp (s₀, 0) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
          refine h.congr_fderiv ?_
          ext z <;> simp
        have h2 : HasFDerivAt (fun p : ℝ × ℝ => (p.2 / 4) • e₂)
            (((4 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e₂) (s₀, 0) :=
          ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).mul_const (4 : ℝ)⁻¹).smul_const e₂
        exact h1.add h2
      have hQ₀ : P (s₀, (0 : ℝ)).1 + ((s₀, (0 : ℝ)).2 / 4) • e₂ = P s₀ := by simp
      refine injective_mfderiv_comp_of_hasFDerivAt (hφ.mdifferentiableAt (by simp)) hQ
        (hder _ (by rw [hQ₀]; exact crossBox_subset_standardBall hP₀)) ?_
      refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
      have hz' : z.1 • v + ((4 : ℝ)⁻¹ * z.2) • e₂ = 0 := by simpa using hz
      have h2 : z.2 = 0 := by
        have h := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hz'
        simpa [he₂def, hv2] using h
      rw [h2, mul_zero, zero_smul, add_zero] at hz'
      exact Prod.ext ((smul_eq_zero.1 hz').resolve_right hv) h2
  · -- the cores are those of `b'`
    intro i j s s' h
    have h' : b' i (s, 0) = b' j (s', 0) := by
      rw [← hcore' i s, ← hcore' j s']
      exact h
    obtain ⟨hij, -, hk⟩ := hb'.2.2.2.1 i j s 0 s' 0 (by simp) (by simp) h'
    exact ⟨hij, hk⟩
  · intro i s
    show J.IsInteriorPoint (ribbonFibre b g φ (b' i (s, 0)) (lam 0))
    rw [hcore']
    exact hb'.2.2.2.2 i s 0 (by simp)
  · intro i s hnot
    obtain ⟨j, τ, hj⟩ := exists_core_eq_of_notMem hover hunder hC hcore hnot
    refine ⟨j, τ, hj, fun t ht => ?_⟩
    show ribbonFibre b g φ (b' i (s, 0)) (lam t) = g j (τ, t)
    rw [← hj] at hnot ⊢
    rw [ribbonFibre_of_notMem hb hper hnot, hlam1 t ht]
  · intro i s q hq hqe t ht
    show ribbonFibre b g φ (b' i (s, 0)) (lam t) = φ !₂[q 0, q 1, t / 4]
    rw [← hqe, ribbonFibre_of_mem hinj hq, hlam1 t ht]

end Bridge

end Skein
