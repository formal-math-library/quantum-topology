/-
The sweep of the core of a ruled band from one curve to another, in general position with
respect to finitely many static curves; for the proof that the evaluation of a ribbon diagram
does not depend on the tails of its coupons.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.Generic
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.Analysis.PlanePartials
import Mathlib.Topology.MetricSpace.Infsep

/-!
# The sweep

Two smooth curves `z ↦ (K z, z)` and `z ↦ (K₁ z, z)` in space, graphs over the height `z`, agree
outside an interval `(m', z₀)` of heights. Finitely many smooth static curves `ρ i` are given,
which the two graphs miss. We build a smooth one-parameter family of graphs `z ↦ (A (y, z), z)`,
the *sweep*, from the first (`y ≤ 0`) to the second (`1 ≤ y`), fixed outside `(m', z₀)`, which
meets the static curves at finitely many moments only, each time transversally, at an interior
point of one static curve, and never twice at the same time `y`.

The sweep is `A (y, z) = P (χ ((m' + y (z₀ + κ - m') - z) / κ), z)`, where
`P (α, z) = K z + α • (K₁ z - K z) + (α (1 - α) β z) • v` interpolates between the two curves,
pushed by a generic small vector `v` (`β` is positive exactly on `(m', z₀)`), and `χ` is the smooth
transition: the change from `K` to `K₁` happens in a window of heights of length `κ` that moves
upwards with `y`; `κ` is smaller than the gaps between the heights of the finitely many meetings
of the family `P` with the static curves.

## Main results

* `RibbonGraphB.TailIndep.ae_finite_nondegenerate_zeros_sweepPoint`: for almost every `v` the
  family `P` meets a static curve finitely often, transversally.
* `RibbonGraphB.TailIndep.exists_sweep`: the sweep.
-/

open Set MeasureTheory Filter
open scoped ContDiff

namespace RibbonGraphB.TailIndep

/-- The points of a finite set of real numbers keep a positive distance from one another. -/
theorem exists_pos_forall_abs_sub_lt_imp_eq {S : Set ℝ} (hS : S.Finite) :
    ∃ κ > 0, ∀ h ∈ S, ∀ h' ∈ S, |h - h'| < κ → h = h' := by
  by_cases hn : S.Nontrivial
  · refine ⟨S.infsep, hS.infsep_pos_iff_nontrivial.2 hn, fun h hh h' hh' hlt => ?_⟩
    by_contra hne
    have h1 := Set.infsep_le_dist_of_mem hh hh' hne
    rw [Real.dist_eq] at h1
    exact absurd hlt (not_lt.2 h1)
  · exact ⟨1, one_pos, fun h hh h' hh' _ => Set.not_nontrivial_iff.1 hn hh hh'⟩

/-- A smooth function on the line with values in `[0, 1]` that is positive on the open interval
`(a, b)` and vanishes outside it. -/
theorem exists_contDiff_pos_on_Ioo {a b : ℝ} (hab : a < b) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ z, 0 ≤ β z) ∧ (∀ z, β z ≤ 1) ∧
      (∀ z, z ∉ Ioo a b → β z = 0) ∧ ∀ z ∈ Ioo a b, 0 < β z := by
  have hba : 0 < b - a := sub_pos.2 hab
  refine ⟨fun z => Real.smoothTransition ((z - a) / (b - a)) *
    Real.smoothTransition ((b - z) / (b - a)), ?_, ?_, ?_, ?_, ?_⟩
  · exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  · exact fun z => mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · exact fun z => mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  · intro z hz
    change _ * _ = 0
    rcases le_or_gt z a with h | h
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le), zero_mul]
    · have hzb : b ≤ z := not_lt.1 fun hlt => hz ⟨h, hlt⟩
      rw [Real.smoothTransition.zero_of_nonpos (x := (b - z) / (b - a))
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le), mul_zero]
  · intro z hz
    exact mul_pos (Real.smoothTransition.pos_of_pos (div_pos (by linarith [hz.1]) hba))
      (Real.smoothTransition.pos_of_pos (div_pos (by linarith [hz.2]) hba))

/-- The composite of a linear map with non-zero determinant and an injective linear map has
non-zero determinant. -/
theorem det_comp_ne_zero_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L₁ L₂ : E →L[ℝ] E} (h₁ : L₁.det ≠ 0)
    (h₂ : Function.Injective L₂) : (L₁.comp L₂).det ≠ 0 := by
  have h₁' : Function.Injective L₁ := by
    have h := h₁
    rw [ContinuousLinearMap.det, Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not,
      LinearMap.ker_eq_bot] at h
    exact h
  intro h
  rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot] at h
  exact h (LinearMap.ker_eq_bot.2 (h₁'.comp h₂))

/-- The pushed interpolation between two curves `K`, `K₁` of the plane: at the parameter `α` and
the height `z` (the two coordinates of `q`), the point `K z + α • (K₁ z - K z)` between `K z` and
`K₁ z`, pushed by `(α * (1 - α) * β z) • v`. -/
noncomputable def sweepPoint (K K₁ : ℝ → ℝ × ℝ) (β : ℝ → ℝ) (v : ℝ × ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  K q.2 + (q.1 • (K₁ q.2 - K q.2) + (q.1 * (1 - q.1) * β q.2) • v)

/-- At the parameter `0` the pushed interpolation is the first curve. -/
theorem sweepPoint_zero (K K₁ : ℝ → ℝ × ℝ) (β : ℝ → ℝ) (v : ℝ × ℝ) (z : ℝ) :
    sweepPoint K K₁ β v (0, z) = K z := by
  simp [sweepPoint]

/-- At the parameter `1` the pushed interpolation is the second curve. -/
theorem sweepPoint_one (K K₁ : ℝ → ℝ × ℝ) (β : ℝ → ℝ) (v : ℝ × ℝ) (z : ℝ) :
    sweepPoint K K₁ β v (1, z) = K₁ z := by
  simp [sweepPoint]

/-- At a height where the two curves agree and the push vanishes, the pushed interpolation is
the first curve for every parameter. -/
theorem sweepPoint_of_eq {K K₁ : ℝ → ℝ × ℝ} {β : ℝ → ℝ} {z : ℝ} (hK : K₁ z = K z)
    (hβ : β z = 0) (v : ℝ × ℝ) (α : ℝ) : sweepPoint K K₁ β v (α, z) = K z := by
  simp [sweepPoint, hK, hβ]

/-- The pushed interpolation between smooth curves is smooth. -/
theorem contDiff_sweepPoint {K K₁ : ℝ → ℝ × ℝ} {β : ℝ → ℝ} (hK : ContDiff ℝ ∞ K)
    (hK₁ : ContDiff ℝ ∞ K₁) (hβ : ContDiff ℝ ∞ β) (v : ℝ × ℝ) :
    ContDiff ℝ ∞ (sweepPoint K K₁ β v) := by
  unfold sweepPoint
  fun_prop

/-- **General position of the pushed interpolation and a static curve.** Let `K`, `K₁` be smooth
curves of the plane that agree outside the interval `(m', z₀)` of heights, `β` a smooth function
positive exactly on this interval, and `ρ` a smooth curve in space whose points at the parameters
in `[a, b]` and at heights in `[m', z₀]` lie neither on the graph of `K` nor on that of `K₁`.
For almost every vector `v`, the curve `ρ` meets the pushed interpolation at finitely many pairs
(parameter `α ∈ [0, 1]` of the interpolation, parameter `t ∈ [a, b]` of the curve), and at each of
them the derivative of the difference is invertible. -/
theorem ae_finite_nondegenerate_zeros_sweepPoint (μ : Measure (ℝ × ℝ)) [μ.IsAddHaarMeasure]
    {K K₁ : ℝ → ℝ × ℝ} (hK : ContDiff ℝ ∞ K) (hK₁ : ContDiff ℝ ∞ K₁) {m' z₀ : ℝ}
    (hout : ∀ z, z ∉ Ioo m' z₀ → K₁ z = K z) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hβpos : ∀ z ∈ Ioo m' z₀, 0 < β z) {ρ : ℝ → ℝ × ℝ × ℝ}
    (hρ : ContDiff ℝ ∞ ρ) {a b : ℝ}
    (hmiss : ∀ t ∈ Icc a b, (ρ t).2.2 ∈ Icc m' z₀ → ((ρ t).1, (ρ t).2.1) ≠ K (ρ t).2.2)
    (hmiss₁ : ∀ t ∈ Icc a b, (ρ t).2.2 ∈ Icc m' z₀ → ((ρ t).1, (ρ t).2.1) ≠ K₁ (ρ t).2.2) :
    ∀ᵐ v ∂μ,
      {q : ℝ × ℝ | (q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Icc a b ∧ (ρ q.2).2.2 ∈ Icc m' z₀) ∧
        ((ρ q.2).1, (ρ q.2).2.1) = sweepPoint K K₁ β v (q.1, (ρ q.2).2.2)}.Finite ∧
      ∀ q : ℝ × ℝ, (q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Icc a b ∧ (ρ q.2).2.2 ∈ Icc m' z₀) →
        ((ρ q.2).1, (ρ q.2).2.1) = sweepPoint K K₁ β v (q.1, (ρ q.2).2.2) →
        (fderiv ℝ (fun q : ℝ × ℝ => ((ρ q.2).1, (ρ q.2).2.1) -
          sweepPoint K K₁ β v (q.1, (ρ q.2).2.2)) q).det ≠ 0 := by
  set G : ℝ × ℝ → ℝ × ℝ := fun q => ((ρ q.2).1, (ρ q.2).2.1) - K (ρ q.2).2.2 -
    q.1 • (K₁ (ρ q.2).2.2 - K (ρ q.2).2.2) with hG
  set g : ℝ × ℝ → ℝ := fun q => q.1 * (1 - q.1) * β (ρ q.2).2.2 with hg
  set C : Set (ℝ × ℝ) := {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Icc a b ∧ (ρ q.2).2.2 ∈ Icc m' z₀}
    with hC
  have hGs : ContDiff ℝ 1 G := by
    have h : ContDiff ℝ ∞ G := by
      simp only [hG]
      fun_prop
    exact h.of_le (WithTop.coe_le_coe.2 le_top)
  have hgs : ContDiff ℝ 1 g := by
    have h : ContDiff ℝ ∞ g := by
      simp only [hg]
      fun_prop
    exact h.of_le (WithTop.coe_le_coe.2 le_top)
  have hCc : IsCompact C := by
    have hcl : IsClosed {q : ℝ × ℝ | (ρ q.2).2.2 ∈ Icc m' z₀} :=
      isClosed_Icc.preimage (by fun_prop)
    have e : C = (Icc (0 : ℝ) 1 ×ˢ Icc a b) ∩ {q : ℝ × ℝ | (ρ q.2).2.2 ∈ Icc m' z₀} := by
      ext q
      simp only [hC, mem_ofPred_eq, mem_inter_iff, mem_prod, and_assoc]
    rw [e]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right hcl
  have h0 : ∀ q ∈ C, g q = 0 → G q ≠ 0 := by
    rintro q ⟨-, hq2, hq3⟩ hgq
    simp only [hg, mul_eq_zero] at hgq
    simp only [hG]
    rcases hgq with (hq | hq) | hq
    · rw [hq, zero_smul, sub_zero]
      exact sub_ne_zero.2 (hmiss q.2 hq2 hq3)
    · have hq' : q.1 = 1 := by linarith
      rw [hq', one_smul, sub_sub, add_sub_cancel]
      exact sub_ne_zero.2 (hmiss₁ q.2 hq2 hq3)
    · have hn : (ρ q.2).2.2 ∉ Ioo m' z₀ := fun h => (hβpos _ h).ne' hq
      rw [hout _ hn, sub_self, smul_zero, sub_zero]
      exact sub_ne_zero.2 (hmiss q.2 hq2 hq3)
  filter_upwards [ae_finite_nondegenerate_zeros μ hGs hgs hCc h0] with v hv
  have hfun : ∀ q : ℝ × ℝ, G q - g q • v =
      ((ρ q.2).1, (ρ q.2).2.1) - sweepPoint K K₁ β v (q.1, (ρ q.2).2.2) := by
    intro q
    simp only [hG, hg, sweepPoint]
    abel
  have hiff : ∀ q : ℝ × ℝ, ((ρ q.2).1, (ρ q.2).2.1) = sweepPoint K K₁ β v (q.1, (ρ q.2).2.2) →
      G q = g q • v := by
    intro q hq
    rw [← sub_eq_zero, hfun, sub_eq_zero]
    exact hq
  refine ⟨hv.1.subset fun q hq => ⟨hq.1, hiff q hq.2⟩, fun q hq hq' => ?_⟩
  have h := hv.2 q hq (hiff q hq')
  rwa [funext hfun] at h

/-- **General position of the pushed interpolation and a point.** In the setting of
`RibbonGraphB.TailIndep.ae_finite_nondegenerate_zeros_sweepPoint`, let `x` be a point of the
plane at a height `h ∈ [m', z₀]`, different from `K h` and from `K₁ h`. For almost every vector
`v` the pushed interpolation at the height `h` misses `x` for all parameters in `[0, 1]`. -/
theorem ae_forall_ne_sweepPoint (μ : Measure (ℝ × ℝ)) [μ.IsAddHaarMeasure]
    {K K₁ : ℝ → ℝ × ℝ} (hK : ContDiff ℝ ∞ K) (hK₁ : ContDiff ℝ ∞ K₁) {m' z₀ : ℝ}
    (hout : ∀ z, z ∉ Ioo m' z₀ → K₁ z = K z) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hβpos : ∀ z ∈ Ioo m' z₀, 0 < β z) {x : ℝ × ℝ} {h : ℝ}
    (hh : h ∈ Icc m' z₀) (hx : x ≠ K h) (hx₁ : x ≠ K₁ h) :
    ∀ᵐ v ∂μ, ∀ α ∈ Icc (0 : ℝ) 1, x ≠ sweepPoint K K₁ β v (α, h) := by
  filter_upwards [ae_finite_nondegenerate_zeros_sweepPoint μ hK hK₁ hout hβ hβpos
    (ρ := fun _ => (x.1, x.2, h)) contDiff_const (a := 0) (b := 1) (fun _ _ _ => hx)
    (fun _ _ _ => hx₁)] with v hv α hα hxα
  refine ((Icc_infinite (zero_lt_one' ℝ)).image (f := fun s : ℝ => (α, s))
    (fun s _ s' _ hss => (Prod.mk.inj hss).2)).mono ?_ hv.1
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨⟨hα, hs, hh⟩, hxα⟩

/-- **The sweep.** Let `K`, `K₁` be smooth curves of the plane that agree outside the interval
`(m', z₀)` of heights, and let `ρ i` be finitely many smooth curves in space, on the parameter
intervals `[a i, b i]`, injective and pairwise disjoint on the open intervals, whose points at
heights in `[m', z₀]` lie neither on the graph of `K` nor on that of `K₁`. For every `ε > 0` there
is a smooth family `A (y, z)` of curves of the plane, equal to `K` for `y ≤ 0`, to `K₁` for
`1 ≤ y` and to `K z` at all heights `z` outside `(m', z₀)`, within `ε` of the segment from `K z`
to `K₁ z`, with the following properties. Call *event* a triple `(i, y, t)` with `t ∈ [a i, b i]`
such that `ρ i t` is at a height in `[m', z₀]` and on the graph of `A (y, ·)`. There are finitely
many events; each of them has `t` in the open interval `(a i, b i)`, `y` in `(0, 1)` and its
height in `(m', z₀)`, and the derivative at `(y, t)` of the horizontal difference between `ρ i t`
and the graph of `A (y, ·)` is invertible; two events at the same time `y` are equal. -/
theorem exists_sweep {ι : Type*} [Finite ι] {K K₁ : ℝ → ℝ × ℝ} (hK : ContDiff ℝ ∞ K)
    (hK₁ : ContDiff ℝ ∞ K₁) {m' z₀ : ℝ} (hmz : m' < z₀) (hout : ∀ z, z ∉ Ioo m' z₀ → K₁ z = K z)
    {ρ : ι → ℝ → ℝ × ℝ × ℝ} (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) {a b : ι → ℝ}
    (hinj : ∀ i j, ∀ t ∈ Ioo (a i) (b i), ∀ t' ∈ Ioo (a j) (b j), ρ i t = ρ j t' → i = j ∧ t = t')
    (hmiss : ∀ i, ∀ t ∈ Icc (a i) (b i), (ρ i t).2.2 ∈ Icc m' z₀ →
      ((ρ i t).1, (ρ i t).2.1) ≠ K (ρ i t).2.2)
    (hmiss₁ : ∀ i, ∀ t ∈ Icc (a i) (b i), (ρ i t).2.2 ∈ Icc m' z₀ →
      ((ρ i t).1, (ρ i t).2.1) ≠ K₁ (ρ i t).2.2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ A ∧ (∀ p : ℝ × ℝ, p.1 ≤ 0 → A p = K p.2) ∧
      (∀ p : ℝ × ℝ, 1 ≤ p.1 → A p = K₁ p.2) ∧ (∀ p : ℝ × ℝ, p.2 ∉ Ioo m' z₀ → A p = K p.2) ∧
      (∀ p : ℝ × ℝ, ∃ α ∈ Icc (0 : ℝ) 1, ‖A p - (K p.2 + α • (K₁ p.2 - K p.2))‖ < ε) ∧
      {e : ι × ℝ × ℝ | e.2.2 ∈ Icc (a e.1) (b e.1) ∧ (ρ e.1 e.2.2).2.2 ∈ Icc m' z₀ ∧
        ((ρ e.1 e.2.2).1, (ρ e.1 e.2.2).2.1) = A (e.2.1, (ρ e.1 e.2.2).2.2)}.Finite ∧
      (∀ i y t, t ∈ Icc (a i) (b i) → (ρ i t).2.2 ∈ Icc m' z₀ →
        ((ρ i t).1, (ρ i t).2.1) = A (y, (ρ i t).2.2) →
        t ∈ Ioo (a i) (b i) ∧ y ∈ Ioo (0 : ℝ) 1 ∧ (ρ i t).2.2 ∈ Ioo m' z₀ ∧
        (fderiv ℝ (fun q : ℝ × ℝ => ((ρ i q.2).1, (ρ i q.2).2.1) - A (q.1, (ρ i q.2).2.2))
          (y, t)).det ≠ 0) ∧
      ∀ i j y t t', t ∈ Icc (a i) (b i) → (ρ i t).2.2 ∈ Icc m' z₀ →
        ((ρ i t).1, (ρ i t).2.1) = A (y, (ρ i t).2.2) → t' ∈ Icc (a j) (b j) →
        (ρ j t').2.2 ∈ Icc m' z₀ → ((ρ j t').1, (ρ j t').2.1) = A (y, (ρ j t').2.2) →
        i = j ∧ t = t' := by
  obtain ⟨β, hβ, hβnn, hβ1, hβ0, hβpos⟩ := exists_contDiff_pos_on_Ioo hmz
  have hPout : ∀ (v : ℝ × ℝ) (α z : ℝ), z ∉ Ioo m' z₀ → sweepPoint K K₁ β v (α, z) = K z :=
    fun v α z hz => sweepPoint_of_eq (hout z hz) (hβ0 z hz) v α
  -- A generic small push `v`.
  have hae : ∀ᵐ v ∂(Measure.addHaar : Measure (ℝ × ℝ)), ∀ i,
      ({q : ℝ × ℝ | (q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Icc (a i) (b i) ∧ (ρ i q.2).2.2 ∈ Icc m' z₀) ∧
          ((ρ i q.2).1, (ρ i q.2).2.1) = sweepPoint K K₁ β v (q.1, (ρ i q.2).2.2)}.Finite ∧
        ∀ q : ℝ × ℝ, (q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Icc (a i) (b i) ∧ (ρ i q.2).2.2 ∈ Icc m' z₀) →
          ((ρ i q.2).1, (ρ i q.2).2.1) = sweepPoint K K₁ β v (q.1, (ρ i q.2).2.2) →
          (fderiv ℝ (fun q : ℝ × ℝ => ((ρ i q.2).1, (ρ i q.2).2.1) -
            sweepPoint K K₁ β v (q.1, (ρ i q.2).2.2)) q).det ≠ 0) ∧
      ∀ t, (t = a i ∨ t = b i) → t ∈ Icc (a i) (b i) → (ρ i t).2.2 ∈ Icc m' z₀ →
        ∀ α ∈ Icc (0 : ℝ) 1, ((ρ i t).1, (ρ i t).2.1) ≠ sweepPoint K K₁ β v (α, (ρ i t).2.2) := by
    refine eventually_all.2 fun i => ?_
    have hend : ∀ t, ∀ᵐ v ∂(Measure.addHaar : Measure (ℝ × ℝ)), t ∈ Icc (a i) (b i) →
        (ρ i t).2.2 ∈ Icc m' z₀ → ∀ α ∈ Icc (0 : ℝ) 1,
          ((ρ i t).1, (ρ i t).2.1) ≠ sweepPoint K K₁ β v (α, (ρ i t).2.2) := by
      intro t
      by_cases ht : t ∈ Icc (a i) (b i) ∧ (ρ i t).2.2 ∈ Icc m' z₀
      · exact (ae_forall_ne_sweepPoint _ hK hK₁ hout hβ hβpos ht.2 (hmiss i t ht.1 ht.2)
          (hmiss₁ i t ht.1 ht.2)).mono fun v hv _ _ => hv
      · exact Eventually.of_forall fun v h1 h2 => absurd ⟨h1, h2⟩ ht
    filter_upwards [ae_finite_nondegenerate_zeros_sweepPoint _ hK hK₁ hout hβ hβpos (hρ i)
      (hmiss i) (hmiss₁ i), hend (a i), hend (b i)] with v hv hva hvb
    refine ⟨hv, ?_⟩
    rintro t (rfl | rfl)
    · exact hva
    · exact hvb
  obtain ⟨v, hvε, hv⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.measure_ball_pos (Measure.addHaar : Measure (ℝ × ℝ)) (0 : ℝ × ℝ) hε).ne'
    (ae_restrict_of_ae hae)
  have hvn : ‖v‖ < ε := mem_ball_zero_iff.1 hvε
  -- The meetings of the pushed interpolation with the static curves, and the gap `κ` between
  -- their heights.
  set Z : ι → Set (ℝ × ℝ) := fun i => {q : ℝ × ℝ | (q.1 ∈ Icc (0 : ℝ) 1 ∧
    q.2 ∈ Icc (a i) (b i) ∧ (ρ i q.2).2.2 ∈ Icc m' z₀) ∧
    ((ρ i q.2).1, (ρ i q.2).2.1) = sweepPoint K K₁ β v (q.1, (ρ i q.2).2.2)} with hZ
  have hZfin : ∀ i, (Z i).Finite := fun i => (hv i).1.1
  obtain ⟨κ, hκ, hgap⟩ := exists_pos_forall_abs_sub_lt_imp_eq
    (S := ⋃ i, (fun q : ℝ × ℝ => (ρ i q.2).2.2) '' Z i)
    (finite_iUnion fun i => (hZfin i).image _)
  have hc : 0 < z₀ + κ - m' := by linarith
  -- The sweep.
  set al : ℝ × ℝ → ℝ :=
    fun p => Real.smoothTransition ((m' + p.1 * (z₀ + κ - m') - p.2) / κ) with hal
  have hal01 : ∀ p, al p ∈ Icc (0 : ℝ) 1 :=
    fun p => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hals : ContDiff ℝ ∞ al := by
    simp only [hal]
    exact Real.smoothTransition.contDiff.comp (by fun_prop)
  set A : ℝ × ℝ → ℝ × ℝ := fun p => sweepPoint K K₁ β v (al p, p.2) with hA
  have hAs : ContDiff ℝ ∞ A := (contDiff_sweepPoint hK hK₁ hβ v).comp (hals.prodMk contDiff_snd)
  have hA0 : ∀ p : ℝ × ℝ, p.1 ≤ 0 → A p = K p.2 := by
    intro p hp
    by_cases hz : p.2 ∈ Ioo m' z₀
    · have h1 := mul_nonpos_of_nonpos_of_nonneg hp hc.le
      have h0 : al p = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [hz.1]) hκ.le)
      simp only [hA, h0, sweepPoint_zero]
    · exact hPout v _ _ hz
  have hA1 : ∀ p : ℝ × ℝ, 1 ≤ p.1 → A p = K₁ p.2 := by
    intro p hp
    by_cases hz : p.2 ∈ Ioo m' z₀
    · have h1 := le_mul_of_one_le_left hc.le hp
      have h0 : al p = 1 := Real.smoothTransition.one_of_one_le
        ((one_le_div hκ).2 (by linarith [hz.2]))
      simp only [hA, h0, sweepPoint_one]
    · rw [hout _ hz]
      exact hPout v _ _ hz
  have hAout : ∀ p : ℝ × ℝ, p.2 ∉ Ioo m' z₀ → A p = K p.2 := fun p hz => hPout v _ _ hz
  have hAε : ∀ p : ℝ × ℝ, ∃ α ∈ Icc (0 : ℝ) 1,
      ‖A p - (K p.2 + α • (K₁ p.2 - K p.2))‖ < ε := by
    intro p
    refine ⟨al p, hal01 p, ?_⟩
    have e : A p - (K p.2 + al p • (K₁ p.2 - K p.2)) = (al p * (1 - al p) * β p.2) • v := by
      simp only [hA, sweepPoint]
      abel
    have h1 : |al p * (1 - al p) * β p.2| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (hal01 p).1 (sub_nonneg.2 (hal01 p).2)) (hβnn _))]
      exact mul_le_one₀ (mul_le_one₀ (hal01 p).2 (sub_nonneg.2 (hal01 p).2)
        (by linarith [(hal01 p).1])) (hβnn _) (hβ1 _)
    rw [e, norm_smul, Real.norm_eq_abs]
    calc |al p * (1 - al p) * β p.2| * ‖v‖ ≤ 1 * ‖v‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
      _ < ε := by rwa [one_mul]
  -- An event of the sweep is a meeting of the pushed interpolation.
  have hev : ∀ i y t, t ∈ Icc (a i) (b i) → (ρ i t).2.2 ∈ Icc m' z₀ →
      ((ρ i t).1, (ρ i t).2.1) = A (y, (ρ i t).2.2) →
      (al (y, (ρ i t).2.2), t) ∈ Z i ∧
        (m' + y * (z₀ + κ - m') - (ρ i t).2.2) / κ ∈ Ioo (0 : ℝ) 1 ∧
        t ∈ Ioo (a i) (b i) ∧ y ∈ Ioo (0 : ℝ) 1 ∧ (ρ i t).2.2 ∈ Ioo m' z₀ := by
    intro i y t ht hh hzero
    have hmem : (al (y, (ρ i t).2.2), t) ∈ Z i := ⟨⟨hal01 _, ht, hh⟩, hzero⟩
    have hu : (m' + y * (z₀ + κ - m') - (ρ i t).2.2) / κ ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · by_contra hcon
        have h0 : al (y, (ρ i t).2.2) = 0 := Real.smoothTransition.zero_of_nonpos (not_lt.1 hcon)
        have h1 : A (y, (ρ i t).2.2) = K (ρ i t).2.2 := by simp only [hA, h0, sweepPoint_zero]
        exact hmiss i t ht hh (hzero.trans h1)
      · by_contra hcon
        have h0 : al (y, (ρ i t).2.2) = 1 := Real.smoothTransition.one_of_one_le (not_lt.1 hcon)
        have h1 : A (y, (ρ i t).2.2) = K₁ (ρ i t).2.2 := by simp only [hA, h0, sweepPoint_one]
        exact hmiss₁ i t ht hh (hzero.trans h1)
    have hhI : (ρ i t).2.2 ∈ Ioo m' z₀ := by
      by_contra hcon
      exact hmiss i t ht hh (hzero.trans (hAout _ hcon))
    have hy : y ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · by_contra hcon
        exact hmiss i t ht hh (hzero.trans (hA0 (y, _) (not_lt.1 hcon)))
      · by_contra hcon
        exact hmiss₁ i t ht hh (hzero.trans (hA1 (y, _) (not_lt.1 hcon)))
    have hne : ∀ t', (t' = a i ∨ t' = b i) → t ≠ t' := by
      rintro t' ht' rfl
      exact (hv i).2 t ht' ht hh _ (hal01 _) hzero
    exact ⟨hmem, hu, ⟨lt_of_le_of_ne ht.1 (Ne.symm (hne _ (Or.inl rfl))),
      lt_of_le_of_ne ht.2 (hne _ (Or.inr rfl))⟩, hy, hhI⟩
  -- Finitely many events.
  have hfin : {e : ι × ℝ × ℝ | e.2.2 ∈ Icc (a e.1) (b e.1) ∧ (ρ e.1 e.2.2).2.2 ∈ Icc m' z₀ ∧
      ((ρ e.1 e.2.2).1, (ρ e.1 e.2.2).2.1) = A (e.2.1, (ρ e.1 e.2.2).2.2)}.Finite := by
    have hfinU : (⋃ i, (fun q : ℝ × ℝ => (i, q)) '' Z i).Finite :=
      finite_iUnion fun i => (hZfin i).image _
    refine Finite.of_finite_image
      (f := fun e : ι × ℝ × ℝ => (e.1, (al (e.2.1, (ρ e.1 e.2.2).2.2), e.2.2)))
      (hfinU.subset ?_) ?_
    · rintro _ ⟨⟨i, y, t⟩, ⟨ht, hh, hzero⟩, rfl⟩
      exact mem_iUnion.2 ⟨i, _, (hev i y t ht hh hzero).1, rfl⟩
    · rintro ⟨i, y, t⟩ ⟨ht, hh, hzero⟩ ⟨i', y', t'⟩ ⟨ht', hh', hzero'⟩ heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, hα, rfl⟩ := heq
      have hu := (hev i y t ht hh hzero).2.1
      have hu' := (hev i y' t ht' hh' hzero').2.1
      have huu : (m' + y * (z₀ + κ - m') - (ρ i t).2.2) / κ =
          (m' + y' * (z₀ + κ - m') - (ρ i t).2.2) / κ := by
        rcases lt_trichotomy ((m' + y * (z₀ + κ - m') - (ρ i t).2.2) / κ)
          ((m' + y' * (z₀ + κ - m') - (ρ i t).2.2) / κ) with h | h | h
        · exact absurd hα (Real.smoothTransition_lt_of_lt hu.1.le hu'.2.le h).ne
        · exact h
        · exact absurd hα (Real.smoothTransition_lt_of_lt hu'.1.le hu.2.le h).ne'
      have h1 := (div_left_inj' hκ.ne').1 huu
      have h2 : y * (z₀ + κ - m') = y' * (z₀ + κ - m') := by linarith
      rw [mul_right_cancel₀ hc.ne' h2]
  -- Every event is nondegenerate.
  have hdet : ∀ i y t, t ∈ Icc (a i) (b i) → (ρ i t).2.2 ∈ Icc m' z₀ →
      ((ρ i t).1, (ρ i t).2.1) = A (y, (ρ i t).2.2) →
      (fderiv ℝ (fun q : ℝ × ℝ => ((ρ i q.2).1, (ρ i q.2).2.1) - A (q.1, (ρ i q.2).2.2))
        (y, t)).det ≠ 0 := by
    intro i y t ht hh hzero
    obtain ⟨hmem, hu, -, -, -⟩ := hev i y t ht hh hzero
    set H : ℝ × ℝ → ℝ × ℝ := fun q => ((ρ i q.2).1, (ρ i q.2).2.1) -
      sweepPoint K K₁ β v (q.1, (ρ i q.2).2.2) with hH
    set Ψ : ℝ × ℝ → ℝ × ℝ := fun q => (al (q.1, (ρ i q.2).2.2), q.2) with hΨ
    have hHs : ContDiff ℝ ∞ H := by
      have hP := contDiff_sweepPoint hK hK₁ hβ v
      have hρi := hρ i
      simp only [hH]
      fun_prop
    have hΨs : ContDiff ℝ ∞ Ψ := by
      have hρi := hρ i
      simp only [hΨ]
      fun_prop
    have hcomp : (fun q : ℝ × ℝ => ((ρ i q.2).1, (ρ i q.2).2.1) - A (q.1, (ρ i q.2).2.2)) =
        H ∘ Ψ := rfl
    rw [hcomp, fderiv_comp _ (hHs.differentiable (by simp)).differentiableAt
      (hΨs.differentiable (by simp)).differentiableAt]
    refine det_comp_ne_zero_of_injective ((hv i).1.2 _ hmem.1 hmem.2) ?_
    have hA' : HasDerivAt (fun s => Ψ (s, t))
        (deriv Real.smoothTransition ((m' + y * (z₀ + κ - m') - (ρ i t).2.2) / κ) *
          ((z₀ + κ - m') / κ), 0) y := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const y t)
      have hχ : HasDerivAt Real.smoothTransition
          (deriv Real.smoothTransition ((m' + y * (z₀ + κ - m') - (ρ i t).2.2) / κ))
          ((m' + y * (z₀ + κ - m') - (ρ i t).2.2) / κ) :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable
          (by simp)).differentiableAt.hasDerivAt
      have hin : HasDerivAt (fun s : ℝ => (m' + s * (z₀ + κ - m') - (ρ i t).2.2) / κ)
          ((z₀ + κ - m') / κ) y := by
        have h := ((((hasDerivAt_id y).mul_const (z₀ + κ - m')).const_add m').sub_const
          (ρ i t).2.2).div_const κ
        simpa using h
      exact hχ.comp y hin
    have hB' : HasDerivAt (fun s => Ψ (y, s)) (deriv (fun s => al (y, (ρ i s).2.2)) t, 1) t := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_id t)
      have h : ContDiff ℝ ∞ (fun s => al (y, (ρ i s).2.2)) := by
        have hρi := hρ i
        fun_prop
      exact (h.differentiable (by simp)).differentiableAt.hasDerivAt
    refine injective_fderiv_of_partials (hΨs.differentiable (by simp)).differentiableAt hA' hB' ?_
    have hpos := Real.deriv_smoothTransition_pos hu.1 hu.2
    simp only [mul_one, zero_mul, sub_zero]
    exact (mul_pos hpos (div_pos hc hκ)).ne'
  -- Two events at the same time are the same event.
  have hsame : ∀ i j y t t', t ∈ Icc (a i) (b i) → (ρ i t).2.2 ∈ Icc m' z₀ →
      ((ρ i t).1, (ρ i t).2.1) = A (y, (ρ i t).2.2) → t' ∈ Icc (a j) (b j) →
      (ρ j t').2.2 ∈ Icc m' z₀ → ((ρ j t').1, (ρ j t').2.1) = A (y, (ρ j t').2.2) →
      i = j ∧ t = t' := by
    intro i j y t t' ht hh hzero ht' hh' hzero'
    obtain ⟨hmem, hu, htI, -, -⟩ := hev i y t ht hh hzero
    obtain ⟨hmem', hu', htI', -, -⟩ := hev j y t' ht' hh' hzero'
    have hheq : (ρ i t).2.2 = (ρ j t').2.2 := by
      refine hgap _ (mem_iUnion.2 ⟨i, _, hmem, rfl⟩) _ (mem_iUnion.2 ⟨j, _, hmem', rfl⟩) ?_
      have h1 := (div_pos_iff_of_pos_right hκ).1 hu.1
      have h2 := (div_lt_one hκ).1 hu.2
      have h3 := (div_pos_iff_of_pos_right hκ).1 hu'.1
      have h4 := (div_lt_one hκ).1 hu'.2
      rw [abs_lt]
      constructor <;> linarith
    refine hinj i j t htI t' htI' ?_
    have hxy : ((ρ i t).1, (ρ i t).2.1) = ((ρ j t').1, (ρ j t').2.1) := by
      rw [hzero, hzero', hheq]
    exact Prod.ext (Prod.mk.inj hxy).1 (Prod.ext (Prod.mk.inj hxy).2 hheq)
  exact ⟨A, hAs, hA0, hA1, hAout, hAε, hfin, fun i y t ht hh hzero =>
    ⟨(hev i y t ht hh hzero).2.2.1, (hev i y t ht hh hzero).2.2.2.1,
      (hev i y t ht hh hzero).2.2.2.2, hdet i y t ht hh hzero⟩, hsame⟩

end RibbonGraphB.TailIndep
