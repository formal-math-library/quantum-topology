/-
General position of a descending arc and finitely many curves, for the existence of tails of the
coupons of a ribbon diagram.
-/
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# A descending arc misses finitely many curves after a small generic push

Points of space are triples `(x, y, t)` with the height `t` last. An arc that descends is the
graph `t ↦ (a t, t)` of a map `a` from heights to horizontal positions. Pushing it by
`φ t • v`, for a function `φ` of the height and a horizontal vector `v`, gives the arc
`RibbonGraphB.TailExists.pushedGraph a φ v`.

## Main results

* `RibbonGraphB.TailExists.ae_forall_pushedGraph_ne`: for a differentiable curve `γ` and almost
  every `v`, the pushed arc does not meet `γ` at the heights where `φ` does not vanish.
* `RibbonGraphB.TailExists.exists_norm_lt_forall_pushedGraph_ne`: the same for countably many
  curves at once, with `v` as small as we please.

The reason is that the pushed arc meets `γ s` only for one value of `v`, which is a differentiable
function of the single parameter `s`; the values of such a function form a set of measure zero in
the plane.
-/

open Set MeasureTheory Filter Topology

namespace RibbonGraphB.TailExists

/-- The graph over the height of the map `a`, pushed horizontally by `φ t • v` at the height
`t`: the arc `t ↦ (a t + φ t • v, t)` in space. -/
def pushedGraph (a : ℝ → ℝ × ℝ) (φ : ℝ → ℝ) (v : ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  ((a t).1 + φ t * v.1, (a t).2 + φ t * v.2, t)

@[simp]
theorem pushedGraph_height (a : ℝ → ℝ × ℝ) (φ : ℝ → ℝ) (v : ℝ × ℝ) (t : ℝ) :
    (pushedGraph a φ v t).2.2 = t :=
  rfl

/-- Where `φ` vanishes the pushed arc is the graph of `a`. -/
theorem pushedGraph_of_eq_zero (a : ℝ → ℝ × ℝ) {φ : ℝ → ℝ} (v : ℝ × ℝ) {t : ℝ} (h : φ t = 0) :
    pushedGraph a φ v t = ((a t).1, (a t).2, t) := by
  simp [pushedGraph, h]

/-- A continuous linear map of the plane to itself that factors through the first coordinate has
determinant zero. -/
theorem det_comp_fst_eq_zero (L : ℝ →L[ℝ] ℝ × ℝ) :
    (L.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).det = 0 := by
  change LinearMap.det ((L.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = 0
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
  intro h
  have hmem : ((0 : ℝ), (1 : ℝ)) ∈ LinearMap.ker
      ((L.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
    simp
  rw [h, Submodule.mem_bot, Prod.mk_eq_zero] at hmem
  exact one_ne_zero hmem.2

/-- The values of a map that is differentiable on a set of real numbers form a set of measure
zero in the plane. -/
theorem addHaar_image_eq_zero_of_differentiableOn_real (μ : Measure (ℝ × ℝ))
    [μ.IsAddHaarMeasure] {Ψ : ℝ → ℝ × ℝ} {S : Set ℝ}
    (hΨ : ∀ s ∈ S, DifferentiableAt ℝ Ψ s) : μ (Ψ '' S) = 0 := by
  have himage : Ψ '' S = (fun p : ℝ × ℝ => Ψ p.1) '' (S ×ˢ (univ : Set ℝ)) := by
    ext w
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨(s, 0), ⟨hs, mem_univ _⟩, rfl⟩
    · rintro ⟨p, ⟨hp, -⟩, rfl⟩
      exact ⟨p.1, hp, rfl⟩
  rw [himage]
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    (f' := fun p => (fderiv ℝ Ψ p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (fun p hp => ?_)
    (fun p _ => det_comp_fst_eq_zero _)
  exact ((hΨ p.1 hp.1).hasFDerivAt.comp p hasFDerivAt_fst).hasFDerivWithinAt

/-- **General position of a descending arc and a curve.** Let `γ` be a differentiable curve in
space, and `a`, `φ` differentiable functions of the height. For almost every horizontal vector
`v`, the graph of `a` pushed by `φ • v` does not pass through `γ s` for any `s` at whose height
`φ` does not vanish. -/
theorem ae_forall_pushedGraph_ne (μ : Measure (ℝ × ℝ)) [μ.IsAddHaarMeasure]
    {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ) {a : ℝ → ℝ × ℝ} (ha : Differentiable ℝ a)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) :
    ∀ᵐ v ∂μ, ∀ s, φ (γ s).2.2 ≠ 0 → pushedGraph a φ v (γ s).2.2 ≠ γ s := by
  set Ψ : ℝ → ℝ × ℝ := fun s =>
    (φ (γ s).2.2)⁻¹ • (((γ s).1, (γ s).2.1) - a (γ s).2.2) with hΨ
  set S : Set ℝ := {s | φ (γ s).2.2 ≠ 0} with hS
  have hheight : Differentiable ℝ fun s => (γ s).2.2 :=
    differentiable_snd.comp (differentiable_snd.comp hγ)
  have hhor : Differentiable ℝ fun s => ((γ s).1, (γ s).2.1) :=
    (differentiable_fst.comp hγ).prodMk (differentiable_fst.comp (differentiable_snd.comp hγ))
  have hdiff : ∀ s ∈ S, DifferentiableAt ℝ Ψ s := by
    intro s hs
    refine DifferentiableAt.smul (DifferentiableAt.inv ((hφ.comp hheight) s) hs) ?_
    exact (hhor s).sub ((ha.comp hheight) s)
  have hnull : μ (Ψ '' S) = 0 := addHaar_image_eq_zero_of_differentiableOn_real μ hdiff
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with v hv s hs heq
  refine hv ⟨s, hs, ?_⟩
  have h1 : (a (γ s).2.2).1 + φ (γ s).2.2 * v.1 = (γ s).1 := congrArg Prod.fst heq
  have h2 : (a (γ s).2.2).2 + φ (γ s).2.2 * v.2 = (γ s).2.1 :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) heq
  simp only [hΨ]
  ext
  · simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    rw [← h1, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  · simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    rw [← h2, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]

/-- **General position of a descending arc and countably many curves, with a small push.** Let
`γ i` be countably many differentiable curves in space, and `a`, `φ` differentiable functions of
the height. Horizontal vectors `v` as small as we please have the property: the graph of `a`
pushed by `φ • v` does not pass through `γ i s` for any `i` and any `s` at whose height `φ` does
not vanish. -/
theorem exists_norm_lt_forall_pushedGraph_ne {ι : Type*} [Countable ι]
    {γ : ι → ℝ → ℝ × ℝ × ℝ} (hγ : ∀ i, Differentiable ℝ (γ i)) {a : ℝ → ℝ × ℝ}
    (ha : Differentiable ℝ a) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ × ℝ, ‖v‖ < ε ∧
      ∀ i s, φ (γ i s).2.2 ≠ 0 → pushedGraph a φ v (γ i s).2.2 ≠ γ i s := by
  have hae : ∀ᵐ v ∂(Measure.addHaar : Measure (ℝ × ℝ)),
      ∀ i s, φ (γ i s).2.2 ≠ 0 → pushedGraph a φ v (γ i s).2.2 ≠ γ i s :=
    ae_all_iff.mpr fun i => ae_forall_pushedGraph_ne _ (hγ i) ha hφ
  have hpos : 0 < (Measure.addHaar : Measure (ℝ × ℝ)) (Metric.ball (0 : ℝ × ℝ) ε) :=
    Metric.measure_ball_pos _ _ hε
  by_contra hcon
  have hsub : Metric.ball (0 : ℝ × ℝ) ε ⊆
      {v | ¬∀ i s, φ (γ i s).2.2 ≠ 0 → pushedGraph a φ v (γ i s).2.2 ≠ γ i s} := by
    intro v hv hgood
    exact hcon ⟨v, by simpa using hv, hgood⟩
  exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hae))

end RibbonGraphB.TailExists
