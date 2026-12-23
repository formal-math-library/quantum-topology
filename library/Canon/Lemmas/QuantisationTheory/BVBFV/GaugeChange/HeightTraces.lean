/-
Traces at height zero and the coefficients of a form near the parts of the boundary.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.PartsChart
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Lemmas.Manifold.ChartPath
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Orthant.Extension

/-!
# Traces at height zero

On the model half space the projection to height zero splits a product of functions and constant
forms of two points into parts which keep the conditions on the parts of the boundary: a function
less its trace times a form on tangential vectors, or a function times a form which is zero on
them.  A smooth function on pairs of points of the half space extends to the space.

## Main definitions

* `QuantisationTheory.BVBFV.heightProjection`: the projection to height zero, and the identity.
* `QuantisationTheory.BVBFV.heightDefect`: weighted sums of the traces of a function of two points.

## Main results

* `QuantisationTheory.BVBFV.exists_contDiff_eqOn_halfSpaces`
* `QuantisationTheory.BVBFV.eq_zero_of_vanishesOnParts`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ}

/-- The identity and the projection to height zero. -/
def heightProjection (n : ℕ) (i : Bool) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  bif i then ContinuousLinearMap.id ℝ _ -
      (EuclideanSpace.proj (0 : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single 0 1)
  else ContinuousLinearMap.id ℝ _

/-- The projection lands at height zero. -/
theorem heightProjection_true_apply_zero (u : EuclideanSpace ℝ (Fin (n + 1))) :
    heightProjection n true u 0 = 0 := by
  simp [heightProjection]

/-- The projection fixes height zero. -/
theorem heightProjection_apply_of_zero (i : Bool) {u : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : u 0 = 0) : heightProjection n i u = u := by
  cases i <;> simp [heightProjection, hu]

/-- Both projections keep the half space. -/
theorem heightProjection_apply_nonneg (i : Bool) {u : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : 0 ≤ u 0) : 0 ≤ heightProjection n i u 0 := by
  cases i <;> simp [heightProjection, hu]

/-- A weighted sum of the traces of a function of two points. -/
def heightDefect (w w' : Bool → ℝ)
    (φ : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ k, ∑ l, w k * w' l * φ (heightProjection n k u.1, heightProjection n l u.2)

/-- A weighted sum of the traces of a function of one point. -/
def heightTrace (w : Bool → ℝ) (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ k, w k * g (heightProjection n k u)

/-- Traces of sums of products are sums of products of traces. -/
theorem heightDefect_sum_mul {κ : Type*} [Fintype κ] (w w' : Bool → ℝ)
    (g g' : κ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    heightDefect w w' (fun v => ∑ i, g i v.1 * g' i v.2) u =
      ∑ i, heightTrace w (g i) u.1 * heightTrace w' (g' i) u.2 := by
  simp only [heightDefect, heightTrace, Finset.mul_sum, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The weights of the two parts: the trace is subtracted with the form on tangential vectors. -/
def partWeight (μ : ℝ) : Bool → Bool → ℝ
  | _, false => 1
  | true, true => -μ
  | false, true => 0

/-- A constant form split into its part on tangential vectors and the rest. -/
def partForm {p : ℕ} (i : Bool) (α : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ :=
  bif i then α.compContinuousLinearMap (heightProjection n true)
  else α - α.compContinuousLinearMap (heightProjection n true)

/-- The two parts, weighted, give back the form, or its trace. -/
theorem sum_partWeight_smul_partForm {p : ℕ} (μ : ℝ) (k : Bool)
    (α : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ) :
    ∑ i, partWeight μ i k • partForm i α =
      (bif k then -μ else 1) • α.compContinuousLinearMap (heightProjection n k) := by
  cases k
  · simp only [Fintype.sum_bool, partWeight, partForm, cond_true, cond_false, one_smul,
      add_sub_cancel]
    rfl
  · simp [partWeight, partForm]

/-- The rest is zero on tangential vectors. -/
theorem partForm_false_apply_eq_zero {p : ℕ}
    (α : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ)
    {v : Fin p → EuclideanSpace ℝ (Fin (n + 1))} (hv : ∀ i, v i 0 = 0) :
    partForm false α v = 0 := by
  show α v - α (heightProjection n true ∘ v) = 0
  rw [show heightProjection n true ∘ v = v from
    funext fun i => heightProjection_apply_of_zero _ (hv i), sub_self]

/-- A function less its trace vanishes at height zero. -/
theorem heightTrace_partWeight_one (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u 0 = 0) :
    heightTrace (partWeight 1 true) g u = 0 := by
  simp [heightTrace, partWeight, heightProjection_apply_of_zero _ hu]

/-- **Extension from pairs of points of the half space.** -/
theorem exists_contDiff_eqOn_halfSpaces
    {f : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ContDiffOn ℝ ∞ f {u | 0 ≤ u.1 0 ∧ 0 ≤ u.2 0}) :
    ∃ g, ContDiff ℝ ∞ g ∧ EqOn g f {u | 0 ≤ u.1 0 ∧ 0 ≤ u.2 0} := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let e : E := EuclideanSpace.single 0 1
  let L : (Fin 2 → ℝ) × (E × E) → E × E := fun p =>
    (heightProjection n true p.2.1 + p.1 0 • e, heightProjection n true p.2.2 + p.1 1 • e)
  have h0 : ∀ (u : E) (s : ℝ), (heightProjection n true u + s • e) 0 = s := fun u s => by
    show heightProjection n true u 0 + s * (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0 = s
    simp [heightProjection_true_apply_zero]
  have hL : ContDiff ℝ ∞ L :=
    (((heightProjection n true).contDiff.comp (contDiff_fst.comp contDiff_snd)).add
      (((contDiff_apply ℝ ℝ (0 : Fin 2)).comp contDiff_fst).smul contDiff_const)).prodMk
    (((heightProjection n true).contDiff.comp (contDiff_snd.comp contDiff_snd)).add
      (((contDiff_apply ℝ ℝ (1 : Fin 2)).comp contDiff_fst).smul contDiff_const))
  obtain ⟨G, hG, hGf⟩ := exists_contDiff_eqOn_orthant 2 (E × E) ℝ (f ∘ L)
    (hf.comp hL.contDiffOn fun p hp =>
      ⟨(h0 p.2.1 (p.1 0)).ge.trans' (hp 0), (h0 p.2.2 (p.1 1)).ge.trans' (hp 1)⟩)
  refine ⟨fun u => G (![u.1 0, u.2 0], u), hG.comp (ContDiff.prodMk (contDiff_pi.2 fun i => ?_)
    contDiff_id), fun u hu => ?_⟩
  · fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.comp contDiff_snd
  · have hdec : ∀ w : E, heightProjection n true w + w 0 • e = w := fun w => by
      simp [heightProjection, e]
    refine (hGf (x := (![u.1 0, u.2 0], u)) (Fin.forall_fin_two.2 ⟨hu.1, hu.2⟩)).trans ?_
    show f (heightProjection n true u.1 + u.1 0 • e, heightProjection n true u.2 + u.2 0 • e) = f u
    rw [hdec, hdec]

open _root_.BVBFV Manifold Manifold.LocalCohomology

variable {P : PolarisedManifold n} {m : ℕ} {ν : P.PairForm m}

/-- **A reading in two charts is zero on tangential vectors over a part**, also at pairs of equal
points. -/
theorem eq_zero_of_vanishesOnParts
    (hν : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ν) (h : VanishesOnParts P univ ν)
    {c e : P.M} {u v : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : u ∈ (extChartAt (𝓡∂ (n + 1)) c).target) (hv : v ∈ (extChartAt (𝓡∂ (n + 1)) e).target)
    (w : Fin m → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    ((extChartAt (𝓡∂ (n + 1)) c).symm u ∈ P.incl '' P.aPart → (∀ i, (w i).1 0 = 0) →
        formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (c, e) ν (u, v) w = 0) ∧
      ((extChartAt (𝓡∂ (n + 1)) e).symm v ∈ P.incl '' P.bPart → (∀ i, (w i).2 0 = 0) →
        formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (c, e) ν (u, v) w = 0) := by
  let I := 𝓡∂ (n + 1)
  let φ : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun z => formInChartB (I.prod I) (c, e) ν z w
  have hφ : ∀ z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
      z.1 ∈ (extChartAt I c).target → z.2 ∈ (extChartAt I e).target →
      ContinuousWithinAt φ ((extChartAt I c).target ×ˢ (extChartAt I e).target) z := by
    intro z hz₁ hz₂
    have ht : (extChartAt (I.prod I) (c, e)).target =
        (extChartAt I c).target ×ˢ (extChartAt I e).target := by
      rw [extChartAt_prod]; rfl
    have hc := ((ContinuousAlternatingMap.apply ℝ
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ℝ w).continuous
        |>.comp_continuousOn (hν (c, e)).continuousOn) z (by rw [ht]; exact ⟨hz₁, hz₂⟩)
    rw [ht] at hc
    exact hc
  -- off one value of the other point the reading is zero, so everywhere
  have hlim : ∀ {d : P.M} {a : EuclideanSpace ℝ (Fin (n + 1))} (p : P.M)
      (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ), a ∈ (extChartAt I d).target →
      ContinuousWithinAt ψ (extChartAt I d).target a →
      (∀ b ∈ (extChartAt I d).target, (extChartAt I d).symm b ≠ p → ψ b = 0) → ψ a = 0 := by
    intro d a p ψ ha hψ hz
    by_cases hap : (extChartAt I d).symm a = p
    swap
    · exact hz a ha hap
    let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t => a + t • EuclideanSpace.single 0 1
    have hγ : Tendsto γ (𝓝[>] 0) (𝓝[(extChartAt I d).target] a) := by
      have hc : Tendsto γ (𝓝[>] 0) (𝓝 a) :=
        ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 a
          (by simp)).mono_left nhdsWithin_le_nhds
      have hr : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ range I := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have ha0 : 0 ≤ a 0 := by
          have := extChartAt_target_subset_range (I := I) d ha
          rw [range_modelWithCornersEuclideanHalfSpace] at this
          exact this
        rw [range_modelWithCornersEuclideanHalfSpace]
        show 0 ≤ (a + t • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0
        simp
        linarith
      rw [nhdsWithin_extChartAt_target_eq_of_mem ha]
      exact tendsto_nhdsWithin_iff.2 ⟨hc, hr⟩
    refine tendsto_nhds_unique (hψ.tendsto.comp hγ) ((tendsto_const_nhds (x := (0 : ℝ))).congr' ?_)
    filter_upwards [hγ self_mem_nhdsWithin, self_mem_nhdsWithin] with t hmem (ht : 0 < t)
    refine (hz _ hmem fun he => ?_).symm
    have h1 := congrArg (fun b : EuclideanSpace ℝ (Fin (n + 1)) => b 0)
      ((extChartAt I d).symm.injOn hmem ha (he.trans hap.symm))
    simp [γ] at h1
    linarith
  constructor
  · rintro ⟨y, hy, hyu⟩ hw
    refine hlim ((extChartAt I c).symm u) (fun b => φ (u, b)) hv ?_ fun b hb hne => ?_
    · exact (hφ (u, v) hu hv).comp (continuous_const.prodMk continuous_id).continuousWithinAt
        fun b hb => ⟨hu, hb⟩
    · show φ (u, b) = 0
      simp only [φ]
      rw [formInChartB_prod_apply ν hu hb]
      rw [← hyu] at hne ⊢
      refine (vanishesOnParts_iff.1 h).1 y hy _ hne.symm (mem_univ _) _ fun i => ?_
      rw [hyu]
      exact tangentCoordChange_symm_apply_zero hu ⟨y, hyu⟩ (hw i)
  · rintro ⟨y, hy, hyv⟩ hw
    refine hlim ((extChartAt I e).symm v) (fun b => φ (b, v)) hu ?_ fun b hb hne => ?_
    · exact (hφ (u, v) hu hv).comp (f := fun b => (b, v)) (s := (extChartAt I c).target)
        (continuous_id.prodMk continuous_const).continuousWithinAt fun b hb => ⟨hb, hv⟩
    · show φ (b, v) = 0
      simp only [φ]
      rw [formInChartB_prod_apply ν hb hv]
      rw [← hyv] at hne ⊢
      refine (vanishesOnParts_iff.1 h).2 y hy _ hne (mem_univ _) _ fun i => ?_
      rw [hyv]
      exact tangentCoordChange_symm_apply_zero hv ⟨y, hyv⟩ (hw i)

end QuantisationTheory.BVBFV
