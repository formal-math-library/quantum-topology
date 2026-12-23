import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The shear between two planes over one base

Two subspaces of a Euclidean space, given by their orthogonal projections, are graphs over the
vectors orthogonal to a unit vector `e` unless they contain it.  When, beyond a vector `f`
orthogonal to `e`, they lie over the same vectors, one unipotent shear carries the first into the
second: it moves along `e` by the two slopes and, as far as a vector has a component along `f`,
from the lift of `f` in the first to that in the second.  The shear depends continuously on the
projections, is the identity for equal planes and runs straight back to the identity through
invertible maps.

## Main definitions

* `TangleGeneral.graphSlope e P`: the slope of the range of a projection over `eᗮ`.
* `TangleGeneral.graphShift e f P Q`: the shear less the identity.
* `TangleGeneral.graphShear e f P Q σ`: the identity plus `σ` times it.

## Main results

* `TangleGeneral.graphShear_mem_range`: at `σ = 1` it carries one plane into the other.
* `TangleGeneral.eq_zero_of_graphShear_eq_zero`: it is injective at every time.
* `TangleGeneral.continuousAt_graphShift`: continuity.
-/

open Filter
open scoped InnerProductSpace Topology

noncomputable section

namespace TangleGeneral

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (e f : V) (P Q : V →L[ℝ] V)

/-- The vector orthogonal to `e` with which the inner product gives the component along `e` of
the vectors of the range of `P`, when `e` is not among them. -/
def graphSlope : V :=
  (1 - ⟪e, P e⟫_ℝ)⁻¹ • (P e - ⟪e, P e⟫_ℝ • e)

/-- The part orthogonal to `e` of the vector of the range of `P` with component one along `f`. -/
def graphLift : V :=
  (⟪f, P f⟫_ℝ)⁻¹ • (P f - ⟪e, P f⟫_ℝ • e)

/-- The move along `e` and along the difference of the lifts which carries the range of `P` into
that of `Q`. -/
def graphShift : V →L[ℝ] V :=
  (innerSL ℝ f).smulRight (graphLift e f Q - graphLift e f P) +
    (innerSL ℝ (graphSlope e Q - graphSlope e P) +
      ⟪graphSlope e Q, graphLift e f Q - graphLift e f P⟫_ℝ • innerSL ℝ f).smulRight e

/-- The shear at a time: the identity plus the time times the move. -/
def graphShear (σ : ℝ) : V →L[ℝ] V :=
  1 + σ • graphShift e f P Q

/-- The move of a vector. -/
theorem graphShift_apply (y : V) :
    graphShift e f P Q y = ⟪f, y⟫_ℝ • (graphLift e f Q - graphLift e f P) +
      (⟪graphSlope e Q - graphSlope e P, y⟫_ℝ +
        ⟪graphSlope e Q, graphLift e f Q - graphLift e f P⟫_ℝ * ⟪f, y⟫_ℝ) • e := by
  simp [graphShift, inner_sub_left]

/-- The shear of a vector. -/
theorem graphShear_apply (σ : ℝ) (y : V) :
    graphShear e f P Q σ y = y + σ • graphShift e f P Q y := by
  simp [graphShear]

/-- Equal planes are not moved. -/
@[simp]
theorem graphShift_self : graphShift e f P P = 0 := by
  ext y
  simp [graphShift_apply]

/-- At time zero nothing moves. -/
@[simp]
theorem graphShear_zero : graphShear e f P Q 0 = 1 := by
  simp [graphShear]

/-- Between equal planes nothing moves. -/
@[simp]
theorem graphShear_self (σ : ℝ) : graphShear e f P P σ = 1 := by
  simp [graphShear]

variable {e f P Q} (he : ‖e‖ = 1) (hef : ⟪e, f⟫_ℝ = 0)
include he

/-- The slope is orthogonal to `e`. -/
theorem inner_graphSlope : ⟪e, graphSlope e P⟫_ℝ = 0 := by
  simp [graphSlope, inner_smul_right, inner_sub_right, he]

/-- So is the lift. -/
theorem inner_graphLift : ⟪e, graphLift e f P⟫_ℝ = 0 := by
  simp [graphLift, inner_smul_right, inner_sub_right, he]

omit he in
/-- The lift has component one along `f`, when `f` is not orthogonal to the plane. -/
theorem inner_graphLift_right (hef : ⟪e, f⟫_ℝ = 0) (hf : ⟪f, P f⟫_ℝ ≠ 0) :
    ⟪f, graphLift e f P⟫_ℝ = 1 := by
  simp [graphLift, inner_smul_right, inner_sub_right, real_inner_comm e f, hef, hf]

include hef

/-- **The shears are injective**, when the lifts have one component along `f`. -/
theorem eq_zero_of_graphShear_eq_zero
    (hf : ⟪f, graphLift e f P⟫_ℝ = ⟪f, graphLift e f Q⟫_ℝ) {σ : ℝ} {y : V}
    (h : graphShear e f P Q σ y = 0) : y = 0 := by
  have hfe : ⟪f, e⟫_ℝ = 0 := by rw [real_inner_comm, hef]
  rw [graphShear_apply, graphShift_apply] at h
  have hy : ⟪f, y⟫_ℝ = 0 := by
    simpa [inner_add_right, inner_smul_right, inner_sub_right, hf, hfe] using
      congrArg (fun v ↦ ⟪f, v⟫_ℝ) h
  simp only [hy, zero_smul, zero_add, mul_zero, add_zero] at h
  have hs : ⟪graphSlope e Q - graphSlope e P, y⟫_ℝ = 0 := by
    simpa [inner_add_right, inner_smul_right, inner_sub_left, inner_zero_right,
      real_inner_comm e (graphSlope e Q), real_inner_comm e (graphSlope e P),
      inner_graphSlope he] using congrArg (fun v ↦ ⟪graphSlope e Q - graphSlope e P, v⟫_ℝ) h
  simpa [hs] using h

variable [CompleteSpace V]

omit he hef in
/-- The slope gives the component along `e` of the vectors of the range. -/
theorem inner_graphSlope_of_apply_eq (hP : IsSelfAdjoint P) (heP : ⟪e, P e⟫_ℝ ≠ 1) {y : V}
    (hy : P y = y) : ⟪graphSlope e P, y⟫_ℝ = ⟪e, y⟫_ℝ := by
  have h : ⟪P e, y⟫_ℝ = ⟪e, y⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hP.adjoint_eq, hy]
  simp only [graphSlope, inner_smul_left, inner_sub_left, h, RCLike.conj_to_real]
  field_simp [sub_ne_zero.2 (Ne.symm heP)]

/-- **The shear carries the one plane into the other**, when the vectors of the first without
component along `f` lie over vectors of the second. -/
theorem graphShear_mem_range (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (heP : ⟪e, P e⟫_ℝ ≠ 1) (heQ : ⟪e, Q e⟫_ℝ ≠ 1) (hfP : ⟪f, P f⟫_ℝ ≠ 0)
    (hover : ∀ t, P t = t → ⟪f, t⟫_ℝ = 0 →
      ∃ t', Q t' = t' ∧ t' - ⟪e, t'⟫_ℝ • e = t - ⟪e, t⟫_ℝ • e)
    {y : V} (hy : P y = y) : Q (graphShear e f P Q 1 y) = graphShear e f P Q 1 y := by
  have hfe : ⟪f, e⟫_ℝ = 0 := by rw [real_inner_comm, hef]
  have hPi : ∀ x, P (P x) = P x := fun x ↦ DFunLike.congr_fun hP.isIdempotentElem.eq x
  have hQi : ∀ x, Q (Q x) = Q x := fun x ↦ DFunLike.congr_fun hQ.isIdempotentElem.eq x
  set r := ⟪f, y⟫_ℝ * (⟪f, P f⟫_ℝ)⁻¹ with hr
  set r' := ⟪f, y⟫_ℝ * (⟪f, Q f⟫_ℝ)⁻¹ with hr'
  obtain ⟨t', ht', hover⟩ := hover (y - r • P f) (by rw [map_sub, map_smul, hy, hPi])
    (by rw [inner_sub_right, inner_smul_right, hr, mul_assoc, inv_mul_cancel₀ hfP]; ring)
  set z := t' + r' • Q f with hz
  have hQz : Q z = z := by rw [hz, map_add, map_smul, ht', hQi]
  have key : graphShear e f P Q 1 y = z := by
    have hhor : z - ⟪e, z⟫_ℝ • e =
        y - ⟪e, y⟫_ℝ • e + ⟪f, y⟫_ℝ • (graphLift e f Q - graphLift e f P) := by
      have e₁ : r' • (Q f - ⟪e, Q f⟫_ℝ • e) = ⟪f, y⟫_ℝ • graphLift e f Q := by
        rw [hr', graphLift, smul_smul]
      have e₂ : r • (P f - ⟪e, P f⟫_ℝ • e) = ⟪f, y⟫_ℝ • graphLift e f P := by
        rw [hr, graphLift, smul_smul]
      rw [smul_sub, ← e₁, ← e₂, hz, inner_add_right, inner_smul_right]
      rw [inner_sub_right, inner_smul_right] at hover
      linear_combination (norm := module) hover
    have hlast : ⟪e, z⟫_ℝ = ⟪graphSlope e Q, z - ⟪e, z⟫_ℝ • e⟫_ℝ := by
      rw [inner_sub_right, inner_smul_right, real_inner_comm e (graphSlope e Q),
        inner_graphSlope he, mul_zero, sub_zero,
        inner_graphSlope_of_apply_eq hQ.isSelfAdjoint heQ hQz]
    rw [hhor] at hlast
    simp only [inner_add_right, inner_sub_right, inner_smul_right,
      real_inner_comm e (graphSlope e Q), inner_graphSlope he, mul_zero, sub_zero] at hlast
    have hy' := inner_graphSlope_of_apply_eq hP.isSelfAdjoint heP hy
    rw [graphShear_apply, one_smul, graphShift_apply]
    have h₁ : y + ⟪f, y⟫_ℝ • (graphLift e f Q - graphLift e f P) =
        z - ⟪e, z⟫_ℝ • e + ⟪e, y⟫_ℝ • e := by
      rw [hhor]
      abel
    rw [← add_assoc, h₁, hlast, inner_sub_left, hy', inner_sub_right]
    match_scalars <;> ring
  rw [key, hQz]

omit he hef [CompleteSpace V]

/-- **The move is continuous** where the planes are graphs over vectors with components along
`f`. -/
theorem continuousAt_graphShift {p : (V →L[ℝ] V) × (V →L[ℝ] V)} (h₁ : ⟪e, p.1 e⟫_ℝ ≠ 1)
    (h₂ : ⟪e, p.2 e⟫_ℝ ≠ 1) (h₃ : ⟪f, p.1 f⟫_ℝ ≠ 0) (h₄ : ⟪f, p.2 f⟫_ℝ ≠ 0) :
    ContinuousAt (fun p : (V →L[ℝ] V) × (V →L[ℝ] V) ↦ graphShift e f p.1 p.2) p := by
  have hap : ∀ v : V, Continuous fun A : V →L[ℝ] V ↦ A v := fun v ↦
    continuous_id.clm_apply continuous_const
  have hin : ∀ v w : V, Continuous fun A : V →L[ℝ] V ↦ ⟪v, A w⟫_ℝ := fun v w ↦
    continuous_const.inner (hap w)
  have hslope : ∀ {A : V →L[ℝ] V}, ⟪e, A e⟫_ℝ ≠ 1 → ContinuousAt (graphSlope e) A := fun hA ↦
    ((continuous_const.sub (hin e e)).continuousAt.inv₀ (sub_ne_zero.2 (Ne.symm hA))).smul
      ((hap e).sub ((hin e e).smul continuous_const)).continuousAt
  have hlift : ∀ {A : V →L[ℝ] V}, ⟪f, A f⟫_ℝ ≠ 0 → ContinuousAt (graphLift e f) A := fun hA ↦
    ((hin f f).continuousAt.inv₀ hA).smul
      ((hap f).sub ((hin e f).smul continuous_const)).continuousAt
  have hc := ((hlift h₄).comp (x := p) continuousAt_snd).sub
    ((hlift h₃).comp (x := p) continuousAt_fst)
  have hs := (hslope h₂).comp (x := p) continuousAt_snd
  have hd := hs.sub ((hslope h₁).comp (x := p) continuousAt_fst)
  have hR : Continuous fun q : StrongDual ℝ V × V ↦ q.1.smulRight q.2 :=
    ((ContinuousLinearMap.smulRightL ℝ V V).continuous.comp continuous_fst).clm_apply continuous_snd
  have hI : Continuous fun v : V ↦ innerSL ℝ v := (innerSL ℝ).continuous
  have ht₁ : ContinuousAt (fun p : (V →L[ℝ] V) × (V →L[ℝ] V) ↦
      (innerSL ℝ f).smulRight (graphLift e f p.2 - graphLift e f p.1)) p :=
    (hR.comp (Continuous.prodMk_right (innerSL ℝ f))).continuousAt.comp hc
  have hφ : ContinuousAt (fun p : (V →L[ℝ] V) × (V →L[ℝ] V) ↦
      innerSL ℝ (graphSlope e p.2 - graphSlope e p.1) +
        ⟪graphSlope e p.2, graphLift e f p.2 - graphLift e f p.1⟫_ℝ • innerSL ℝ f) p :=
    (hI.continuousAt.comp hd).add ((hs.inner (𝕜 := ℝ) hc).smul (continuousAt_const (y := innerSL ℝ f)))
  exact ht₁.add ((hR.comp (Continuous.prodMk_left e)).continuousAt.comp hφ)

end TangleGeneral
