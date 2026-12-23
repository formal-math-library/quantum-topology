/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates
import Canon.Lemmas.Teichmuller.Penner.WPVectors

/-!
# Lambda lengths of one triangulation as differentiable functions of those of another

The lambda length of an arc is read from one closed curve and two horocycles, and in the vector
model of a triangulation the trace of the curve and the lengths of the horocycles are smooth in
the logarithms of the lambda lengths of that triangulation.  So the change of coordinates between
two triangulations is differentiable.

## Main results

* `Teichmuller.exists_differentiableAt_changeTriangulation`: the change of lambda lengths.
-/

open Topology FareySet FareySet.IdealTriangulation
open scoped ContDiff

noncomputable section

namespace Teichmuller

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G X] [SimplyConnectedSpace X]
  {p : X → S} {cusp : C → Filter X} {E : Type*} [Fintype E]
  {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar}
  {g k n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) E} {π : C × C × C → Fin n × Fin 3}

/-- The determinant of two horocycle vectors is differentiable in positive lambda lengths. -/
theorem differentiableAt_vecDet_pennerVec (T : FareySet.IdealTriangulation G p cusp E)
    (B : Developing.BaseFace T) (a b : C) {y : E → ℝ} (hy : ∀ e, 0 < y e) :
    DifferentiableAt ℝ (fun z => vecDet (pennerVec T z B a) (pennerVec T z B b)) y := by
  have hdet : ContDiff ℝ ∞ fun u : E → ℝ => vecDet (pennerVec T (fun e => Real.exp (u e)) B a)
      (pennerVec T (fun e => Real.exp (u e)) B b) := by
    simp only [← Penner.det_logVec, Penner.det_pair]
    exact ((Penner.contDiff_logVec a 0).mul (Penner.contDiff_logVec b 1)).sub
      ((Penner.contDiff_logVec a 1).mul (Penner.contDiff_logVec b 0))
  have hlog : DifferentiableAt ℝ (fun (z : E → ℝ) e => Real.log (z e)) y :=
    differentiableAt_pi.2 fun e => (differentiableAt_apply e y).log (hy e).ne'
  refine ((hdet.differentiable (by simp)).differentiableAt.comp y hlog).congr_of_eventuallyEq ?_
  have hev : ∀ᶠ z in 𝓝 y, ∀ e, 0 < z e :=
    Filter.eventually_all.2 fun e => (continuous_apply e).tendsto y |>.eventually_const_lt (hy e)
  filter_upwards [hev] with z hz
  simp [Real.exp_log (hz _)]

/-- The length of a closed curve, through the absolute trace of its holonomy, is differentiable
in positive lambda lengths where it is positive. -/
theorem exists_differentiableAt_trace (hS : Surface.IsPuncturedSurface j g k)
    (T : FareySet.IdealTriangulation G p cusp E) (hπ : IsCornerMap G T.label T₀.side π)
    (hL : HasFaceLifts p cusp T.label T₀ π) (c : C(Circle, S)) :
    ∃ t : (E → ℝ) → ℝ, ∀ (x : DecoratedSpace j) (y : E → ℝ),
      (∀ e, Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2) = y e) →
      2 < 2 * Real.cosh (FiniteAreaSpace.lengthFunction c x.forget / 2) →
        2 * Real.cosh (FiniteAreaSpace.lengthFunction c x.forget / 2) = t y ∧
          DifferentiableAt ℝ t y := by
  have : T2Space S := hS.isOfType.t2Space
  obtain ⟨B⟩ := Developing.nonempty_baseFace (T := T)
  obtain ⟨l, a, hl, ha⟩ := T.isQuotientCoveringMap.exists_deck_of_closedCurve c
  obtain ⟨c₁, c₂, c₃, h12, -, -⟩ := T.exists_three
  have h12' : a • c₁ ≠ a • c₂ := fun h => h12 (MulAction.injective a h)
  let w : C → C → (E → ℝ) → ℝ := fun d d' z => vecDet (pennerVec T z B d) (pennerVec T z B d')
  refine ⟨fun z => |w (a • c₁) c₂ z + w c₁ c₂ z / w (a • c₁) (a • c₂) z * w c₁ (a • c₂) z| /
    |w c₁ c₂ z|, fun x y hxy h2 => ?_⟩
  have hy : ∀ e, 0 < y e := fun e => hxy e ▸ Real.exp_pos _
  obtain ⟨Φ, hx⟩ := exists_isVectorModel_of_lambdaLength hS T hπ hL B
    (lam := fun e => ⟨y e, hy e⟩) hxy
  have hne : ∀ d d', d ≠ d' → w d d' y ≠ 0 :=
    fun d d' h => vecDet_pennerVec_ne_zero T hy B h
  obtain ⟨N, hN⟩ := hx.exists_matrix a
  rw [hx.lengthFunction_eq hl ha hN, abs_trace_eq N (hne _ _ h12) (hN c₁) (hN c₂),
    mul_div_cancel_left₀ _ two_ne_zero, Real.cosh_arcosh (le_max_left _ _)] at h2 ⊢
  have hgt : 1 < |w (a • c₁) c₂ y + w c₁ c₂ y / w (a • c₁) (a • c₂) y * w c₁ (a • c₂) y| /
      |w c₁ c₂ y| / 2 := by
    by_contra h
    rw [max_eq_left (not_lt.1 h)] at h2
    linarith
  refine ⟨by rw [max_eq_right hgt.le]; ring, ?_⟩
  have hd := fun d d' => differentiableAt_vecDet_pennerVec T B d d' hy
  simp only [w, div_eq_mul_inv]
  refine (DifferentiableAt.abs ?_ fun h0 => ?_).mul
    (((hd _ _).abs (hne _ _ h12)).inv (abs_ne_zero.2 (hne _ _ h12)))
  · exact (hd _ _).add (((hd _ _).mul ((hd _ _).inv (hne _ _ h12'))).mul (hd _ _))
  · simp only [w, div_eq_mul_inv] at hgt
    rw [h0, abs_zero, zero_mul, zero_mul] at hgt
    linarith

/-- The length of a horocycle is differentiable in positive lambda lengths. -/
theorem exists_differentiableAt_horocycleLength (hS : Surface.IsPuncturedSurface j g k)
    (T : FareySet.IdealTriangulation G p cusp E) (hπ : IsCornerMap G T.label T₀.side π)
    (hL : HasFaceLifts p cusp T.label T₀ π) (q : Puncture j) :
    ∃ h : (E → ℝ) → ℝ, ∀ (x : DecoratedSpace j) (y : E → ℝ),
      (∀ e, Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2) = y e) →
        (x.horocycleLength q : ℝ) = h y ∧ DifferentiableAt ℝ h y := by
  have : T2Space Sbar := hS.1.t2Space
  obtain ⟨B⟩ := Developing.nonempty_baseFace (T := T)
  obtain ⟨pt, hpt, hrange, -⟩ := T.exists_punctureMap hS
  obtain ⟨c, hc⟩ : q.1 ∈ Set.range pt := by rw [hrange]; exact q.2
  obtain ⟨d, hcd⟩ : ∃ d, c ≠ d := by
    obtain ⟨x, y, -, hxy, -, -⟩ := T.exists_three
    rcases eq_or_ne c x with rfl | h
    · exact ⟨y, hxy⟩
    · exact ⟨x, h⟩
  obtain ⟨a, ha1, ha, had⟩ := exists_stabilizer_forwards hS T hcd
  refine ⟨fun z => |vecDet (pennerVec T z B d) (pennerVec T z B (a • d))| /
    vecDet (pennerVec T z B c) (pennerVec T z B d) ^ 2, fun x y hxy => ?_⟩
  have hy : ∀ e, 0 < y e := fun e => hxy e ▸ Real.exp_pos _
  obtain ⟨Φ, hx⟩ := exists_isVectorModel_of_lambdaLength hS T hπ hL B
    (lam := fun e => ⟨y e, hy e⟩) hxy
  have hne := vecDet_pennerVec_ne_zero T hy B hcd
  have hd := fun u v => differentiableAt_vecDet_pennerVec T B u v hy
  have hdd : a • d ≠ d := fun h => ha1 (T.eq_one_of_smul_eq a c d hcd
    (MulAction.mem_stabilizer_iff.1 (ha ▸ Subgroup.mem_zpowers a)) h)
  refine ⟨hx.horocycleLength_eq hne ha1 ha (hc ▸ hpt c), ?_⟩
  simp only [div_eq_mul_inv]
  exact ((hd _ _).abs (vecDet_pennerVec_ne_zero T hy B hdd.symm)).mul
    (((hd _ _).pow 2).inv (pow_ne_zero 2 hne))

omit [TopologicalSpace X] [Group G] [CircularOrder C] [MulAction G C] [MulAction G X]
  [SimplyConnectedSpace X] in
/-- **The change of lambda lengths between two triangulations is differentiable.** -/
theorem exists_differentiableAt_changeTriangulation (hS : Surface.IsPuncturedSurface j g k)
    {F F' E' : Type*} [Fintype E'] (T : Surface.IdealTriangulation S F E)
    (T' : Surface.IdealTriangulation S F' E') :
    ∃ Φ : (E → ℝ) → E' → ℝ,
      (∀ x : DecoratedSpace j,
        Φ (fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)) =
          fun e => Real.exp (DecoratedSpace.signedLength x (T'.edgeSet e) / 2)) ∧
      ∀ x : DecoratedSpace j, DifferentiableAt ℝ Φ
        fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2) := by
  have : ConnectedSpace S := hS.isOfType.connectedSpace
  obtain ⟨G, C, X, _, _, _, _, _, _, p, cusp, U, m, T₀, π, -, hπ, hL, hedge⟩ :=
    exists_isLiftOfSide_hasFaceLifts T
  obtain ⟨G', C', X', _, _, _, _, _, _, p', cusp', U', m', T₀', π', -, hπ', hL', hedge'⟩ :=
    exists_isLiftOfSide_hasFaceLifts T'
  choose c q q' hcq using fun e => exists_curve_lambdaLength (j := j) hS U' hπ' hL' e
  choose t ht using fun e => exists_differentiableAt_trace (j := j) hS U hπ hL (c e)
  choose h hh using exists_differentiableAt_horocycleLength (j := j) hS U hπ hL
  refine ⟨fun y e => Real.sqrt ((t e y - 2) / (h (q e) y * h (q' e) y)),
    fun x => funext fun e => ?_, fun x => differentiableAt_pi.2 fun e => ?_⟩
  all_goals
    have hxy : ∀ d, Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet d) / 2) =
        (fun d => Real.exp (DecoratedSpace.signedLength x (T.edgeSet d) / 2)) d :=
      fun d => by rw [hedge d]
    obtain ⟨h2, he⟩ := hcq e x
    obtain ⟨t1, t2⟩ := ht e x _ hxy h2
    obtain ⟨q1, q2⟩ := hh (q e) x _ hxy
    obtain ⟨r1, r2⟩ := hh (q' e) x _ hxy
  · rw [← hedge' e, he, t1, q1, r1]
  · rw [t1] at h2
    have hq := (x.horocycleLength (q e)).2
    have hr := (x.horocycleLength (q' e)).2
    rw [q1] at hq
    rw [r1] at hr
    simp only [div_eq_mul_inv]
    exact ((t2.sub_const 2).mul ((q2.mul r2).inv (mul_pos hq hr).ne')).sqrt
      (mul_pos (sub_pos.2 h2) (inv_pos.2 (mul_pos hq hr))).ne'

end Teichmuller
