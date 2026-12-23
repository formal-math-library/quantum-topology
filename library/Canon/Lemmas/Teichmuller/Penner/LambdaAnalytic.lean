/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.DeckLoop
import Canon.Lemmas.Teichmuller.Penner.IsotopyEnds
import Canon.Lemmas.Teichmuller.Penner.LengthTrace
import Canon.Lemmas.Teichmuller.Penner.ModelCoordinates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Lambda lengths are analytic in the lengths of curves and horocycles

The two parabolic deck transformations at the ends of an edge give a closed curve whose length `L`
satisfies `2 cosh (L / 2) = 2 + h h' λ²`, `h` and `h'` being the lengths of the two horocycles.
So lambda lengths are real-analytic.

## Main statements

* `Teichmuller.IsVectorModel.lengthFunction_eq`: the length of the curve of a deck transformation.
* `Teichmuller.exists_curve_lambdaLength`: the lambda length from one curve and two horocycles.
* `Teichmuller.isRealAnalytic_lambdaLength`: lambda lengths are real-analytic.
* `Teichmuller.continuous_of_isRealAnalytic`: real-analytic functions are continuous.
-/

open UpperHalfPlane Topology Filter FareySet FareySet.IdealTriangulation
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

/-- A real-analytic function on decorated space is continuous. -/
theorem continuous_of_isRealAnalytic {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {j : S → Sbar} {f : DecoratedSpace j → ℝ} (hf : DecoratedSpace.IsRealAnalytic f) :
    Continuous f := by
  have hpair : Continuous fun x : DecoratedSpace j => (x.forget, x.horocycleLength) :=
    continuous_induced_dom
  have hlen : Continuous fun (y : FiniteAreaSpace S) (c : C(Circle, S)) =>
      FiniteAreaSpace.lengthFunction c y := continuous_induced_dom
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨k, m, c, q, F, hF, hev⟩ := hf x
  have hA : Continuous fun y : DecoratedSpace j =>
      ((fun i => FiniteAreaSpace.lengthFunction (c i) y.forget),
        fun i => (y.horocycleLength (q i) : ℝ)) :=
    (continuous_pi fun i => (continuous_apply (c i)).comp
        (hlen.comp (continuous_fst.comp hpair))).prodMk
      (continuous_pi fun i => continuous_subtype_val.comp
        ((continuous_apply (q i)).comp (continuous_snd.comp hpair)))
  exact (hF.continuousAt.comp (f := fun y : DecoratedSpace j =>
    ((fun i => FiniteAreaSpace.lengthFunction (c i) y.forget),
      fun i => (y.horocycleLength (q i) : ℝ))) hA.continuousAt).congr
    (hev.mono fun y hy => hy.symm)

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}
  {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar} {T : IdealTriangulation G p cusp ι}
  {u : C → ℝ × ℝ} {Φ : E ≃ₜ ℍ} {x : DecoratedSpace j}

/-- **The length of the curve of a deck transformation.** -/
theorem IsVectorModel.lengthFunction_eq [T2Space S] (hx : IsVectorModel T j u Φ x)
    {c : C(Circle, S)} {l : C(ℝ, E)} (hl : ∀ s : ℝ, p (l s) = c (Circle.exp (2 * Real.pi * s)))
    {a : G} (ha : a • l 0 = l 1) {N : SL(2, ℝ)}
    (hN : ∀ d, mobVec N (u d) = u (a • d) ∨ mobVec N (u d) = -u (a • d)) :
    FiniteAreaSpace.lengthFunction c x.forget =
      2 * Real.arcosh (max 1 (|N 0 0 + N 1 1| / 2)) := by
  obtain ⟨Δ, hΔ, hmem⟩ := exists_isUniformization_developed T Φ hx.map_smul hx.exists_matrix
  obtain ⟨hp, hfor⟩ := hx.forget_eq
  rw [hfor]
  exact FiniteAreaSpace.lengthFunction_mk hΔ hp (c := c)
    (l := ⟨fun s => Φ (l s), Φ.continuous.comp l.continuous⟩)
    (fun s => by simp [hl]) ((hmem N).2 ⟨a, hN⟩) (by
      change N • Φ (l 0) = Φ (l 1)
      rw [← hx.map_smul a N hN, ha])

omit [CircularOrder C] in
/-- The matrices of two deck transformations give the one of a product with an inverse. -/
theorem mobVec_mul_inv_eq_or_neg {N M : SL(2, ℝ)} {a b : G}
    (hN : ∀ d, mobVec N (u d) = u (a • d) ∨ mobVec N (u d) = -u (a • d))
    (hM : ∀ d, mobVec M (u d) = u (b • d) ∨ mobVec M (u d) = -u (b • d)) (d : C) :
    mobVec (N * M⁻¹) (u d) = u ((a * b⁻¹) • d) ∨ mobVec (N * M⁻¹) (u d) = -u ((a * b⁻¹) • d) := by
  have e : mobVec M⁻¹ (mobVec M (u (b⁻¹ • d))) = u (b⁻¹ • d) := by
    rw [← mobVec_mul, inv_mul_cancel, mobVec_one]
  have h := hM (b⁻¹ • d)
  rw [smul_inv_smul] at h
  rw [mobVec_mul, mul_smul]
  rcases h with h | h <;> rw [h] at e
  · rw [e]
    exact hN _
  · rw [mobVec_neg, neg_eq_iff_eq_neg] at e
    rw [e, mobVec_neg]
    rcases hN (b⁻¹ • d) with h' | h' <;> rw [h'] <;> simp

omit [SimplyConnectedSpace E] [TopologicalSpace S] [TopologicalSpace E] in
/-- The sign of an image under a deck transformation does not matter for the orientation of a
triple. -/
theorem vecDet3_pos_of_eq_or_neg {v w z z' : ℝ × ℝ} (h : z' = z ∨ z' = -z)
    (hpos : 0 < vecDet3 v w z) : 0 < vecDet3 v w z' := by
  rcases h with rfl | rfl
  · exact hpos
  · convert hpos using 1
    simp only [vecDet3, vecDet, Prod.fst_neg, Prod.snd_neg]
    ring

/-- A generator of the stabiliser of a cusp, turning forwards as seen from another cusp. -/
theorem exists_stabilizer_forwards {g k : ℕ} (hS : Surface.IsPuncturedSurface j g k)
    (T : IdealTriangulation G p cusp ι) {c d : C} (hcd : c ≠ d) :
    ∃ a : G, a ≠ 1 ∧ MulAction.stabilizer G c = Subgroup.zpowers a ∧ sbtw c d (a • d) := by
  have := T.isFareyAction
  obtain ⟨n, T₀, π, hpat⟩ := T.exists_isPatternUnder hS.isOfType
  obtain ⟨a, ha, ha'⟩ := hpat.exists_stabilizer_eq_zpowers c
  have ha1 : a ≠ 1 := fun h1 => one_ne_zero (ha' 1 (by rw [zpow_one, h1]))
  have hac : a • c = c := by
    rw [← MulAction.mem_stabilizer_iff, ha]
    exact Subgroup.mem_zpowers a
  have had : a • d ≠ d := fun h => ha1 (T.eq_one_of_smul_eq a c d hcd hac h)
  have hacd : a • d ≠ c := fun h => hcd (MulAction.injective a (h.trans hac.symm)).symm
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw c
  have : sbtw c d (a • d) ∨ sbtw c (a • d) d := by
    have := hbot d
    have := hbot (a • d)
    simp only [hL]
    grind
  rcases this with h | h
  · exact ⟨a, ha1, ha, h⟩
  · refine ⟨a⁻¹, inv_ne_one.2 ha1, by rw [ha, Subgroup.zpowers_inv], ?_⟩
    have h' := (sbtw_smul_iff a⁻¹).2 h
    rwa [inv_smul_eq_iff.2 hac.symm, inv_smul_smul] at h'

variable [Finite ι]

/-- **The lambda length from one curve and two horocycles.** -/
theorem exists_curve_lambdaLength {g k : ℕ} (hS : Surface.IsPuncturedSurface j g k)
    (T : IdealTriangulation G p cusp ι) {n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3} (hπ : IsCornerMap G T.label T₀.side π)
    (hL : HasFaceLifts p cusp T.label T₀ π) (e : ι) :
    ∃ (c : C(Circle, S)) (q q' : Puncture j), ∀ x : DecoratedSpace j,
      2 < 2 * Real.cosh (FiniteAreaSpace.lengthFunction c x.forget / 2) ∧
      Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2) =
        Real.sqrt ((2 * Real.cosh (FiniteAreaSpace.lengthFunction c x.forget / 2) - 2) /
          ((x.horocycleLength q : ℝ) * x.horocycleLength q')) := by
  have : T2Space S := hS.isOfType.t2Space
  have : T2Space Sbar := hS.1.t2Space
  obtain ⟨s, hs⟩ := T.exists_label_eq e
  induction s using Sym2.ind with
  | _ c d => ?_
  have hcd : c ≠ d := fun h => by
    rw [T.label_eq_none_of_isDiag _ (Sym2.mk_isDiag_iff.2 h)] at hs
    simp at hs
  obtain ⟨a, ha1, ha, had⟩ := exists_stabilizer_forwards hS T hcd
  obtain ⟨b, hb1, hb, hbc⟩ := exists_stabilizer_forwards hS T hcd.symm
  obtain ⟨pt, hpt, hrange, -⟩ := T.exists_punctureMap hS
  have hmem : ∀ c, pt c ∉ Set.range j := fun c => by
    rw [← Set.mem_compl_iff, ← hrange]
    exact Set.mem_range_self c
  obtain ⟨curve, l, hl, hlab⟩ := T.isQuotientCoveringMap.exists_closedCurve (a * b⁻¹)
  refine ⟨curve, ⟨pt c, hmem c⟩, ⟨pt d, hmem d⟩, fun x => ?_⟩
  obtain ⟨Φ, u, hx, hu, hne⟩ := exists_isVectorModel_of_point hS T x
  obtain ⟨N, hN⟩ := hx.exists_matrix a
  obtain ⟨M, hM⟩ := hx.exists_matrix b
  have hac : a • c = c := by
    rw [← MulAction.mem_stabilizer_iff, ha]
    exact Subgroup.mem_zpowers a
  have hbd : b • d = d := by
    rw [← MulAction.mem_stabilizer_iff, hb]
    exact Subgroup.mem_zpowers b
  have htr := abs_trace_mul_inv N M (v := u c) (w := u d) (hne c d hcd)
    (by simpa [hac] using hN c) (by simpa [hbd] using hM d)
    (vecDet3_pos_of_eq_or_neg (hN d) (hu c (a • d) d had))
    (vecDet3_pos_of_eq_or_neg (hM c) (hu d (b • c) c hbc))
  have hN' : |vecDet (u d) (mobVec N (u d))| = |vecDet (u d) (u (a • d))| := by
    rcases hN d with h | h <;> rw [h]
    simp only [vecDet, Prod.fst_neg, Prod.snd_neg]
    rw [← abs_neg]
    ring_nf
  have hM' : |vecDet (u c) (mobVec M (u c))| = |vecDet (u c) (u (b • c))| := by
    rcases hM c with h | h <;> rw [h]
    simp only [vecDet, Prod.fst_neg, Prod.snd_neg]
    rw [← abs_neg]
    ring_nf
  have hc := hx.horocycleLength_eq (hne c d hcd) ha1 ha (q := ⟨pt c, hmem c⟩) (hpt c)
  have hd := hx.horocycleLength_eq (hne d c hcd.symm) hb1 hb (q := ⟨pt d, hmem d⟩) (hpt d)
  rw [vecDet_swap (u c) (u d), neg_sq] at hd
  rw [hN', hM', ← hc, ← hd] at htr
  set D := vecDet (u c) (u d) with hD
  set h := (x.horocycleLength ⟨pt c, hmem c⟩ : ℝ) with hh
  set h' := (x.horocycleLength ⟨pt d, hmem d⟩ : ℝ) with hh'
  have hh0 : 0 < h := (x.horocycleLength ⟨pt c, hmem c⟩).2
  have hh0' : 0 < h' := (x.horocycleLength ⟨pt d, hmem d⟩).2
  have hD0 : 0 < D ^ 2 := by
    have := hne c d hcd
    positivity
  have hpos : 0 < h * h' * D ^ 2 := by positivity
  rw [hx.lengthFunction_eq hl hlab (mobVec_mul_inv_eq_or_neg hN hM), htr,
    mul_div_cancel_left₀ _ two_ne_zero, max_eq_right (by linarith),
    Real.cosh_arcosh (by linarith), (hx.signedLength_edgeSet hS hne hπ hL hs).2,
    mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (abs_pos.2 (hne c d hcd))]
  refine ⟨by linarith, ?_⟩
  have e2 : (2 * ((2 + h * h' * D ^ 2) / 2) - 2) / (h * h') = D ^ 2 := by
    field_simp
    ring
  rw [e2, Real.sqrt_sq_eq_abs]

/-- **Lambda lengths are real-analytic.** -/
theorem isRealAnalytic_lambdaLength {g k : ℕ} (hS : Surface.IsPuncturedSurface j g k)
    (T : IdealTriangulation G p cusp ι) {n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3} (hπ : IsCornerMap G T.label T₀.side π)
    (hL : HasFaceLifts p cusp T.label T₀ π) (e : ι) :
    DecoratedSpace.IsRealAnalytic fun x : DecoratedSpace j =>
      Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2) := by
  obtain ⟨c, q, q', h⟩ := exists_curve_lambdaLength hS T hπ hL e
  intro x
  let F : (Fin 1 → ℝ) × (Fin 2 → ℝ) → ℝ := fun z =>
    Real.exp (Real.log ((2 * Real.cosh (z.1 0 / 2) - 2) / (z.2 0 * z.2 1)) / 2)
  refine ⟨1, 2, fun _ => c, ![q, q'], F, ?_, Eventually.of_forall fun y => ?_⟩
  · set z₀ : (Fin 1 → ℝ) × (Fin 2 → ℝ) :=
      (fun _ => FiniteAreaSpace.lengthFunction c x.forget,
        fun i => (x.horocycleLength (![q, q'] i) : ℝ))
    have h1 : AnalyticAt ℝ (fun z : (Fin 1 → ℝ) × (Fin 2 → ℝ) => z.1 0) z₀ :=
      ((ContinuousLinearMap.proj 0).comp
        (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 2 → ℝ))).analyticAt z₀
    have h2 : ∀ i, AnalyticAt ℝ (fun z : (Fin 1 → ℝ) × (Fin 2 → ℝ) => z.2 i) z₀ := fun i =>
      ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 2 → ℝ))).analyticAt z₀
    have hne : z₀.2 0 * z₀.2 1 ≠ 0 := mul_ne_zero (x.horocycleLength q).2.ne'
      (x.horocycleLength q').2.ne'
    have hpos : 0 < (2 * Real.cosh (z₀.1 0 / 2) - 2) / (z₀.2 0 * z₀.2 1) :=
      div_pos (by linarith [(h x).1]) (mul_pos (x.horocycleLength q).2 (x.horocycleLength q').2)
    have hdiv2 : AnalyticAt ℝ (fun z : (Fin 1 → ℝ) × (Fin 2 → ℝ) => z.1 0 / 2) z₀ :=
      h1.div analyticAt_const two_ne_zero
    have hcosh : AnalyticAt ℝ (fun z : (Fin 1 → ℝ) × (Fin 2 → ℝ) => Real.cosh (z.1 0 / 2)) z₀ :=
      Real.analyticAt_cosh.comp (f := fun z : (Fin 1 → ℝ) × (Fin 2 → ℝ) => z.1 0 / 2) hdiv2
    have hlog : AnalyticAt ℝ (fun z : (Fin 1 → ℝ) × (Fin 2 → ℝ) =>
        Real.log ((2 * Real.cosh (z.1 0 / 2) - 2) / (z.2 0 * z.2 1))) z₀ :=
      (analyticAt_log hpos).comp
        (f := fun z : (Fin 1 → ℝ) × (Fin 2 → ℝ) =>
          (2 * Real.cosh (z.1 0 / 2) - 2) / (z.2 0 * z.2 1))
        (((analyticAt_const.mul hcosh).sub analyticAt_const).div ((h2 0).mul (h2 1)) hne)
    exact (hlog.div analyticAt_const two_ne_zero).rexp'
  · simp only [F, (h y).2, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos (by linarith [(h y).1])
      (mul_pos (y.horocycleLength q).2 (y.horocycleLength q').2))]
    ring_nf

end Teichmuller
