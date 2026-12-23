/-
The Green operators of the data along a path depend continuously on the time.
-/
import Canon.Lemmas.MonopoleFloer.Levels.SliceChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.NearGreen
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SlicePaths

/-!
# The Green operators along a path of data

The operator over the cylinder over a datum with a constant term of order zero has an inverse, which
is an operator on paths of sections over the slice.  For the data of a path these operators depend
continuously on the time and on the term.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_norm_green_sub_le`: near points.
* `FurtherProofs.MonopoleKnot.DataPath.continuous_green`: continuity.
-/

open scoped ContDiff Topology NNReal
open Filter Manifold MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Abstract

variable {H₀ H₁ H : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [NormedAddCommGroup H₁]
  [InnerProductSpace ℝ H₁] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A₀ : H₀ ≃L[ℝ] H}
  {A₁ : H₁ ≃L[ℝ] H} {C : H₀ ≃L[ℝ] H₁} (h : ∀ x, A₁ (C x) = A₀ x)

include h

private theorem arrowCongr_eq (β : H₁ →L[ℝ] H₁) :
    A₀.arrowCongr A₀ (C.symm.arrowCongr C.symm β) = A₁.arrowCongr A₁ β := by
  obtain rfl : C = A₀.trans A₁.symm :=
    ContinuousLinearEquiv.ext (funext fun x => (A₁.eq_symm_apply).2 (h x))
  ext x
  simp

private theorem operatorEquiv_eq (R : SquarePaths H₁ →L[ℝ] SquarePaths H₁) :
    operatorEquiv A₀ (operatorEquiv C.symm R) = operatorEquiv A₁ R := by
  have h1 (f : SquarePaths H₁) : pathEquiv A₁ f = pathEquiv A₀ (pathEquiv C.symm f) := Lp.ext <| by
    filter_upwards [coeFn_pathEquiv A₁ f, coeFn_pathEquiv C.symm f,
      coeFn_pathEquiv A₀ (pathEquiv C.symm f)] with t h1 h2 h3
    rw [h1, h3, h2, ← h, C.apply_symm_apply]
  refine ContinuousLinearMap.ext fun f => ?_
  obtain ⟨f, rfl⟩ := (pathEquiv A₁).surjective f
  rw [operatorEquiv_apply_pathEquiv, h1, h1, operatorEquiv_apply_pathEquiv,
    operatorEquiv_apply_pathEquiv]

omit h

/-- Operators on paths in isomorphic spaces which depend continuously on a term of order zero. -/
private theorem continuous_operatorEquiv {Z : Type*} [TopologicalSpace Z] {S : Z → Type*}
    [∀ z, NormedAddCommGroup (S z)] [∀ z, InnerProductSpace ℝ (S z)] {A : ∀ z, S z ≃L[ℝ] H}
    {C : ∀ z w, S z ≃L[ℝ] S w} (hC : ∀ z w x, A w (C z w x) = A z x) {β : ∀ z, S z →L[ℝ] S z}
    (hβ : Continuous fun z => (A z).arrowCongr (A z) (β z))
    {R : ∀ z, SquarePaths (S z) →L[ℝ] SquarePaths (S z)}
    (hR : ∀ z, ∀ ε > 0, ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ᶠ w in 𝓝 z,
      ‖(C z w).symm.arrowCongr (C z w).symm (β w) - β z‖ ≤ ρ →
        ‖operatorEquiv (C z w).symm (R w) - R z‖ ≤ ε) :
    Continuous fun z => operatorEquiv (A z) (R z) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  have h1 : Tendsto (fun w => (C z w).symm.arrowCongr (C z w).symm (β w)) (𝓝 z) (𝓝 (β z)) := by
    have h2 := (((A z).arrowCongr (A z)).symm.continuous.tendsto _).comp (hβ.tendsto z)
    rw [ContinuousLinearEquiv.symm_apply_apply] at h2
    refine h2.congr fun w => ?_
    rw [Function.comp_apply, ← arrowCongr_eq (hC z w), ContinuousLinearEquiv.symm_apply_apply]
  have h2 : Tendsto (fun w => operatorEquiv (C z w).symm (R w)) (𝓝 z) (𝓝 (R z)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨ρ, hρ, h3⟩ := hR z (ε / 2) (half_pos hε)
    filter_upwards [h3, h1.eventually (Metric.closedBall_mem_nhds _ hρ)] with w h4 h5
    exact (mem_closedBall_iff_norm.2 (h4 (mem_closedBall_iff_norm.1 h5))).trans_lt (half_lt_self hε)
  exact (((operatorEquiv (A z)).continuous.tendsto _).comp h2).congr fun w =>
    operatorEquiv_eq (hC z w) (R w)

end Abstract

/-- The Green operator is the inverse of an operator over the cylinder. -/
theorem SliceDatum.isLineGreen_green (N : SliceDatum) {β : N.ZeroTerm}
    (hβ : (N.line (.const ℝ β)).IsInvertible) :
    N.pairs.IsLineGreen N.spinc.pairs pairSymbol slicePair.toContinuousLinearEquiv
      slicePair.symm.toContinuousLinearEquiv β (N.green β) :=
  MetricBundle.isLineGreen_lineGreen (Ψ := N.metric.cylinderEnd 1 (by norm_num)) hβ

private theorem SliceDatum.exists_norm_operatorEquiv_green_sub_le (N : SliceDatum) {β : N.ZeroTerm}
    (hβ : (N.line (.const ℝ β)).IsInvertible) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ {T : MetricFrame (𝓡 3) N.Slice 3} {F : MetricBundle T SlicePair}
      {G : MetricBundle T.cylinder PairSpace} {δ δ' : ℝ≥0} (h : N.pairs.IsNear F δ),
      N.pairs.cylinder.IsNear F.cylinder δ' → N.spinc.pairs.IsNear G ρ →
      ∀ {γ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)},
      ‖h.sliceChange.symm.arrowCongr h.sliceChange.symm γ - β‖ ≤ ρ →
      ∀ {R : SquarePaths (Completion (SmoothSection F)) →L[ℝ]
        SquarePaths (Completion (SmoothSection F))}, F.IsLineGreen G pairSymbol
          slicePair.toContinuousLinearEquiv slicePair.symm.toContinuousLinearEquiv γ R →
      ‖operatorEquiv h.sliceChange.symm R - N.green β‖ ≤ ε :=
  (N.isLineGreen_green hβ).exists_norm_operatorEquiv_sub_le hε

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

/-- Terms of order zero over the slice at two points. -/
theorem arrowCongr_sliceChange (s t : V) (b : (P.datum s).ZeroTerm) :
    (P.sliceChange s t).arrowCongr (P.sliceChange s t) b =
      (P.sliceChange t s).symm.arrowCongr (P.sliceChange t s).symm b :=
  congrArg (fun A : Completion (SmoothSection (P.datum s).pairs) ≃L[ℝ]
    Completion (SmoothSection (P.datum t).pairs) => A.arrowCongr A b) (P.symm_sliceChange s t).symm

private theorem exists_norm_operatorEquiv_green_sub_le {s : V} {β : (P.datum s).ZeroTerm}
    (hβ : ((P.datum s).line (.const ℝ β)).IsInvertible) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ {r : V}, (P.datum s).spinc.pairs.IsNear (P.datum r).spinc.pairs ρ →
      ∀ {γ : (P.datum r).ZeroTerm}, ((P.datum r).line (.const ℝ γ)).IsInvertible →
      ‖(P.sliceChange s r).symm.arrowCongr (P.sliceChange s r).symm γ - β‖ ≤ ρ →
      ‖operatorEquiv (P.sliceChange s r).symm ((P.datum r).green γ) - (P.datum s).green β‖ ≤ ε :=
  ((P.datum s).exists_norm_operatorEquiv_green_sub_le hβ hε).imp fun _ h =>
    ⟨h.1, fun {r} hr {_} hγ hn => h.2 (P.exists_isNear_pairs s r).choose_spec
      (P.isNear_cylinder hr) hr hn ((P.datum r).isLineGreen_green hγ)⟩

/-- **The Green operators** at near points with near terms. -/
theorem exists_norm_green_sub_le {t : V} {β : (P.datum t).ZeroTerm}
    (hβ : ((P.datum t).line (.const ℝ β)).IsInvertible) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ᶠ s in 𝓝 t, ∀ {γ : (P.datum s).ZeroTerm},
      ((P.datum s).line (.const ℝ γ)).IsInvertible →
      ‖(P.sliceChange s t).arrowCongr (P.sliceChange s t) γ - β‖ ≤ ρ →
      ‖operatorEquiv (P.sliceChange s t) ((P.datum s).green γ) - (P.datum t).green β‖ ≤ ε := by
  have h := P.exists_norm_operatorEquiv_green_sub_le hβ hε
  obtain ⟨ρ, hρ, h⟩ := h
  refine ⟨ρ, hρ, (P.eventually_isNear t hρ).mono fun s hs γ hγ hn => ?_⟩
  have h1 := h hs hγ (le_of_eq_of_le (congrArg (‖· - β‖) (P.arrowCongr_sliceChange s t γ).symm) hn)
  exact le_of_eq_of_le (congrArg (fun A : Completion (SmoothSection (P.datum s).pairs) ≃L[ℝ]
    Completion (SmoothSection (P.datum t).pairs) => ‖operatorEquiv A ((P.datum s).green γ) -
      (P.datum t).green β‖) (P.symm_sliceChange s t).symm) h1

/-- **The Green operators** of the data depend continuously on the point and the term. -/
theorem continuous_green (t : V) {Z : Type*} [TopologicalSpace Z] {s : Z → V} (hs : Continuous s)
    {β : ∀ z, (P.datum (s z)).ZeroTerm}
    (hβ : Continuous fun z => (P.sliceChange (s z) t).arrowCongr (P.sliceChange (s z) t) (β z))
    (hi : ∀ z, ((P.datum (s z)).line (.const ℝ (β z))).IsInvertible) :
    Continuous fun z => operatorEquiv (P.sliceChange (s z) t) ((P.datum (s z)).green (β z)) := by
  refine continuous_operatorEquiv (C := fun z w => P.sliceChange (s z) (s w))
    (fun z w => P.sliceChange_sliceChange (s z) (s w) t) hβ fun z ε hε => ?_
  exact (P.exists_norm_operatorEquiv_green_sub_le (hi z) hε).imp fun ρ h => ⟨h.1,
    (hs.continuousAt.eventually (P.eventually_isNear (s z) h.1)).mono fun w hw => h.2 hw (hi w)⟩

end DataPath

end FurtherProofs.MonopoleKnot
