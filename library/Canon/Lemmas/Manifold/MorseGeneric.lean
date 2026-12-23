/-
Generic perturbations of a real function on a surface are Morse on a compact set.
-/
import Canon.Lemmas.Manifold.MorseInvariance
import Canon.Lemmas.Analysis.MorsePerturbation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Generic perturbations of functions on surfaces

A smooth real function on a surface, possibly with boundary, becomes a Morse function on a given
compact set of interior points after an arbitrarily small perturbation, which can be taken to
leave the function unchanged on a given closed set away from that compact set.

The perturbation is built chart by chart.  In a chart, the critical points of `h + ⟪a, ·⟫` are
non-degenerate for almost every vector `a` (`MorsePerturbation.ae_forall_nondegenerate`), and the
vectors `a` for which a degenerate critical point appears on a compact set form a closed set
(`MorsePerturbation.isClosed_setOf_exists_degenerate`).  So one may add, one chart after the
other, a small multiple `⟨a, Λ⟩` of a chart `Λ` cut off by a bump function, keeping what was
achieved on the compact pieces treated before.

## Main results

* `Manifold.isCriticalPoint_extChartAt_symm_iff`,
  `Manifold.isNondegenerateCriticalPoint_extChartAt_symm_iff`: critical points and non-degenerate
  critical points of a smooth function, read in a preferred chart at the points interior to the
  chart.
* `Manifold.isClosed_setOf_exists_degenerate_of_isCompact`: the vectors `a` for which
  `h + ⟪a, Λ⟫` has a degenerate critical point on a compact set of interior points form a closed
  set.
* `Manifold.exists_forall_nondegenerate_add_sum`: the perturbation along finitely many charts.
* `Manifold.exists_contMDiff_forall_nondegenerate`: existence of Morse perturbations relative to
  a closed set.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Filter Topology Metric MeasureTheory

noncomputable section

namespace Manifold

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The inverse of the preferred extended chart at `x₀`, on the interior of the target of the
chart, as a partial diffeomorphism from the model vector space to the manifold. -/
def extChartAtSymmPartialDiffeomorph (x₀ : M) : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞ where
  toPartialEquiv := (extChartAt I x₀).symm.restr (interior (extChartAt I x₀).target)
  open_source := by
    rw [PartialEquiv.restr_source, PartialEquiv.symm_source, inter_eq_right.2 interior_subset]
    exact isOpen_interior
  open_target := by
    rw [PartialEquiv.restr_target, PartialEquiv.symm_target, PartialEquiv.symm_symm]
    exact (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀)
      isOpen_interior
  contMDiffOn_toFun := (contMDiffOn_extChartAt_symm x₀).mono inter_subset_left
  contMDiffOn_invFun := by
    refine (contMDiffOn_extChartAt (x := x₀)).mono ?_
    rw [PartialEquiv.restr_target, PartialEquiv.symm_target, extChartAt_source]
    exact inter_subset_left

/-- The inverse of the preferred extended chart at `x₀` is a local diffeomorphism from the model
vector space to the manifold at the interior points of the target of the chart. -/
theorem isLocalDiffeomorphAt_extChartAt_symm (x₀ : M) {y : E}
    (hy : y ∈ interior (extChartAt I x₀).target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ (extChartAt I x₀).symm y :=
  (extChartAtSymmPartialDiffeomorph x₀).isLocalDiffeomorphAt 𝓘(ℝ, E) I ∞
    ⟨interior_subset hy, hy⟩

/-- A smooth function on a manifold with values in a normed space, read in the preferred chart at
`x₀`, is smooth on the interior of the target of the chart. -/
theorem contDiffOn_comp_extChartAt_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : M → F} (hh : ContMDiff I 𝓘(ℝ, F) ∞ h) (x₀ : M) :
    ContDiffOn ℝ ∞ (h ∘ (extChartAt I x₀).symm) (interior (extChartAt I x₀).target) := by
  have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (h ∘ (extChartAt I x₀).symm)
      (interior (extChartAt I x₀).target) :=
    hh.comp_contMDiffOn ((contMDiffOn_extChartAt_symm x₀).mono interior_subset)
  exact contMDiffOn_iff_contDiffOn.1 h1

/-- **Critical points in a chart.**  A point of the chart domain at `x₀` whose image `y` is
interior to the target of the extended chart is a critical point of a smooth function `h` if and
only if the derivative of `h`, read in the chart, vanishes at `y`. -/
theorem isCriticalPoint_extChartAt_symm_iff {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (x₀ : M)
    {y : E} (hy : y ∈ interior (extChartAt I x₀).target) :
    IsCriticalPoint I h ((extChartAt I x₀).symm y) ↔
      fderiv ℝ (h ∘ (extChartAt I x₀).symm) y = 0 := by
  rw [isCriticalPoint_iff_comp_of_isLocalDiffeomorphAt (isLocalDiffeomorphAt_extChartAt_symm x₀ hy)
    (hh.mdifferentiableAt (by simp))]
  exact and_iff_right (((contDiffOn_comp_extChartAt_symm hh x₀).contDiffAt
    (isOpen_interior.mem_nhds hy)).differentiableAt (by simp))

/-- **Non-degenerate critical points in a chart.**  A point of the chart domain at `x₀` whose
image `y` is interior to the target of the extended chart is a non-degenerate critical point of
a smooth function `h` if and only if `y` is a non-degenerate critical point, in the sense of
calculus, of `h` read in the chart. -/
theorem isNondegenerateCriticalPoint_extChartAt_symm_iff [FiniteDimensional ℝ E] {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (x₀ : M) {y : E}
    (hy : y ∈ interior (extChartAt I x₀).target) :
    IsNondegenerateCriticalPointB I h ((extChartAt I x₀).symm y) ↔
      fderiv ℝ (h ∘ (extChartAt I x₀).symm) y = 0 ∧ ∀ u : E, u ≠ 0 →
        ∃ v : E, fderiv ℝ (fderiv ℝ (h ∘ (extChartAt I x₀).symm)) y u v ≠ 0 := by
  rw [isNondegenerateCriticalPoint_iff_comp_of_isLocalDiffeomorphAt
    (isLocalDiffeomorphAt_extChartAt_symm x₀ hy) (Eventually.of_forall fun z => hh z)]
  have hd : DifferentiableAt ℝ (h ∘ (extChartAt I x₀).symm) y :=
    ((contDiffOn_comp_extChartAt_symm hh x₀).contDiffAt
      (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)
  rw [and_iff_right hd]

/-- A critical point that is degenerate, read in a chart. -/
theorem isCriticalPoint_and_not_isNondegenerateCriticalPoint_iff [FiniteDimensional ℝ E] {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (x₀ : M) {y : E}
    (hy : y ∈ interior (extChartAt I x₀).target) :
    (IsCriticalPoint I h ((extChartAt I x₀).symm y) ∧
        ¬IsNondegenerateCriticalPointB I h ((extChartAt I x₀).symm y)) ↔
      fderiv ℝ (h ∘ (extChartAt I x₀).symm) y = 0 ∧ ∃ u : E, u ≠ 0 ∧
        ∀ v : E, fderiv ℝ (fderiv ℝ (h ∘ (extChartAt I x₀).symm)) y u v = 0 := by
  rw [isCriticalPoint_extChartAt_symm_iff hh x₀ hy,
    isNondegenerateCriticalPoint_extChartAt_symm_iff hh x₀ hy]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0, ?_⟩
    by_contra hcon
    push Not at hcon
    exact h1 ⟨h0, hcon⟩
  · rintro ⟨h0, u, hu, huv⟩
    refine ⟨h0, fun hcon => ?_⟩
    obtain ⟨v, hv⟩ := hcon.2 u hu
    exact hv (huv v)

end Chart

section Partial

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The first and second derivatives in the second variable of a function of two variables of
class `C²` are jointly continuous. -/
theorem continuousOn_fderiv_snd {G : P × F → ℝ} {U : Set F} (hU : IsOpen U)
    (hG : ContDiffOn ℝ 2 G (univ ×ˢ U)) :
    ContinuousOn (fun q : P × F => fderiv ℝ (fun y => G (q.1, y)) q.2) (univ ×ˢ U) ∧
      ContinuousOn (fun q : P × F => fderiv ℝ (fderiv ℝ fun y => G (q.1, y)) q.2)
        (univ ×ˢ U) := by
  have hO : IsOpen ((univ : Set P) ×ˢ U) := isOpen_univ.prod hU
  have hD : ContDiffOn ℝ 1 (fderiv ℝ G) (univ ×ˢ U) := hG.fderiv_of_isOpen hO (by norm_num)
  have key1 : ∀ a : P, ∀ y ∈ U, fderiv ℝ (fun y' => G (a, y')) y =
      (fderiv ℝ G (a, y)).comp (ContinuousLinearMap.inr ℝ P F) := by
    intro a y hy
    have hGd : DifferentiableAt ℝ G (a, y) :=
      (hG.differentiableOn (by norm_num) (a, y) ⟨mem_univ _, hy⟩).differentiableAt
        (hO.mem_nhds ⟨mem_univ _, hy⟩)
    exact (hGd.hasFDerivAt.comp y (hasFDerivAt_prodMk_right a y)).fderiv
  constructor
  · have hc : ContinuousOn (fun q : P × F => (fderiv ℝ G q).comp (ContinuousLinearMap.inr ℝ P F))
        (univ ×ˢ U) :=
      (hG.continuousOn_fderiv_of_isOpen hO (by norm_num)).clm_comp continuousOn_const
    refine hc.congr ?_
    rintro ⟨a, y⟩ ⟨-, hy⟩
    exact key1 a y hy
  · set L : (P × F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ F (P × F) ℝ).flip (ContinuousLinearMap.inr ℝ P F) with hL
    have hc : ContinuousOn (fun q : P × F =>
        (L.comp (fderiv ℝ (fderiv ℝ G) q)).comp (ContinuousLinearMap.inr ℝ P F)) (univ ×ˢ U) :=
      (continuousOn_const.clm_comp (hD.continuousOn_fderiv_of_isOpen hO le_rfl)).clm_comp
        continuousOn_const
    refine hc.congr ?_
    rintro ⟨a, y⟩ ⟨-, hy⟩
    have heq : (fderiv ℝ fun y' => G (a, y')) =ᶠ[𝓝 y] fun y' => L (fderiv ℝ G (a, y')) := by
      filter_upwards [hU.mem_nhds hy] with y' hy'
      rw [key1 a y' hy']
      rfl
    have hDd : DifferentiableAt ℝ (fderiv ℝ G) (a, y) :=
      (hD.differentiableOn one_ne_zero (a, y) ⟨mem_univ _, hy⟩).differentiableAt
        (hO.mem_nhds ⟨mem_univ _, hy⟩)
    have h2 : HasFDerivAt (fun y' => L (fderiv ℝ G (a, y')))
        (L.comp ((fderiv ℝ (fderiv ℝ G) (a, y)).comp (ContinuousLinearMap.inr ℝ P F))) y :=
      L.hasFDerivAt.comp y (hDd.hasFDerivAt.comp y (hasFDerivAt_prodMk_right a y))
    show fderiv ℝ (fderiv ℝ fun y' => G (a, y')) y = _
    rw [heq.fderiv_eq, h2.fderiv]
    rfl

end Partial

section Perturbation

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {h : M → ℝ} {Λ : M → EuclideanSpace ℝ (Fin 2)}

/-- A smooth real function plus the inner product of a vector with a smooth vector-valued
function is smooth. -/
theorem contMDiff_add_inner (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hΛ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ Λ) (a : EuclideanSpace ℝ (Fin 2)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => h x + ⟪a, Λ x⟫ :=
  hh.add ((innerSL ℝ a).contMDiff.comp hΛ)

variable [IsManifold I ∞ M]

/-- **Degenerate perturbations in a chart form a closed set.**  For smooth `h` and `Λ` and a
compact set `K` of the interior of the target of the chart at `x₀`, the set of vectors `a` for
which `h + ⟪a, Λ⟫` has a degenerate critical point in the chart image of `K` is closed. -/
theorem isClosed_setOf_exists_degenerate_chart (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hΛ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ Λ) (x₀ : M)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKU : K ⊆ interior (extChartAt I x₀).target) :
    IsClosed {a : EuclideanSpace ℝ (Fin 2) | ∃ y ∈ K,
      IsCriticalPoint I (fun x => h x + ⟪a, Λ x⟫) ((extChartAt I x₀).symm y) ∧
        ¬IsNondegenerateCriticalPointB I (fun x => h x + ⟪a, Λ x⟫) ((extChartAt I x₀).symm y)} := by
  set U := interior (extChartAt I x₀).target with hUdef
  have hU : IsOpen U := isOpen_interior
  have hmaps : MapsTo (Prod.snd : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → _)
      (univ ×ˢ U) U := fun q hq => hq.2
  have hF : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      (h ∘ (extChartAt I x₀).symm) q.2 + ⟪q.1, (Λ ∘ (extChartAt I x₀).symm) q.2⟫)
      (univ ×ˢ U) :=
    ((contDiffOn_comp_extChartAt_symm hh x₀).comp contDiffOn_snd hmaps).add
      (contDiffOn_fst.inner ℝ ((contDiffOn_comp_extChartAt_symm hΛ x₀).comp contDiffOn_snd hmaps))
  obtain ⟨h1, h2⟩ := continuousOn_fderiv_snd hU (hF.of_le (WithTop.coe_le_coe.2 le_top))
  have hcl := MorsePerturbation.isClosed_setOf_exists_degenerate (P := EuclideanSpace ℝ (Fin 2))
    (G := fun a y => (h ∘ (extChartAt I x₀).symm) y + ⟪a, (Λ ∘ (extChartAt I x₀).symm) y⟫)
    hU hK hKU h1 h2
  convert hcl using 1
  ext a
  refine exists_congr fun y => and_congr_right fun hy => ?_
  exact isCriticalPoint_and_not_isNondegenerateCriticalPoint_iff (contMDiff_add_inner hh hΛ a) x₀
    (hKU hy)

/-- **Degenerate perturbations on a compact set form a closed set.**  For smooth `h` and `Λ`
and a compact set `Z` of interior points, the set of vectors `a` for which `h + ⟪a, Λ⟫` has a
degenerate critical point in `Z` is closed. -/
theorem isClosed_setOf_exists_degenerate_of_isCompact [T2Space M]
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hΛ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ Λ)
    {Z : Set M} (hZ : IsCompact Z) (hZi : ∀ x ∈ Z, I.IsInteriorPoint x) :
    IsClosed {a : EuclideanSpace ℝ (Fin 2) | ∃ x ∈ Z,
      IsCriticalPoint I (fun x => h x + ⟪a, Λ x⟫) x ∧
        ¬IsNondegenerateCriticalPointB I (fun x => h x + ⟪a, Λ x⟫) x} := by
  -- a closed ball in each chart
  have key : ∀ z ∈ Z, ∃ ε : ℝ, 0 < ε ∧
      closedBall (extChartAt I z z) ε ⊆ interior (extChartAt I z).target := fun z hz =>
    nhds_basis_closedBall.mem_iff.1
      (isOpen_interior.mem_nhds (ModelWithCorners.isInteriorPoint_iff.1 (hZi z hz)))
  choose! ε hε hεsub using key
  have hnhds : ∀ z ∈ Z, (extChartAt I z).source ∩ extChartAt I z ⁻¹' ball (extChartAt I z z) (ε z)
      ∈ 𝓝 z := fun z hz =>
    ((continuousOn_extChartAt z).isOpen_inter_preimage (isOpen_extChartAt_source z)
      isOpen_ball).mem_nhds ⟨mem_extChartAt_source z, mem_ball_self (hε z hz)⟩
  obtain ⟨t, htZ, hcover⟩ := hZ.elim_nhds_subcover _ hnhds
  -- the pieces of `Z` read in the charts
  have hpiece : ∀ z ∈ t, IsCompact (closedBall (extChartAt I z z) (ε z) ∩
      (extChartAt I z).symm ⁻¹' Z) := fun z hz =>
    (isCompact_closedBall _ _).of_isClosed_subset
      (((continuousOn_extChartAt_symm z).mono
        ((hεsub z (htZ z hz)).trans interior_subset)).preimage_isClosed_of_isClosed
        isClosed_closedBall hZ.isClosed) inter_subset_left
  have hunion : {a : EuclideanSpace ℝ (Fin 2) | ∃ x ∈ Z,
      IsCriticalPoint I (fun x => h x + ⟪a, Λ x⟫) x ∧
        ¬IsNondegenerateCriticalPointB I (fun x => h x + ⟪a, Λ x⟫) x} =
      ⋃ z ∈ t, {a : EuclideanSpace ℝ (Fin 2) | ∃ y ∈ closedBall (extChartAt I z z) (ε z) ∩
        (extChartAt I z).symm ⁻¹' Z,
        IsCriticalPoint I (fun x => h x + ⟪a, Λ x⟫) ((extChartAt I z).symm y) ∧
          ¬IsNondegenerateCriticalPointB I (fun x => h x + ⟪a, Λ x⟫)
            ((extChartAt I z).symm y)} := by
    ext a
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨x, hx, hbad⟩
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hcover hx)
      refine ⟨z, hz, extChartAt I z x, ⟨ball_subset_closedBall hxz.2, ?_⟩, ?_⟩
      · rw [mem_preimage, (extChartAt I z).left_inv hxz.1]
        exact hx
      · rw [(extChartAt I z).left_inv hxz.1]
        exact hbad
    · rintro ⟨z, -, y, hy, hbad⟩
      exact ⟨_, hy.2, hbad⟩
  rw [hunion]
  exact isClosed_biUnion_finset fun z hz =>
    isClosed_setOf_exists_degenerate_chart hh hΛ z (hpiece z hz)
      (inter_subset_left.trans (hεsub z (htZ z hz)))

/-- **Generic perturbations are Morse in a chart.**  Let `U` be an open subset of the target of
the chart at `x₀` on which `Λ`, read in the chart, is the identity.  For almost every vector `a`
every critical point of `h + ⟪a, Λ⟫` in the chart image of `U` is non-degenerate. -/
theorem ae_forall_nondegenerate_chart (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hΛ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ Λ) (x₀ : M)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hUt : U ⊆ (extChartAt I x₀).target)
    (hΛU : ∀ y ∈ U, Λ ((extChartAt I x₀).symm y) = y) :
    ∀ᵐ a : EuclideanSpace ℝ (Fin 2), ∀ y ∈ U,
      IsCriticalPoint I (fun x => h x + ⟪a, Λ x⟫) ((extChartAt I x₀).symm y) →
        IsNondegenerateCriticalPointB I (fun x => h x + ⟪a, Λ x⟫) ((extChartAt I x₀).symm y) := by
  have hUi : U ⊆ interior (extChartAt I x₀).target := interior_maximal hUt hU
  have hg : ContDiffOn ℝ ∞ (h ∘ (extChartAt I x₀).symm) U :=
    (contDiffOn_comp_extChartAt_symm hh x₀).mono hUi
  filter_upwards [MorsePerturbation.ae_forall_nondegenerate hU hg] with a ha y hy hcrit
  have hs := contMDiff_add_inner hh hΛ a
  have heq : (fun x => h x + ⟪a, Λ x⟫) ∘ (extChartAt I x₀).symm =ᶠ[𝓝 y]
      fun y' => (h ∘ (extChartAt I x₀).symm) y' + ⟪a, y'⟫ := by
    filter_upwards [hU.mem_nhds hy] with y' hy'
    simp only [Function.comp_apply, hΛU y' hy']
  rw [isCriticalPoint_extChartAt_symm_iff hs x₀ (hUi hy), heq.fderiv_eq] at hcrit
  rw [isNondegenerateCriticalPoint_extChartAt_symm_iff hs x₀ (hUi hy), heq.fderiv_eq,
    heq.fderiv.fderiv_eq]
  exact ⟨hcrit, ha y hy hcrit⟩

/-- **One step of the perturbation.**  Let `h` have no degenerate critical point on a compact
set `Z` of interior points, and let `Λ`, read in the chart at `x₀`, be the identity on an open
subset `U` of the target of the chart.  Then there are arbitrarily small vectors `a` such that
`h + ⟪a, Λ⟫` has no degenerate critical point on `Z` or on the chart image of `U`. -/
theorem exists_norm_lt_forall_nondegenerate [T2Space M] (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hΛ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ Λ) {Z : Set M} (hZ : IsCompact Z)
    (hZi : ∀ x ∈ Z, I.IsInteriorPoint x)
    (hgood : ∀ x ∈ Z, IsCriticalPoint I h x → IsNondegenerateCriticalPointB I h x) (x₀ : M)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hUt : U ⊆ (extChartAt I x₀).target)
    (hΛU : ∀ y ∈ U, Λ ((extChartAt I x₀).symm y) = y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : EuclideanSpace ℝ (Fin 2), ‖a‖ < δ ∧ ∀ x ∈ Z ∪ (extChartAt I x₀).symm '' U,
      IsCriticalPoint I (fun x => h x + ⟪a, Λ x⟫) x →
        IsNondegenerateCriticalPointB I (fun x => h x + ⟪a, Λ x⟫) x := by
  have hcl := isClosed_setOf_exists_degenerate_of_isCompact hh hΛ hZ hZi
  set B : Set (EuclideanSpace ℝ (Fin 2)) := {a | ∃ x ∈ Z,
    IsCriticalPoint I (fun x => h x + ⟪a, Λ x⟫) x ∧
      ¬IsNondegenerateCriticalPointB I (fun x => h x + ⟪a, Λ x⟫) x} with hB
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ B := by
    rintro ⟨x, hx, hc, hn⟩
    simp only [inner_zero_left, add_zero] at hc hn
    exact hn (hgood x hx hc)
  have hO : IsOpen (ball (0 : EuclideanSpace ℝ (Fin 2)) δ ∩ Bᶜ) :=
    isOpen_ball.inter hcl.isOpen_compl
  have hpos : volume (ball (0 : EuclideanSpace ℝ (Fin 2)) δ ∩ Bᶜ) ≠ 0 :=
    (hO.measure_pos volume ⟨0, mem_ball_self hδ, h0⟩).ne'
  obtain ⟨a, ha, hP⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae (ae_forall_nondegenerate_chart hh hΛ x₀ hU hUt hΛU))
  refine ⟨a, mem_ball_zero_iff.1 ha.1, ?_⟩
  rintro x (hx | ⟨y, hy, rfl⟩) hc
  · by_contra hn
    exact ha.2 ⟨x, hx, hc, hn⟩
  · exact hP y hy hc

/-- **Perturbation along finitely many charts.**  Let `f₀` have no degenerate critical point on a
compact set `Z₀` of interior points.  For finitely many charts with compact sets `K i` inside
open subsets `U i` of their targets, and smooth functions `Λ i` which, read in the `i`-th chart,
are the identity on `U i`, there are arbitrarily small vectors `a i` such that
`f₀ + ∑ i, ⟪a i, Λ i⟫` has no degenerate critical point on `Z₀` or on the chart images of the
sets `K i`. -/
theorem exists_forall_nondegenerate_add_sum [T2Space M] {ι : Type*} (s : Finset ι) {f₀ : M → ℝ}
    (hf₀ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₀) {Z₀ : Set M} (hZ₀ : IsCompact Z₀)
    (hZ₀i : ∀ x ∈ Z₀, I.IsInteriorPoint x)
    (hgood : ∀ x ∈ Z₀, IsCriticalPoint I f₀ x → IsNondegenerateCriticalPointB I f₀ x)
    (x : ι → M) (K U : ι → Set (EuclideanSpace ℝ (Fin 2))) (hK : ∀ i, IsCompact (K i))
    (hKU : ∀ i, K i ⊆ U i) (hU : ∀ i, IsOpen (U i))
    (hUt : ∀ i, U i ⊆ (extChartAt I (x i)).target)
    (Λ : ι → M → EuclideanSpace ℝ (Fin 2))
    (hΛ : ∀ i, ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (Λ i))
    (hΛU : ∀ i, ∀ y ∈ U i, Λ i ((extChartAt I (x i)).symm y) = y) (δ : ι → ℝ)
    (hδ : ∀ i, 0 < δ i) :
    ∃ a : ι → EuclideanSpace ℝ (Fin 2), (∀ i, ‖a i‖ < δ i) ∧
      ∀ w ∈ Z₀ ∪ ⋃ i ∈ s, (extChartAt I (x i)).symm '' K i,
        IsCriticalPoint I (fun w => f₀ w + ∑ i ∈ s, ⟪a i, Λ i w⟫) w →
          IsNondegenerateCriticalPointB I (fun w => f₀ w + ∑ i ∈ s, ⟪a i, Λ i w⟫) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun i => by simpa using hδ i, fun w hw hc => ?_⟩
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty] at hw
    simp only [Finset.sum_empty, add_zero] at hc ⊢
    exact hgood w hw hc
  | insert j s hj ih =>
    obtain ⟨a, ha, hgood'⟩ := ih
    have hUi : ∀ i, U i ⊆ interior (extChartAt I (x i)).target := fun i =>
      interior_maximal (hUt i) (hU i)
    -- the function and the compact set reached so far
    have hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun w => f₀ w + ∑ i ∈ s, ⟪a i, Λ i w⟫ :=
      hf₀.add (contMDiff_finsetSum fun i _ => (innerSL ℝ (a i)).contMDiff.comp (hΛ i))
    have hZ : IsCompact (Z₀ ∪ ⋃ i ∈ s, (extChartAt I (x i)).symm '' K i) :=
      hZ₀.union (s.isCompact_biUnion fun i _ =>
        (hK i).image_of_continuousOn ((continuousOn_extChartAt_symm (x i)).mono
          ((hKU i).trans (hUt i))))
    have hZi : ∀ w ∈ Z₀ ∪ ⋃ i ∈ s, (extChartAt I (x i)).symm '' K i, I.IsInteriorPoint w := by
      rintro w (hw | hw)
      · exact hZ₀i w hw
      · obtain ⟨i, -, y, hy, rfl⟩ := mem_iUnion₂.1 hw
        exact ((isLocalDiffeomorphAt_extChartAt_symm (x i) (hUi i (hKU i hy))).isInteriorPoint_iff
          (by simp)).1 BoundarylessManifold.isInteriorPoint
    obtain ⟨b, hb, hgood''⟩ := exists_norm_lt_forall_nondegenerate hh (hΛ j) hZ hZi hgood' (x j)
      (hU j) (hUt j) (hΛU j) (hδ j)
    refine ⟨Function.update a j b, fun i => ?_, fun w hw hc => ?_⟩
    · by_cases hij : i = j
      · subst hij
        simpa using hb
      · simpa [Function.update_of_ne hij] using ha i
    · have hfun : (fun w => f₀ w + ∑ i ∈ insert j s, ⟪Function.update a j b i, Λ i w⟫) =
          fun w => (f₀ w + ∑ i ∈ s, ⟪a i, Λ i w⟫) + ⟪b, Λ j w⟫ := by
        funext w
        rw [Finset.sum_insert hj, Function.update_self]
        have : ∑ i ∈ s, ⟪Function.update a j b i, Λ i w⟫ = ∑ i ∈ s, ⟪a i, Λ i w⟫ :=
          Finset.sum_congr rfl fun i hi => by
            have hij : i ≠ j := by
              rintro rfl
              exact hj hi
            rw [Function.update_of_ne hij]
        rw [this]
        ring
      rw [hfun] at hc ⊢
      refine hgood'' w ?_ hc
      rw [Finset.set_biUnion_insert] at hw
      rcases hw with hw | hw | hw
      · exact Or.inl (Or.inl hw)
      · exact Or.inr (image_mono (hKU j) hw)
      · exact Or.inl (Or.inr hw)

/-- **Existence of Morse perturbations relative to a closed set.**  Let `f₀` be a smooth function
on a surface with no degenerate critical point on a compact set `Z₀` of interior points, let `C`
be a compact set of interior points and `S` a closed set disjoint from `C`.  Then `f₀` can be
changed by less than any given `ε > 0`, without changing it on `S`, into a smooth function with
no degenerate critical point on `Z₀ ∪ C`. -/
theorem exists_contMDiff_forall_nondegenerate [T2Space M] {f₀ : M → ℝ}
    (hf₀ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₀) {Z₀ C S : Set M} (hZ₀ : IsCompact Z₀)
    (hZ₀i : ∀ x ∈ Z₀, I.IsInteriorPoint x)
    (hgood : ∀ x ∈ Z₀, IsCriticalPoint I f₀ x → IsNondegenerateCriticalPointB I f₀ x)
    (hC : IsCompact C) (hCi : ∀ x ∈ C, I.IsInteriorPoint x) (hS : IsClosed S)
    (hCS : Disjoint C S) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ w ∈ S, f w = f₀ w) ∧ (∀ w, |f w - f₀ w| < ε) ∧
      ∀ w ∈ Z₀ ∪ C, IsCriticalPoint I f w → IsNondegenerateCriticalPointB I f w := by
  classical
  -- a ball in the chart at each point of `C`, inside the chart and away from `S`
  have key : ∀ x : C, ∃ r : ℝ, 0 < r ∧ closedBall (extChartAt I (x : M) x) (3 * r) ⊆
      interior (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' Sᶜ := by
    intro x
    have h1 : interior (extChartAt I (x : M)).target ∈ 𝓝 (extChartAt I (x : M) x) :=
      isOpen_interior.mem_nhds (ModelWithCorners.isInteriorPoint_iff.1 (hCi x x.2))
    have h2 : (extChartAt I (x : M)).symm ⁻¹' Sᶜ ∈ 𝓝 (extChartAt I (x : M) x) := by
      refine (continuousAt_extChartAt_symm (x : M)).preimage_mem_nhds ?_
      rw [extChartAt_to_inv]
      exact hS.isOpen_compl.mem_nhds (disjoint_left.1 hCS x.2)
    obtain ⟨ρ, hρ, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem h1 h2)
    refine ⟨ρ / 3, by positivity, ?_⟩
    rwa [mul_div_cancel₀ ρ (by norm_num : (3 : ℝ) ≠ 0)]
  choose r hr hsub using key
  set cc : C → EuclideanSpace ℝ (Fin 2) := fun x => extChartAt I (x : M) x with hcc
  have htarget : ∀ x : C, closedBall (cc x) (3 * r x) ⊆ (extChartAt I (x : M)).target := fun x =>
    (hsub x).trans (inter_subset_left.trans interior_subset)
  have hball : ∀ x : C, ball (cc x) (2 * r x) ⊆ closedBall (cc x) (3 * r x) := fun x =>
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by have := hr x; linarith))
  -- the chart at each point of `C`, cut off by a bump function
  let bump : ∀ x : C, SmoothBumpFunction I (x : M) := fun x =>
    ⟨⟨2 * r x, 3 * r x, by have := hr x; positivity, by have := hr x; linarith⟩,
      inter_subset_left.trans (htarget x)⟩
  set Λ : C → M → EuclideanSpace ℝ (Fin 2) := fun x w => bump x w • extChartAt I (x : M) w
    with hΛdef
  have hΛ : ∀ x, ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (Λ x) := fun x =>
    (bump x).contMDiff_smul contMDiffOn_extChartAt
  have hΛU : ∀ x : C, ∀ y ∈ ball (cc x) (2 * r x), Λ x ((extChartAt I (x : M)).symm y) = y := by
    intro x y hy
    have hyt : y ∈ (extChartAt I (x : M)).target := htarget x (hball x hy)
    have hs : (extChartAt I (x : M)).symm y ∈ (chartAt H (x : M)).source := by
      rw [← extChartAt_source I]
      exact (extChartAt I (x : M)).map_target hyt
    have h1 : bump x ((extChartAt I (x : M)).symm y) = 1 := by
      apply (bump x).one_of_dist_le hs
      rw [(extChartAt I (x : M)).right_inv hyt]
      exact (mem_ball.1 hy).le
    show bump x _ • extChartAt I (x : M) _ = y
    rw [h1, one_smul, (extChartAt I (x : M)).right_inv hyt]
  have hsupp : ∀ x : C, ∀ w, bump x w ≠ 0 →
      w ∈ (extChartAt I (x : M)).source ∧ extChartAt I (x : M) w ∈ ball (cc x) (3 * r x) := by
    intro x w hne
    have hw : w ∈ Function.support (bump x) := hne
    rw [(bump x).support_eq_inter_preimage, ← extChartAt_source I] at hw
    exact hw
  have hΛS : ∀ x : C, ∀ w ∈ S, Λ x w = 0 := by
    intro x w hw
    have h0 : bump x w = 0 := by
      by_contra hne
      obtain ⟨h1, h2⟩ := hsupp x w hne
      have hmem := (hsub x (ball_subset_closedBall h2)).2
      rw [mem_preimage, (extChartAt I (x : M)).left_inv h1] at hmem
      exact hmem hw
    show bump x w • _ = 0
    rw [h0, zero_smul]
  have hΛB : ∀ x : C, ∀ w, ‖Λ x w‖ ≤ ‖cc x‖ + 3 * r x := by
    intro x w
    have hr' := hr x
    by_cases hne : bump x w = 0
    · show ‖bump x w • extChartAt I (x : M) w‖ ≤ _
      rw [hne, zero_smul, norm_zero]
      positivity
    · obtain ⟨-, h2⟩ := hsupp x w hne
      have h3 : ‖extChartAt I (x : M) w - cc x‖ < 3 * r x := mem_ball_iff_norm.1 h2
      have h1 : ‖extChartAt I (x : M) w‖ ≤ ‖cc x‖ + 3 * r x := by
        calc ‖extChartAt I (x : M) w‖ = ‖cc x + (extChartAt I (x : M) w - cc x)‖ := by
              rw [add_sub_cancel]
          _ ≤ ‖cc x‖ + ‖extChartAt I (x : M) w - cc x‖ := norm_add_le _ _
          _ ≤ ‖cc x‖ + 3 * r x := by linarith
      show ‖bump x w • extChartAt I (x : M) w‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (bump x).nonneg]
      calc bump x w * ‖extChartAt I (x : M) w‖ ≤ 1 * ‖extChartAt I (x : M) w‖ :=
            mul_le_mul_of_nonneg_right (bump x).le_one (norm_nonneg _)
        _ ≤ ‖cc x‖ + 3 * r x := by rwa [one_mul]
  -- finitely many of the smaller balls cover `C`
  have hnhds : ∀ x (hx : x ∈ C), (extChartAt I x).source ∩
      extChartAt I x ⁻¹' ball (extChartAt I x x) (r ⟨x, hx⟩) ∈ 𝓝 x := fun x hx =>
    ((continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      isOpen_ball).mem_nhds ⟨mem_extChartAt_source x, mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨t, hcover⟩ := hC.elim_nhds_subcover' _ hnhds
  -- the perturbation
  set δ : C → ℝ := fun x => ε / ((t.card + 1) * (‖cc x‖ + 3 * r x + 1)) with hδdef
  have hδ : ∀ x, 0 < δ x := fun x => by
    have := hr x
    positivity
  obtain ⟨a, ha, hmorse⟩ := exists_forall_nondegenerate_add_sum t hf₀ hZ₀ hZ₀i hgood
    (fun x : C => (x : M)) (fun x => closedBall (cc x) (r x)) (fun x => ball (cc x) (2 * r x))
    (fun x => isCompact_closedBall _ _)
    (fun x => closedBall_subset_ball (by have := hr x; linarith)) (fun x => isOpen_ball)
    (fun x => (hball x).trans (htarget x)) Λ hΛ hΛU δ hδ
  refine ⟨fun w => f₀ w + ∑ x ∈ t, ⟪a x, Λ x w⟫, ?_, ?_, ?_, ?_⟩
  · exact hf₀.add (contMDiff_finsetSum fun x _ => (innerSL ℝ (a x)).contMDiff.comp (hΛ x))
  · intro w hw
    have h0 : ∑ x ∈ t, ⟪a x, Λ x w⟫ = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hΛS x w hw, inner_zero_right]
    show f₀ w + ∑ x ∈ t, ⟪a x, Λ x w⟫ = f₀ w
    rw [h0, add_zero]
  · intro w
    show |f₀ w + ∑ x ∈ t, ⟪a x, Λ x w⟫ - f₀ w| < ε
    rw [add_sub_cancel_left]
    have hterm : ∀ x ∈ t, |⟪a x, Λ x w⟫| ≤ ε / (t.card + 1) := by
      intro x _
      have hr' := hr x
      have hB : 0 ≤ ‖cc x‖ + 3 * r x := by positivity
      calc |⟪a x, Λ x w⟫| ≤ ‖a x‖ * ‖Λ x w‖ := abs_real_inner_le_norm _ _
        _ ≤ δ x * (‖cc x‖ + 3 * r x) :=
            mul_le_mul (ha x).le (hΛB x w) (norm_nonneg _) (hδ x).le
        _ ≤ ε / (t.card + 1) := by
            rw [hδdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
            have h1 : (0 : ℝ) ≤ ε * (t.card + 1) := by positivity
            nlinarith
    calc |∑ x ∈ t, ⟪a x, Λ x w⟫| ≤ ∑ x ∈ t, |⟪a x, Λ x w⟫| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ t, ε / (t.card + 1) := Finset.sum_le_sum hterm
      _ = t.card * (ε / (t.card + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  · rintro w (hw | hw) hc
    · exact hmorse w (Or.inl hw) hc
    · refine hmorse w (Or.inr ?_) hc
      obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 (hcover hw)
      exact mem_iUnion₂.2 ⟨x, hx, extChartAt I (x : M) w, ball_subset_closedBall hwx.2,
        (extChartAt I (x : M)).left_inv hwx.1⟩

end Perturbation

end Manifold
