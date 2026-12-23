/-
Fragments of isotopies supported in a chart of a manifold.
-/
import Canon.Lemmas.MicrolocalSheaf.Geometry.CotangentFamily
import Canon.Lemmas.MicrolocalSheaf.Geometry.Generating

/-!
# Fragments in charts

A chart fragment is a small profile in the coordinates of a chart onto the model space, vanishing
outside a compact set. It gives a family of homogeneous transformations of all non-zero covectors
of the manifold that is the identity outside the chart.

## Main definitions

* `MicrolocalSheaf.ChartFragment`: the data of a fragment, with `toMap` and `invMap`.
* `MicrolocalSheaf.composeFragments`: the composition of a list of fragments.
-/

open Filter Topology Set Bundle
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace MicrolocalSheaf

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The gradients of a profile vanish near a point where it vanishes, and the fragment is the
identity there. -/
theorem IsSmallProfile.fragment_eq_self_of_eventually {χ : P × E × E → ℝ} (h : IsSmallProfile χ)
    {p : P} {x ξ : E} (hξ : ξ ≠ 0) (h0 : ∀ᶠ v in 𝓝 (x, direction ξ), χ (p, v) = 0) :
    fragment χ (p, x, ξ) = (x, ξ) := by
  obtain ⟨hb, hf⟩ := grad_eq_zero_of_hasFDerivAt (h.differentiable (p, x, direction ξ))
    ((hasFDerivAt_const (0 : ℝ) (x, direction ξ)).congr_of_eventuallyEq h0)
  exact h.fragment_eq_self hξ h0.self_of_nhds hb hf

variable (P E) in
/-- A chart onto the model space and a small profile in its coordinates that vanishes outside a
compact set. -/
structure ChartFragment (M : Type*) [TopologicalSpace M] [ChartedSpace E M] where
  /-- The chart. -/
  chart : OpenPartialHomeomorph M E
  /-- The profile. -/
  profile : P × E × E → ℝ
  /-- The compact set of the coordinates outside of which the profile vanishes. -/
  support : Set E
  /-- The chart is onto the model space. -/
  isChartOntoModel : IsChartOntoModel chart
  /-- The profile is small. -/
  isSmallProfile : IsSmallProfile profile
  /-- The set is compact. -/
  isCompact_support : IsCompact support
  /-- The profile vanishes outside the set. -/
  profile_eq_zero : ∀ p x, x ∉ support → ∀ w, profile (p, x, w) = 0

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

namespace ChartFragment

/-- The transformation of the covectors of a fragment. -/
def toMap (a : ChartFragment P E M) (z : P × Manifold.CotangentBundle 𝓘(ℝ, E) M) :
    Manifold.CotangentBundle 𝓘(ℝ, E) M :=
  chartMap a.chart (fragment a.profile) z

/-- The inverse transformation of a fragment. -/
def invMap (a : ChartFragment P E M) (z : P × Manifold.CotangentBundle 𝓘(ℝ, E) M) :
    Manifold.CotangentBundle 𝓘(ℝ, E) M :=
  chartMap a.chart (fragmentInv a.profile) z

variable (a : ChartFragment P E M) {p : P} {q : Manifold.CotangentBundle 𝓘(ℝ, E) M}

/-- In coordinates a fragment is the identity outside the support. -/
theorem fragment_eq_self_of_notMem {x ξ : E} (hx : x ∉ a.support) (hξ : ξ ≠ 0) :
    fragment a.profile (p, x, ξ) = (x, ξ) := by
  refine a.isSmallProfile.fragment_eq_self_of_eventually hξ ?_
  filter_upwards [(a.isCompact_support.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds
    (show (x, direction ξ).1 ∈ a.supportᶜ from hx)] with v hv
  exact a.profile_eq_zero p v.1 hv v.2

/-- The inverse map undoes a fragment. -/
theorem invMap_toMap (hq : q ∈ puncturedCotangent 𝓘(ℝ, E)) :
    a.invMap (p, a.toMap (p, q)) = q :=
  a.isChartOntoModel.chartMap_chartMap
    (fun _ hz => a.isSmallProfile.fragmentInv_fragment hz) hq

/-- A fragment undoes the inverse map. -/
theorem toMap_invMap (hq : q ∈ puncturedCotangent 𝓘(ℝ, E)) :
    a.toMap (p, a.invMap (p, q)) = q :=
  a.isChartOntoModel.chartMap_chartMap
    (fun _ hz => a.isSmallProfile.fragment_fragmentInv hz) hq

/-- Where a fragment fixes a covector, so does its inverse. -/
theorem invMap_eq_self (hq : q ∈ puncturedCotangent 𝓘(ℝ, E)) (h : a.toMap (p, q) = q) :
    a.invMap (p, q) = q := by
  conv_lhs => rw [← h]
  exact a.invMap_toMap hq

/-- A fragment is the identity at a parameter where its profile vanishes. -/
theorem toMap_eq_self (h : ∀ x w, a.profile (p, x, w) = 0)
    (hq : q ∈ puncturedCotangent 𝓘(ℝ, E)) : a.toMap (p, q) = q :=
  a.isChartOntoModel.chartMap_eq_self (z := (p, q)) fun hqe =>
    a.isSmallProfile.fragment_eq_self_of_eventually (x := (cotangentCoord a.chart q).1)
      (a.isChartOntoModel.cotangentCoord_snd_ne_zero hqe hq)
      (Eventually.of_forall fun v => h v.1 v.2)

variable [CompleteSpace P] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- A fragment is a family on all non-zero covectors. -/
theorem isCotangentFamily_toMap : IsCotangentFamily a.toMap univ :=
  a.isChartOntoModel.isCotangentFamily_chartMap a.isSmallProfile.isHomogeneousFamilyOn_fragment
    a.isCompact_support fun _ _ hx _ hξ => a.fragment_eq_self_of_notMem hx hξ

/-- The inverse map of a fragment is a family on all non-zero covectors. -/
theorem isCotangentFamily_invMap : IsCotangentFamily a.invMap univ := by
  refine a.isChartOntoModel.isCotangentFamily_chartMap
    a.isSmallProfile.isHomogeneousFamilyOn_fragmentInv a.isCompact_support fun p x hx ξ hξ => ?_
  have h := a.isSmallProfile.fragmentInv_fragment (q := (p, x, ξ)) hξ
  rwa [a.fragment_eq_self_of_notMem hx hξ] at h

omit [T2Space M] in
/-- Over the source of the chart the covariable of a fragment is that of its hypersurfaces. -/
theorem timeCovariable_toMap (b : ChartFragment ℝ E M) {t : ℝ}
    (hq : q ∈ puncturedCotangent 𝓘(ℝ, E)) (hqe : q.proj ∈ b.chart.source) :
    timeCovariable b.toMap (t, q) = covariable b.profile (t, cotangentCoord b.chart q) 1 := by
  change timeCovariable (chartMap b.chart (fragment b.profile)) (t, q) = _
  rw [b.isChartOntoModel.timeCovariable_chartMap
    b.isSmallProfile.isHomogeneousFamilyOn_fragment hq hqe,
    b.isSmallProfile.covariable_fragment (q := (t, cotangentCoord b.chart q))
      (b.isChartOntoModel.cotangentCoord_snd_ne_zero hqe hq)]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
/-- Outside the source of the chart the covariable of a fragment vanishes. -/
theorem timeCovariable_toMap_of_notMem (b : ChartFragment ℝ E M) {t : ℝ}
    (hqe : q.proj ∉ b.chart.source) : timeCovariable b.toMap (t, q) = 0 := by
  rw [timeCovariable_congr (A := b.toMap) (B := Prod.snd)
    (Eventually.of_forall fun s => chartMap_of_notMem (z := (s, q)) hqe)]
  simp [timeCovariable, mfderiv_const]
  exact map_zero _

end ChartFragment

/-- The composition of a list of fragments at one parameter, the last one applied first. -/
def composeFragments :
    List (ChartFragment P E M) → P × Manifold.CotangentBundle 𝓘(ℝ, E) M →
      Manifold.CotangentBundle 𝓘(ℝ, E) M
  | [], z => z.2
  | a :: L, z => a.toMap (z.1, composeFragments L z)

@[simp] theorem composeFragments_nil (z : P × Manifold.CotangentBundle 𝓘(ℝ, E) M) :
    composeFragments ([] : List (ChartFragment P E M)) z = z.2 := rfl

@[simp] theorem composeFragments_cons (a : ChartFragment P E M) (L : List (ChartFragment P E M))
    (z : P × Manifold.CotangentBundle 𝓘(ℝ, E) M) :
    composeFragments (a :: L) z = a.toMap (z.1, composeFragments L z) := rfl

/-- The composition of a concatenation. -/
theorem composeFragments_append (L L' : List (ChartFragment P E M)) (p : P)
    (q : Manifold.CotangentBundle 𝓘(ℝ, E) M) :
    composeFragments (L ++ L') (p, q) = composeFragments L (p, composeFragments L' (p, q)) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.cons_append, composeFragments_cons, ih]

variable [CompleteSpace P] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- A composition of fragments is a family on all non-zero covectors. -/
theorem isCotangentFamily_composeFragments (L : List (ChartFragment P E M)) :
    IsCotangentFamily (composeFragments L) univ := by
  induction L with
  | nil => exact isCotangentFamily_snd P E M
  | cons a L ih =>
    have h := a.isCotangentFamily_toMap.comp ih
    rwa [inter_self] at h

/-- The covariable of a composition of fragments, one fragment at a time. -/
theorem timeCovariable_composeFragments_cons (a : ChartFragment ℝ E M)
    (L : List (ChartFragment ℝ E M)) (t : ℝ) {q : Manifold.CotangentBundle 𝓘(ℝ, E) M}
    (hq : q ∈ puncturedCotangent 𝓘(ℝ, E)) :
    timeCovariable (composeFragments (a :: L)) (t, q) =
      timeCovariable a.toMap (t, composeFragments L (t, q)) +
        timeCovariable (composeFragments L) (t, q) :=
  a.isCotangentFamily_toMap.timeCovariable_comp (isCotangentFamily_composeFragments L)
    (mem_univ t) (mem_univ t) hq

end MicrolocalSheaf
