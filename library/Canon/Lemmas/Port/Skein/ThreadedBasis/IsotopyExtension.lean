import Canon.Lemmas.Port.Manifold.Open.Immersion
import Canon.Lemmas.Port.Skein.CurveIsotopy
import Canon.Lemmas.Port.Skein.Homotopy.NullSets
import Canon.Lemmas.Port.Notions.Skein.FramedLink
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Canon.Lemmas.Port.Skein.FramedLinkIsotopy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Canon.Lemmas.Port.Notions.Manifold.Orientation
import Canon.Lemmas.Port.Notions.Knot.Diagram.Plane
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Compactness.Compact
import Canon.Lemmas.Port.Notions.Skein.Threading
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Canon.Lemmas.Port.Notions.Skein.SkeinModule
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Fin.Tuple.Sort
import Canon.Lemmas.Port.Notions.Skein.Curves
import Canon.Lemmas.Port.Manifold.LocalDiffeomorph
import Canon.Lemmas.Port.Notions.Skein.Interval
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Diffeomorph
import Canon.Lemmas.Port.Notions.Skein.Thickening
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Isotopy extension for disjoint curves of a surface

A smooth family of disjoint simple closed curves on an oriented surface without boundary is
carried along by homeomorphisms of the surface that are the identity outside a compact set. For a
nearby parameter the homeomorphism is supported in bands around the curves, where it adds to the
coordinates a small displacement that is cut off across the band.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function Module Filter

namespace Port

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]

omit [IsManifold I ∞ F] in
/-- A map of the plane into a surface has a smooth inverse near a point where its differential
is injective. -/
theorem exists_smooth_inverse_near (hE : finrank ℝ E = 2) {e : ℝ × ℝ → F}
    (he : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ e) {p : ℝ × ℝ}
    (hp : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I e p)) :
    ∃ g : F → ℝ × ℝ, ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ g (e p) ∧ g (e p) = p ∧
      ∀ᶠ y in 𝓝 (e p), e (g y) = y := by
  set φ := extChartAt I (e p)
  have hf : ContDiffAt ℝ ∞ (φ ∘ e) p :=
    ((contMDiffAt_extChartAt (n := ∞) (x := e p)).comp p (he p)).contDiffAt
  have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) I e p = fderiv ℝ (φ ∘ e) p := by
    rw [((he p).mdifferentiableAt (by simp)).mfderiv]
    simp [writtenInExtChartAt, φ]
    rfl
  rw [hd] at hp
  let L : (ℝ × ℝ) ≃L[ℝ] E := (LinearEquiv.ofBijective (fderiv ℝ (φ ∘ e) p).toLinearMap
    ⟨hp, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (φ ∘ e) p).toLinearMap)
      (by rw [finrank_prod, finrank_self, hE])).1 hp⟩).toContinuousLinearEquiv
  have hL : HasFDerivAt (φ ∘ e) (L : (ℝ × ℝ) →L[ℝ] E) p :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  set P := hf.toOpenPartialHomeomorph (φ ∘ e) hL (by simp)
  have hPs := hf.to_localInverse hL (by simp)
  have hgp : P.symm (φ (e p)) = p := hf.localInverse_apply_image hL (by simp)
  have hg : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ (P.symm ∘ φ) (e p) :=
    ContMDiffAt.comp (e p) hPs.contMDiffAt contMDiffAt_extChartAt
  refine ⟨P.symm ∘ φ, hg, hgp, ?_⟩
  have h1 : ∀ᶠ y in 𝓝 (e p), φ y ∈ P.target :=
    (contMDiffAt_extChartAt (n := ∞)).continuousAt
      (P.open_target.mem_nhds (hf.image_mem_toOpenPartialHomeomorph_target hL (by simp)))
  have h2 : ∀ᶠ y in 𝓝 (e p), e (P.symm (φ y)) ∈ φ.source :=
    (he.continuous.continuousAt.comp hg.continuousAt).tendsto.eventually_mem
      (by rw [comp_apply, comp_apply, hgp]; exact extChartAt_source_mem_nhds (e p))
  filter_upwards [extChartAt_source_mem_nhds (I := I) (e p), h1, h2] with y hy hy1 hy2
  exact φ.injOn hy2 hy (P.right_inv hy1)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Two points of a band with the same image whose first coordinates differ by less than one are
equal. -/
lemma IsSmoothBand.eq_of_abs_sub_lt {e : ℝ × ℝ → F} {δ : ℝ} (h : IsSmoothBand I e δ)
    {p q : ℝ × ℝ} (hp : |p.2| ≤ δ) (hq : |q.2| ≤ δ) (hpq : e p = e q) (hd : |q.1 - p.1| < 1) :
    p = q := by
  obtain ⟨h2, k, hk⟩ := h.injective p.1 q.1 p.2 q.2 hp hq hpq
  refine Prod.ext ?_ h2
  rw [hk, add_sub_cancel_left, ← Int.cast_abs] at hd
  have : |k| < 1 := by exact_mod_cast hd
  rw [hk, Int.abs_lt_one_iff.1 this, Int.cast_zero, add_zero]

omit [IsManifold I ∞ F] in
/-- A family of curves that starts in the middle of a band has smooth coordinates in the band. -/
theorem IsSmoothBand.exists_lift (hE : finrank ℝ E = 2) {e : ℝ × ℝ → F} {δ : ℝ}
    (h : IsSmoothBand I e δ) {Φ : ℝ × ℝ → F} (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ Φ)
    (hper : ∀ u t, Φ (u, t + 1) = Φ (u, t)) {u₀ : ℝ} (hmid : ∀ t, Φ (u₀, t) = e (t, 0)) :
    ∃ (U : Set ℝ) (l : ℝ × ℝ → ℝ × ℝ), IsOpen U ∧ u₀ ∈ U ∧ ContDiffOn ℝ ∞ l (U ×ˢ univ) ∧
      (∀ u ∈ U, ∀ t, |(l (u, t)).2| < δ ∧ e (l (u, t)) = Φ (u, t) ∧
        l (u, t + 1) = l (u, t) + (1, 0)) ∧ ∀ t, l (u₀, t) = (t, 0) := by
  classical
  have hδ := h.width_pos
  let Good : ℝ × ℝ → ℝ × ℝ → Prop := fun z q => |q.2| < δ ∧ |q.1 - z.2| < 1 / 2 ∧ e q = Φ z
  have huniq : ∀ z q q', Good z q → Good z q' → q = q' := fun z q q' hq hq' =>
    h.eq_of_abs_sub_lt hq.1.le hq'.1.le (hq.2.2.trans hq'.2.2.symm)
      (by
          have a := abs_lt.1 hq.2.1
          have b := abs_lt.1 hq'.2.1
          rw [abs_lt]
          constructor <;> linarith)
  have hgood : ∀ z q, Good z q → ∃ g : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ g z ∧
      ∀ᶠ z' in 𝓝 z, Good z' (g z') := by
    rintro z q ⟨h2, h1, he⟩
    obtain ⟨g, hg, hgp, hev⟩ := exists_smooth_inverse_near hE h.smooth (h.immersion q.1 q.2 h2.le)
    rw [show ((q.1, q.2) : ℝ × ℝ) = q from rfl, he] at hg hgp hev
    refine ⟨g ∘ Φ, (hg.comp z (hΦ z)).contDiffAt, ?_⟩
    have hc : ContinuousAt (g ∘ Φ) z := hg.continuousAt.comp hΦ.continuous.continuousAt
    have ha : ∀ᶠ z' in 𝓝 z, |(g (Φ z')).2| < δ :=
      (hc.snd.abs).eventually_lt continuousAt_const (by show |(g (Φ z)).2| < δ; rw [hgp]; exact h2)
    have hb : ∀ᶠ z' in 𝓝 z, |(g (Φ z')).1 - z'.2| < 1 / 2 :=
      ((hc.fst.sub continuousAt_snd).abs).eventually_lt continuousAt_const
        (by show |(g (Φ z)).1 - z.2| < 1 / 2; rw [hgp]; exact h1)
    filter_upwards [ha, hb, hΦ.continuous.continuousAt.tendsto.eventually hev] with z' a b c
    exact ⟨a, b, c⟩
  have hshift : ∀ u t q, Good (u, t) q → ∀ k : ℤ, Good (u, t + k) (q + ((k : ℝ), 0)) := by
    rintro u t q ⟨h2, h1, he⟩ k
    refine ⟨by simpa using h2, by simpa using h1, ?_⟩
    have e1 : Periodic (fun t => Φ (u, t)) 1 := hper u
    have a := (e1.int_mul k) t
    have b := (h.periodic q.2).int_mul k q.1
    simp only [mul_one] at a b
    rw [a, show q + ((k : ℝ), (0 : ℝ)) = (q.1 + k, q.2) from Prod.ext rfl (add_zero _), b]
    exact he
  have hstart : ∀ t, Good (u₀, t) (t, 0) := fun t =>
    ⟨by simpa using hδ, by simp, (hmid t).symm⟩
  have hex : ∀ᶠ u in 𝓝 u₀, ∀ t ∈ Icc (0 : ℝ) 1, ∃ q, Good (u, t) q := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    obtain ⟨g, -, hg⟩ := hgood _ _ (hstart t)
    exact hg.mono fun z hz => ⟨g z, hz⟩
  obtain ⟨U, hU, hUo, hu₀⟩ := eventually_nhds_iff.1 hex
  have hUall : ∀ u ∈ U, ∀ t, ∃ q, Good (u, t) q := by
    intro u hu t
    obtain ⟨q, hq⟩ := hU u hu (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    refine ⟨q + ((⌊t⌋ : ℝ), 0), ?_⟩
    have := hshift u _ q hq ⌊t⌋
    rwa [Int.fract_add_floor] at this
  let l : ℝ × ℝ → ℝ × ℝ := fun z => if hz : ∃ q, Good z q then hz.choose else 0
  have hl : ∀ z q, Good z q → l z = q := fun z q hq => by
    have hz : ∃ q, Good z q := ⟨q, hq⟩
    simp only [l, dif_pos hz]
    exact huniq z _ _ hz.choose_spec hq
  refine ⟨U, l, hUo, hu₀, fun z hz => ?_, fun u hu t => ?_, fun t => hl _ _ (hstart t)⟩
  · obtain ⟨q, hq⟩ := hUall z.1 hz.1 z.2
    obtain ⟨g, hg, hev⟩ := hgood _ _ hq
    exact (hg.congr_of_eventuallyEq (hev.mono fun z' hz' => hl z' _ hz')).contDiffWithinAt
  · obtain ⟨q, hq⟩ := hUall u hu t
    have h1 := hshift u t q hq 1
    rw [Int.cast_one] at h1
    rw [hl _ _ hq, hl _ _ h1]
    exact ⟨hq.1, hq.2.2, rfl⟩

end Port

end
