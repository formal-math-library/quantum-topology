/-
Transverse maps of complementary dimensions meet in isolated pairs.
-/
import Canon.Lemmas.SU2Rep.SliceMap
import Canon.Manifold.Intersection
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Meetings of transverse maps

Two smooth transverse maps into a manifold whose dimension is the sum of theirs meet in isolated
pairs of points, so in finitely many if the meetings form a compact set.

## Main results

* `Manifold.Transverse.eventually_eq_of_meeting`
* `Manifold.Transverse.finite_meetings`
-/

open Set Filter Topology Function
open scoped ContDiff Manifold

noncomputable section

namespace Manifold

variable {a b n : ℕ} {A : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin a)) A]
  [IsManifold (𝓡 a) ∞ A] {B : Type*} [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin b)) B] [IsManifold (𝓡 b) ∞ B]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {f : A → N} {h : B → N}

/-- The differential of a smooth map in the preferred charts. -/
theorem hasFDerivAt_chart_mfderiv (hf : ContMDiff (𝓡 a) (𝓡 n) ∞ f) (x : A) :
    HasFDerivAt (fun v => chartAt (EuclideanSpace ℝ (Fin n)) (f x)
        (f ((chartAt (EuclideanSpace ℝ (Fin a)) x).symm v)))
      (show EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin n) from
        mfderiv (𝓡 a) (𝓡 n) f x) (chartAt (EuclideanSpace ℝ (Fin a)) x x) := by
  set φ := chartAt (EuclideanSpace ℝ (Fin a)) x with hφ
  set χ := chartAt (EuclideanSpace ℝ (Fin n)) (f x) with hχ
  have h1 : ContMDiffAt (𝓡 a) (𝓡 a) ∞ φ.symm (φ x) :=
    contMDiffOn_chart_symm.contMDiffAt (φ.open_target.mem_nhds (φ.map_source (mem_chart_source _ x)))
  have h2 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ χ (f (φ.symm (φ x))) := by
    rw [φ.left_inv (mem_chart_source _ x)]
    exact contMDiffOn_chart.contMDiffAt (χ.open_source.mem_nhds (mem_chart_source _ (f x)))
  have h3 : ContMDiffAt (𝓡 a) (𝓡 n) ∞ (fun v => f (φ.symm v)) (φ x) :=
    ContMDiffAt.comp (g := f) (f := φ.symm) (φ x) hf.contMDiffAt h1
  have h4 : ContMDiffAt (𝓡 a) (𝓡 n) ∞ (fun v => χ (f (φ.symm v))) (φ x) :=
    ContMDiffAt.comp (g := χ) (f := fun v => f (φ.symm v)) (φ x) h2 h3
  have hd : DifferentiableAt ℝ (fun v => χ (f (φ.symm v))) (φ x) :=
    (contMDiffAt_iff_contDiffAt.1 h4).differentiableAt (by simp)
  have hm : (show EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin n) from
      mfderiv (𝓡 a) (𝓡 n) f x) = fderiv ℝ (fun v => χ (f (φ.symm v))) (φ x) := by
    have e := ((hf x).mdifferentiableAt (by simp)).mfderiv
    simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, range_id, fderivWithin_univ, id_comp, comp_id] at e
    exact e
  exact hm ▸ hd.hasFDerivAt

/-- Near a meeting of transverse maps of complementary dimensions there is no other one. -/
theorem Transverse.eventually_eq_of_meeting (hdim : a + b = n) (hf : ContMDiff (𝓡 a) (𝓡 n) ∞ f)
    (hh : ContMDiff (𝓡 b) (𝓡 n) ∞ h) (ht : Transverse (𝓡 a) (𝓡 b) (𝓡 n) f h) {x : A} {y : B}
    (hxy : f x = h y) : ∀ᶠ p in 𝓝 (x, y), f p.1 = h p.2 → p = (x, y) := by
  set φ := chartAt (EuclideanSpace ℝ (Fin a)) x with hφ
  set β := chartAt (EuclideanSpace ℝ (Fin b)) y with hβ
  set χ := chartAt (EuclideanSpace ℝ (Fin n)) (f x) with hχ
  let V := EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)
  let u : EuclideanSpace ℝ (Fin a) → EuclideanSpace ℝ (Fin n) := fun v => χ (f (φ.symm v))
  let w : EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin n) := fun v => χ (h (β.symm v))
  have hu : ContMDiffOn (𝓡 a) (𝓡 n) ∞ (fun v => f (φ.symm v)) φ.target :=
    hf.comp_contMDiffOn contMDiffOn_chart_symm
  have hw : ContMDiffOn (𝓡 b) (𝓡 n) ∞ (fun v => h (β.symm v)) β.target :=
    hh.comp_contMDiffOn contMDiffOn_chart_symm
  let U₁ := φ.target ∩ (fun v => f (φ.symm v)) ⁻¹' χ.source
  let U₂ := β.target ∩ (fun v => h (β.symm v)) ⁻¹' χ.source
  have hU₁ : IsOpen U₁ := hu.continuousOn.isOpen_inter_preimage φ.open_target χ.open_source
  have hU₂ : IsOpen U₂ := hw.continuousOn.isOpen_inter_preimage β.open_target χ.open_source
  have hu' : ContDiffOn ℝ ∞ u U₁ := contMDiffOn_iff_contDiffOn.1
    (contMDiffOn_chart.comp (hu.mono inter_subset_left) fun v hv => hv.2)
  have hw' : ContDiffOn ℝ ∞ w U₂ := contMDiffOn_iff_contDiffOn.1
    (contMDiffOn_chart.comp (hw.mono inter_subset_left) fun v hv => hv.2)
  let F : V → EuclideanSpace ℝ (Fin n) := fun p => u p.1 - w p.2
  have hF : ContDiffOn ℝ ∞ F (U₁ ×ˢ U₂) :=
    (hu'.comp contDiff_fst.contDiffOn fun p hp => hp.1).sub
      (hw'.comp contDiff_snd.contDiffOn fun p hp => hp.2)
  have hx : φ x ∈ U₁ := ⟨φ.map_source (mem_chart_source _ x), by
    show f (φ.symm (φ x)) ∈ χ.source
    rw [φ.left_inv (mem_chart_source _ x)]
    exact mem_chart_source _ (f x)⟩
  have hy : β y ∈ U₂ := ⟨β.map_source (mem_chart_source _ y), by
    show h (β.symm (β y)) ∈ χ.source
    rw [β.left_inv (mem_chart_source _ y), ← hxy]
    exact mem_chart_source _ (f x)⟩
  set Du : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 a) (𝓡 n) f x with hDu
  set Dw : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 b) (𝓡 n) h y with hDw
  have hdu : HasFDerivAt u Du (φ x) := hasFDerivAt_chart_mfderiv hf x
  have hdw : HasFDerivAt w Dw (β y) := by
    have := hasFDerivAt_chart_mfderiv hh y
    rw [← hxy] at this
    exact this
  have h1 : HasFDerivAt (fun p : V => u p.1) (Du.comp (.fst ℝ _ _)) (φ x, β y) :=
    HasFDerivAt.comp (g := u) (f := fun p : V => p.1) (φ x, β y) hdu hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : V => w p.2) (Dw.comp (.snd ℝ _ _)) (φ x, β y) :=
    HasFDerivAt.comp (g := w) (f := fun p : V => p.2) (φ x, β y) hdw hasFDerivAt_snd
  have hdF : HasFDerivAt F (Du.comp (.fst ℝ _ _) - Dw.comp (.snd ℝ _ _)) (φ x, β y) :=
    HasFDerivAt.sub h1 h2
  have hsurj : Surjective (fderiv ℝ F (φ x, β y)) := fun v => by
    obtain ⟨⟨p, q⟩, hpq⟩ := ht x y hxy v
    refine ⟨(p, -q), ?_⟩
    rw [hdF.fderiv]
    show Du p - Dw (-q) = v
    rw [map_neg, sub_neg_eq_add]
    exact hpq
  have hrank : Module.finrank ℝ V = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simp [V, hdim]
  have hbij : Bijective (fderiv ℝ F (φ x, β y)) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).2 hsurj, hsurj⟩
  obtain ⟨e, he, heU, hef, -⟩ :=
    SU2Rep.exists_openPartialHomeomorph_of_bijective_fderiv (hU₁.prod hU₂) hF ⟨hx, hy⟩ hbij
  let P : A × B → V := fun p => (φ p.1, β p.2)
  have hP : ContinuousAt P (x, y) :=
    ((φ.continuousAt (mem_chart_source _ x)).comp continuousAt_fst).prodMk
      ((β.continuousAt (mem_chart_source _ y)).comp continuousAt_snd)
  filter_upwards [hP.preimage_mem_nhds (e.open_source.mem_nhds he),
    (φ.open_source.prod β.open_source).mem_nhds
      (show (x, y) ∈ φ.source ×ˢ β.source from ⟨mem_chart_source _ x, mem_chart_source _ y⟩)]
    with p hp hps hmeet
  have h0 : ∀ q : A × B, q.1 ∈ φ.source → q.2 ∈ β.source → f q.1 = h q.2 → F (P q) = 0 :=
    fun q h1 h2 h3 => by
      simp only [F, u, w, P, φ.left_inv h1, β.left_inv h2, h3, sub_self]
  have hPe : P p = P (x, y) := e.injOn hp he (by
    rw [hef, hef, h0 p hps.1 hps.2 hmeet, h0 (x, y) (mem_chart_source _ x) (mem_chart_source _ y) hxy])
  exact Prod.ext (φ.injOn hps.1 (mem_chart_source _ x) (congrArg Prod.fst hPe))
    (β.injOn hps.2 (mem_chart_source _ y) (congrArg Prod.snd hPe))

/-- Transverse maps of complementary dimensions with compact meetings meet finitely often. -/
theorem Transverse.finite_meetings (hdim : a + b = n) (hf : ContMDiff (𝓡 a) (𝓡 n) ∞ f)
    (hh : ContMDiff (𝓡 b) (𝓡 n) ∞ h) (ht : Transverse (𝓡 a) (𝓡 b) (𝓡 n) f h)
    (hc : IsCompact {p : A × B | f p.1 = h p.2}) : {p : A × B | f p.1 = h p.2}.Finite := by
  obtain ⟨T, hTs, hT⟩ := hc.elim_nhds_subcover
    (fun p => {q : A × B | f p.1 = h p.2 → f q.1 = h q.2 → q = p}) fun p hp =>
      (ht.eventually_eq_of_meeting hdim hf hh hp).mono fun q hq _ => hq
  refine T.finite_toSet.subset fun q hq => ?_
  obtain ⟨p, hpT, hqp⟩ := mem_iUnion₂.1 (hT hq)
  exact hqp (hTs p hpT) hq ▸ hpT

end Manifold

end
