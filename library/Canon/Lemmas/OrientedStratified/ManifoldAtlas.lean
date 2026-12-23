/-
The signed charts of an oriented smooth manifold in the sense of Mathlib.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.EuclideanDet
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.OrientedStratified.SmoothExtension
import Canon.Lemmas.OrientedStratified.SmoothStructure

/-!
# Signed charts of an oriented manifold

A smooth manifold in the sense of Mathlib with an orientation of its tangent spaces has an atlas of
signed charts.

## Main definition and result

* `MaximalAtlas.ofOrientation`: the atlas of signed charts.
* `MaximalAtlas.isIsoAt_ofOrientation`: local diffeomorphisms that preserve the orientations.
-/

open Set Filter Topology SignedModel OrientedStratified
open scoped ContDiff Manifold

noncomputable section

namespace MaximalAtlas

/-- The standard orientation of `ℝ^n`, reversed if `σ = -1`. -/
def signedEuclidean (n : ℕ) (σ : ℤˣ) : Manifold.Orientation (𝓡 n) (EuclideanSpace ℝ (Fin n)) :=
  if σ = 1 then Manifold.Orientation.euclidean n else -Manifold.Orientation.euclidean n

theorem pos_of_preservesAt_signedEuclidean {n : ℕ} {σ τ : ℤˣ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (h : (signedEuclidean n σ).PreservesAt (signedEuclidean n τ) g x)
    (hd : (fderiv ℝ g x).det ≠ 0) : 0 < sign (σ * τ) * (fderiv ℝ g x).det := by
  have h1 : (Manifold.Orientation.euclidean n).PreservesAt (signedEuclidean n (σ * τ)) g x := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simpa [signedEuclidean] using h
    · have h2 := h.neg_neg
      rcases Int.units_eq_one_or τ with rfl | rfl <;>
        simpa [signedEuclidean, Manifold.Orientation.neg_neg] using h2
  rcases Int.units_eq_one_or (σ * τ) with e | e <;> rw [e] at h1 ⊢
  · simpa [sign] using Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos.1 (by
      simpa [signedEuclidean] using h1)
  · refine by_contra fun h2 => ?_
    have h3 : 0 < (fderiv ℝ g x).det := lt_of_le_of_ne (by simpa [sign] using h2) hd.symm
    exact (Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos.2 h3).not_neg (by
      simpa [signedEuclidean] using h1)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The signed charts of an oriented manifold. -/
def manifoldCharts (o : Manifold.Orientation (𝓡 n) M) :
    Set (OpenPartialHomeomorph M (SignedModel (fullSpace n))) :=
  {c | ∀ x ∈ c.source,
    IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (fun y => WithLp.toLp 2 ((c y).2 : Fin n → ℝ)) x ∧
      o.PreservesAt (signedEuclidean n (c x).1) (fun y => WithLp.toLp 2 ((c y).2 : Fin n → ℝ)) x}

theorem exists_mem_manifoldCharts (o : Manifold.Orientation (𝓡 n) M) (x : M) :
    ∃ c ∈ manifoldCharts o, x ∈ c.source := by
  let φ := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hφ : ∀ y ∈ φ.source, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ φ y := fun y hy =>
    (Manifold.partialDiffeomorphOfChartSymm _
      (IsManifold.chart_mem_maximalAtlas (I := 𝓡 n) (n := ∞) x)).symm.isLocalDiffeomorphAt (𝓡 n)
        (𝓡 n) ∞ hy
  have hx := mem_chart_source (EuclideanSpace ℝ (Fin n)) x
  obtain ⟨σ, hσ⟩ : ∃ σ, o.PreservesAt (signedEuclidean n σ) φ x := by
    rcases o.preservesAt_or_neg (Manifold.Orientation.euclidean n)
      ((hφ x hx).mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
    · exact ⟨1, by simpa [signedEuclidean] using h⟩
    · exact ⟨-1, by simpa [signedEuclidean] using h⟩
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1
    (hσ.eventually ((hφ x hx).contMDiffAt.of_le (by simp)))
  refine ⟨φ.restr U ≫ₕ (sheet n σ).symm, fun y hy => ?_, ?_, trivial⟩
  · have hy' : y ∈ φ.source ∩ U := φ.restr_source' U hUo ▸ hy.1
    exact ⟨hφ y hy'.1, hU y hy'.2⟩
  · change x ∈ (φ.restr U).source
    rw [φ.restr_source' U hUo]
    exact ⟨hx, hxU⟩

theorem compatible_manifoldCharts (o : Manifold.Orientation (𝓡 n) M) :
    ∀ c ∈ manifoldCharts o, ∀ c' ∈ manifoldCharts o,
      c.symm ≫ₕ c' ∈ smoothGroupoid (fullSpace n) := by
  intro c hc c' hc'
  refine mem_smoothGroupoid_of_forall fun p hp => ?_
  have hx : c.symm p ∈ c.source := c.map_target hp.1
  have hcx : c (c.symm p) = p := c.right_inv hp.1
  let j : M → EuclideanSpace ℝ (Fin n) := fun y => WithLp.toLp 2 ((c y).2 : Fin n → ℝ)
  let ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun v =>
    WithLp.toLp 2 ((c' (c.symm (p.1, ⟨WithLp.ofLp v, trivial⟩))).2 : Fin n → ℝ)
  have hψ : (fun y => WithLp.toLp 2 ((c' y).2 : Fin n → ℝ)) =ᶠ[𝓝 (c.symm p)] ψ ∘ j := by
    filter_upwards [c.open_source.mem_nhds hx, (continuous_fst.continuousAt.comp
      (c.continuousAt hx)).preimage_mem_nhds ((isOpen_discrete {p.1}).mem_nhds
        (congrArg Prod.fst hcx))] with y hy hy'
    have : c.symm (p.1, ⟨WithLp.ofLp (j y), trivial⟩) = y := by
      rw [← show (c y).1 = p.1 from hy']
      exact c.left_inv hy
    simp only [Function.comp_apply, ψ, this]
  have h1 := hc _ hx
  have h1' := hc' _ hp.2
  have h2 : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ ψ (j (c.symm p)) :=
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq h1.1 h1'.1 (hψ.mono fun _ h => h.symm)
  have h3 := pos_of_preservesAt_signedEuclidean (h1.2.of_comp_right
    (h1'.2.congr_of_eventuallyEq hψ) (h2.contMDiffAt.mdifferentiableAt (by simp))
    (h1.1.contMDiffAt.mdifferentiableAt (by simp))) h2.det_fderiv_ne_zero
  have hjp : j (c.symm p) = WithLp.toLp 2 (p.2 : Fin n → ℝ) :=
    congrArg (fun q : SignedModel (fullSpace n) => WithLp.toLp 2 (q.2 : Fin n → ℝ)) hcx
  let B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] Fin n → ℝ := EuclideanSpace.equiv (Fin n) ℝ
  have h4 : ContDiffAt ℝ ∞ ψ (B.symm p.2) := by
    rw [← show j (c.symm p) = B.symm p.2 from hjp]
    exact h2.contMDiffAt.contDiffAt
  refine ⟨by simp [KeepsInterior, fullSpace], fun v => B (ψ (B.symm v)), ?_, ?_, ?_⟩
  · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      ((isOpen_discrete {p.1}).mem_nhds rfl), (continuous_fst.continuousAt.comp
        ((c.symm ≫ₕ c').continuousAt hp)).preimage_mem_nhds ((isOpen_discrete _).mem_nhds rfl)]
      with q hq hq'
    refine ⟨hq'.symm, ?_⟩
    have : q = (p.1, ⟨WithLp.ofLp (B.symm q.2), trivial⟩) := Prod.ext hq rfl
    exact congrArg (fun q => ((c' (c.symm q)).2 : Fin n → ℝ)) this
  · exact B.contDiff.contDiffAt.comp _ (h4.comp _ B.symm.contDiff.contDiffAt)
  · have h5 : fderiv ℝ (fun v => B (ψ (B.symm v))) p.2 = (B : EuclideanSpace ℝ (Fin n) →L[ℝ] _).comp
        ((fderiv ℝ ψ (B.symm p.2)).comp (B.symm : (Fin n → ℝ) →L[ℝ] _)) :=
      (B.hasFDerivAt.comp _ ((h4.differentiableAt (by simp)).hasFDerivAt.comp _
        B.symm.hasFDerivAt)).fderiv
    have h6 : (fderiv ℝ (fun v => B (ψ (B.symm v))) p.2).det = (fderiv ℝ ψ (j (c.symm p))).det := by
      rw [h5, hjp]
      exact LinearMap.det_conj (fderiv ℝ ψ (B.symm p.2)).toLinearMap B.toLinearEquiv
    rw [h6, one_mul]
    rwa [congrArg Prod.fst hcx] at h3

/-- The atlas of signed charts of an oriented manifold. -/
def ofOrientation (o : Manifold.Orientation (𝓡 n) M) :
    MaximalAtlas (smoothGroupoid (fullSpace n)) M :=
  generate (manifoldCharts o) (exists_mem_manifoldCharts o) (compatible_manifoldCharts o)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {o : Manifold.Orientation (𝓡 n) M} {o' : Manifold.Orientation (𝓡 n) N}

/-- Local diffeomorphisms that preserve the orientations are isomorphisms of the atlases of signed
charts. -/
theorem isIsoAt_ofOrientation {f : M → N} {x : M} (hf : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ f x)
    (h : o.PreservesAt o' f x) : (ofOrientation o).IsIsoAt (ofOrientation o') f x := by
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1
    (h.eventually (hf.contMDiffAt.of_le (by simp)))
  obtain ⟨Φ, hx, hΦ⟩ := hf
  obtain ⟨c, hc, hxc⟩ := exists_mem_manifoldCharts o' (f x)
  let e := Φ.toOpenPartialHomeomorph.restr U ≫ₕ c
  have he : ∀ y, y ∈ e.source ↔ (y ∈ Φ.source ∧ y ∈ U) ∧ f y ∈ c.source := fun y => by
    have h1 : y ∈ e.source ↔ y ∈ (Φ.toOpenPartialHomeomorph.restr U).source ∧ Φ y ∈ c.source :=
      Iff.rfl
    rw [h1, OpenPartialHomeomorph.restr_source' _ _ hUo]
    exact and_congr_right fun hy => by rw [hΦ hy.1]
  refine ⟨e, subset_generate _ _ fun y hy => ?_, c, subset_generate _ _ hc,
    (he x).2 ⟨⟨hx, hxU⟩, hxc⟩, fun y hy => ((he y).1 hy).2,
    fun y hy => congrArg c (hΦ ((he y).1 hy).1.1)⟩
  obtain ⟨⟨hy1, hy2⟩, hy3⟩ := (he y).1 hy
  have hey : ∀ᶠ z in 𝓝 y, e z = c (f z) := by
    filter_upwards [Φ.open_source.mem_nhds hy1] with z hz
    exact congrArg c (hΦ hz).symm
  have h1 : (fun z => WithLp.toLp 2 ((c z).2 : Fin n → ℝ)) ∘ f =ᶠ[𝓝 y]
      fun z => WithLp.toLp 2 ((e z).2 : Fin n → ℝ) :=
    hey.mono fun z hz => by simp only [Function.comp_apply, hz]
  have hfy : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ f y := ⟨Φ, hy1, hΦ⟩
  refine ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (hfy.comp (𝓡 n) _ (hc _ hy3).1) h1, ?_⟩
  rw [hey.self_of_nhds]
  exact ((hc _ hy3).2.comp (hU y hy2) ((hc _ hy3).1.contMDiffAt.mdifferentiableAt (by simp))
    (hfy.contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq h1

end MaximalAtlas

end
