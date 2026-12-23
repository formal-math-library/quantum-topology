/-
The topological orientation of an oriented piecewise-linear surface.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Local.Selection
import Canon.Lemmas.BordismPresentation.StringNet.Local.StarOrder
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.EmbeddedSquare
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PositiveConnected
import Canon.BordismPresentation.StringNet.Orientation

/-!
# Piecewise-linear and topological orientations of a surface

An orientation of a piecewise-linear surface is an atlas of positive charts, and so is one of a
topological surface; positivity is measured by determinants in the first case and by local degrees
in the second. An injective selection among affine maps of positive determinant has local
degree one. So the positive charts of a piecewise-linear surface are a topological orientation, and
its piecewise-linear embedded discs are topological ones.

## Main definitions

* `Links5.StringNet.topOrientation σ`: the topological orientation with the same charts.

## Main results

* `Links5.StringNet.isPlaneOrientationPreservingAt_of_selection`: positive selections have local
  degree one.
* `Links5.StringNet.isEmbeddedSquare`: piecewise-linear discs are topological discs.
-/

open Set Filter Topology
open scoped Manifold

noncomputable section

namespace Links5.StringNet

open Canon (IsPlaneOrientationPreservingAt)

/-- An affine map of the plane with positive determinant preserves the orientation. -/
theorem isPlaneOrientationPreservingAt_affineMap {a : ℂ →ᵃ[ℝ] ℂ} (ha : 0 < LinearMap.det a.linear)
    (p : ℂ) : IsPlaneOrientationPreservingAt a p := by
  let c : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let L₀ : ℂ ≃ₗ[ℝ] ℂ := LinearMap.equivOfDetNeZero a.linear ha.ne'
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (c.symm.toLinearEquiv.trans (L₀.trans c.toLinearEquiv)).toContinuousLinearEquiv
  have hL : ∀ v, L v = c (a.linear (c.symm v)) := fun v => rfl
  have hd : HasFDerivAt (c ∘ a ∘ c.symm)
      (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (c p) := by
    have h : c ∘ a ∘ c.symm = fun v => L v + c (a 0) := funext fun v => by
      rw [hL, ← map_add]
      exact congrArg c (congrFun a.decomp (c.symm v))
    rw [h]
    exact L.hasFDerivAt.add_const _
  refine (Canon.isOrientationPreservingAt_iff_det_pos hd (Eventually.of_forall fun x => ?_)).2 ?_
  · exact (c.continuous.comp
      (a.continuous_of_finiteDimensional.comp c.symm.continuous)).continuousAt
  · have h : ((L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        (c.toLinearEquiv : ℂ →ₗ[ℝ] _) ∘ₗ a.linear ∘ₗ (c.toLinearEquiv.symm : _ →ₗ[ℝ] ℂ) :=
      LinearMap.ext fun v => rfl
    rw [ContinuousLinearMap.det, h, LinearMap.det_conj]
    exact ha

/-- **Positive selections have local degree one**: a continuous injection which near a point is a
selection among affine maps of positive determinant preserves the orientation there. -/
theorem isPlaneOrientationPreservingAt_of_selection {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hc : ContinuousOn f V) (hi : InjOn f V) {p : ℂ} (hp : p ∈ V)
    (hf : PL.IsSignedAffineSelectionAt 1 (id : ℂ → ℂ) f p) :
    IsPlaneOrientationPreservingAt f p := by
  obtain ⟨u, hu, A, hA, hsel⟩ := hf
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hu (hV.mem_nhds hp))
  obtain ⟨a, ha, V', hV', hV'o, ⟨q, hq⟩, heq⟩ :=
    BordismPresentation.StringNets.exists_open_eqOn A (Metric.isOpen_ball (x := p) (ε := r))
      ⟨p, Metric.mem_ball_self hr⟩ (hc.mono fun z hz => (hball hz).2)
      fun z hz => hsel z (hball hz).1
  refine IsPlaneOrientationPreservingAt.of_isPreconnected Metric.isOpen_ball
    (convex_ball p r).isPreconnected (hc.mono fun z hz => (hball hz).2)
    (hi.mono fun z hz => (hball hz).2) (hV' hq) (Metric.mem_ball_self hr)
    ((isPlaneOrientationPreservingAt_affineMap (by simpa using hA a ha) q).congr ?_)
  filter_upwards [hV'o.mem_nhds hq] with z hz
  exact (heq z hz).symm

universe s

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Every point of a surface with charts in the plane is an interior point. -/
theorem mem_manifoldInterior (x : S) : x ∈ Canon.manifoldInterior 2 S :=
  ⟨(chartAt ℂ x).trans Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, by
    simp⟩

variable [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  (σ : BordismPresentation.StringNet.SurfaceOrientation S)

/-- The topological orientation of an oriented piecewise-linear surface: the same charts. -/
def topOrientation : Canon.SurfaceOrientation S where
  charts := σ.charts
  exists_chart x _ := σ.exists_chart x
  compatible e he e' he' x hx := by
    have h1 : MapsTo e.symm (e.symm.trans e').source (e.source ∩ e'.source) := fun z hz => by
      rw [OpenPartialHomeomorph.trans_source] at hz
      exact ⟨e.map_target hz.1, hz.2⟩
    refine isPlaneOrientationPreservingAt_of_selection (e.symm.trans e').open_source
      (e.symm.trans e').continuousOn (e.symm.trans e').injOn ?_ (σ.compatible e he e' he' x hx)
    simp [hx.1, hx.2]

variable {σ} {U : Set S} {h : ℂ → S}

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- A map that is positive for a piecewise-linear orientation, continuous and injective near the
point, is positive for the topological orientation. -/
theorem isPositiveAt_topOrientation {V : Set ℂ} (hV : IsOpen V) (hc : ContinuousOn h V)
    (hi : InjOn h V) {p : ℂ} (hp : p ∈ V) (hh : σ.IsPositiveAt h p) :
    (topOrientation σ).IsPositiveAt h p :=
  ⟨mem_manifoldInterior _, hc.continuousAt (hV.mem_nhds hp), fun e he hpe =>
    isPlaneOrientationPreservingAt_of_selection (hc.isOpen_inter_preimage hV e.open_source)
      (e.continuousOn.comp (hc.mono inter_subset_left) fun _ hz => hz.2)
      (fun _ hz _ hw ezw => hi hz.1 hw.1 (e.injOn hz.2 hw.2 ezw)) ⟨hp, hpe⟩ (hh e he hpe)⟩

/-- **A piecewise-linear embedded disc is a topological one.** -/
theorem isEmbeddedSquare (hh : BordismPresentation.StringNet.IsEmbeddedDisc σ U h) :
    Canon.StringNet.IsEmbeddedSquare (topOrientation σ) U h :=
  have := σ.t2Space
  have hc : ContinuousOn h BordismPresentation.StringNet.unitSquare :=
    continuousOn_iff_continuous_domRestrict.2 hh.isPLMap.1
  { isEmbedding := Canon.StringNet.isEmbedding_domRestrict hc hh.injOn
    mapsTo := hh.mapsTo
    positive := fun z hz => isPositiveAt_topOrientation
      BordismPresentation.StringNets.isOpen_openUnitSquare
      (hc.mono BordismPresentation.StringNets.openUnitSquare_subset)
      (hh.injOn.mono BordismPresentation.StringNets.openUnitSquare_subset) hz (hh.positive z hz) }

end Links5.StringNet

end
