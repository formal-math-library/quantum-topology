/-
The smooth structure of a stratum as an instance of Mathlib's manifolds.
-/
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.TQFT.Defect.SignedLift
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Smooth structures of strata

The maximal atlas of signed charts of an oriented smooth manifold gives it the structure of a smooth
manifold in the sense of Mathlib, and coordinates of a stratum are the local diffeomorphisms to
Euclidean space.

## Main definition and results

* `MaximalAtlas.chartedSpace`: the charts without their signs, with `MaximalAtlas.isManifold`.
* `MaximalAtlas.exists_chart_of_isLocalDiffeomorphAt`,
  `OrientedStratified.Stratification.exists_hasCoordinates`: local diffeomorphisms are coordinates.
-/

open Set Filter Topology SignedModel OrientedStratified
open scoped ContDiff Manifold

noncomputable section

universe u

namespace SignedModel

variable {j : ℕ}

/-- The coordinates of the signed points of sign `σ`. -/
def sheet (j : ℕ) (σ : ℤˣ) :
    OpenPartialHomeomorph (SignedModel (fullSpace j)) (EuclideanSpace ℝ (Fin j)) where
  toFun p := WithLp.toLp 2 p.2.1
  invFun v := (σ, ⟨WithLp.ofLp v, trivial⟩)
  source := {p | p.1 = σ}
  target := univ
  map_source' _ _ := trivial
  map_target' _ _ := rfl
  left_inv' _ hp := Prod.ext hp.symm rfl
  right_inv' _ _ := rfl
  open_source := (isOpen_discrete {σ}).preimage continuous_fst
  open_target := isOpen_univ
  continuousOn_toFun := ((PiLp.continuous_toLp 2 _).comp
    (continuous_subtype_val.comp continuous_snd)).continuousOn
  continuousOn_invFun := (continuous_const.prodMk
    ((PiLp.continuous_ofLp 2 _).subtype_mk _)).continuousOn

end SignedModel

namespace MaximalAtlas

variable {j : ℕ} {Y : Type*} [TopologicalSpace Y]
  (a : MaximalAtlas (smoothGroupoid (fullSpace j)) Y)

/-- The charts of a maximal atlas of signed charts without their signs. -/
abbrev chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin j)) Y where
  atlas := {e | ∃ c ∈ a.charts, ∃ σ, e = c ≫ₕ sheet j σ}
  chartAt x := (a.exists_mem_source x).choose ≫ₕ sheet j ((a.exists_mem_source x).choose x).1
  mem_chart_source x := ⟨(a.exists_mem_source x).choose_spec.2, rfl⟩
  chart_mem_atlas x := ⟨_, (a.exists_mem_source x).choose_spec.1, _, rfl⟩

variable {a} in
theorem contDiffAt_change {c c' : OpenPartialHomeomorph Y (SignedModel (fullSpace j))}
    (hc : c ∈ a.charts) (hc' : c' ∈ a.charts) {σ : ℤˣ} {v : EuclideanSpace ℝ (Fin j)}
    (hv : (sheet j σ).symm v ∈ (c.symm ≫ₕ c').source) :
    ContDiffAt ℝ ∞ (fun w => WithLp.toLp 2 (c' (c.symm ((sheet j σ).symm w))).2.1) v := by
  obtain ⟨-, g, hg, hgs, -⟩ := (a.compatible c hc c' hc').1 _ hv
  have h1 : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin j) => WithLp.toLp 2 (g (WithLp.ofLp w)))
      v := (PiLp.contDiff_toLp.contDiffAt.comp v
    (ContDiffAt.comp v (f := fun w : EuclideanSpace ℝ (Fin j) => WithLp.ofLp w) hgs
      PiLp.contDiff_ofLp.contDiffAt))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [((sheet j σ).symm.continuousAt (x := v) trivial).eventually hg] with w hw
  exact congrArg (WithLp.toLp 2) hw.2

theorem isManifold : letI := a.chartedSpace; IsManifold (𝓡 j) ∞ Y := by
  let _ := a.chartedSpace
  refine isManifold_of_contDiffOn (𝓡 j) ∞ Y ?_
  rintro _ _ ⟨c, hc, σ, rfl⟩ ⟨c', hc', σ', rfl⟩ v hv
  exact (contDiffAt_change hc hc' (σ := σ) (v := v) ⟨hv.1.1.2, hv.1.2.1⟩).contDiffWithinAt

end MaximalAtlas

/-- A local diffeomorphism of Euclidean space has a non-zero Jacobian. -/
theorem IsLocalDiffeomorphAt.det_fderiv_ne_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K : F → F} {v : F} (h : IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ K v) :
    (fderiv ℝ K v).det ≠ 0 := by
  have h1 := h.mfderivToContinuousLinearEquiv_coe (by simp)
  rw [mfderiv_eq_fderiv] at h1
  rw [← h1]
  exact (LinearEquiv.isUnit_det' (h.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv).ne_zero

namespace MaximalAtlas

variable {j : ℕ} {M : Type*} [TopologicalSpace M]
  {a : MaximalAtlas (smoothGroupoid (fullSpace j)) M} {x : M}

/-- The coordinates given by a local diffeomorphism to Euclidean space belong to a chart. -/
theorem exists_chart_of_isLocalDiffeomorphAt {q : M → Fin j → ℝ}
    (hq : letI := a.chartedSpace
      IsLocalDiffeomorphAt (𝓡 j) (𝓡 j) ∞ (fun y => WithLp.toLp 2 (q y)) x) :
    ∃ c ∈ a.charts, x ∈ c.source ∧
      ∀ᶠ y in 𝓝 x, (c y).1 = (c x).1 ∧ ((c y).2 : Fin j → ℝ) = q y := by
  let _ := a.chartedSpace
  have _ := a.isManifold
  obtain ⟨c, hc, hxc⟩ := a.exists_mem_source x
  let e := c ≫ₕ sheet j (c x).1
  have hxe : x ∈ e.source := ⟨hxc, rfl⟩
  have he : e ∈ IsManifold.maximalAtlas (𝓡 j) ∞ M :=
    IsManifold.subset_maximalAtlas ⟨c, hc, _, rfl⟩
  let B : EuclideanSpace ℝ (Fin j) ≃L[ℝ] Fin j → ℝ := EuclideanSpace.equiv (Fin j) ℝ
  -- the map in the coordinates of the chart
  let k : (Fin j → ℝ) → Fin j → ℝ := fun v => q (e.symm (B.symm v))
  have h1 : IsLocalDiffeomorphAt (𝓡 j) 𝓘(ℝ, Fin j → ℝ) ∞ q x :=
    hq.comp 𝓘(ℝ, Fin j → ℝ) _ (B.toDiffeomorph.isLocalDiffeomorph _)
  have h2 : IsLocalDiffeomorphAt (𝓡 j) 𝓘(ℝ, Fin j → ℝ) ∞ (fun v => q (e.symm v)) (e x) :=
    (Manifold.isLocalDiffeomorphAt_chart_symm he (e.map_source hxe)).comp 𝓘(ℝ, Fin j → ℝ) _
      (g := q) (by rw [e.left_inv hxe]; exact h1)
  have h3 : IsLocalDiffeomorphAt 𝓘(ℝ, Fin j → ℝ) 𝓘(ℝ, Fin j → ℝ) ∞ k (B (e x)) :=
    (B.symm.toDiffeomorph.isLocalDiffeomorph _).comp 𝓘(ℝ, Fin j → ℝ) _
      (g := fun v => q (e.symm v)) (by
        rw [show B.symm.toDiffeomorph (B (e x)) = e x from B.symm_apply_apply _]
        exact h2)
  obtain ⟨τ, hτ⟩ : ∃ τ : ℤˣ, 0 < sign τ * (fderiv ℝ k (B (e x))).det := by
    rcases lt_or_gt_of_ne h3.det_fderiv_ne_zero with h | h
    · exact ⟨-1, by simpa [sign] using h⟩
    · exact ⟨1, by simpa [sign] using h⟩
  have hcont : ContinuousAt (fun v => sign τ * (fderiv ℝ k v).det) (B (e x)) :=
    continuousAt_const.mul (ContinuousLinearMap.continuous_det.continuousAt.comp
      (h3.contMDiffAt.contDiffAt.fderiv_right (m := 0) (by simp)).continuousAt)
  obtain ⟨Φ, hΦ, heq⟩ := h3
  obtain ⟨O, hO, hOo, hxO⟩ := _root_.eventually_nhds_iff.1 (hcont.eventually (lt_mem_nhds hτ))
  let K := Φ.toOpenPartialHomeomorph.restr O
  have hK : ∀ v ∈ K.source, v ∈ Φ.source ∧ v ∈ O := fun v hv => by
    rwa [OpenPartialHomeomorph.restr_source' _ _ hOo] at hv
  have hmem : signedLift τ K ∈ smoothGroupoid (fullSpace j) :=
    signedLift_mem_smoothGroupoid fun v hv => by
      have h4 : K =ᶠ[𝓝 v] k := by
        filter_upwards [Φ.open_source.mem_nhds (hK v hv).1] with w hw
        exact (heq hw).symm
      refine ⟨ContDiffAt.congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, (hK v hv).1, heq⟩).contDiffAt h4, ?_⟩
      rw [h4.fderiv_eq]
      exact hO v (hK v hv).2
  have hxK : ((c x).2 : Fin j → ℝ) ∈ K.source := by
    rw [OpenPartialHomeomorph.restr_source' _ _ hOo]
    exact ⟨hΦ, hxO⟩
  refine ⟨c ≫ₕ signedLift τ K, a.trans_mem hc hmem, ⟨hxc, mem_signedLift_source.2 hxK⟩, ?_⟩
  filter_upwards [e.open_source.mem_nhds hxe, ((continuous_subtype_val.comp
    continuous_snd).continuousAt.comp (c.continuousAt hxc)).preimage_mem_nhds
      (K.open_source.mem_nhds hxK)] with y hy hy'
  refine ⟨congrArg (τ * ·) hy.2, ?_⟩
  show Φ ((c y).2 : Fin j → ℝ) = q y
  exact (heq (hK _ hy').1).symm.trans (congrArg q (e.left_inv hy))

end MaximalAtlas

namespace OrientedStratified.Stratification

variable {X : Type u} [TopologicalSpace X] {n j : ℕ} (S : Stratification fullSpace n X)
  {q : X → Fin j → ℝ} {x : X}

/-- A local diffeomorphism of a stratum to Euclidean space gives coordinates of some sign. -/
theorem exists_hasCoordinates (hx : x ∈ S.stratum j)
    (hq : letI := (S.strataAtlas j).chartedSpace
      IsLocalDiffeomorphAt (𝓡 j) (𝓡 j) ∞ (fun y : S.stratum j => WithLp.toLp 2 (q y)) ⟨x, hx⟩) :
    ∃ σ, S.HasCoordinates j σ q x :=
  let ⟨c, hc, hxc, h⟩ := MaximalAtlas.exists_chart_of_isLocalDiffeomorphAt hq
  ⟨_, hx, c, hc, hxc, h⟩

end OrientedStratified.Stratification
