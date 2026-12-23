/-
Charts of the flat three-torus in which a given point is the origin.
-/
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.FlatTorus

/-!
# Centred charts of the flat three-torus

* `Manifold.FlatTorus.exists_centredChart`: every point `q` of the flat three-torus lies in
  the domain of a chart of the smooth structure in which a point has the same `i`-th coordinate
  as `q` exactly when its `i`-th chart coordinate vanishes.
* `Manifold.FlatTorus.exists_translationChart`: around the image of `b ∈ ℝ³` there are charts
  of the smooth structure of the torus that are the translation by `-b` on small lifts.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.FlatTorus

variable {d : ℕ}

/-- The preferred chart of the torus at `q` sends `q` to its representative `lift q`. -/
theorem chartAt_self (q : FlatTorus d) : chartAt (EuclideanSpace ℝ (Fin d)) q q = lift q := by
  have h := isLocalHomeomorph_proj.localInverseAt_apply_self (x := lift q)
  rw [proj_lift] at h
  rw [chartAt_eq]
  simpa using h

/-- Two points of `ℝᵈ` whose `i`-th coordinates differ by less than one have the same `i`-th
coordinate in the torus exactly when these coordinates are equal. -/
theorem proj_apply_eq_iff {x y : EuclideanSpace ℝ (Fin d)} {i : Fin d} (h : |x i - y i| < 1) :
    (proj x : FlatTorus d) i = (proj y : FlatTorus d) i ↔ x i = y i := by
  change ((x i : ℝ) : AddCircle (1 : ℝ)) = ((y i : ℝ) : AddCircle (1 : ℝ)) ↔ _
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    simp only [zsmul_eq_mul, mul_one] at hn
    rw [← hn] at h
    have h0 : n = 0 := by
      have : ((|n| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
        rw [Int.cast_abs, Int.cast_one]
        exact h
      exact Int.abs_lt_one_iff.1 (Int.cast_lt.1 this)
    rw [h0] at hn
    simpa [sub_eq_zero] using hn.symm
  · intro h
    exact ⟨0, by simp [h]⟩

/-- **Centred charts of the flat three-torus.**  Every point `q` lies in the domain of a chart
of the smooth structure in which a point has the same `i`-th coordinate as `q` exactly when its
`i`-th chart coordinate vanishes. -/
theorem exists_centredChart (q : FlatTorus 3) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (FlatTorus 3), q ∈ φ.source ∧
      ∀ y ∈ φ.source, ∀ i, y i = q i ↔ φ y i = 0 := by
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) q with hc
  have hcq : c q = lift q := chartAt_self q
  set V : Set (EuclideanSpace ℝ (Fin 3)) := c.target ∩ ⋂ i, {z | |z i - lift q i| < 1} with hV
  have hVo : IsOpen V := by
    refine c.open_target.inter (isOpen_iInter_of_finite fun i => ?_)
    exact isOpen_lt (by fun_prop) continuous_const
  have haV : lift q ∈ V := by
    refine ⟨hcq ▸ c.map_source (mem_chart_source _ q), mem_iInter.2 fun i => ?_⟩
    simp
  obtain ⟨φ, hφ, hqφ, hφG⟩ := exists_mem_maximalAtlas_comp
    (IsManifold.chart_mem_maximalAtlas (I := 𝓡 3) (n := ∞) q) hVo inter_subset_left haV
    (G := fun z => z - lift q) (contDiff_id.sub contDiff_const).contDiffOn
    (A := ContinuousLinearEquiv.refl ℝ _) ((hasFDerivAt_id _).sub_const _)
  refine ⟨φ, hφ, ?_, fun y hy i => ?_⟩
  · rwa [← hcq, ← hc, c.left_inv (mem_chart_source _ q)] at hqφ
  · obtain ⟨hys, hyV, hyφ⟩ := hφG y hy
    have hp : proj (c y) = y := by
      have := proj_extChartAt q (q' := y) (by simpa using hys)
      simpa using this
    have hlt : |c y i - lift q i| < 1 := mem_iInter.1 hyV.2 i
    rw [hyφ]
    conv_lhs => rw [← hp, ← proj_lift q]
    rw [proj_apply_eq_iff hlt]
    simp [hc, sub_eq_zero]

/-- **Translation charts of the flat three-torus.**  Around the image of `b ∈ ℝ³` there is a
chart of the smooth structure whose domain consists of images of points `w` with all coordinates
within `ε` of those of `b`, and whose value at the image of such a `w` is `w - b`. -/
theorem exists_translationChart (b : EuclideanSpace ℝ (Fin 3)) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (FlatTorus 3), proj b ∈ φ.source ∧
      ∀ y ∈ φ.source, ∃ w : EuclideanSpace ℝ (Fin 3), proj w = y ∧ (∀ i, |w i - b i| < ε) ∧
        φ y = w - b := by
  set q : FlatTorus 3 := proj b with hq
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) q with hc
  have hcq : c q = lift q := chartAt_self q
  have hd : ∀ i, ∃ k : ℤ, lift q i - b i = k := proj_eq_proj_iff.1 (proj_lift q).symm
  set V : Set (EuclideanSpace ℝ (Fin 3)) := c.target ∩ ⋂ i, {z | |z i - lift q i| < ε} with hV
  have hVo : IsOpen V := by
    refine c.open_target.inter (isOpen_iInter_of_finite fun i => ?_)
    exact isOpen_lt (by fun_prop) continuous_const
  have haV : lift q ∈ V := by
    refine ⟨hcq ▸ c.map_source (mem_chart_source _ q), mem_iInter.2 fun i => ?_⟩
    simpa using hε
  obtain ⟨φ, hφ, hqφ, hφG⟩ := exists_mem_maximalAtlas_comp
    (IsManifold.chart_mem_maximalAtlas (I := 𝓡 3) (n := ∞) q) hVo inter_subset_left haV
    (G := fun z => z - lift q) (contDiff_id.sub contDiff_const).contDiffOn
    (A := ContinuousLinearEquiv.refl ℝ _) ((hasFDerivAt_id _).sub_const _)
  refine ⟨φ, hφ, ?_, fun y hy => ?_⟩
  · rwa [← hcq, ← hc, c.left_inv (mem_chart_source _ q)] at hqφ
  · obtain ⟨hys, hyV, hyφ⟩ := hφG y hy
    have hp : proj (c y) = y := by
      have := proj_extChartAt q (q' := y) (by simpa using hys)
      simpa using this
    refine ⟨c y - (lift q - b), ?_, fun i => ?_, ?_⟩
    · have hpw : (proj (c y - (lift q - b)) : FlatTorus 3) = proj (c y) := by
        refine proj_eq_proj_iff.2 fun i => ?_
        obtain ⟨k, hk⟩ := hd i
        refine ⟨k, ?_⟩
        rw [← hk]
        simp only [PiLp.sub_apply]
        ring
      exact hpw.trans hp
    · have hlt : |c y i - lift q i| < ε := mem_iInter.1 hyV.2 i
      have he : (c y - (lift q - b)) i - b i = c y i - lift q i := by
        simp only [PiLp.sub_apply]
        ring
      rw [he]
      exact hlt
    · rw [hyφ]
      abel

end Manifold.FlatTorus
