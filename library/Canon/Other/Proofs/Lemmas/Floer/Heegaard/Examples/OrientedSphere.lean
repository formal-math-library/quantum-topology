import Canon.Other.Proofs.Manifold.BoundaryOrientation
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Examples.EmptyDiagram
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The oriented equator of the three-sphere

The 2-sphere is smoothly embedded as the equator of `S³`, oriented as the boundary of the unit ball
of `ℝ⁴`: inverse stereographic projection takes the round sphere of `ℝ³` to the equator, the inside
to the lower and the outside to the upper hemisphere, so a vector crossing upwards followed by a
positive frame of the round sphere is positive.
-/

noncomputable section

open Metric Set Function Module Filter
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.Examples

/-- The three-sphere with its standard orientation. -/
def standardSphereThree : ClosedOrientedManifold 3 :=
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  ⟨UnitSphere 3, ManifoldOrientation.sphere 3⟩

/-- The linear inclusion of `ℝ³` as the hyperplane `x₃ = 0` of `ℝ⁴`. -/
def flatInclusion : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun v := !₂[v 0, v 1, v 2, 0]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_four, Fin.sum_univ_three]

theorem inner_single_flatInclusion (v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) (flatInclusion v) = 0 := by
  simp [EuclideanSpace.inner_single_left, flatInclusion]

theorem isSmoothEmbedding_equatorEmbedding :
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ equatorEmbedding := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨⟨ℝ, inferInstance, inferInstance, fun z => ?_⟩, isEmbedding_equatorEmbedding⟩
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ => z.1) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    obtain rfl : i = 0 := hi
    obtain rfl : j = 0 := hj
    simp
  obtain ⟨e, he⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have he0 : e 0 = z.1 := he 0 rfl
  have hw : Orthonormal ℝ (Fin.snoc (fun i => flatInclusion (e i))
      (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) : Fin (3 + 1) → EuclideanSpace ℝ (Fin 4)) := by
    rw [orthonormal_iff_ite]
    intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
    · simp
    · rw [inner_single_flatInclusion, if_neg (Fin.castSucc_lt_last _).ne']
    · rw [real_inner_comm, inner_single_flatInclusion, if_neg (Fin.castSucc_lt_last _).ne]
    · simp [LinearIsometry.inner_map_map, orthonormal_iff_ite.1 e.orthonormal]
  let b : OrthonormalBasis (Fin (3 + 1)) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    OrthonormalBasis.mk hw (by
      rw [hw.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)])
  have hb : ∀ (v : EuclideanSpace ℝ (Fin 3)),
      b.repr (flatInclusion v) (Fin.last 3) = 0 ∧
        ∀ i : Fin 3, b.repr (flatInclusion v) i.castSucc = e.repr v i := by
    intro v
    refine ⟨?_, fun i => ?_⟩
    · simp only [b, OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_mk, Fin.snoc_last,
        inner_single_flatInclusion]
    · simp only [b, OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_mk, Fin.snoc_castSucc,
        LinearIsometry.inner_map_map]
  let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p => !₂[p.1 0, p.1 1, p.2]
        invFun := fun v => (!₂[v 0, v 1], v 2)
        left_inv := fun p => by
          refine Prod.ext (PiLp.ext fun i => ?_) ?_
          · fin_cases i <;> simp
          · simp
        right_inv := fun v => by ext i; fin_cases i <;> simp
        map_add' := fun p p' => by ext i; fin_cases i <;> simp
        map_smul' := fun r p => by ext i; fin_cases i <;> simp }
  have hval : ∀ w : S2, (equatorEmbedding w).1 = flatInclusion w.1 := fun w => rfl
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    isEmbedding_equatorEmbedding.continuous.continuousAt L (gnomonicChart e) (gnomonicChart b)
    ?_ ?_ (gnomonicChart_mem_maximalAtlas e) (gnomonicChart_mem_maximalAtlas b) fun u _ => ?_
  · show 0 < e.repr z.1 0
    rw [← he0, e.repr_self]
    simp
  · show 0 < b.repr (equatorEmbedding z).1 (Fin.castSucc (0 : Fin 3))
    rw [hval, (hb _).2 0, ← he0, e.repr_self]
    simp
  · refine PiLp.ext fun i => ?_
    show gnomonicChart b (equatorEmbedding (gnomonicSymm e u)) i = _
    have hne := gnomonicPoint_ne_zero e u
    rw [gnomonicChart_apply, hval, show (0 : Fin (3 + 1)) = (0 : Fin 3).castSucc from rfl,
      (hb _).2 0, repr_gnomonicSymm_zero]
    fin_cases i
    · show b.repr _ (Fin.castSucc (1 : Fin 3)) / _ = u 0
      rw [(hb _).2 1, show (1 : Fin 3) = (0 : Fin 2).succ from rfl, repr_gnomonicSymm_succ]
      field_simp
    · show b.repr _ (Fin.castSucc (2 : Fin 3)) / _ = u 1
      rw [(hb _).2 2, show (2 : Fin 3) = (1 : Fin 2).succ from rfl, repr_gnomonicSymm_succ]
      field_simp
    · show b.repr _ (Fin.last 3) / _ = 0
      rw [(hb _).1, zero_div]

theorem toSphereThree_coe (z : S2) : toSphereThree z.1 = equatorEmbedding z := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;>
    simp [toSphereThree, equatorEmbedding, SphereThree.mk', sqLength, sum_sq z] <;> ring

/-- The last coordinate, read in the chart at `x`. -/
def lastCoordInChart (x : SphereThree) (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((extChartAt (𝓡 3) x).symm w).1 3

theorem differentiableAt_lastCoordInChart (x : SphereThree) :
    DifferentiableAt ℝ (lastCoordInChart x) (extChartAt (𝓡 3) x x) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (extChartAt (𝓡 3) x).symm (extChartAt (𝓡 3) x x) :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  have hv : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun w => ((extChartAt (𝓡 3) x).symm w).1) (extChartAt (𝓡 3) x x) :=
    (contMDiff_coe_sphere.contMDiffAt).comp (extChartAt (𝓡 3) x x) hs
  exact differentiableAt_euclidean.1
    ((contMDiffAt_iff_contDiffAt.1 hv).differentiableAt (by simp)) 3

theorem lastCoordInChart_self (y : S2) :
    lastCoordInChart (equatorEmbedding y)
      (extChartAt (𝓡 3) (equatorEmbedding y) (equatorEmbedding y)) = 0 := by
  simp [lastCoordInChart, equatorEmbedding, SphereThree.mk']

/-- Pushing the radius of the round sphere forward gives a vector across the equator from the
lower to the upper hemisphere, and before a positive frame of the round sphere a positive frame. -/
theorem exists_crossing_vector (y : S2) : ∃ ν : EuclideanSpace ℝ (Fin 3),
    (∀ᶠ t : ℝ in 𝓝[>] 0,
      (extChartAt (𝓡 3) (equatorEmbedding y)).symm
        (extChartAt (𝓡 3) (equatorEmbedding y) (equatorEmbedding y) + t • ν) ∈
          hemi true \ hemi false) ∧
    (∀ᶠ t : ℝ in 𝓝[<] 0,
      (extChartAt (𝓡 3) (equatorEmbedding y)).symm
        (extChartAt (𝓡 3) (equatorEmbedding y) (equatorEmbedding y) + t • ν) ∈
          hemi false \ hemi true) ∧
    PreservesOrientation (normalFirstMap (𝓡 3) (𝓡 2) equatorEmbedding y ν).toLinearMap
      (prodOrientation realOrientation (roundSphere.orient y))
      ((ManifoldOrientation.sphere 3).orient (equatorEmbedding y)) ∧
    fderiv ℝ (lastCoordInChart (equatorEmbedding y))
      (extChartAt (𝓡 3) (equatorEmbedding y) (equatorEmbedding y)) ν = 1 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [← toSphereThree_coe y]
  set p : EuclideanSpace ℝ (Fin 3) := y.1 with hp
  set x := toSphereThree p with hx
  set D := differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) toSphereThree p with hD
  have hT : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) toSphereThree p :=
    contMDiff_toSphereThree.mdifferentiableAt (by simp)
  -- the last coordinate along the line through `x` with direction `D p`
  let h : EuclideanSpace ℝ (Fin 3) → ℝ := lastCoordInChart x
  set c := extChartAt (𝓡 3) x x with hc
  have hh : DifferentiableAt ℝ h c := differentiableAt_lastCoordInChart x
  have hray : HasDerivAt (fun s : ℝ => (1 + s) • p) p 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const p
  have hext : HasFDerivAt (extChartAt (𝓡 3) x ∘ toSphereThree) D p := by
    have := hT.hasMFDerivAt.2
    have h' : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) p
        toSphereThree) D (range (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))))
        (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p p) := this
    simpa [writtenInExtChartAt, mfld_simps, chartAt_self_eq, hx, hasFDerivWithinAt_univ] using h'
  have hcurve : HasDerivAt (fun s : ℝ => extChartAt (𝓡 3) x (toSphereThree ((1 + s) • p))) (D p)
      0 := by
    have h' : HasFDerivAt (extChartAt (𝓡 3) x ∘ toSphereThree) D ((1 + (0 : ℝ)) • p) := by
      simpa using hext
    exact h'.comp_hasDerivAt (0 : ℝ) hray
  have hlast : ∀ s : ℝ, (toSphereThree ((1 + s) • p)).1 3 =
      ((1 + s) ^ 2 - 1) / ((1 + s) ^ 2 + 1) := fun s => by
    have : sqLength ((1 + s) • p) = (1 + s) ^ 2 := by
      simp only [sqLength, PiLp.smul_apply, smul_eq_mul]
      linear_combination (1 + s) ^ 2 * sum_sq y
    simp [toSphereThree, SphereThree.mk', this]
  have hnear : (fun s : ℝ => h (extChartAt (𝓡 3) x (toSphereThree ((1 + s) • p)))) =ᶠ[𝓝 0]
      fun s : ℝ => ((1 + s) ^ 2 - 1) / ((1 + s) ^ 2 + 1) := by
    have hcont : Continuous fun s : ℝ => toSphereThree ((1 + s) • p) :=
      continuous_toSphereThree.comp ((continuous_const.add continuous_id).smul continuous_const)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓡 3) (toSphereThree ((1 + (0 : ℝ)) • p)))] with s hs
    have hs' : toSphereThree ((1 + s) • p) ∈ (extChartAt (𝓡 3) x).source := by simpa [hx] using hs
    simp only [h, lastCoordInChart, (extChartAt (𝓡 3) x).left_inv hs', hlast]
  have hone : fderiv ℝ h c (D p) = 1 := by
    have h1 : HasDerivAt (fun s : ℝ => h (extChartAt (𝓡 3) x (toSphereThree ((1 + s) • p))))
        (fderiv ℝ h c (D p)) 0 := by
      have h' : HasFDerivAt h (fderiv ℝ h c)
          (extChartAt (𝓡 3) x (toSphereThree ((1 + (0 : ℝ)) • p))) := by
        simpa [hc, hx] using hh.hasFDerivAt
      exact h'.comp_hasDerivAt (0 : ℝ) hcurve
    have h2 : HasDerivAt (fun s : ℝ => ((1 + s) ^ 2 - 1) / ((1 + s) ^ 2 + 1)) 1 0 := by
      have h3 : HasDerivAt (fun s : ℝ => (1 + s) ^ 2) 2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow 2
      refine ((h3.sub_const 1).fun_div (h3.add_const 1) (by norm_num)).congr_deriv ?_
      norm_num
    exact h1.unique (h2.congr_of_eventuallyEq hnear)
  have hline : HasDerivAt (fun t : ℝ => h (c + t • D p)) 1 0 := by
    have h' : HasFDerivAt h (fderiv ℝ h c) (c + (0 : ℝ) • D p) := by simpa using hh.hasFDerivAt
    have := h'.comp_hasDerivAt (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const (D p)).const_add c)
    simpa [hone, comp_def] using this
  have h0 : h (c + (0 : ℝ) • D p) = 0 := by
    simp [h, lastCoordInChart, hc, hx, hp, toSphereThree_coe, equatorEmbedding, SphereThree.mk']
  have hslope : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < h (c + t • D p) / t := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope.1 hline).eventually
      (eventually_gt_nhds one_pos)] with t ht
    rw [slope_def_field, h0, sub_zero, sub_zero] at ht
    exact ht
  refine ⟨D p, ?_, ?_, ?_, hone⟩
  · filter_upwards [hslope.filter_mono (nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne'),
      self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    have : 0 < h (c + t • D p) := by simpa [ht0] using (div_pos_iff_of_pos_right ht0).1 ht
    refine ⟨?_, ?_⟩
    · show 0 ≤ sign' true * h (c + t • D p)
      simp [sign', this.le]
    · show ¬(0 ≤ sign' false * h (c + t • D p))
      simp [sign', this]
  · filter_upwards [hslope.filter_mono (nhdsWithin_mono _ fun t (ht : t < 0) => ht.ne),
      self_mem_nhdsWithin] with t ht (ht0 : t < 0)
    have : h (c + t • D p) < 0 := by
      rcases div_pos_iff.1 ht with ⟨-, h'⟩ | ⟨h', -⟩
      · linarith
      · exact h'
    refine ⟨?_, ?_⟩
    · show 0 ≤ sign' false * h (c + t • D p)
      simp [sign', this.le]
    · show ¬(0 ≤ sign' true * h (c + t • D p))
      simp [sign', this]
  · have hS := preservesOrientation_sphereNormalMap (n := 2) y
    have hT' : PreservesOrientation D.toLinearMap (euclideanOrientation 3)
        ((ManifoldOrientation.sphere 3).orient x) := preservesOrientationAt_toSphereThree p
    have hcomp : (normalFirstMap (𝓡 3) (𝓡 2) equatorEmbedding y (D p)).toLinearMap =
        D.toLinearMap ∘ₗ (sphereNormalMap y).toLinearMap := by
      have hd : differential (𝓡 2) (𝓡 3) equatorEmbedding y =
          D.comp (differential (𝓡 2) (𝓡 3)
            (Subtype.val : S2 → EuclideanSpace ℝ (Fin 3)) y) := by
        rw [show equatorEmbedding = toSphereThree ∘ Subtype.val from
          funext fun z => (toSphereThree_coe z).symm]
        exact mfderiv_comp y hT ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp))
      refine LinearMap.ext fun v => ?_
      simp [normalFirstMap, sphereNormalMap, hd, hp]
    rw [hcomp]
    exact PreservesOrientation.comp hS hT'

/-- A vector crossing the equator upwards has non-negative last coordinate. -/
theorem fderiv_lastCoord_nonneg {y : S2} {ν : EuclideanSpace ℝ (Fin 3)}
    (hν : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (extChartAt (𝓡 3) (equatorEmbedding y)).symm
        (extChartAt (𝓡 3) (equatorEmbedding y) (equatorEmbedding y) + t • ν) ∈
          hemi true \ hemi false) :
    0 ≤ fderiv ℝ (lastCoordInChart (equatorEmbedding y))
      (extChartAt (𝓡 3) (equatorEmbedding y) (equatorEmbedding y)) ν := by
  set x := equatorEmbedding y
  set c := extChartAt (𝓡 3) x x with hc
  have hd : HasDerivAt (fun t : ℝ => lastCoordInChart x (c + t • ν))
      (fderiv ℝ (lastCoordInChart x) c ν) 0 := by
    have h' : HasFDerivAt (lastCoordInChart x) (fderiv ℝ (lastCoordInChart x) c)
        (c + (0 : ℝ) • ν) := by
      rw [zero_smul, add_zero]
      exact (differentiableAt_lastCoordInChart x).hasFDerivAt
    simpa [comp_def] using
      h'.comp_hasDerivAt (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add c)
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne')) ?_
  filter_upwards [hν, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [slope_def_field, zero_smul, add_zero, hc, lastCoordInChart_self, sub_zero, sub_zero]
  refine div_nonneg ?_ ht0.le
  have h : 0 ≤ sign' true * lastCoordInChart x (c + t • ν) := ht.1
  rw [show sign' true = 1 from rfl, one_mul] at h
  exact h

/-- Vectors tangent to the equator have vanishing last coordinate. -/
theorem fderiv_lastCoord_differential (y : S2) (w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (lastCoordInChart (equatorEmbedding y))
      (extChartAt (𝓡 3) (equatorEmbedding y) (equatorEmbedding y))
      (differential (𝓡 2) (𝓡 3) equatorEmbedding y w) = 0 := by
  set x := equatorEmbedding y with hx
  have hf : MDifferentiableAt (𝓡 2) (𝓡 3) equatorEmbedding y :=
    isSmoothEmbedding_equatorEmbedding.isImmersion.contMDiff.mdifferentiableAt (by simp)
  have hφ : HasMFDerivAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (extChartAt (𝓡 3) x) x
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (extChartAt (𝓡 3) x) x) :=
    (mdifferentiableAt_extChartAt (mem_chart_source _ x)).hasMFDerivAt
  rw [mfderiv_extChartAt_self] at hφ
  have hg : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) (lastCoordInChart x)
      (extChartAt (𝓡 3) x x) (fderiv ℝ (lastCoordInChart x) (extChartAt (𝓡 3) x x)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 (differentiableAt_lastCoordInChart x).hasFDerivAt
  have hcomp := (hg.comp x hφ).comp y hf.hasMFDerivAt
  have hzero : lastCoordInChart x ∘ extChartAt (𝓡 3) x ∘ equatorEmbedding =ᶠ[𝓝 y]
      fun _ => (0 : ℝ) := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓡 3) x)] with z hz
    simp only [comp_apply, lastCoordInChart, (extChartAt (𝓡 3) x).left_inv hz]
    simp [equatorEmbedding, SphereThree.mk']
  have h0 := hcomp.congr_of_eventuallyEq hzero.symm
  have := congrArg (fun L => L w) (hasMFDerivAt_unique h0 (hasMFDerivAt_const (0 : ℝ) y))
  exact this

/-- A tangent vector at the equator is a multiple, by its last coordinate, of a positively crossing
vector plus a vector along the equator. -/
theorem exists_crossing_decomposition (y : S2) (ν' : EuclideanSpace ℝ (Fin 3)) :
    ∃ (ν : EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 2)),
      PreservesOrientation (normalFirstMap (𝓡 3) (𝓡 2) equatorEmbedding y ν).toLinearMap
        (prodOrientation realOrientation (roundSphere.orient y))
        ((ManifoldOrientation.sphere 3).orient (equatorEmbedding y)) ∧
      ν' = fderiv ℝ (lastCoordInChart (equatorEmbedding y))
          (extChartAt (𝓡 3) (equatorEmbedding y) (equatorEmbedding y)) ν' • ν +
        differential (𝓡 2) (𝓡 3) equatorEmbedding y w := by
  obtain ⟨ν, -, -, hν, hone⟩ := exists_crossing_vector y
  obtain ⟨⟨s, w⟩, rfl⟩ := hν.bijective.2 ν'
  refine ⟨ν, w, hν, ?_⟩
  simp only [normalFirstMap, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.toSpanSingleton_apply]
  rw [map_add, map_smul]
  erw [hone, fderiv_lastCoord_differential y w]
  simp

/-- Every vector with positive last coordinate, followed by a positive frame of the round sphere,
is a positive frame of the three-sphere. -/
theorem preservesOrientation_normalFirstMap_of_pos {y : S2} {ν' : EuclideanSpace ℝ (Fin 3)}
    (hpos : 0 < fderiv ℝ (lastCoordInChart (equatorEmbedding y))
      (extChartAt (𝓡 3) (equatorEmbedding y) (equatorEmbedding y)) ν') :
    PreservesOrientation (normalFirstMap (𝓡 3) (𝓡 2) equatorEmbedding y ν').toLinearMap
      (prodOrientation realOrientation (roundSphere.orient y))
      ((ManifoldOrientation.sphere 3).orient (equatorEmbedding y)) := by
  obtain ⟨ν, w, hν, hsw'⟩ := exists_crossing_decomposition y ν'
  generalize fderiv ℝ (lastCoordInChart (equatorEmbedding y))
    (extChartAt (𝓡 3) (equatorEmbedding y) (equatorEmbedding y)) ν' = s at hpos hsw'
  set L := (normalFirstMap (𝓡 3) (𝓡 2) equatorEmbedding y ν).toLinearMap
  let T : ℝ × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
    (LinearMap.lsmul ℝ _).flip (s, w) ∘ₗ LinearMap.fst ℝ _ _ +
      LinearMap.inr ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _
  have hLT : (normalFirstMap (𝓡 3) (𝓡 2) equatorEmbedding y ν').toLinearMap = L ∘ₗ T := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨t, u⟩ := v
    simp only [LinearMap.comp_apply]
    rw [show T (t, u) = (t * s, t • w + u) by simp [T]]
    simp [L, normalFirstMap, hsw', smul_add, mul_smul, add_assoc]
  have hdet : LinearMap.det T = s := by
    let b := (Basis.singleton Unit ℝ).prod (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b, show LinearMap.toMatrix b b T = Matrix.fromBlocks
      (Matrix.of fun _ _ => s) 0 (Matrix.of fun i _ => w i) 1 by
        ext (i | i) (j | j) <;>
          simp [b, T, LinearMap.toMatrix_apply, Matrix.one_apply, PiLp.single_apply]]
    simp
  rw [hLT]
  exact PreservesOrientation.comp
    ((preservesOrientation_self_iff_det_pos T _).2 (hdet ▸ hpos)) hν

/-- With the orientation of the three-sphere reversed, no vector crossing the equator upwards
followed by a positive frame of the round sphere is a positive frame. -/
theorem not_preservesOrientation_reverse {y : S2} {ν' : EuclideanSpace ℝ (Fin 3)}
    (hpos : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (extChartAt (𝓡 3) (equatorEmbedding y)).symm
        (extChartAt (𝓡 3) (equatorEmbedding y) (equatorEmbedding y) + t • ν') ∈
          hemi true \ hemi false) :
    ¬ PreservesOrientation (normalFirstMap (𝓡 3) (𝓡 2) equatorEmbedding y ν').toLinearMap
      (prodOrientation realOrientation (roundSphere.orient y))
      (-(ManifoldOrientation.sphere 3).orient (equatorEmbedding y)) := by
  intro hν'
  refine Module.Ray.ne_neg_self _ ((preservesOrientation_normalFirstMap_of_pos
    ((fderiv_lastCoord_nonneg hpos).lt_of_ne fun h0 => ?_)).unique hν')
  obtain ⟨ν, w, -, hw⟩ := exists_crossing_decomposition y ν'
  rw [← h0, zero_smul, zero_add] at hw
  have := hν'.bijective.1 (a₁ := ((1 : ℝ), -w)) (a₂ := 0) (by simp [normalFirstMap, hw])
  simp at this

/-- The hemispheres, the lower one first, form a Heegaard splitting of the three-sphere. -/
theorem isHeegaardSplitting_hemi_swap : IsHeegaardSplitting 0 (hemi false) (hemi true) where
  isClosed_left := isHeegaardSplitting_hemi.isClosed_right
  isClosed_right := isHeegaardSplitting_hemi.isClosed_left
  union_eq_univ := (union_comm _ _).trans isHeegaardSplitting_hemi.union_eq_univ
  isHandlebody_left := isHeegaardSplitting_hemi.isHandlebody_right
  isHandlebody_right := isHeegaardSplitting_hemi.isHandlebody_left
  inter_eq_boundary_left := by
    rw [inter_comm]; exact isHeegaardSplitting_hemi.inter_eq_boundary_right
  inter_eq_boundary_right := by
    rw [inter_comm]; exact isHeegaardSplitting_hemi.inter_eq_boundary_left

end Canon.Floer.Heegaard.Examples

end
