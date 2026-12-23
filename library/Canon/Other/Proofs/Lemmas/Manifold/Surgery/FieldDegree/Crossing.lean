import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.Torus
import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CubeChain
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph
import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.Knot.Link.Basic

/-!
# The degree at a positive crossing

A positive triangle in the disc of a meridian and the curve that crosses it have differences of
degree one.

## Main results

* `Canon.FieldDegree.chainDegree_crossing`
-/

noncomputable section

open Set Metric Topology Filter Module
open scoped Manifold ContDiff Real

namespace Canon.FieldDegree

/-- The vertices of a positive triangle on the unit circle. -/
def triangleVertices : Fin 3 → (EuclideanSpace ℝ (Fin 2)) :=
  ![!₂[1, 0], !₂[-1 / 2, √3 / 2], !₂[-1 / 2, -(√3 / 2)]]

/-- The positive triangle. -/
def triangle : SingularSimplex (EuclideanSpace ℝ (Fin 2)) 2 := straightSimplex triangleVertices

/-- The plane and time as space, time reversed about the middle of its interval. -/
def levelMap : C((EuclideanSpace ℝ (Fin 2)) × ℝ, (EuclideanSpace ℝ (Fin 3))) :=
  ⟨fun q => !₂[q.1 0, q.1 1, 1 / 2 - q.2], by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k <;> simp <;> fun_prop⟩

theorem levelMap_eq_zero {q : (EuclideanSpace ℝ (Fin 2)) × ℝ} (h : levelMap q = 0) : q = (0, 1 / 2)
    := by
  have h0 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0) h
  have h1 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 1) h
  have h2 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 2) h
  simp [levelMap] at h0 h1 h2
  refine Prod.ext (PiLp.ext fun k => ?_) (by linarith)
  fin_cases k <;> simp [h0, h1]

theorem triangle_frontier_ne {t : ClosedSimplex 2} (ht : t ∈ simplexFrontier 2) :
    triangle t ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => v 0) h
  have h1 := congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => v 1) h
  simp [triangle, straightSimplex_apply, triangleVertices, Fin.sum_univ_three] at h0 h1
  have hs := stdSimplex.sum_eq_one t
  rw [Fin.sum_univ_three] at hs
  have h12 : t 1 = t 2 := by
    have : √3 * (t 1 - t 2) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
  obtain ⟨k, hk⟩ := ht
  fin_cases k <;> simp at hk <;> linarith

theorem singularBoundary_triangle_mem :
    singularBoundary (EuclideanSpace ℝ (Fin 2)) 1 triangle.toChain ∈ chainsWithin
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) 1 := by
  rw [← ContinuousMap.comp_id triangle, ← pushChain_toChain, ← pushChain_singularBoundary]
  exact pushChain_mem_chainsWithin _
    (show MapsTo triangle (simplexFrontier 2) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) from
      fun t ht => triangle_frontier_ne ht) (singularBoundary_id_mem_simplexFrontier 1)

/-- The boundary of the prism over the triangle avoids the middle of the centre line. -/
theorem singularBoundary_prism_triangle_mem :
    singularBoundary ((EuclideanSpace ℝ (Fin 2)) × ℝ) 2
        (prismChain (EuclideanSpace ℝ (Fin 2)) 1 2 triangle.toChain) ∈
      chainsWithin (({(0, 1 / 2)}ᶜ : Set ((EuclideanSpace ℝ (Fin 2)) × ℝ)) ∩ univ ×ˢ Icc (0 : ℝ) 1)
          2 := by
  refine mem_chainsWithin_inter ?_
    (singularBoundary_mem_chainsWithin (prismChain_one_mem_chainsWithin
      (by simp [chainsWithin_univ])))
  rw [singularBoundary_prismChain]
  refine sub_mem (sub_mem (pushChain_mem _ (B := ({(0, 1 / 2)}ᶜ : Set
      ((EuclideanSpace ℝ (Fin 2)) × ℝ))) (fun x h => ?_) _)
      (pushChain_mem _ (B := ({(0, 1 / 2)}ᶜ : Set ((EuclideanSpace ℝ (Fin 2)) × ℝ)))
          (fun x h => ?_) _))
    (chainsWithin_mono ?_ (prismChain_mem_chainsWithin 1 singularBoundary_triangle_mem))
  · have := congrArg Prod.snd (show ((x, 1) : (EuclideanSpace ℝ (Fin 2)) × ℝ) = (0, 1 / 2) from h)
    norm_num at this
  · have := congrArg Prod.snd (show ((x, 0) : (EuclideanSpace ℝ (Fin 2)) × ℝ) = (0, 1 / 2) from h)
    norm_num at this
  · intro q hq h
    exact hq.1 (congrArg Prod.fst (show q = ((0 : (EuclideanSpace ℝ (Fin 2))), (1 / 2 : ℝ)) from h))

/-- The vertices of the simplices of the prism over the triangle. -/
def prismTriangleVertices (i : Fin 3) : Fin 4 → (EuclideanSpace ℝ (Fin 3)) := fun k =>
  let v := FiniteGauge.prismVertices (levelVertices 0 2) (levelVertices 1 2) i k
  levelMap (triangle v.1, v.2)

theorem levelMap_comp_prismSimplex (i : Fin 3) :
    levelMap.comp (prismSimplex triangle
        (FiniteGauge.prismVertices (levelVertices 0 2) (levelVertices 1 2) i)) =
      straightSimplex (prismTriangleVertices i) := by
  refine ContinuousMap.ext fun t => ?_
  let v := FiniteGauge.prismVertices (levelVertices 0 2) (levelVertices 1 2) i
  have hlin : triangle (affineSimplex (Prod.fst ∘ v) t) =
      ∑ k, t k • triangle (v k).1 := by
    simp only [triangle, straightSimplex_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul]
    congr 1
  have hs := stdSimplex.sum_eq_one t
  show levelMap (triangle (affineSimplex (Prod.fst ∘ v) t), straightSimplex (Prod.snd ∘ v) t) = _
  rw [hlin, straightSimplex_apply, straightSimplex_apply]
  rw [Fin.sum_univ_four] at hs
  refine PiLp.ext fun m => ?_
  fin_cases m <;>
    simp [levelMap, prismTriangleVertices, v, Fin.sum_univ_four]
  linear_combination (-1 / 2 : ℝ) * hs

/-- The weights of the middle of the centre line in the middle simplex of the prism. -/
def middleWeights : ClosedSimplex 3 :=
  ⟨![1 / 3, 1 / 6, 1 / 6, 1 / 3], fun k => by fin_cases k <;> norm_num,
    by simp [Fin.sum_univ_four]; norm_num⟩

theorem middleWeights_apply (k : Fin 4) :
    middleWeights k = (![1 / 3, 1 / 6, 1 / 6, 1 / 3] : Fin 4 → ℝ) k := rfl

/-- In the reversed prism over the triangle only the middle simplex contains the origin, and it is
positive. -/
theorem chainDegree_prism_triangle :
    chainDegree 0 (pushChain levelMap 3 (prismChain (EuclideanSpace ℝ (Fin 2)) 1 2
        triangle.toChain)) = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hv : prismTriangleVertices = ![
      ![!₂[1, 0, 1 / 2], !₂[1, 0, -1 / 2], !₂[-1 / 2, √3 / 2, -1 / 2],
        !₂[-1 / 2, -(√3 / 2), -1 / 2]],
      ![!₂[1, 0, 1 / 2], !₂[-1 / 2, √3 / 2, 1 / 2], !₂[-1 / 2, √3 / 2, -1 / 2],
        !₂[-1 / 2, -(√3 / 2), -1 / 2]],
      ![!₂[1, 0, 1 / 2], !₂[-1 / 2, √3 / 2, 1 / 2], !₂[-1 / 2, -(√3 / 2), 1 / 2],
        !₂[-1 / 2, -(√3 / 2), -1 / 2]]] := by
    have hvert : ∀ j, triangle (simplexVertex j) = triangleVertices j := fun j => by
      simp [triangle, straightSimplex_apply, simplexVertex, Pi.single_apply]
    funext i k
    fin_cases i <;> fin_cases k <;>
      (ext m; fin_cases m <;>
        simp [prismTriangleVertices, FiniteGauge.prismVertices, levelVertices, levelMap, hvert,
          triangleVertices] <;>
        norm_num)
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  have hne : ∀ i : Fin 3, i ≠ 1 →
      (straightSimplex (prismTriangleVertices i)).toChain ∈
        chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 3 := by
    intro i hi
    refine toChain_mem_chainsOf ?_
    rintro _ ⟨t, rfl⟩ h
    have hs := stdSimplex.sum_eq_one t
    rw [Fin.sum_univ_four] at hs
    have p0 : (0 : ℝ) ≤ t 0 := t.2.1 0
    have p1 : (0 : ℝ) ≤ t 1 := t.2.1 1
    have p2 : (0 : ℝ) ≤ t 2 := t.2.1 2
    have p3 : (0 : ℝ) ≤ t 3 := t.2.1 3
    have h0 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0)
        (show straightSimplex _ t = 0 from h)
    have h1 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 1)
        (show straightSimplex _ t = 0 from h)
    have h2 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 2)
        (show straightSimplex _ t = 0 from h)
    fin_cases i
    · simp [straightSimplex_apply, hv, Fin.sum_univ_four] at h0 h1 h2
      have : √3 * (t 2 - t 3) = 0 := by linarith
      have e := (mul_eq_zero.1 this).resolve_left h3
      linarith
    · exact hi rfl
    · simp [straightSimplex_apply, hv, Fin.sum_univ_four] at h0 h1 h2
      have : √3 * (t 1 - t 2 - t 3) = 0 := by linarith
      have e := (mul_eq_zero.1 this).resolve_left h3
      linarith
  let V := prismTriangleVertices 1
  have hV : straightSimplex V middleWeights = 0 := by
    ext m
    fin_cases m <;>
      simp [straightSimplex_apply, V, hv, middleWeights_apply, Fin.sum_univ_four] <;> ring
  have hVpos : ∀ k, 0 < middleWeights k := fun k => by
    show (0 : ℝ) < (![1 / 3, 1 / 6, 1 / 6, 1 / 3] : Fin 4 → ℝ) k
    fin_cases k <;> norm_num
  have hdet : 0 < b.det (simplexEdges tetrahedronVertices) * b.det (simplexEdges V) := by
    rw [det_edges_tetrahedronVertices, Basis.det_apply]
    simp [b, Matrix.det_fin_three, Basis.toMatrix_apply, simplexEdges, V, hv]
    nlinarith [Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)]
  let O : (univ : Set (EuclideanSpace ℝ (Fin 3))) := ⟨0, mem_univ _⟩
  have h1 : IsNullAway ({0} : Set (EuclideanSpace ℝ (Fin 3)))
      (pushChain (subtypeInclusion univ) 3
          (straightSimplexIn convex_univ tetrahedronVertices fun _ => mem_univ _).toChain -
        pushChain (subtypeInclusion univ) 3
          (straightSimplexIn convex_univ V fun _ => mem_univ _).toChain) := by
    rw [← map_sub]
    exact (isNullAway_straight b convex_univ (p := O) Filter.univ_mem (fun _ => mem_univ _)
      (fun _ => mem_univ _) hdet barycenter_pos hVpos
      straightSimplex_tetrahedronVertices_barycenter hV).pushChain _
      (fun y hy h => hy (Subtype.ext h))
  have e : ∀ (u : Fin 4 → (EuclideanSpace ℝ (Fin 3))),
      (subtypeInclusion (univ : Set (EuclideanSpace ℝ (Fin 3)))).comp
          (straightSimplexIn convex_univ u fun _ => mem_univ _) =
        straightSimplex u := fun u => ContinuousMap.ext fun _ => rfl
  rw [pushChain_toChain, pushChain_toChain, e, e] at h1
  have hVc : IsCycleAway ({0} : Set (EuclideanSpace ℝ (Fin 3))) (straightSimplex V).toChain := by
    rw [isCycleAway_succ, ← ContinuousMap.comp_id (straightSimplex V), ← pushChain_toChain,
      ← pushChain_singularBoundary]
    have hind : LinearIndependent ℝ (simplexEdges V) :=
      linearIndependent_of_det_ne_zero b fun h => by simp [h] at hdet
    have hm : MapsTo (straightSimplex V) (simplexFrontier 3)
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := fun t ht h =>
      straightSimplex_ne_of_interior hind hVpos ht (h.trans hV.symm)
    exact pushChain_mem_chainsWithin _ hm (singularBoundary_id_mem_simplexFrontier 2)
  have hdeg : chainDegree 0 (straightSimplex V).toChain = 1 := by
    rw [← chainDegree_eq_of_isNullAway isCycleAway_tetrahedron hVc h1, chainDegree_tetrahedron]
  have hcyc : ∀ {z : singularChains (EuclideanSpace ℝ (Fin 3)) 3}, z ∈ chainsWithin
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 3 →
      IsCycleAway ({0} : Set (EuclideanSpace ℝ (Fin 3))) z := fun h =>
    isCycleAway_succ.2 (singularBoundary_mem_chainsWithin h)
  have h0 := hne 0 (by decide)
  have h2 := hne 2 (by decide)
  rw [prismChain_toChain, FiniteGauge.prismSum, Fin.sum_univ_three]
  simp only [map_add, map_neg, pushChain_toChain, levelMap_comp_prismSimplex, Fin.val_zero,
    Fin.val_one, Fin.val_two, pow_zero, pow_one, neg_one_sq, one_zsmul, neg_zsmul]
  have hV' : straightSimplex (prismTriangleVertices 1) = straightSimplex V := rfl
  rw [hV', ← sub_eq_add_neg, chainDegree_add (isCycleAway_sub (hcyc h0) hVc) (hcyc h2),
    chainDegree_sub (hcyc h0) hVc, hdeg, chainDegree_eq_zero_of_isNullAway (isNullAway_of_mem h0),
    chainDegree_eq_zero_of_isNullAway (isNullAway_of_mem h2)]
  norm_num

/-- The horizontal plane of space. -/
def planeInclusion : C((EuclideanSpace ℝ (Fin 2)), (EuclideanSpace ℝ (Fin 3))) :=
  ⟨fun x => !₂[x 0, x 1, 0], by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k <;> simp <;> fun_prop⟩

/-- The straight line through the origin upwards. -/
def axisPoint (z : ℝ) : (EuclideanSpace ℝ (Fin 3)) := !₂[0, 0, z]

variable {φ : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))}
    {γ : ℝ → (EuclideanSpace ℝ (Fin 3))} {s : ℝ → ℝ}

/-- The differences from a curve that crosses the plane of a positive chart once and upwards,
along the middle of its period, have degree minus one over the triangle. -/
theorem chainDegree_crossing (hφ : ContDiff ℝ ∞ φ) (hinj : Function.Injective φ)
    (hdet : 0 < (fderiv ℝ φ 0).det) (hγ : Continuous γ)
    (hs : StrictMono s) (hsc : Continuous s) (hs0 : s 0 = 1 / 2)
    (hax : ∀ z, φ (axisPoint z) = γ (s z))
    (hoff : ∀ x u, φ (planeInclusion x) = γ u → x = 0 ∧ ∃ k : ℤ, u = 1 / 2 + k) :
    chainDegree 0 (pushChain (sweepMap (Canon.pathSimplex
        ⟨fun t => γ (t : ℝ), hγ.comp continuous_subtype_val⟩)) 3
            (prismChain (EuclideanSpace ℝ (Fin 3)) 1 2
          (pushChain ((⟨φ, hφ.continuous⟩ : C((EuclideanSpace ℝ (Fin 3)),
              (EuclideanSpace ℝ (Fin 3)))).comp planeInclusion) 2
            triangle.toChain))) = -1 := by
  let F : C((EuclideanSpace ℝ (Fin 2)), (EuclideanSpace ℝ (Fin 3))) :=
      (⟨φ, hφ.continuous⟩ : C((EuclideanSpace ℝ (Fin 3)), (EuclideanSpace ℝ (Fin 3)))).comp planeInclusion
  let e : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1 :=
    Canon.pathSimplex ⟨fun t => γ (t : ℝ), hγ.comp continuous_subtype_val⟩
  let cl : ℝ → ℝ := fun h => (projIcc (0 : ℝ) 1 zero_le_one h : ℝ)
  have hclc : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  let c := prismChain (EuclideanSpace ℝ (Fin 2)) 1 2 triangle.toChain
  let B : Set ((EuclideanSpace ℝ (Fin 2)) × ℝ) := ({(0, 1 / 2)}ᶜ : Set
      ((EuclideanSpace ℝ (Fin 2)) × ℝ)) ∩ univ ×ˢ Icc (0 : ℝ) 1
  have hc : singularBoundary _ 2 c ∈ chainsWithin B 2 := singularBoundary_prism_triangle_mem
  have hcl : ∀ q ∈ B, cl q.2 = q.2 := fun q hq =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one hq.2.2)
  obtain ⟨ε, hε, hε1, hεs⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ z ∈ Icc (-(ε / 2)) (ε / 2), s z ∈ Ioo (0 : ℝ) 1 := by
    have : s ⁻¹' Ioo (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
      (isOpen_Ioo.preimage hsc).mem_nhds (by simp [hs0]; norm_num)
    obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.mem_iff.1 this
    refine ⟨min (2 * δ) 1, by positivity, min_le_right _ _, fun z hz => hball ?_⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hz.1, hz.2, min_le_left (2 * δ) 1]
  have hsweep : pushChain (sweepMap e) 3 (prismChain (EuclideanSpace ℝ (Fin 3)) 1 2
      (pushChain F 2 triangle.toChain)) =
      pushChain ⟨fun q => F q.1 - γ (cl q.2), by fun_prop⟩ 3 c := by
    rw [← pushChain_prismChain, ← pushChain_comp]
    refine congrArg (fun f => pushChain f 3 c) (ContinuousMap.ext fun q => ?_)
    show F q.1 - e (clampEdge q.2) = _
    refine congrArg (F q.1 - ·) ?_
    show γ ((stdSimplexHomeomorphUnitInterval
      (stdSimplexHomeomorphUnitInterval.symm (projIcc 0 1 zero_le_one q.2)) : ℝ)) = _
    rw [Homeomorph.apply_symm_apply]
  rw [hsweep]
  -- the time is deformed into the chart and the triangle shrunk
  let P : C((EuclideanSpace ℝ (Fin 2)) × ℝ, (EuclideanSpace ℝ (Fin 3))) := ⟨fun q => φ (planeInclusion (ε • q.1)), by fun_prop⟩
  rw [chainDegree_pushChain_eq_of_homotopy hc
    (g := ⟨fun q => P q - φ (axisPoint (ε * (cl q.2 - 1 / 2))), by
      simp only [axisPoint]
      refine P.continuous.sub (hφ.continuous.comp ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun k => ?_)))
      fin_cases k <;> simp <;> fun_prop⟩)
    ⟨fun q => φ (planeInclusion (((1 - (q.1 : ℝ)) + (q.1 : ℝ) * ε) • q.2.1)) -
      γ ((1 - (q.1 : ℝ)) * cl q.2.2 + (q.1 : ℝ) * s (ε * (cl q.2.2 - 1 / 2))), by fun_prop⟩
    (fun q _ => by simp [F]) (fun q _ => by simp [P, hax]) ?_]
  swap
  · intro t q hq h
    obtain ⟨hx, k, hk⟩ := hoff _ _ (sub_eq_zero.1 h)
    have hq1 := hcl q hq
    rw [hq1] at hk
    have hI := hq.2.2
    have hmem : ε * (q.2 - 1 / 2) ∈ Icc (-(ε / 2)) (ε / 2) := by
      constructor <;> nlinarith [hI.1, hI.2]
    have hsz := hεs _ hmem
    have ht0 := t.2.1
    have ht1 := t.2.2
    have hw : 0 < (1 - (t : ℝ)) + (t : ℝ) * ε := by
      rcases eq_or_lt_of_le ht0 with h | h
      · simp [← h]
      · nlinarith
    have hk0 : k = 0 := by
      have a1 : (k : ℝ) < 1 := by
        nlinarith [mul_le_mul_of_nonneg_left hI.2 (sub_nonneg.2 ht1),
          mul_le_mul_of_nonneg_left hsz.2.le ht0]
      have a2 : (-1 : ℝ) < k := by
        nlinarith [mul_nonneg (sub_nonneg.2 ht1) hI.1, mul_nonneg ht0 hsz.1.le]
      norm_cast at a1 a2
      omega
    rw [hk0, Int.cast_zero, add_zero] at hk
    refine hq.1 (Prod.ext ((smul_eq_zero.1 hx).resolve_left hw.ne') ?_)
    show q.2 = 1 / 2
    rcases lt_trichotomy q.2 (1 / 2) with hlt | heq | hgt
    · have := hs (show ε * (q.2 - 1 / 2) < 0 by nlinarith)
      rw [hs0] at this
      rcases eq_or_lt_of_le ht0 with h | h
      · rw [← h] at hk; linarith
      · nlinarith [mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.2 ht1)]
    · exact heq
    · have := hs (show 0 < ε * (q.2 - 1 / 2) by nlinarith)
      rw [hs0] at this
      rcases eq_or_lt_of_le ht0 with h | h
      · rw [← h] at hk; linarith
      · nlinarith [mul_le_mul_of_nonneg_left hgt.le (sub_nonneg.2 ht1)]
  -- differences of values of an injective map deform to values at differences
  let ψ : C((EuclideanSpace ℝ (Fin 3)), (EuclideanSpace ℝ (Fin 3))) :=
      ⟨fun v => φ v - φ 0, hφ.continuous.sub continuous_const⟩
  rw [chainDegree_pushChain_eq_of_homotopy hc (g := ψ.comp ⟨fun q => ε • levelMap q, by fun_prop⟩)
    ⟨fun q => φ (planeInclusion (ε • q.2.1) - (q.1 : ℝ) • axisPoint (ε * (cl q.2.2 - 1 / 2))) -
      φ ((1 - (q.1 : ℝ)) • axisPoint (ε * (cl q.2.2 - 1 / 2))), by
        simp only [axisPoint]
        fun_prop⟩
    (fun q _ => by simp [P]) ?_ ?_]
  rotate_left
  · intro q hq
    show φ _ - φ _ = φ (ε • levelMap q) - φ 0
    rw [hcl q hq, show ((1 : unitInterval) : ℝ) = 1 from rfl, sub_self, zero_smul]
    refine congrArg (fun v => φ v - φ 0) (PiLp.ext fun m => ?_)
    fin_cases m <;> simp [planeInclusion, levelMap, axisPoint]
    ring
  · intro t q hq h
    have e := hinj (sub_eq_zero.1 h)
    have h0 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0) e
    have h1 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 1) e
    have h2 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 2) e
    simp [planeInclusion, axisPoint, hcl q hq] at h0 h1 h2
    have hz : ε * (q.2 - 1 / 2) = 0 := by nlinarith
    refine hq.1 (Prod.ext (PiLp.ext fun m => ?_) ?_)
    · fin_cases m
      · simpa [hε.ne'] using h0
      · simpa [hε.ne'] using h1
    · show q.2 = 1 / 2
      linarith [(mul_eq_zero.1 hz).resolve_left hε.ne']
  rw [chainDegree_pushChain_eq_of_homotopy hc (g := ψ.comp levelMap)
    ⟨fun q => ψ ((ε + (q.1 : ℝ) * (1 - ε)) • levelMap q.2), by fun_prop⟩
    (fun q _ => by simp) (fun q _ => by simp) fun t q hq h => ?_, pushChain_comp]
  swap
  · exact hq.1 (levelMap_eq_zero ((smul_eq_zero.1 (hinj (sub_eq_zero.1 h))).resolve_left
      (by nlinarith [mul_nonneg t.2.1 (sub_nonneg.2 hε1)])))
  -- a positive map keeps the degree
  have hd : HasFDerivAt φ (fderiv ℝ φ 0) 0 :=
    (hφ.differentiable (by simp) 0).hasFDerivAt
  let L : (EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
      (LinearMap.equivOfIsUnitDet (f := (fderiv ℝ φ 0).toLinearMap)
    (isUnit_iff_ne_zero.2 hdet.ne')).toContinuousLinearEquiv
  have hL : (L : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3))) = fderiv ℝ φ 0 := ContinuousLinearMap.ext fun _ => by simp [L]
  have hor : IsOrientationPreservingAt (fun v => φ v - φ 0) 0 :=
    (isOrientationPreservingAt_iff_det_pos (L := L) (hL ▸ hd.sub_const (φ 0))
      (Eventually.of_forall fun _ => ψ.continuous.continuousAt)).2 (by rw [hL]; exact hdet)
  let U : Set (EuclideanSpace ℝ (Fin 3)) := univ
  obtain ⟨c', hc'⟩ := exists_pushChain_eq
    (show pushChain levelMap 3 c ∈ chainsWithin U 3 by simp [U, chainsWithin_univ])
  have hc0 : IsCycleAway ({0} : Set (EuclideanSpace ℝ (Fin 3))) (pushChain levelMap 3 c) := by
    rw [isCycleAway_succ, ← pushChain_singularBoundary]
    exact pushChain_mem_chainsWithin _ (show MapsTo levelMap B
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) from
      fun q hq h => hq.1 (levelMap_eq_zero h)) hc
  have hc'c : IsCycleAway (Subtype.val ⁻¹' ({0} : Set (EuclideanSpace ℝ (Fin 3))) : Set U) c' := by
    have h := isCycleAway_succ.1 hc0
    rw [← hc', ← pushChain_singularBoundary] at h
    have := chainRestriction_mem_preimage (U := U) h
    rwa [chainRestriction_pushChain, preimage_compl] at this
  have h := degreeAt_map_eq (isOpen_univ (X := (EuclideanSpace ℝ (Fin 3)))) (mem_univ 0)
      (ψ.comp (subtypeInclusion U))
    (fun x y hxy => Subtype.ext (hinj (sub_left_inj.1 hxy))) (fun _ => rfl) hor hc'c
  rw [pushChain_comp, hc', show φ 0 - φ 0 = (0 : (EuclideanSpace ℝ (Fin 3))) from sub_self _] at h
  rw [chainDegree, h, ← chainDegree]
  exact chainDegree_prism_triangle

end Canon.FieldDegree

end
