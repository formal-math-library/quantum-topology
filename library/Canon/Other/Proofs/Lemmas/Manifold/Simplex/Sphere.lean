import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.LocalClass
import Canon.Other.Proofs.Lemmas.Topology.SphereDegree
import Canon.Other.Proofs.Manifold.SphereOrientation
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The boundary of a simplex as a sphere

Radial projection after subtracting the last barycentric coordinate maps the boundary of the
`(n + 1)`-simplex homeomorphically onto the unit sphere in `ℝⁿ⁺¹`; the facet opposite the last
vertex is positively oriented for the standard orientation at the image of its barycentre.
-/

noncomputable section

open Module Set Metric
open scoped Manifold Topology

namespace Canon.SimplexSphere

local instance {k : ℕ} : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {n : ℕ}

/-- The boundary of the standard `(n + 1)`-simplex. -/
def boundarySet (n : ℕ) : Set (Fin (n + 2) → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin (n + 2)) ∧ ∃ i, x i = 0}

instance : CompactSpace (boundarySet n) :=
  isCompact_iff_compactSpace.1 ((isCompact_stdSimplex ℝ (Fin (n + 2))).of_isClosed_subset
    ((isClosed_stdSimplex ℝ (Fin (n + 2))).inter
      (show IsClosed {x : Fin (n + 2) → ℝ | ∃ i, x i = 0} by
        rw [show {x : Fin (n + 2) → ℝ | ∃ i, x i = 0} = ⋃ i, {x | x i = 0} from
          Set.ext fun x ↦ by simp]
        exact isClosed_iUnion_of_finite fun i ↦ isClosed_eq (continuous_apply i) continuous_const))
    fun _ h ↦ h.1)

/-- Subtracting the last coordinate from the others. -/
def centred : C(Fin (n + 2) → ℝ, EuclideanSpace ℝ (Fin (n + 1))) where
  toFun x := WithLp.toLp 2 fun i ↦ x i.castSucc - x (Fin.last (n + 1))
  continuous_toFun := (PiLp.continuous_toLp 2 fun _ : Fin (n + 1) ↦ ℝ).comp
    (continuous_pi fun i ↦ (continuous_apply _).sub (continuous_apply _))

theorem centred_apply (x : Fin (n + 2) → ℝ)
    (i : Fin (n + 1)) : centred x i = x i.castSucc - x (Fin.last (n + 1)) := rfl

theorem centred_ne_zero {x : Fin (n + 2) → ℝ} (hx : x ∈ (boundarySet n)) : centred x ≠ 0 := by
  intro h
  obtain ⟨⟨-, hs⟩, i, hi⟩ := hx
  have he : ∀ j, x j = x (Fin.last (n + 1)) := Fin.lastCases rfl fun j ↦ by
    have := congrArg (fun u : EuclideanSpace ℝ (Fin (n + 1)) ↦ u j) h
    simp only [centred_apply, WithLp.ofLp_zero, Pi.zero_apply] at this
    linarith
  rw [he i] at hi
  rw [Finset.sum_congr rfl fun j _ ↦ (he j).trans hi, Finset.sum_const_zero] at hs
  exact zero_ne_one hs

/-- Radial projection of the boundary of the simplex to the unit sphere. -/
def toSphere (n : ℕ) : C((boundarySet n), UnitSphere n) :=
  (unitSphereRetraction (EuclideanSpace ℝ (Fin (n + 1)))).comp
    ⟨fun x ↦ ⟨centred x.1, centred_ne_zero x.2⟩,
      (centred.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem toSphere_apply (x : (boundarySet n)) :
    ((toSphere n) x : EuclideanSpace ℝ (Fin (n + 1))) = ‖centred x.1‖⁻¹ • centred x.1 := rfl

theorem toSphere_injective : Function.Injective (toSphere n) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  have hx0 := norm_pos_iff.2 (centred_ne_zero hx)
  have hy0 := norm_pos_iff.2 (centred_ne_zero hy)
  obtain ⟨c, hc, hce⟩ : ∃ c : ℝ, 0 < c ∧ centred x = c • centred y := by
    refine ⟨‖centred x‖ * ‖centred y‖⁻¹, by positivity, ?_⟩
    rw [mul_smul, show ‖centred y‖⁻¹ • centred y = ‖centred x‖⁻¹ • centred x from
      (congrArg Subtype.val h).symm, smul_inv_smul₀ hx0.ne']
  have hd : ∀ j, x j = c * y j + (x (Fin.last (n + 1)) - c * y (Fin.last (n + 1))) := Fin.lastCases
    (by simp) fun j ↦ by
      have := congrArg (fun u : EuclideanSpace ℝ (Fin (n + 1)) ↦ u j) hce
      simp only [centred_apply, PiLp.smul_apply, smul_eq_mul] at this
      linarith
  obtain ⟨i, hi⟩ := hx.2
  obtain ⟨k, hk⟩ := hy.2
  have h0 : x (Fin.last (n + 1)) - c * y (Fin.last (n + 1)) = 0 := le_antisymm
    (by nlinarith [hd i, hy.1.1 i]) (by nlinarith [hd k, hx.1.1 k])
  have hc1 : c = 1 := by
    have := hx.1.2
    rw [Finset.sum_congr rfl fun j _ ↦ hd j, h0] at this
    simpa [← Finset.mul_sum, hy.1.2] using this
  refine Subtype.ext (funext fun j ↦ ?_)
  show x j = y j
  rw [hd j, h0, hc1, one_mul, add_zero]

theorem toSphere_surjective : Function.Surjective (toSphere n) := by
  intro u
  let a : Fin (n + 2) → ℝ := Fin.snoc (fun i ↦ (u : EuclideanSpace ℝ (Fin (n + 1))) i) 0
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  have hb : ∀ j, 0 ≤ a j - a i := fun j ↦ sub_nonneg.2 (hi j (Finset.mem_univ j))
  set S := ∑ j, (a j - a i)
  have hS : 0 < S := by
    refine (Finset.sum_nonneg fun j _ ↦ hb j).lt_of_ne' fun h ↦ ?_
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hb j).1 h
    refine ne_zero_of_mem_unit_sphere u ?_
    ext j
    have h1 := hall j.castSucc (Finset.mem_univ _)
    have h2 := hall (Fin.last (n + 1)) (Finset.mem_univ _)
    simp only [a, Fin.snoc_castSucc, Fin.snoc_last] at h1 h2
    simp only [WithLp.ofLp_zero, Pi.zero_apply]
    linarith
  let x : Fin (n + 2) → ℝ := fun j ↦ (a j - a i) / S
  have hx : x ∈ (boundarySet n) := ⟨⟨fun j ↦ div_nonneg (hb j) hS.le, by
    simp only [x, ← Finset.sum_div]; exact div_self hS.ne'⟩, i, by simp [x]⟩
  refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
  have hcx : centred x = S⁻¹ • (u : EuclideanSpace ℝ (Fin (n + 1))) := by
    ext j
    simp only [centred_apply, x, a, Fin.snoc_castSucc, PiLp.smul_apply, smul_eq_mul,
      Fin.snoc_last]
    ring
  rw [toSphere_apply, hcx, norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hS), inv_inv, smul_inv_smul₀ hS.ne']

/-- The boundary of the simplex is homeomorphic to the sphere by radial projection. -/
def homeo : (boundarySet n) ≃ₜ UnitSphere n :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (toSphere n)
    ⟨toSphere_injective, toSphere_surjective⟩) (toSphere n).continuous

theorem map_mem_boundarySet {f : Fin (n + 1) → Fin (n + 2)} {m : Fin (n + 2)} (hm : ∀ k, f k ≠ m)
    (t : stdSimplex ℝ (Fin (n + 1))) : ⇑(stdSimplex.map f t) ∈ (boundarySet n) :=
  ⟨(stdSimplex.map f t).2, m, by
    simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, hm]⟩

/-- The facet omitting vertex `m`, on the sphere. -/
def tetrahedron (m : Fin (n + 2)) : SingularSimplex (UnitSphere n) n :=
  (toSphere n).comp ⟨fun t ↦ ⟨_, map_mem_boundarySet (Fin.succAbove_ne m) t⟩,
    (continuous_subtype_val.comp (stdSimplex.continuous_map _)).subtype_mk _⟩

/-- The image of the barycentre of the facet omitting the last vertex. -/
def center (n : ℕ) : UnitSphere n :=
  ⟨WithLp.toLp 2 fun _ ↦ (Real.sqrt ((n : ℝ) + 1))⁻¹, by
    have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp [EuclideanSpace.norm_eq, Real.sq_sqrt h.le, mul_inv_cancel₀ h.ne']⟩

theorem map_castSucc_apply (t : stdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    stdSimplex.map (Fin.last (n + 1)).succAbove t i.castSucc = t i := by
  rw [← Fin.succAbove_last_apply i, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.sum_eq_single i (fun j hj hji ↦ absurd (Fin.succAbove_right_injective
      (Finset.mem_filter.1 hj).2) hji) (by simp)]

theorem map_castSucc_apply_last (t : stdSimplex ℝ (Fin (n + 1))) :
    stdSimplex.map (Fin.last (n + 1)).succAbove t (Fin.last (n + 1)) = 0 := by
  simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]

theorem centred_map_castSucc (t : stdSimplex ℝ (Fin (n + 1))) :
    centred (stdSimplex.map (Fin.last (n + 1)).succAbove t) = WithLp.toLp 2 ⇑t := by
  ext i
  rw [centred_apply, map_castSucc_apply, map_castSucc_apply_last, sub_zero]

/-- The barycentre. -/
def barycentre : stdSimplex ℝ (Fin (n + 1)) :=
  ⟨fun _ ↦ 1 / ((n : ℝ) + 1), fun _ ↦ by positivity, by
    simp [mul_inv_cancel₀ (show ((n : ℝ) + 1) ≠ 0 by positivity)]⟩

theorem barycentre_apply (i : Fin (n + 1)) : barycentre i = 1 / ((n : ℝ) + 1) := rfl

theorem toLp_barycentre : (WithLp.toLp 2 ⇑(barycentre (n := n)) : EuclideanSpace ℝ _) =
    (Real.sqrt ((n : ℝ) + 1))⁻¹ • ((center n) : EuclideanSpace ℝ (Fin (n + 1))) := by
  ext i
  simp only [barycentre_apply, center, PiLp.smul_apply, smul_eq_mul, one_div]
  rw [← mul_inv, Real.mul_self_sqrt (by positivity)]

theorem tetrahedron_barycentre : tetrahedron (Fin.last (n + 1)) barycentre = center n := by
  refine Subtype.ext ?_
  show ‖centred (stdSimplex.map (Fin.last (n + 1)).succAbove barycentre)‖⁻¹ •
    centred (stdSimplex.map (Fin.last (n + 1)).succAbove barycentre) =
      ((center n) : EuclideanSpace ℝ (Fin (n + 1)))
  rw [centred_map_castSucc, show (WithLp.toLp 2 ⇑(barycentre (n := n)) : EuclideanSpace ℝ _) =
    (Real.sqrt ((n : ℝ) + 1))⁻¹ • ((center n) : EuclideanSpace ℝ
      (Fin (n + 1))) from toLp_barycentre,
    norm_smul, mem_sphere_zero_iff_norm.1 (center n).2, mul_one, Real.norm_eq_abs,
    abs_of_pos (by positivity), smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- Each facet's image of the barycentre is on no other facet. -/
theorem tetrahedron_barycentre_notMem_range {m m' : Fin (n + 2)} (hm : m' ≠ m) :
    tetrahedron m barycentre ∉ range (tetrahedron m') := by
  rintro ⟨t, ht⟩
  have h := congrArg (fun x : (boundarySet n) ↦ x.1 m') (toSphere_injective ht)
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hm
  have h0 : stdSimplex.map (m.succAbove i).succAbove t (m.succAbove i) = 0 := by
    simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]
  have h1 : stdSimplex.map m.succAbove barycentre (m.succAbove i) = 1 / ((n : ℝ) + 1) := by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      Finset.sum_eq_single i (fun j hj hji ↦ absurd (Fin.succAbove_right_injective
        (Finset.mem_filter.1 hj).2) hji) (by simp)]
    rfl
  change stdSimplex.map (m.succAbove i).succAbove t (m.succAbove i) =
    stdSimplex.map m.succAbove barycentre (m.succAbove i) at h
  rw [h0, h1] at h
  exact (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity).ne h

/-- The linear part of the chart at `(center n)`: orthogonal projection to its tangent
hyperplane. -/
def tangentProjection (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere
      (-(center n)))).repr.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (ℝ ∙ ((-(center n) : UnitSphere n) : EuclideanSpace ℝ (Fin (n + 1))))ᗮ.orthogonalProjectionOnto

theorem chartAt_center_apply (y : UnitSphere n) : extChartAt (𝓡 n) (center n) y =
    (2 / (1 + inner ℝ ((center n) : EuclideanSpace ℝ (Fin (n + 1))) y)) • (tangentProjection n) y := by
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, OpenPartialHomeomorph.toFun_eq_coe]
  show stereographic' n (-(center n)) y = _
  show (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere (-(center n)))).repr
      (stereographic (norm_eq_of_mem_sphere (-(center n))) y) = _
  rw [stereographic_apply, map_smul]
  congr 1
  simp [inner_neg_left]

theorem extChartAt_center_target : (extChartAt (𝓡 n) (center n)).target = univ := by
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl]
  exact stereographic'_target (-(center n))

theorem tangentProjection_center :
    (tangentProjection n) ((center n) : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
  rw [tangentProjection, ContinuousLinearMap.comp_apply,
    Submodule.orthogonalProjectionOnto_eq_zero_iff.2 (by
      rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton]
      exact ⟨-1, by simp⟩), map_zero]

theorem extChartAt_center : extChartAt (𝓡 n) (center n) (center n) = 0 := by
  rw [chartAt_center_apply, tangentProjection_center, smul_zero]

theorem inner_center (u : EuclideanSpace ℝ (Fin (n + 1))) :
    inner ℝ ((center n) : EuclideanSpace ℝ (Fin (n + 1))) u = (∑ i,
      u i) / Real.sqrt ((n : ℝ) + 1) := by
  simp [center, PiLp.inner_apply, div_eq_mul_inv, Finset.sum_mul]

theorem tangentProjection_eq_zero {u : EuclideanSpace ℝ (Fin (n + 1))}
    (h : (tangentProjection n) u = 0) :
    ∀ i j, u i = u j := by
  intro i j
  have h1 : (ℝ ∙ ((-(center n) : UnitSphere n) : EuclideanSpace ℝ (Fin (n + 1))))ᗮ.orthogonalProjectionOnto
      u = 0 := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere (-(center n)))).repr.map_eq_zero_iff.1 h
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal,
    Submodule.mem_span_singleton] at h1
  obtain ⟨a, rfl⟩ := h1
  simp [center]

/-- The differential of the inclusion of the sphere at `(center n)` undoes the projection on tangent
vectors. -/
theorem differential_tangentProjection {e : EuclideanSpace ℝ (Fin (n + 1))}
    (he : inner ℝ ((center n) : EuclideanSpace ℝ (Fin (n + 1))) e = 0) :
    differential (𝓡 n) (𝓡 (n + 1)) (Subtype.val : UnitSphere n → EuclideanSpace ℝ (Fin (n + 1)))
      (center n)
      ((tangentProjection n) e) = e := by
  have hd : MDifferentiableAt (𝓡 n) (𝓡 (n + 1))
      (Subtype.val : UnitSphere n → EuclideanSpace ℝ (Fin (n + 1))) (center n) :=
    (contMDiff_coe_sphere (m := 1) (center n)).mdifferentiableAt one_ne_zero
  rw [differential, hd.mfderiv]
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere (-(center n)))).repr
  let v : EuclideanSpace ℝ (Fin (n + 1)) := ((-(center n) : UnitSphere n) : EuclideanSpace ℝ
    (Fin (n + 1)))
  have hf : HasFDerivAt ((stereoInvFunAux v ∘ (Subtype.val : (ℝ ∙ v)ᗮ → _)) ∘ U.symm)
      ((ℝ ∙ v)ᗮ.subtypeL ∘L (U.symm.toContinuousLinearEquiv : _ →L[ℝ] (ℝ ∙ v)ᗮ)) 0 :=
    HasFDerivAt.comp 0 (by
      rw [map_zero]; exact hasFDerivAt_stereoInvFunAux_comp_coe v)
      U.symm.toContinuousLinearEquiv.hasFDerivAt
  have hzero := extChartAt_center (n := n)
  have hfun : writtenInExtChartAt (𝓡 n) (𝓡 (n + 1)) (center n)
      (Subtype.val : UnitSphere n → EuclideanSpace ℝ (Fin (n + 1))) =
      (stereoInvFunAux v ∘ (Subtype.val : (ℝ ∙ v)ᗮ → _)) ∘ U.symm := rfl
  rw [hfun, hzero, ModelWithCorners.range_eq_univ, fderivWithin_univ, hf.fderiv]
  show ((U.symm ((tangentProjection n) e) : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin (n + 1))) = e
  simp only [tangentProjection, ContinuousLinearMap.comp_apply, U,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.symm_apply_apply]
  refine Submodule.starProjection_eq_self_iff.2 ?_
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [inner_neg_left, he]

/-- The vertices in the chart of the facet omitting the last vertex. -/
def chartVertices (n : ℕ) (k : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) :=
  (tangentProjection n) (EuclideanSpace.single k 1)

theorem straightSimplex_chartVertices (t : stdSimplex ℝ (Fin (n + 1))) :
    straightSimplex (chartVertices n) t = (tangentProjection n) (WithLp.toLp 2 ⇑t) := by
  rw [straightSimplex_apply]
  simp only [chartVertices, ← map_smul, ← map_sum]
  congr 1
  ext i
  simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]

/-- The centre and the edges of a facet at the first vertex form a positive frame. -/
theorem det_center_edges_pos :
    0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (Fin.cons (center n).1 fun k : Fin n ↦
      EuclideanSpace.single k.succ (1 : ℝ) - EuclideanSpace.single 0 1) := by
  classical
  set B := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  let e : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let rest : Fin n → EuclideanSpace ℝ (Fin (n + 1)) := fun k ↦ e k.succ - e 0
  let u : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := Fin.cons (e 0) rest
  have hu : B.det u = 1 := by
    rw [Basis.det_apply, Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_eq_one fun i _ ↦ ?_
      refine Fin.cases ?_ (fun k ↦ ?_) i <;>
        simp [B, u, rest, e, Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]
    · intro i j hij
      simp only [id] at hij
      refine Fin.cases (fun h ↦ ?_) (fun k h ↦ ?_) j hij
      · simp [B, u, e, Basis.toMatrix_apply, EuclideanSpace.basisFun_repr, h.ne']
      · simp [B, u, rest, e, Basis.toMatrix_apply, EuclideanSpace.basisFun_repr, h.ne',
          (lt_trans (Fin.succ_pos k) h).ne']
  have hc : ((center n) : EuclideanSpace ℝ (Fin (n + 1))) = (Real.sqrt ((n : ℝ) + 1))⁻¹ •
      (((n : ℝ) + 1) • e 0 + ∑ k, rest k) := by
    ext i
    refine Fin.cases ?_ (fun k ↦ ?_) i <;>
      simp [center, rest, e, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply, Fin.succ_ne_zero]
    ring
  show 0 < B.det (Fin.cons ((center n) : EuclideanSpace ℝ (Fin (n + 1))) rest)
  rw [← Fin.update_cons_zero (x := e 0), hc, AlternatingMap.map_update_smul,
    AlternatingMap.map_update_add, AlternatingMap.map_update_smul, AlternatingMap.map_update_sum,
    Finset.sum_eq_zero fun k _ ↦ B.det.map_eq_zero_of_eq _ (i := 0) (j := k.succ)
      (by simp) (Fin.succ_ne_zero k).symm]
  simp [u] at hu
  simp [hu]
  positivity

/-- At the image of its barycentre the facet opposite the last vertex has the local class
of the standard orientation. -/
theorem hasLocalOrientationClass_tetrahedron {m : ℕ} :
    HasLocalOrientationClass (n := (m + 1)) (ManifoldOrientation.sphere (m + 1)) (center (m + 1))
      (tetrahedron (Fin.last ((m + 1) + 1))).toChain := by
  have hE := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := (m + 1))
  set φ := extChartAt (𝓡 (m + 1)) (center (m + 1))
  have htarget : univ ⊆ φ.target := extChartAt_center_target.ge
  let g := chartInverse (center (m + 1)) htarget
  let σ' : SingularSimplex (UnitSphere (m + 1)) (m + 1) :=
    g.comp (straightSimplexIn convex_univ (chartVertices (m + 1)) fun _ ↦ mem_univ _)
  have hbar : straightSimplex (chartVertices (m + 1)) barycentre = φ (center (m + 1)) := by
    rw [straightSimplex_chartVertices, show φ (center (m + 1)) = 0 from extChartAt_center,
      toLp_barycentre,
      map_smul, tangentProjection_center, smul_zero]
  let u : stdSimplex ℝ (Fin ((m + 1) + 1)) → EuclideanSpace ℝ (Fin ((m + 1) + 1)) := fun t ↦
    WithLp.toLp 2 ⇑t
  let D : stdSimplex ℝ (Fin ((m + 1) + 1)) → ℝ := fun t ↦
    ‖u t‖ + inner ℝ ((center (m + 1)) : EuclideanSpace ℝ (Fin ((m + 1) + 1))) (u t)
  have hD : ∀ t, 0 < D t := fun t ↦ by
    have h1 : inner ℝ ((center (m + 1)) : EuclideanSpace ℝ (Fin ((m + 1) + 1)))
      (u t) = (Real.sqrt (((m + 1 : ℕ) : ℝ) + 1))⁻¹ := by
      rw [inner_center]
      show (∑ i, t i) / Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) = _
      rw [stdSimplex.sum_eq_one, one_div]
    have := norm_nonneg (u t)
    simp only [D, h1]
    positivity
  have hu : Continuous u :=
    (PiLp.continuous_toLp 2 fun _ : Fin ((m + 1) + 1) ↦ ℝ).comp continuous_subtype_val
  have hDc : Continuous D := hu.norm.add (continuous_const.inner hu)
  let H : C(unitInterval × stdSimplex ℝ (Fin ((m + 1) + 1)), EuclideanSpace ℝ (Fin (m + 1))) :=
    ⟨fun q ↦ ((1 - (q.1 : ℝ)) * (2 / D q.2) + q.1) • (tangentProjection (m + 1)) (u q.2),
      ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_const.div (hDc.comp continuous_snd) fun q ↦ (hD q.2).ne')).add
        (continuous_subtype_val.comp continuous_fst)).smul
        ((tangentProjection (m + 1)).continuous.comp (hu.comp continuous_snd)))⟩
  have hφ : ∀ t,
    φ (tetrahedron (Fin.last ((m + 1) + 1)) t) = (2 / D t) • (tangentProjection (m + 1)) (u t) :=
      fun t ↦ by
    rw [chartAt_center_apply]
    show (2 / (1 + inner ℝ _ (‖centred (stdSimplex.map (Fin.last ((m + 1) + 1)).succAbove t)‖⁻¹ • centred
      (stdSimplex.map (Fin.last ((m + 1) + 1)).succAbove t)))) • (tangentProjection (m + 1)) _ = _
    show (2 / (1 + inner ℝ _ (‖centred (stdSimplex.map (Fin.last ((m + 1) + 1)).succAbove t)‖⁻¹ • centred
      (stdSimplex.map (Fin.last ((m + 1) + 1)).succAbove t)))) • (tangentProjection (m + 1))
        (‖centred (stdSimplex.map (Fin.last ((m + 1) + 1)).succAbove t)‖⁻¹ • centred
          (stdSimplex.map (Fin.last ((m + 1) + 1)).succAbove t)) = _
    have hne : (0 : ℝ) < ‖u t‖ := norm_pos_iff.2 fun h ↦ by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin ((m + 1) + 1)) ↦ ∑ i, w i) h
      simp [u, stdSimplex.sum_eq_one] at this
    rw [centred_map_castSucc, map_smul, smul_smul, real_inner_smul_right]
    congr 1
    have := hD t
    simp only [D, u] at *
    field_simp
  let τ : SingularSimplex (EuclideanSpace ℝ (Fin (m + 1))) (m + 1) :=
    ⟨fun t ↦ φ (tetrahedron (Fin.last ((m + 1) + 1)) t), by
      simp only [hφ]; exact (continuous_const.div hDc fun t ↦ (hD t).ne').smul
        ((tangentProjection (m + 1)).continuous.comp hu)⟩
  have hnull : IsNullAway {φ (center (m + 1))}
      (SingularSimplex.toChain (straightSimplex (chartVertices (m + 1))) - τ.toChain) := by
    refine isNullAway_sub_of_homotopy (m := m) H (fun t ↦ ?_) (fun t ↦ ?_) fun s t ht h ↦ ?_
    · simp [H, τ]
      exact (hφ t).symm
    · simp [H, straightSimplex_chartVertices, u]
    · obtain ⟨i, hi⟩ := ht
      rw [← hbar, straightSimplex_chartVertices] at h
      have hz : (tangentProjection (m + 1)) (WithLp.toLp 2 ⇑barycentre) = 0 := by
        rw [← straightSimplex_chartVertices, hbar]
        exact extChartAt_center
      rw [hz] at h
      have hs : (0 : ℝ) < (1 - (s : ℝ)) * (2 / D t) + s := by
        rcases s.2.1.eq_or_lt with h0 | h0
        · rw [← h0]; simp; exact hD t
        · have : 0 ≤ (1 - (s : ℝ)) * (2 / D t) :=
            mul_nonneg (sub_nonneg.2 s.2.2) (div_pos two_pos (hD t)).le
          linarith
      have heq := tangentProjection_eq_zero ((smul_eq_zero.1 h).resolve_left hs.ne')
      have hsum := stdSimplex.sum_eq_one t
      rw [Finset.sum_congr rfl fun j _ ↦ (show t j = t i from heq j i), hi] at hsum
      simp at hsum
  refine ⟨σ', 1, ⟨hE, (chartVertices (m + 1)), (subset_univ _).trans htarget,
    ⟨barycentre, fun _ ↦ show (0 : ℝ) < 1 / (((m + 1 : ℕ) : ℝ) + 1) by positivity, hbar⟩, fun t ↦
      rfl,
    Or.inl ⟨rfl, ?_⟩⟩, ?_⟩
  · -- the outward normal and the edges of the facet form a positive frame of `ℝⁿ⁺¹`
    obtain ⟨b, ε, hε, hsign⟩ :=
      exists_basis_isPositiveFrame (m := m) (sphereTangentOrientation (center (m + 1))) hE
    let w : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)))) → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun k ↦ (chartVertices (m + 1)) (Fin.cast hE k).succ - (chartVertices (m + 1)) 0
    have hA : ∀ k, differential (𝓡 (m + 1)) (𝓡 ((m + 1) + 1)) (Subtype.val : UnitSphere (m + 1) → _)
      (center (m + 1)) (w k) =
        EuclideanSpace.single (Fin.cast hE k).succ (1 : ℝ) - EuclideanSpace.single 0 1 := fun k ↦ by
      simp only [w, chartVertices, ← map_sub]
      exact differential_tangentProjection (by simp [inner_center, Finset.sum_sub_distrib])
    have hw : IsPositiveFrame (sphereTangentOrientation (center (m + 1))) w ∨
        IsPositiveFrame (-sphereTangentOrientation (center (m + 1))) w := by
      rw [show w = fun k ↦ simplexEdges (chartVertices (m + 1)) (Fin.cast hE k) from rfl,
        (hsign _).1, (hsign _).2]
      refine (lt_or_gt_of_ne (mul_ne_zero hε fun h0 ↦ ?_)).symm
      have hrel : ¬ LinearIndependent ℝ (simplexEdges (chartVertices (m + 1))) := fun hli ↦
        ((b.is_basis_iff_det).1 ⟨hli, hli.span_eq_top_of_card_eq_finrank (by simp)⟩).ne_zero h0
      refine hrel (LinearIndependent.of_comp (differential (𝓡 (m + 1)) (𝓡 ((m + 1) + 1))
        (Subtype.val : UnitSphere (m + 1) → EuclideanSpace ℝ (Fin ((m + 1) + 1)))
          (center (m + 1))).toLinearMap ?_)
      rw [show ((differential (𝓡 (m + 1)) (𝓡 ((m + 1) + 1)) (Subtype.val : UnitSphere (m + 1) →
        _) (center (m + 1))).toLinearMap ∘
          simplexEdges (chartVertices (m + 1))) = fun k ↦ EuclideanSpace.single k.succ (1 : ℝ) -
            EuclideanSpace.single 0 1 from funext fun k ↦ hA (Fin.cast hE.symm k)]
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have := congrArg (fun x : EuclideanSpace ℝ (Fin ((m + 1) + 1)) ↦ x j.succ) hc
      simpa [WithLp.ofLp_sum, Finset.sum_apply, Fin.succ_ne_zero, Pi.single_apply] using this
    refine hw.resolve_right fun hneg ↦ ?_
    obtain ⟨h, hN⟩ := preservesOrientation_sphereNormalMap (center (m + 1))
    let one : Fin (finrank ℝ ℝ) → ℝ := fun _ ↦ 1
    have hone : IsPositiveFrame realOrientation one := by
      convert isPositiveFrame_orientation_self ((Basis.singleton (Fin 1) ℝ).reindex
        (finCongr (finrank_self ℝ).symm)) using 1
      · rfl
      · funext i; simp [one]
    have hpr : IsPositiveFrame (-prodOrientation realOrientation
      (sphereTangentOrientation (center (m + 1))))
        (prodFrame one w) := by
      rw [← prodOrientation_neg_right]
      exact (isPositiveFrame_prodOrientation_iff _ _ _ _).2 (Or.inl ⟨hone, hneg⟩)
    refine hpr.not_neg ?_
    rw [show ∀ a : Orientation ℝ (ℝ × EuclideanSpace ℝ (Fin (m + 1)))
        (Fin (finrank ℝ (ℝ × EuclideanSpace ℝ (Fin (m + 1))))), -(-a) = a from fun a ↦ by
      induction a using Module.Ray.ind with | h f hf => simp [neg_rayOfNeZero]]
    refine (hN _).2 ?_
    let v' : Fin ((m + 1) + 1) → EuclideanSpace ℝ (Fin ((m + 1) + 1)) :=
      Fin.cons (center (m + 1)).1 fun k ↦ EuclideanSpace.single k.succ
        (1 : ℝ) - EuclideanSpace.single 0 1
    have hv' : IsPositiveFrame (euclideanOrientation ((m + 1) + 1))
        (v' ∘ Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := (m + 1) + 1))) := by
      rw [euclideanOrientation, Basis.isPositiveFrame_orientation, Basis.det_reindex]
      let B := (EuclideanSpace.basisFun (Fin ((m + 1) + 1)) ℝ).toBasis
      have hM : 0 < B.det v' := det_center_edges_pos
      convert hM using 2
      funext i
      simp
    convert hv' using 1
    funext j
    obtain ⟨k, hk⟩ := (prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin (m + 1)))).surjective (Fin.cast h j)
    simp only [frameMap, Function.comp_apply, ← hk, prodFrame, Equiv.symm_apply_apply]
    have hval' := congrArg Fin.val hk
    simp only [prodFrameEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast] at hval'
    rcases k with a | c
    · have hj : Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := (m + 1) + 1)) j = 0 := by
        have : (a : ℕ) < 1 := a.isLt.trans_eq (finrank_self ℝ)
        apply Fin.ext
        simp [finSumFinEquiv_apply_left] at hval'
        simp; omega
      rw [hj]
      simp [sphereNormalMap, one, v']
    · have hj : Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := (m + 1) + 1)) j = (Fin.cast hE c).succ := by
        apply Fin.ext
        simp [finSumFinEquiv_apply_right, finrank_self] at hval'
        simp; omega
      rw [hj]
      simp [sphereNormalMap, v', hA]
  · let incl : C(EuclideanSpace ℝ (Fin (m + 1)), (univ : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
      ⟨fun y ↦ ⟨y, mem_univ y⟩, continuous_id.subtype_mk _⟩
    have h := hnull.pushChain (g.comp incl) (B := {(center (m + 1))}) fun y hy hy' ↦ hy (by
      show y = φ (center (m + 1))
      rw [← φ.right_inv (htarget (mem_univ y))]
      exact congrArg φ hy')
    rw [map_sub, pushChain_toChain, pushChain_toChain] at h
    have hτ : (g.comp incl).comp τ = tetrahedron (Fin.last ((m + 1) + 1)) :=
      ContinuousMap.ext fun t ↦ by
      refine φ.left_inv (x := tetrahedron (Fin.last ((m + 1) + 1)) t) ?_
      rw [extChartAt_source]
      show tetrahedron (Fin.last ((m + 1) + 1)) t ∈ (stereographic' (m + 1)
        (-(center (m + 1)))).source
      rw [stereographic'_source, mem_compl_iff, mem_singleton_iff]
      intro he
      have := congrArg (fun y : UnitSphere (m + 1) ↦
        inner ℝ ((center (m + 1)) : EuclideanSpace ℝ (Fin ((m + 1) + 1)))
          (y : EuclideanSpace ℝ (Fin ((m + 1) + 1)))) he
      simp only [coe_neg_sphere, inner_neg_right, real_inner_self_eq_norm_sq,
        mem_sphere_zero_iff_norm.1 (center (m + 1)).2] at this
      change inner ℝ _ (‖centred (stdSimplex.map (Fin.last ((m + 1) + 1)).succAbove t)‖⁻¹ •
        centred (stdSimplex.map (Fin.last ((m + 1) + 1)).succAbove t)) = _ at this
      rw [centred_map_castSucc, real_inner_smul_right, inner_center] at this
      simp [stdSimplex.sum_eq_one] at this
      have h0 := norm_nonneg (WithLp.toLp 2 ⇑t : EuclideanSpace ℝ (Fin ((m + 1) + 1)))
      have hpos : (0 : ℝ) ≤ ‖(WithLp.toLp 2 ⇑t : EuclideanSpace ℝ (Fin ((m + 1) + 1)))‖⁻¹ *
          (Real.sqrt ((m : ℝ) + 1 + 1))⁻¹ := by positivity
      linarith
    rw [hτ] at h
    rw [one_zsmul]
    have h' := h.neg
    rw [neg_sub] at h'
    exact h'

end Canon.SimplexSphere

end
