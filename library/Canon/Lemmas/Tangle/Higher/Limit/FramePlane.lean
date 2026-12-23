import Canon.Lemmas.Analysis.InnerProductSpace.FramePath
import Canon.Lemmas.Tangle.Higher.Limit.ComplPlane
import Canon.Tangle.Higher.ToBord

/-!
# Frames of the planes of a framed tangle

The complements of the planes of a framing of a tangle in `ℝ^m × ℝ^k` carry frames, obtained by
partial transport, that end at the coordinate frame of `0 × ℝ^k`.  Conversely a path of frames
gives a path of planes of codimension `k` as its complements.

## Main definitions and results

* `coordIncl ι`: the isometric inclusion of the coordinates `ι`.
* `HigherTangle.complPlane A`: the orthogonal complement of the range of an injective `A`.
* `HigherTangle.TangSimplex.planeFrame σ x`: the frames along the framing at `x`.
* `HigherTangle.TangSimplex.proj_planeFrame`, `HigherTangle.TangSimplex.planeFrame_one`.
-/

open ContinuousLinearMap Module RangeProjection ProjectionPath

namespace HigherTangle

open HigherBord

section Coord

variable {r n k : ℕ}

/-- The inclusion of `ℝ^k` as the coordinates `ι` of the box part of `ℝ^r × ℝ^n`. -/
noncomputable def coordIncl (r : ℕ) (ι : Fin k ↪ Fin n) :
    EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin n) :=
  ((EuclideanSpace.basisFun (Fin k) ℝ).toBasis.constr ℝ
      fun a => EuclideanSpace.single (Sum.inr (ι a)) (1 : ℝ)).isometryOfOrthonormal
    (v := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis)
    (by simp [(EuclideanSpace.basisFun (Fin k) ℝ).orthonormal])
    (by
      simp only [Function.comp_def, Module.Basis.constr_basis]
      exact EuclideanSpace.orthonormal_single.comp _ (Sum.inr_injective.comp ι.injective))

/-- The values of the inclusion. -/
theorem coordIncl_apply (ι : Fin k ↪ Fin n) (u : EuclideanSpace ℝ (Fin k)) :
    coordIncl r ι u = ∑ a, u a • EuclideanSpace.single (Sum.inr (ι a)) (1 : ℝ) := by
  change (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.constr ℝ _ u = _
  simp [Module.Basis.constr_apply_fintype]

/-- The inclusion at one of its coordinates. -/
theorem coordIncl_apply_apply (ι : Fin k ↪ Fin n) (u : EuclideanSpace ℝ (Fin k)) (a : Fin k) :
    coordIncl r ι u (Sum.inr (ι a)) = u a := by
  simp [coordIncl_apply, Pi.single_apply, ι.injective.eq_iff]

/-- The inclusion vanishes at the other coordinates. -/
theorem coordIncl_apply_eq_zero (ι : Fin k ↪ Fin n) (u : EuclideanSpace ℝ (Fin k))
    {b : Fin r ⊕ Fin n} (hb : ∀ a, b ≠ Sum.inr (ι a)) : coordIncl r ι u b = 0 := by
  simp [coordIncl_apply, hb]

/-- The adjoint of the inclusion reads the coordinates. -/
theorem adjoint_coordIncl (ι : Fin k ↪ Fin n) (v : EuclideanSpace ℝ (Fin r ⊕ Fin n)) (a : Fin k) :
    adjoint (coordIncl r ι).toContinuousLinearMap v a = v (Sum.inr (ι a)) := by
  have h : inner ℝ (EuclideanSpace.single a (1 : ℝ))
      (adjoint (coordIncl r ι).toContinuousLinearMap v) =
        inner ℝ (coordIncl r ι (EuclideanSpace.single a (1 : ℝ))) v :=
    adjoint_inner_right _ _ _
  simpa [coordIncl_apply, EuclideanSpace.inner_single_left, sum_inner, inner_smul_left] using h

end Coord

variable {m k l : ℕ}

/-- The inclusion of `ℝ^k` as the last coordinates of `ℝ^(m+k)`. -/
noncomputable def tailIncl (m k : ℕ) :
    EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (m + k)) :=
  coordIncl 0 ⟨Fin.natAdd m, Fin.natAdd_injective k m⟩

/-- The complement of the last coordinates is the base plane. -/
theorem orthogonal_range_tailIncl :
    (tailIncl m k).toContinuousLinearMap.rangeᗮ = basePlane 0 m k := by
  ext v
  refine ⟨fun h j => ?_, fun h => ?_⟩
  · refine (adjoint_coordIncl ⟨Fin.natAdd m, Fin.natAdd_injective k m⟩ v j).symm.trans ?_
    have h0 : adjoint (tailIncl m k).toContinuousLinearMap v = 0 :=
      LinearMap.mem_ker.1 (orthogonal_range (tailIncl m k).toContinuousLinearMap ▸ h)
    exact congrArg (fun z : EuclideanSpace ℝ (Fin k) => z j) h0
  · rw [orthogonal_range, LinearMap.mem_ker]
    ext j
    exact (adjoint_coordIncl _ v j).trans (h j)

variable {K : Fin (m + k) → ℕ} (σ : TangSimplex 0 m k K l)

/-- The transport to `ℝ^k` is the transport along the complements read in the last
coordinates. -/
theorem TangSimplex.tangentFrame_apply (x : σ.M) (u : (Fin 0 → ℝ) × (Fin (m + k) → ℝ)) :
    σ.tangentFrame x u = adjoint (tailIncl m k).toContinuousLinearMap
      (transport (σ.complPath x) (euclid 0 (m + k) u)) := by
  ext j
  rw [tailIncl, adjoint_coordIncl]
  rfl

/-- The values of the paths of complements are orthogonal projections. -/
theorem TangSimplex.isStarProjection_complPath (x : σ.M) (t : unitInterval) :
    IsStarProjection (σ.complPath x t) :=
  ((σ.framing x.1.2.2).toFun ⟨_, euclid_mem_fibre x.2⟩ t).2.1.one_sub

/-- The complements have dimension `k`. -/
theorem TangSimplex.finrank_range_complPath (x : σ.M) (t : unitInterval) :
    finrank ℝ (σ.complPath x t).range = finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
  set P := (σ.framing x.1.2.2).toFun ⟨_, euclid_mem_fibre x.2⟩ t with hP
  obtain ⟨K, hK, hPK⟩ := isStarProjection_iff_eq_starProjection.1 P.2.1
  have hr : finrank ℝ K = 0 + m := by
    rw [← P.2.2, hPK, Submodule.range_starProjection]
  change finrank ℝ (1 - P.1).range = _
  rw [hPK, ← Submodule.starProjection_orthogonal', Submodule.range_starProjection,
    finrank_euclideanSpace_fin]
  have := K.finrank_add_finrank_orthogonal
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 0 ⊕ Fin (m + k))) = 0 + (m + k) := by simp
  omega

/-- At time `1` a vector of a complement vanishes when its last coordinates do. -/
theorem TangSimplex.eq_zero_of_adjoint_tailIncl (x : σ.M)
    {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (m + k))} (hv : σ.complPath x 1 v = v)
    (h : adjoint (tailIncl m k).toContinuousLinearMap v = 0) : v = 0 := by
  refine σ.eq_zero_of_framing_one _ ⟨_, euclid_mem_fibre x.2⟩ ?_ fun j => ?_
  · rwa [TangSimplex.complPath, sub_apply, one_apply_eq_self, sub_eq_self] at hv
  · exact (adjoint_coordIncl _ v j).symm.trans
      (congrArg (fun z : EuclideanSpace ℝ (Fin k) => z j) h)

/-- The frames of the complements along the framing at a point. -/
noncomputable def TangSimplex.planeFrame (x : σ.M) (τ : unitInterval) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (m + k)) :=
  frameAlong (σ.complPath x) (adjoint (tailIncl m k).toContinuousLinearMap) τ

/-- The frames are jointly continuous. -/
theorem TangSimplex.continuous_planeFrame : Continuous ↿σ.planeFrame :=
  continuous_frameAlong σ.continuous_complPath σ.isStarProjection_complPath
    (fun x => σ.finrank_range_complPath x 0) fun x _ => σ.eq_zero_of_adjoint_tailIncl x

/-- The frames are injective. -/
theorem TangSimplex.injective_planeFrame (x : σ.M) (τ : unitInterval) :
    Function.Injective (σ.planeFrame x τ) :=
  injective_frameAlong (σ.continuous_complPath_apply x) (σ.isStarProjection_complPath x)
    (σ.finrank_range_complPath x 0) (fun _ => σ.eq_zero_of_adjoint_tailIncl x) τ

/-- The planes of the frames are the complements. -/
theorem TangSimplex.proj_planeFrame (x : σ.M) (τ : unitInterval) :
    RangeProjection.proj (σ.planeFrame x τ) = σ.complPath x τ :=
  proj_frameAlong (σ.continuous_complPath_apply x) (σ.isStarProjection_complPath x)
    (σ.finrank_range_complPath x 0) (fun _ => σ.eq_zero_of_adjoint_tailIncl x)
    (σ.finrank_range_complPath x) τ

/-- The frame at the end is that of the last coordinates. -/
theorem TangSimplex.planeFrame_one (x : σ.M) :
    σ.planeFrame x 1 = (tailIncl m k).toContinuousLinearMap := by
  have h1 := comp_frameAlong_one (σ.continuous_complPath_apply x) (σ.isStarProjection_complPath x)
    (σ.finrank_range_complPath x 0) fun _ => σ.eq_zero_of_adjoint_tailIncl x
  refine ContinuousLinearMap.ext fun w => sub_eq_zero.1 (σ.eq_zero_of_adjoint_tailIncl x ?_ ?_)
  · have h2 : σ.complPath x 1 (tailIncl m k w) = tailIncl m k w := by
      rw [TangSimplex.complPath, sub_apply, one_apply_eq_self, sub_eq_self]
      have hmem : tailIncl m k w ∈
          ((σ.framing x.1.2.2).toFun ⟨_, euclid_mem_fibre x.2⟩ 1).toSubmoduleᗮ := by
        rw [(σ.framing x.1.2.2).map_one, ← orthogonal_range_tailIncl,
          Submodule.orthogonal_orthogonal]
        exact ⟨w, rfl⟩
      rw [RealGrassmannian.toSubmodule] at hmem
      obtain ⟨K, hK, hPK⟩ := isStarProjection_iff_eq_starProjection.1
        ((σ.framing x.1.2.2).toFun ⟨_, euclid_mem_fibre x.2⟩ 1).2.1
      rw [hPK, Submodule.range_starProjection] at hmem
      rw [hPK]
      exact K.starProjection_apply_eq_zero_iff.2 hmem
    rw [map_sub, TangSimplex.planeFrame, apply_frameAlong (σ.continuous_complPath_apply x)
      (σ.isStarProjection_complPath x)]
    exact congrArg (_ - ·) h2
  · rw [map_sub, TangSimplex.planeFrame]
    have h3 := DFunLike.congr_fun h1 w
    rw [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h3
    rw [h3, sub_eq_zero]
    exact (adjoint_apply_apply (tailIncl m k) w).symm

/-- The frame at the beginning reads as the identity through the transport. -/
theorem TangSimplex.transport_planeFrame_zero (x : σ.M) (w : EuclideanSpace ℝ (Fin k)) :
    transport (σ.complPath x) (σ.planeFrame x 0 w) = tailIncl m k w := by
  have h := DFunLike.congr_fun (σ.planeFrame_one x) w
  rw [TangSimplex.planeFrame, frameAlong, ContinuousLinearMap.comp_apply,
    partialTransport_one] at h
  rw [TangSimplex.planeFrame, frameAlong, ContinuousLinearMap.comp_apply,
    partialTransport_zero fun t => σ.isIdempotentElem_complPath x t,
    apply_frameAlong_zero (σ.isStarProjection_complPath x)]
  exact h

end HigherTangle
