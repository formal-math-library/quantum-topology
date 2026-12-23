import Canon.Tangle.Higher.Tang
import Canon.Lemmas.Tangle.Higher.FramedCircle
import Canon.Lemmas.Bordism.Higher.StrStabilize

/-!
# Framed tangles with one more ambient coordinate

A framed tangle in `ℝ^r × ℝ^e × ℝ^n` can be regarded as a framed tangle in `ℝ^(r+1) × ℝ^e × ℝ^n`
through the inclusion of `ℝ^r` in `ℝ^(r+1)` as the vectors with vanishing last coordinate: the
manifold is the same one inside the hyperplane, and the planes of the framing are enlarged by the
new coordinate direction.  This is the map on simplices behind the functors
`Tang_{k,n} → Tang_{k,n+1}` of Lurie's Remark 4.4.3.

## Main definitions

* `StarProjection.mapAddLine φ u P`: the operator `φ P φ* + p_u`, the orthogonal projection onto
  the span of the image of a plane and a unit vector orthogonal to the image of `φ`.
* `HigherTangle.Framing.hyperplane`: the framing of a framed subset placed in a hyperplane.
* `HigherTangle.TangSimplex.stabilize`: a simplex of framed tangles with one more coordinate.

## Main statements

* `HigherTangle.TangSimplex.stabilize_spatial`, `HigherTangle.TangSimplex.stabilize_reindex`:
  adding a coordinate commutes with the structure maps.
* `HigherTangle.TangSimplex.mem_stabilize_framing_iff`: the planes of the new homotopy.
* `HigherTangle.TangSimplex.stabilize_injective`: adding a coordinate is injective.
-/

open Module ContinuousLinearMap

namespace StarProjection

section OrthogonalSum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The sum of two star projections whose products vanish is a star projection. -/
theorem isStarProjection_add {P Q : E →L[ℝ] E} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) : IsStarProjection (P + Q) := by
  refine ⟨?_, hP.isSelfAdjoint.add hQ.isSelfAdjoint⟩
  change (P + Q) * (P + Q) = P + Q
  rw [mul_add, add_mul, add_mul, hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq, hPQ, hQP,
    add_zero, zero_add]

/-- The range of the sum of two star projections whose products vanish is the span of their
ranges. -/
theorem range_add {P Q : E →L[ℝ] E} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) : (P + Q).range = P.range ⊔ Q.range := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    exact Submodule.add_mem_sup ⟨y, rfl⟩ ⟨y, rfl⟩
  · refine sup_le ?_ ?_
    · rintro _ ⟨y, rfl⟩
      refine ⟨P y, ?_⟩
      have h1 := congrArg (fun f : E →L[ℝ] E => f y) hP.isIdempotentElem.eq
      have h2 := congrArg (fun f : E →L[ℝ] E => f y) hQP
      change P (P y) = P y at h1
      change Q (P y) = 0 at h2
      change P (P y) + Q (P y) = P y
      rw [h1, h2, add_zero]
    · rintro _ ⟨y, rfl⟩
      refine ⟨Q y, ?_⟩
      have h1 := congrArg (fun f : E →L[ℝ] E => f y) hQ.isIdempotentElem.eq
      have h2 := congrArg (fun f : E →L[ℝ] E => f y) hPQ
      change Q (Q y) = Q y at h1
      change P (Q y) = 0 at h2
      change P (Q y) + Q (Q y) = Q y
      rw [h1, h2, zero_add]

/-- The rank of the sum of two star projections whose products vanish is the sum of their
ranks. -/
theorem finrank_range_add {P Q : E →L[ℝ] E} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) :
    finrank ℝ (P + Q).range = finrank ℝ P.range + finrank ℝ Q.range := by
  have h1 := trace_eq_finrank_range hP
  have h2 := trace_eq_finrank_range hQ
  have h3 := trace_eq_finrank_range (isStarProjection_add hP hQ hPQ hQP)
  have h4 : ((P + Q : E →L[ℝ] E) : E →ₗ[ℝ] E) = (P : E →ₗ[ℝ] E) + (Q : E →ₗ[ℝ] E) := rfl
  rw [h4, map_add, h1, h2] at h3
  exact_mod_cast h3.symm

end OrthogonalSum

section Hyperplane

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The operator `φ P φ* + p_u` on `F`, for a linear isometric embedding `φ` of `E` in `F`, an
operator `P` on `E` and a vector `u` of `F`, where `p_u` is the orthogonal projection onto the
line of `u`.  When `P` is the orthogonal projection onto a plane and `u` is a unit vector
orthogonal to the image of `φ`, this is the orthogonal projection onto the span of the image of
the plane and `u`. -/
noncomputable def mapAddLine (φ : E →ₗᵢ[ℝ] F) (u : F) (P : E →L[ℝ] E) : F →L[ℝ] F :=
  φ.toContinuousLinearMap ∘L P ∘L adjoint φ.toContinuousLinearMap + (ℝ ∙ u).starProjection

/-- The transported operator `φ P φ*` kills the line of a vector `u` that the adjoint of `φ`
kills. -/
theorem map_mul_starProjection (φ : E →ₗᵢ[ℝ] F) {u : F}
    (hφu : adjoint φ.toContinuousLinearMap u = 0) (P : E →L[ℝ] E) :
    (φ.toContinuousLinearMap ∘L P ∘L adjoint φ.toContinuousLinearMap) *
      (ℝ ∙ u).starProjection = 0 := by
  ext y
  change φ (P (adjoint φ.toContinuousLinearMap ((ℝ ∙ u).starProjection y))) = 0
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((ℝ ∙ u).starProjection_apply_mem y)
  rw [← ha, map_smul, hφu, smul_zero, map_zero, map_zero]

/-- The projection onto the line of a vector `u` that the adjoint of `φ` kills, kills the image
of `φ`. -/
theorem starProjection_mul_map (φ : E →ₗᵢ[ℝ] F) {u : F}
    (hφu : adjoint φ.toContinuousLinearMap u = 0) (P : E →L[ℝ] E) :
    (ℝ ∙ u).starProjection *
      (φ.toContinuousLinearMap ∘L P ∘L adjoint φ.toContinuousLinearMap) = 0 := by
  ext y
  change (ℝ ∙ u).starProjection (φ (P (adjoint φ.toContinuousLinearMap y))) = 0
  rw [Submodule.starProjection_apply_eq_zero_iff,
    Submodule.mem_orthogonal_singleton_iff_inner_right]
  have := adjoint_inner_left φ.toContinuousLinearMap (P (adjoint φ.toContinuousLinearMap y)) u
  rw [hφu, inner_zero_left] at this
  exact this.symm

/-- If `P` is a star projection and the adjoint of `φ` kills `u`, then `φ P φ* + p_u` is a star
projection. -/
theorem isStarProjection_mapAddLine (φ : E →ₗᵢ[ℝ] F) {u : F}
    (hφu : adjoint φ.toContinuousLinearMap u = 0) {P : E →L[ℝ] E} (hP : IsStarProjection P) :
    IsStarProjection (mapAddLine φ u P) :=
  isStarProjection_add (isStarProjection_map φ hP) isStarProjection_starProjection
    (map_mul_starProjection φ hφu P) (starProjection_mul_map φ hφu P)

/-- The range of `φ P φ* + p_u` is spanned by the image under `φ` of the range of `P` and by
`u`. -/
theorem range_mapAddLine (φ : E →ₗᵢ[ℝ] F) {u : F}
    (hφu : adjoint φ.toContinuousLinearMap u = 0) {P : E →L[ℝ] E} (hP : IsStarProjection P) :
    (mapAddLine φ u P).range = P.range.map φ.toLinearMap ⊔ ℝ ∙ u := by
  unfold mapAddLine
  rw [range_add (isStarProjection_map φ hP) isStarProjection_starProjection
    (map_mul_starProjection φ hφu P) (starProjection_mul_map φ hφu P), range_map,
    Submodule.range_starProjection]

/-- The rank of `φ P φ* + p_u` is the rank of `P` plus one, for `u ≠ 0`. -/
theorem finrank_range_mapAddLine (φ : E →ₗᵢ[ℝ] F) {u : F} (hu : u ≠ 0)
    (hφu : adjoint φ.toContinuousLinearMap u = 0) {P : E →L[ℝ] E} (hP : IsStarProjection P) :
    finrank ℝ (mapAddLine φ u P).range = finrank ℝ P.range + 1 := by
  unfold mapAddLine
  rw [finrank_range_add (isStarProjection_map φ hP) isStarProjection_starProjection
    (map_mul_starProjection φ hφu P) (starProjection_mul_map φ hφu P), finrank_range_map,
    Submodule.range_starProjection, finrank_span_singleton hu]

/-- The operator `φ P φ* + p_u` determines `P`. -/
theorem mapAddLine_injective (φ : E →ₗᵢ[ℝ] F) (u : F) : Function.Injective (mapAddLine φ u) := by
  intro P P' h
  have h' : φ.toContinuousLinearMap ∘L P ∘L adjoint φ.toContinuousLinearMap =
      φ.toContinuousLinearMap ∘L P' ∘L adjoint φ.toContinuousLinearMap := add_right_cancel h
  ext x
  have h2 := congrArg (fun f : F →L[ℝ] F => adjoint φ.toContinuousLinearMap (f (φ x))) h'
  change adjoint φ.toContinuousLinearMap (φ (P (adjoint φ.toContinuousLinearMap (φ x)))) =
    adjoint φ.toContinuousLinearMap (φ (P' (adjoint φ.toContinuousLinearMap (φ x)))) at h2
  simp only [adjoint_linearIsometry_apply] at h2
  exact h2

/-- The operator `φ P φ* + p_u` depends continuously on `P`. -/
theorem continuous_mapAddLine (φ : E →ₗᵢ[ℝ] F) (u : F) : Continuous (mapAddLine φ u) :=
  (continuous_map φ).add continuous_const

end Hyperplane

end StarProjection

namespace HigherTangle

open HigherBord

section Hyperplane

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Adding a coordinate to a local equation.  Let `L : E' → E` be a continuous linear map with a
section `j`, and `ψ` a continuous linear functional on `E'` that vanishes on the image of `j` and
takes the value one at a vector `u` of the kernel of `L`.  If `F` is a local equation of `M` at
`L x`, then `ψ` together with `F ∘ L` is a local equation at `x` of the part of the preimage of
`M` where `ψ` vanishes. -/
theorem isLocalEquation_preimage_inter_ker {M : Set E} (L : E' →L[ℝ] E) (ψ : E' →L[ℝ] ℝ)
    (j : E → E') (hj : ∀ e, L (j e) = e) (hψj : ∀ e, ψ (j e) = 0) {u : E'} (hu : L u = 0)
    (hψu : ψ u = 1) {x : E'} {c : ℕ} {F : E → Fin c → ℝ} (hF : IsLocalEquation M (L x) F) :
    IsLocalEquation (L ⁻¹' M ∩ {e | ψ e = 0}) x
      (fun e => (Fin.cons (ψ e) (F (L e)) : Fin (c + 1) → ℝ)) := by
  obtain ⟨hFs, hs, U, hU, hxU, hMU⟩ := hF
  have hd : HasFDerivAt (fun e => (Fin.cons (ψ e) (F (L e)) : Fin (c + 1) → ℝ))
      (ψ.finCons ((fderiv ℝ F (L x)).comp L)) x :=
    HasFDerivAt.finCons ψ.hasFDerivAt
      (((hFs.differentiable (by simp) _).hasFDerivAt).comp x L.hasFDerivAt)
  have hcons : ∀ (a : ℝ) (b : Fin c → ℝ), (Fin.cons a b : Fin (c + 1) → ℝ) = 0 ↔
      a = 0 ∧ b = 0 := by
    intro a b
    constructor
    · intro h0
      exact ⟨by simpa using congrFun h0 0, funext fun i => by simpa using congrFun h0 i.succ⟩
    · rintro ⟨h1, h2⟩
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using h1
      · simpa using congrFun h2 i
  refine ⟨?_, ?_, L ⁻¹' U, hU.preimage L.continuous, hxU, ?_⟩
  · rw [contDiff_pi]
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using ψ.contDiff
    · simpa using (contDiff_pi.1 (hFs.comp L.contDiff)) i
  · rw [hd.fderiv]
    intro y
    obtain ⟨e, he⟩ := hs (Fin.tail y)
    refine ⟨j e + y 0 • u, ?_⟩
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hψj, hψu]
    · simp [hj, hu, he, Fin.tail]
  · ext z
    have := Set.ext_iff.mp hMU (L z)
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_ofPred_eq] at this ⊢
    rw [hcons]
    tauto

/-- In a finite-dimensional inner product space, the orthogonal complement of an intersection of
two subspaces is the span of their orthogonal complements. -/
theorem orthogonal_inf (A B : Submodule ℝ E') : (A ⊓ B)ᗮ = Aᗮ ⊔ Bᗮ := by
  have h := Submodule.inf_orthogonal Aᗮ Bᗮ
  rw [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at h
  rw [h, Submodule.orthogonal_orthogonal]

omit [FiniteDimensional ℝ E'] in
/-- The orthogonal complement of the hyperplane of the vectors orthogonal to `u` is the line of
`u`. -/
theorem orthogonal_ker_innerSL (u : E') :
    (LinearMap.ker (innerSL ℝ u : E' →ₗ[ℝ] ℝ))ᗮ = ℝ ∙ u := by
  have h : LinearMap.ker (innerSL ℝ u : E' →ₗ[ℝ] ℝ) = (ℝ ∙ u)ᗮ := by
    ext y
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    rfl
  rw [h, Submodule.orthogonal_orthogonal]

/-- A vector killed by the adjoint of a linear isometric embedding `φ` is orthogonal to the image
of `φ`. -/
theorem inner_linearIsometry_eq_zero (φ : E →ₗᵢ[ℝ] E') {u : E'}
    (hφu : adjoint φ.toContinuousLinearMap u = 0) (e : E) : innerSL ℝ u (φ e) = 0 := by
  have h := adjoint_inner_left φ.toContinuousLinearMap e u
  rw [hφu, inner_zero_left] at h
  exact h.symm

omit [FiniteDimensional ℝ E'] in
/-- The inner product of a unit vector with itself is one. -/
theorem inner_self_eq_one {u : E'} (hu : ‖u‖ = 1) : innerSL ℝ u u = 1 := by
  change inner ℝ u u = 1
  rw [real_inner_self_eq_norm_sq, hu, one_pow]

/-- A framed subset in a hyperplane.  Let `φ` be a linear isometric embedding of `E` into `E'`
with adjoint `φ*`, and `u` a unit vector of `E'` orthogonal to the image of `φ`.  A framing of
`M ⊆ E` of codimension `c` with base plane `P₀` gives a framing of codimension `c + 1` of the
copy of `M` in the hyperplane orthogonal to `u`, the set of the points orthogonal to `u` that
`φ*` sends into `M`, with base plane the span of `φ(P₀)` and `u`: the plane at a point is the
span of `u` and the image under `φ` of the plane at the corresponding point of `M`. -/
noncomputable def Framing.hyperplane (φ : E →ₗᵢ[ℝ] E') {u : E'} (hu : ‖u‖ = 1)
    (hφu : adjoint φ.toContinuousLinearMap u = 0) {c c' : ℕ} (hc : c' = c + 1) {M : Set E}
    {M' : Set E'} (hM : M' = adjoint φ.toContinuousLinearMap ⁻¹' M ∩ {y | inner ℝ u y = 0})
    {P₀ : Submodule ℝ E} {P₀' : Submodule ℝ E'} (hP : P₀' = P₀.map φ.toLinearMap ⊔ ℝ ∙ u)
    (F : Framing (StableFraming.self _) c M P₀) : Framing (StableFraming.self _) c' M' P₀' :=
  Framing.ofEuclidean
    (isSubmanifold := fun x hx => by
      subst hc hM
      obtain ⟨G, hG⟩ := F.exists_isLocalEquation _ hx.1
      exact ⟨_, isLocalEquation_preimage_inter_ker (adjoint φ.toContinuousLinearMap) (innerSL ℝ u) φ
        (StarProjection.adjoint_linearIsometry_apply φ) (inner_linearIsometry_eq_zero φ hφu) hφu
        (inner_self_eq_one hu) hG⟩)
    (toFun := fun x t =>
      ⟨StarProjection.mapAddLine φ u (F.toFun ⟨_, (hM.subset x.2).1⟩ t).1,
        StarProjection.isStarProjection_mapAddLine φ hφu (F.toFun ⟨_, (hM.subset x.2).1⟩ t).2.1, by
          rw [StarProjection.finrank_range_mapAddLine φ (by
            rintro rfl
            simp at hu) hφu (F.toFun ⟨_, (hM.subset x.2).1⟩ t).2.1, hc]
          exact congrArg (· + 1) (F.toFun ⟨_, (hM.subset x.2).1⟩ t).2.2⟩)
    (continuous_toFun := by
      have h1 : Continuous fun p : ↥M' × unitInterval =>
          ((⟨adjoint φ.toContinuousLinearMap (p.1 : E'), (hM.subset p.1.2).1⟩ : M), p.2) :=
        (Continuous.subtype_mk ((adjoint φ.toContinuousLinearMap).continuous.comp
          (continuous_subtype_val.comp continuous_fst)) _).prodMk continuous_snd
      exact Continuous.subtype_mk ((StarProjection.continuous_mapAddLine φ u).comp
        (continuous_subtype_val.comp (F.continuous_toFun.comp h1))) _)
    (map_zero := fun x => by
      obtain ⟨x, hx⟩ := x
      subst hM
      obtain ⟨G, hG⟩ := F.exists_isLocalEquation _ hx.1
      have ht := tangentSpace_preimage_inter_ker (M := M) (adjoint φ.toContinuousLinearMap)
        (innerSL ℝ u) φ (StarProjection.adjoint_linearIsometry_apply φ)
        (inner_linearIsometry_eq_zero φ hφu) hφu (inner_self_eq_one hu) hx.1 hx.2 hG
      change (StarProjection.mapAddLine φ u (F.toFun ⟨_, hx.1⟩ 0).1).range =
        (tangentSpace (adjoint φ.toContinuousLinearMap ⁻¹' M ∩ {y | innerSL ℝ u y = 0}) x)ᗮ
      rw [StarProjection.range_mapAddLine φ hφu (F.toFun ⟨_, hx.1⟩ 0).2.1, ht, orthogonal_inf,
        orthogonal_comap_adjoint, orthogonal_ker_innerSL]
      exact congrArg (fun K => Submodule.map φ.toLinearMap K ⊔ ℝ ∙ u) (F.map_zero_eq ⟨_, hx.1⟩))
    (map_one := fun x => by
      change (StarProjection.mapAddLine φ u (F.toFun ⟨_, (hM.subset x.2).1⟩ 1).1).range = _
      rw [StarProjection.range_mapAddLine φ hφu (F.toFun ⟨_, (hM.subset x.2).1⟩ 1).2.1, hP]
      exact congrArg (fun K => Submodule.map φ.toLinearMap K ⊔ ℝ ∙ u) (F.map_one ⟨_, _⟩))

/-- The plane of `Framing.hyperplane` at a point and a time. -/
theorem Framing.hyperplane_toFun (φ : E →ₗᵢ[ℝ] E') {u : E'} (hu : ‖u‖ = 1)
    (hφu : adjoint φ.toContinuousLinearMap u = 0) {c c' : ℕ} (hc : c' = c + 1) {M : Set E}
    {M' : Set E'} (hM : M' = adjoint φ.toContinuousLinearMap ⁻¹' M ∩ {y | inner ℝ u y = 0})
    {P₀ : Submodule ℝ E} {P₀' : Submodule ℝ E'} (hP : P₀' = P₀.map φ.toLinearMap ⊔ ℝ ∙ u)
    (F : Framing (StableFraming.self _) c M P₀) (x : M') (t : unitInterval) :
    ((F.hyperplane φ hu hφu hc hM hP).toFun x t).toSubmodule =
      (F.toFun ⟨_, (hM.subset x.2).1⟩ t).toSubmodule.map φ.toLinearMap ⊔ ℝ ∙ u :=
  StarProjection.range_mapAddLine φ hφu (F.toFun ⟨_, (hM.subset x.2).1⟩ t).2.1

end Hyperplane

section AddCoordinate

variable (r d : ℕ)

/-- The inclusion of `ℝ^r × ℝ^d` in `ℝ^(r+1) × ℝ^d` as the vectors whose last coordinate in
`ℝ^(r+1)` vanishes, a linear isometric embedding. -/
noncomputable def inclLast :
    EuclideanSpace ℝ (Fin r ⊕ Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (r + 1) ⊕ Fin d) where
  toFun v := WithLp.toLp 2
    (Sum.elim (Fin.snoc (fun i => v (Sum.inl i)) 0) fun j => v (Sum.inr j))
  map_add' a b := by
    ext i
    rcases i with i | j
    · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    · simp
  map_smul' c a := by
    ext i
    rcases i with i | j
    · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    · simp
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
    simp

/-- The unit vector of the last coordinate of `ℝ^(r+1)` in `ℝ^(r+1) × ℝ^d`. -/
noncomputable def lastVec : EuclideanSpace ℝ (Fin (r + 1) ⊕ Fin d) :=
  EuclideanSpace.single (Sum.inl (Fin.last r)) 1

/-- Forgetting the last coordinate of `ℝ^(r+1)`: the map `ℝ^(r+1) × ℝ^d → ℝ^r × ℝ^d`. -/
noncomputable def dropLast (w : EuclideanSpace ℝ (Fin (r + 1) ⊕ Fin d)) :
    EuclideanSpace ℝ (Fin r ⊕ Fin d) :=
  WithLp.toLp 2 (Sum.elim (fun i => w (Sum.inl i.castSucc)) fun j => w (Sum.inr j))

variable {r d}

/-- The vector of the new coordinate is a unit vector. -/
theorem norm_lastVec : ‖lastVec r d‖ = 1 := by
  simp [lastVec]

/-- The inner product with the vector of the new coordinate is the new coordinate. -/
theorem inner_lastVec (w : EuclideanSpace ℝ (Fin (r + 1) ⊕ Fin d)) :
    inner ℝ (lastVec r d) w = w (Sum.inl (Fin.last r)) := by
  simp [lastVec, EuclideanSpace.inner_single_left]

/-- The adjoint of the inclusion forgets the last coordinate. -/
theorem adjoint_inclLast (w : EuclideanSpace ℝ (Fin (r + 1) ⊕ Fin d)) :
    adjoint (inclLast r d).toContinuousLinearMap w = dropLast r d w := by
  refine ext_inner_left ℝ fun z => ?_
  rw [adjoint_inner_right]
  change inner ℝ (inclLast r d z) w = _
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
  simp [inclLast, dropLast]

/-- The adjoint of the inclusion kills the vector of the new coordinate. -/
theorem adjoint_inclLast_lastVec :
    adjoint (inclLast r d).toContinuousLinearMap (lastVec r d) = 0 := by
  rw [adjoint_inclLast]
  ext i
  rcases i with i | j <;> simp [dropLast, lastVec, Fin.castSucc_ne_last]

end AddCoordinate

section Stabilize

variable {r e n l m : ℕ} {k k' : Fin (e + n) → ℕ}

/-- The fibres of a family regarded as embedded in `ℝ^(r+1) × ℝ^d`: the vectors with vanishing
last coordinate in `ℝ^(r+1)` whose other coordinates form a point of the fibre of the family. -/
theorem fibre_stabilize {d : ℕ} (M : Set (Total r d l)) (s : ExtSimplex l) :
    fibre {x : Total (r + 1) d l | x.dropLast ∈ M ∧ x.1 (Fin.last r) = 0} s =
      adjoint (inclLast r d).toContinuousLinearMap ⁻¹' fibre M s ∩
        {y | inner ℝ (lastVec r d) y = 0} := by
  ext v
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, adjoint_inclLast,
    inner_lastVec]
  rfl

/-- A vector of `ℝ^(r+1) × ℝ^d` is the sum of the image of the vector of its other coordinates
and of a multiple of the unit vector of the new coordinate. -/
theorem self_eq_inclLast_add {d : ℕ} (w : EuclideanSpace ℝ (Fin (r + 1) ⊕ Fin d)) :
    w = inclLast r d (dropLast r d w) + w (Sum.inl (Fin.last r)) • lastVec r d := by
  ext i
  rcases i with i | j
  · refine Fin.lastCases ?_ (fun i => ?_) i <;>
      simp [inclLast, dropLast, lastVec, Fin.castSucc_ne_last]
  · simp [inclLast, dropLast, lastVec]

/-- The base plane `ℝ^(r+1) × ℝ^e × 0` is spanned by the image of the base plane `ℝ^r × ℝ^e × 0`
and the unit vector of the new coordinate. -/
theorem basePlane_succ (r e n : ℕ) :
    basePlane (r + 1) e n =
      (basePlane r e n).map (inclLast r (e + n)).toLinearMap ⊔ ℝ ∙ lastVec r (e + n) := by
  apply le_antisymm
  · intro w hw
    rw [self_eq_inclLast_add w]
    refine Submodule.add_mem_sup ⟨dropLast r (e + n) w, fun j => ?_, rfl⟩
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    simpa [dropLast] using hw j
  · refine sup_le ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩ j
      simpa [inclLast] using hv j
    · rw [Submodule.span_singleton_le_iff_mem]
      intro j
      simp [lastVec]

/-- A simplex of framed tangles in `ℝ^r × ℝ^e × ℝ^n`, regarded as a simplex of framed tangles in
`ℝ^(r+1) × ℝ^e × ℝ^n` through the inclusion of `ℝ^r` in `ℝ^(r+1)` as the vectors with vanishing
last coordinate: the manifold is the same one inside the hyperplane, and its normal planes and
the planes of the homotopy are enlarged by the new coordinate direction. -/
noncomputable def TangSimplex.stabilize (σ : TangSimplex r e n k l) :
    TangSimplex (r + 1) e n k l where
  toPBordSimplex := σ.toPBordSimplex.stabilize
  framing s := (σ.framing s).hyperplane (inclLast r (e + n)) norm_lastVec adjoint_inclLast_lastVec
    (Nat.add_right_comm r 1 e) (fibre_stabilize σ.M s) (basePlane_succ r e n)
  continuous_framing := by
    have h1 : Continuous fun p : {q : EuclideanSpace ℝ (Fin (r + 1) ⊕ Fin (e + n)) ×
        ExtSimplex l // q.1 ∈ fibre σ.toPBordSimplex.stabilize.M q.2} × unitInterval =>
        ((⟨(adjoint (inclLast r (e + n)).toContinuousLinearMap p.1.1.1, p.1.1.2),
          ((fibre_stabilize σ.M p.1.1.2).subset p.1.2).1⟩ :
            {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l // q.1 ∈ fibre σ.M q.2}),
          p.2) :=
      (Continuous.subtype_mk (((adjoint (inclLast r (e + n)).toContinuousLinearMap).continuous.comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))) _).prodMk
            continuous_snd
    exact Continuous.subtype_mk ((StarProjection.continuous_mapAddLine _ _).comp
      (continuous_subtype_val.comp (σ.continuous_framing.comp h1))) _

namespace TangSimplex

/-- Adding a coordinate commutes with the spatial structure maps. -/
theorem stabilize_spatial (f : Fin (m + 1) → Fin (l + 1)) (σ : TangSimplex r e n k l) :
    (σ.spatial f).stabilize = σ.stabilize.spatial f :=
  TangSimplex.ext_framing (PBordSimplex.ext rfl rfl) fun _ _ _ _ _ => rfl

/-- Adding a coordinate commutes with the simplicial structure maps. -/
theorem stabilize_reindex (g : ∀ i : Fin (e + n), Fin (k' i + 1) →o Fin (k i + 1))
    (σ : TangSimplex r e n k l) : (σ.reindex g).stabilize = σ.stabilize.reindex g := by
  refine TangSimplex.ext_framing (PBordSimplex.ext rfl ?_) fun _ _ _ _ _ => rfl
  ext x
  change (x.dropLast ∈ σ.M ∧ _) ∧ _ ↔ (x.dropLast ∈ σ.M ∧ _) ∧ _
  tauto

/-- A vector lies in a plane of the homotopy of the simplex with one more coordinate exactly when
the vector of its other coordinates lies in the corresponding plane of the given simplex. -/
theorem mem_stabilize_framing_iff (σ : TangSimplex r e n k l) (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin (r + 1) ⊕ Fin (e + n))) (hv : v ∈ fibre σ.stabilize.M s)
    (hv' : dropLast r (e + n) v ∈ fibre σ.M s) (t : unitInterval)
    (w : EuclideanSpace ℝ (Fin (r + 1) ⊕ Fin (e + n))) :
    w ∈ ((σ.stabilize.framing s).toFun ⟨v, hv⟩ t).toSubmodule ↔
      dropLast r (e + n) w ∈ ((σ.framing s).toFun ⟨dropLast r (e + n) v, hv'⟩ t).toSubmodule := by
  have h0 : ∀ z, adjoint (inclLast r (e + n)).toContinuousLinearMap z = dropLast r (e + n) z :=
    adjoint_inclLast
  have h1 : ((σ.stabilize.framing s).toFun ⟨v, hv⟩ t).toSubmodule =
      ((σ.framing s).toFun ⟨_, ((fibre_stabilize σ.M s).subset hv).1⟩ t).toSubmodule.map
        (inclLast r (e + n)).toLinearMap ⊔ ℝ ∙ lastVec r (e + n) :=
    Framing.hyperplane_toFun (inclLast r (e + n)) norm_lastVec adjoint_inclLast_lastVec
      (Nat.add_right_comm r 1 e) (fibre_stabilize σ.M s) (basePlane_succ r e n) (σ.framing s)
      ⟨v, hv⟩ t
  rw [h1, σ.framing_congr_point s (h0 v) _ hv' t]
  constructor
  · intro hw
    obtain ⟨_, ⟨p, hp, rfl⟩, _, hq, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hq
    have h2 : dropLast r (e + n) ((inclLast r (e + n)).toLinearMap p + a • lastVec r (e + n)) =
        p := by
      rw [← h0, map_add, map_smul, adjoint_inclLast_lastVec, smul_zero, add_zero]
      exact StarProjection.adjoint_linearIsometry_apply _ p
    rw [h2]
    exact hp
  · intro hw
    rw [self_eq_inclLast_add w]
    exact Submodule.add_mem_sup ⟨_, hw, rfl⟩
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- Adding a coordinate is injective on simplices. -/
theorem stabilize_injective :
    Function.Injective (stabilize : TangSimplex r e n k l → TangSimplex (r + 1) e n k l) := by
  intro σ τ h
  have hI : σ.I = τ.I := congrArg (fun ρ : TangSimplex (r + 1) e n k l => ρ.I) h
  have hM : σ.M = τ.M := by
    have hM' : σ.stabilize.M = τ.stabilize.M :=
      congrArg (fun ρ : TangSimplex (r + 1) e n k l => ρ.M) h
    ext x
    have hx : Total.dropLast ((Fin.snoc x.1 0 : Fin (r + 1) → ℝ), x.2) = x :=
      Prod.ext (funext fun i => by simp [Total.dropLast]) rfl
    have := Set.ext_iff.1 hM' ((Fin.snoc x.1 0 : Fin (r + 1) → ℝ), x.2)
    change (Total.dropLast _ ∈ σ.M ∧ _) ↔ (Total.dropLast _ ∈ τ.M ∧ _) at this
    rw [hx] at this
    simpa using this
  refine TangSimplex.ext_framing (PBordSimplex.ext hI hM) fun s v hv hv' t => ?_
  have hd : adjoint (inclLast r (e + n)).toContinuousLinearMap (inclLast r (e + n) v) = v :=
    StarProjection.adjoint_linearIsometry_apply _ v
  have hvs : inclLast r (e + n) v ∈ fibre σ.stabilize.M s :=
    (fibre_stabilize σ.M s).symm.subset
      ⟨by rw [Set.mem_preimage, hd]; exact hv,
        inner_linearIsometry_eq_zero _ adjoint_inclLast_lastVec v⟩
  have hvt : inclLast r (e + n) v ∈ fibre τ.stabilize.M s := h ▸ hvs
  have key := congrArg Subtype.val (framing_congr_simplex h s _ hvs hvt t)
  have key' := StarProjection.mapAddLine_injective _ _ key
  rw [σ.framing_congr_point s hd.symm hv ((fibre_stabilize σ.M s).subset hvs).1 t,
    τ.framing_congr_point s hd.symm hv' ((fibre_stabilize τ.M s).subset hvt).1 t]
  exact Subtype.ext key'

end TangSimplex

end Stabilize

end HigherTangle
