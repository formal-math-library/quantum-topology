/-
The covectors of the rays of a four-chain along the turned vector field.
-/
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.SkeinCount.Compatible
import Canon.Lemmas.SkeinCount.RadialChain

/-!
# The covectors of the rays along `Jv`

Let `v` be a vector field on a Lagrangian `L`.  The rays in the directions `±Jv` are those of the
covectors `±ω(·, Jv)` on `L`.

## Main results

* `SkeinsOnBranes.contMDiff_rayForm`: these covectors form a smooth one-form on `L`.
* `SkeinsOnBranes.rayForm_pos`: it is positive on `v` where `v` is not zero.
* `SkeinsOnBranes.StartsAlongCovectors.exists_ray`: a chain that starts along these covectors leaves
  `L` in the directions `±Jv`.
-/

open Bundle Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X}
  {v : ∀ m : M, TangentSpace IM m}

set_option backward.isDefEq.respectTransparency false in
/-- The covectors of the rays along `Jv` form a smooth one-form. -/
theorem contMDiff_rayForm (hJ : IsAlmostComplexStructure J) (hi : ContMDiff IM 𝓘(ℝ, E) ∞ i)
    (hv : ContMDiff IM IM.tangent ∞ fun m => (⟨m, v m⟩ : TangentBundle IM M)) :
    ContMDiff IM (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      fun m => (⟨m, rayForm σ J i v m⟩ : Manifold.CotangentBundle IM M) := by
  intro m₀
  have hB := (contMDiffAt_section m₀).1 (σ.contMDiff_inducedForm hJ hi m₀)
  have hV := (contMDiffAt_section m₀).1 (hv m₀)
  refine (contMDiffAt_section m₀).2 ?_
  have hf : ContDiff ℝ ∞ fun B : F →L[ℝ] F →L[ℝ] ℝ => B.flip := by
    change ContDiff ℝ ∞ ⇑(ContinuousLinearMap.flipₗᵢ ℝ F F ℝ)
    exact LinearIsometryEquiv.contDiff _
  refine ((hf.contMDiff.contMDiffAt.comp m₀ hB).clm_apply hV).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt HM m₀).open_source.mem_nhds (mem_chart_source HM m₀)] with m hm
  refine ContinuousLinearMap.ext fun u => ?_
  set e := trivializationAt F (TangentSpace IM (M := M)) m₀ with he
  have h := (e.symmL_apply (R := ℝ) hm _).trans (e.symm_apply_apply_mk hm (v m))
  simpa [rayForm, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    Trivialization.linearMapAt_apply, TangentSpace, hm, ← he] using
      congrArg (σ.inducedForm (I := IM) J i m (e.symmL ℝ m u)) h.symm

/-- The covector of the ray along `Jv` is positive on `v`. -/
theorem rayForm_pos [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hJ : σ.IsTamed J)
    (hi : σ.IsLagrangianEmbedding IM i) {m : M} (hv : v m ≠ 0) : 0 < rayForm σ J i v m (v m) :=
  (hJ (i m) _ fun h => hv (hi.1.injective_mfderiv m (h.trans (map_zero _).symm))).trans_eq
    (σ.inducedForm_apply (F := F) J i m (v m) (v m)).symm

/-- A chain that starts at the Lagrangian along the covectors `±ω(·, Jv)` **leaves it in the
directions `±Jv`**: some outward vector is mapped to `-Jv` on the first copy of the Lagrangian in
the boundary and to `Jv` on the second. -/
theorem StartsAlongCovectors.exists_ray [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [BoundarylessManifold IM M] {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] {f : W → X} {j : M ⊕ M → W}
    (h : StartsAlongCovectors σ i (rayForm σ J i v) f j) (hi : σ.IsLagrangianEmbedding IM i)
    {o : Manifold.Orientation IM (M ⊕ M)} {w : Manifold.Orientation (𝓡∂ 4) W}
    (hj : o.IsBoundary j w) (hf : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E) ∞ f)
    (hfj : ∀ m, f (j m) = i (Sum.elim id id m)) (m : M ⊕ M) :
    ∃ ν, Manifold.IsOutwardPointing (𝓡∂ 4) (j m) ν ∧
      (show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) f (j m) ν) =
        Sum.elim (-SkeinCount.turnedField J i v) (SkeinCount.turnedField J i v) m := by
  have hb : j m ∈ (𝓡∂ 4).boundary W := hj.2.2.1 ▸ mem_range_self m
  obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing hb
  obtain ⟨r, u, hr, hu⟩ := h.startsAlongRays hi
    (fun m w => (σ.inducedForm_apply (F := F) J i m w (v m)).symm) m ν hν
  have key (k : M → M ⊕ M) (hk : ContMDiff IM IM 1 k) (h : ∀ x, f (j (k x)) = i x) (x : M)
      (u : TangentSpace IM x) : (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) f (j (k x)) (mfderiv IM (𝓡∂ 4) j (k x)
        (mfderiv IM IM k x u)) : E) = mfderiv IM 𝓘(ℝ, E) i x u := by
    have h1 := (hk x).mdifferentiableAt one_ne_zero
    have h2 := (hj.1 (k x)).mdifferentiableAt one_ne_zero
    have h3 := mfderiv_comp x ((hf (j (k x))).mdifferentiableAt (by simp)) (h2.comp x h1)
    rw [mfderiv_comp x h2 h1] at h3
    exact (DFunLike.congr_fun h3 u).symm.trans
      (congrArg (fun g : M → X => (mfderiv IM 𝓘(ℝ, E) g x u : E)) (funext h))
  have hw (x : TangentSpace IM m) : Manifold.IsOutwardPointing (𝓡∂ 4) (j m)
      (r⁻¹ • (ν + mfderiv IM (𝓡∂ 4) j m x)) := by
    refine (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hb, ?_⟩
    have h1 := Manifold.mfderiv_apply_zero_eq_zero ((hj.1 m).mdifferentiableAt one_ne_zero)
      BoundarylessManifold.isInteriorPoint hb x
    refine (congrArg (r⁻¹ * ·) (congrArg (@id (EuclideanSpace ℝ (Fin 4)) ν 0 + ·) h1)).trans_lt ?_
    rw [add_zero]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hr)
      ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hν).2
  have hD (x : TangentSpace IM m) (hx : (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) f (j m)
      (mfderiv IM (𝓡∂ 4) j m x) : E) = mfderiv IM 𝓘(ℝ, E) i (Sum.elim id id m) u) :
      (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) f (j m) (r⁻¹ • (ν + mfderiv IM (𝓡∂ 4) j m x)) : E) =
        -(sheetSign m • SkeinCount.turnedField J i v (Sum.elim id id m)) := by
    have h (a b : E) (s : ℝ) : r⁻¹ • (-((s * r) • a + b) + b) = -(s • a) := by
      rw [neg_add, neg_add_cancel_right, smul_neg, smul_smul, mul_comm,
        mul_inv_cancel_right₀ hr.ne']
    exact (map_smul _ _ _).trans ((congrArg (r⁻¹ • ·) ((map_add _ _ _).trans
      (congrArg₂ (· + ·) (neg_eq_iff_eq_neg.1 hu) hx))).trans (h _ _ _))
  rcases m with m | m
  · refine ⟨_, hw (mfderiv IM IM Sum.inl m u), (hD _ (key _ .inl (fun _ => hfj _) m u)).trans ?_⟩
    exact congrArg Neg.neg (one_smul ℝ _)
  · refine ⟨_, hw (mfderiv IM IM Sum.inr m u), (hD _ (key _ .inr (fun _ => hfj _) m u)).trans ?_⟩
    exact (congrArg Neg.neg (neg_one_smul ℝ _)).trans (neg_neg _)

end SkeinsOnBranes
