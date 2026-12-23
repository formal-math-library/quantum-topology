import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscsInDiscs

/-!
# Framed discs round given points

In a chart the inverse of the coordinates, composed with the linear map which makes its derivative
at the centre a positive multiple of the framing, is a framed embedding of a disc, as small as
wanted. So any finitely many points of an open subset are centres of a framed embedding into it.

## Main results

* `Canon.FramedEmbeddingFamily.exists_disc_centre_eq`
* `Canon.FramedEmbeddingFamily.exists_range_subset_of_finite`
-/

open Set Metric Canon.Bordism
open scoped unitInterval Topology

namespace Canon.FramedEmbeddingFamily

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E}

/-- A parametrisation of the manifold near a point, with the matrix writing the standard basis in
the framing. -/
theorem exists_parametrisation (p : M.carrier) :
    ∃ (O : Set (EuclideanSpace ℝ (Fin n))) (χ : EuclideanSpace ℝ (Fin n) → E)
      (Q : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ),
      IsOpen O ∧ 0 ∈ O ∧ χ 0 = p ∧ (∀ v ∈ O, χ v ∈ M.carrier) ∧ InjOn χ O ∧
      IsSmoothAlongFibres (fun q : EuclideanSpace ℝ (Fin n) × PUnit.{1} ↦ χ q.1) (O ×ˢ univ) ∧
      ContinuousOn Q O ∧ (∀ v ∈ O, (Q v).det ≠ 0) ∧
      ∀ v (h : χ v ∈ M.carrier), v ∈ O → ∀ a, fderiv ℝ χ v (EuclideanSpace.single a 1) =
        ∑ b, Q v b a • M.vec ⟨χ v, h⟩ b := by
  obtain ⟨Φ, L, hpΦ, hL, hfst, hs, hs', hmem⟩ :=
    M.isSubmanifold ((p : E), PUnit.unit) ⟨p.2, mem_univ _⟩
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective L.subtype L.ker_subtype
  let e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := LinearEquiv.ofFinrankEq _ _
    (by rw [hL, finrank_euclideanSpace_fin])
  let π : E →L[ℝ] EuclideanSpace ℝ (Fin n) := (e.toLinearMap.comp r).toContinuousLinearMap
  let ι : EuclideanSpace ℝ (Fin n) →L[ℝ] E :=
    (L.subtype.comp e.symm.toLinearMap).toContinuousLinearMap
  have hπι : ∀ v, π (ι v) = v := fun v ↦
    (congrArg e (DFunLike.congr_fun hr (e.symm v))).trans (e.apply_symm_apply v)
  have hιπ : ∀ a ∈ L, ι (π a) = a := fun a ha ↦ by
    show (e.symm (e (r a)) : E) = a
    rw [e.symm_apply_apply]
    exact congrArg Subtype.val (DFunLike.congr_fun hr ⟨a, ha⟩)
  let a₀ := π (Φ (p.1, PUnit.unit)).1
  let shift := fun v : EuclideanSpace ℝ (Fin n) ↦ (ι (a₀ + v), PUnit.unit.{1})
  let O := shift ⁻¹' Φ.target
  let χ := fun v : EuclideanSpace ℝ (Fin n) ↦ (Φ.symm (shift v)).1
  have hO : IsOpen O := Φ.open_target.preimage (by fun_prop)
  have hshift0 : shift 0 = Φ (p.1, PUnit.unit) := by
    refine Prod.ext ?_ rfl
    show ι (a₀ + 0) = _
    rw [add_zero, hιπ _ ((hmem _ hpΦ).1 ⟨p.2, mem_univ _⟩)]
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ O := by
    show shift 0 ∈ Φ.target
    rw [hshift0]
    exact Φ.map_source hpΦ
  have hχ0 : χ 0 = p := by
    show (Φ.symm (shift 0)).1 = _
    rw [hshift0, Φ.left_inv hpΦ]
  have hsrc : ∀ v ∈ O, (χ v, PUnit.unit) ∈ Φ.source := fun v hv ↦ Φ.map_target hv
  have hΦχ : ∀ v ∈ O, Φ (χ v, PUnit.unit) = shift v := fun v hv ↦ Φ.right_inv hv
  have hM : ∀ v ∈ O, χ v ∈ M.carrier := fun v hv ↦
    ((hmem _ (hsrc v hv)).2 (by rw [hΦχ v hv]; exact Subtype.coe_prop _)).1
  have hinj : InjOn χ O := fun v hv w hw he ↦ by
    have h := congrArg (fun q : E × PUnit.{1} ↦ π q.1)
      ((hΦχ v hv).symm.trans ((congrArg (fun z ↦ Φ (z, PUnit.unit)) he).trans (hΦχ w hw)))
    simpa [shift, hπι] using h
  have hsh : IsSmoothAlongFibres
      (fun q : EuclideanSpace ℝ (Fin n) × PUnit.{1} ↦ ι (a₀ + q.1)) univ :=
    IsSmoothAlongFibres.of_contDiff (g := fun v ↦ ι (a₀ + v))
      (ι.contDiff.comp (contDiff_const.add contDiff_id))
  have hχ : IsSmoothAlongFibres (fun q : EuclideanSpace ℝ (Fin n) × PUnit.{1} ↦ χ q.1)
      (O ×ˢ univ) :=
    hs'.comp (hsh.mono (subset_univ _)) (hO.prod isOpen_univ) Φ.open_target fun q hq ↦ hq.1
  have hχd : ∀ v ∈ O, HasFDerivAt χ (fderiv ℝ χ v) v := fun v hv ↦
    hχ.hasFDerivAt (q := (v, PUnit.unit)) ⟨hv, mem_univ _⟩
  let c := fun (v : O) (b : Fin n) ↦
    π (Bordism.fibreDeriv (fun q ↦ (Φ q).1) (χ v.1, PUnit.unit) (M.vec ⟨χ v.1, hM v.1 v.2⟩ b))
  let P : O → Matrix (Fin n) (Fin n) ℝ := fun v a b ↦ c v b a
  have hχc : Continuous fun v : O ↦ χ v.1 :=
    hχ.continuousOn.comp_continuous (f := fun v : O ↦ ((v.1, PUnit.unit) : _ × PUnit.{1}))
      (by fun_prop) fun v ↦ ⟨v.2, mem_univ _⟩
  have hcc : ∀ b, Continuous fun v : O ↦ c v b := fun b ↦ π.continuous.comp
    (((hs.fibreDeriv Φ.open_source).continuousOn.comp_continuous
      (hχc.prodMk continuous_const) fun v ↦ hsrc v.1 v.2).clm_apply
      ((continuous_apply b).comp (M.continuous_vec.comp (hχc.subtype_mk _))))
  have hPc : Continuous P := continuous_matrix fun a b ↦
    ((EuclideanSpace.proj a : _ →L[ℝ] ℝ).continuous.comp (hcc b))
  have hcol : ∀ (v : O) (h : EuclideanSpace ℝ (Fin n)), ∃ w : Fin n → ℝ,
      fderiv ℝ χ v.1 h = ∑ b, w b • M.vec ⟨χ v.1, hM v.1 v.2⟩ b ∧
      (P v).mulVec w = h.ofLp := fun v h ↦ by
    have htan : fderiv ℝ χ v.1 h ∈ Submodule.span ℝ (range (M.vec ⟨χ v.1, hM v.1 v.2⟩)) := by
      rw [M.span_eq]
      refine Submodule.subset_span ?_
      refine tangentConeAt_mono (image_subset_iff.2 fun w hw ↦ hM w hw) ?_
      exact (hχd v.1 v.2).hasFDerivWithinAt.mapsTo_tangent_cone
        (s := O) (by rw [tangentConeAt_of_mem_nhds (hO.mem_nhds v.2)]; exact mem_univ h)
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 htan
    refine ⟨w, hw.symm, ?_⟩
    have hd : HasFDerivAt (fun u ↦ π (Φ (χ u, PUnit.unit)).1)
        ((π.comp (Bordism.fibreDeriv (fun q ↦ (Φ q).1) (χ v.1, PUnit.unit))).comp
          (fderiv ℝ χ v.1)) v.1 :=
      (π.hasFDerivAt.comp (χ v.1) (hs.hasFDerivAt (hsrc v.1 v.2))).comp v.1 (hχd v.1 v.2)
    have hid := hd.unique (((hasFDerivAt_id (𝕜 := ℝ) v.1).const_add a₀).congr_of_eventuallyEq
      ((hO.eventually_mem v.2).mono fun u hu ↦ by
        show π (Φ (χ u, PUnit.unit)).1 = a₀ + u
        rw [hΦχ u hu]
        exact hπι _))
    have h' := DFunLike.congr_fun hid h
    rw [ContinuousLinearMap.comp_apply, ← hw, map_sum] at h'
    simp only [map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h'
    funext a
    have := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z a) h'
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul] at this
    show ∑ b, P v a b * w b = _
    rw [← this]
    exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  have hdet : ∀ v : O, IsUnit (P v) := fun v ↦ Matrix.mulVec_surjective_iff_isUnit.1 fun h ↦
    let ⟨w, _, hw⟩ := hcol v (WithLp.toLp 2 h)
    ⟨w, hw⟩
  classical
  let Q : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun v ↦ if h : v ∈ O then (P ⟨v, h⟩)⁻¹ else 1
  have hQ : ∀ v : O, Q v.1 = (P v)⁻¹ := fun v ↦ dif_pos v.2
  refine ⟨O, χ, Q, hO, h0, hχ0, hM, hinj, hχ, ?_, fun v hv ↦ ?_, fun v h hv a ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (?_ : Continuous fun v : O ↦ (P v)⁻¹).congr fun v ↦ (hQ v).symm
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hPc.matrix_det.inv₀ fun v ↦ ((Matrix.isUnit_iff_isUnit_det _).1 (hdet v)).ne_zero).smul
      hPc.matrix_adjugate
  · rw [hQ ⟨v, hv⟩, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero ((Matrix.isUnit_iff_isUnit_det _).1 (hdet ⟨v, hv⟩)).ne_zero
  · obtain ⟨w, hw, hw'⟩ := hcol ⟨v, hv⟩ (EuclideanSpace.single a 1)
    rw [hw, hQ ⟨v, hv⟩]
    refine Finset.sum_congr rfl fun b _ ↦ congrArg (· • _) ?_
    have h' := congrArg (fun u ↦ (P ⟨v, hv⟩)⁻¹.mulVec u) hw'
    simp only [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (hdet ⟨v, hv⟩)),
      Matrix.one_mulVec] at h'
    simp [h']

/-- A point is the centre of arbitrarily small framed discs. -/
theorem exists_disc_centre_eq (p : M.carrier) {W : Set M.carrier} (hW : IsOpen W) (hp : p ∈ W) :
    ∃ j : FramedEmbeddingFamily M 1 0,
      j.toFun (0 : Fin 1) ⟨0, mem_ball_self one_pos⟩ base = p ∧ ∀ x s,
          j.toFun (0 : Fin 1) x s ∈ W := by
  obtain ⟨O, χ, Q, hO, h0, hχ0, hM, hinj, hχ, hQc, hQd, hder⟩ := exists_parametrisation p
  let χ' : O → M.carrier := fun v ↦ ⟨χ v.1, hM v.1 v.2⟩
  have hχ' : Continuous χ' := Continuous.subtype_mk (hχ.continuousOn.comp_continuous
    (f := fun v : O ↦ ((v.1, PUnit.unit) : _ × PUnit.{1})) (by fun_prop)
    fun v ↦ ⟨v.2, mem_univ _⟩) _
  obtain ⟨U, hU, hUW⟩ := isOpen_induced_iff.1 (hW.preimage hχ')
  have h0U : (0 : EuclideanSpace ℝ (Fin n)) ∈ U := by
    have h : (⟨0, h0⟩ : O) ∈ χ' ⁻¹' W := by
      show χ' ⟨0, h0⟩ ∈ W
      rwa [show χ' ⟨0, h0⟩ = p from Subtype.ext hχ0]
    rwa [← hUW] at h
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hO.inter hU) 0 ⟨h0, h0U⟩
  let B := Q 0
  have hB : IsUnit B.det := (hQd 0 h0).isUnit
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) B⁻¹
  let ε : ℝ := δ / (1 + ‖A‖)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hmem : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : I,
      (t : ℝ) • (ε • A) x ∈ O ∩ U := fun x hx t ↦ hball <| by
    refine mem_ball_zero_iff.2 ?_
    rw [smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg t.2.1, abs_of_pos hε]
    have h₁ := A.le_opNorm x
    have h₂ : ‖A‖ * ‖x‖ ≤ ‖A‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.1 hx).le
    have h₃ : ε * (1 + ‖A‖) = δ := div_mul_cancel₀ _ (by positivity)
    have h₄ : ε * ‖A x‖ ≤ ε * ‖A‖ := mul_le_mul_of_nonneg_left (h₁.trans h₂) hε.le
    have h₅ := mul_le_of_le_one_left (mul_nonneg hε.le (norm_nonneg (A x))) t.2.2
    nlinarith
  have hmem1 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, (ε • A) x ∈ O ∩ U := fun x hx ↦ by
    simpa using hmem x hx 1
  have hAinj : Function.Injective A :=
    BallDiscs.injective_toEuclideanCLM (Matrix.isUnit_nonsing_inv_det _ hB).ne_zero
  let Γ : C(((Fin 1 × Disc n) × TopologicalSimplex 0) × I, Matrix (Fin n) (Fin n) ℝ) :=
    ⟨fun q ↦ ε ^ (q.2 : ℝ) • (Q ((q.2 : ℝ) • (ε • A) q.1.1.2.1) * B⁻¹), by
      refine ((Continuous.rpow continuous_const (by fun_prop) fun _ ↦ Or.inl hε.ne')).smul
        (Continuous.matrix_mul ?_ continuous_const)
      exact hQc.comp_continuous (by fun_prop) fun q ↦ (hmem _ q.1.1.2.2 q.2).1⟩
  refine ⟨{
    toFun := fun _ x _ ↦ χ' ⟨(ε • A) x.1, (hmem1 x.1 x.2).1⟩
    homotopy := Γ
    smooth := fun _ ↦ ?_
    injective := fun _ a b he ↦ ?_
    det_ne_zero := fun q ↦ ?_
    homotopy_zero := fun q ↦ ?_
    homotopy_one := fun i x s a ↦ ?_ }, ?_, fun x _ ↦ ?_⟩
  · exact (((hχ.pullback (g := fun _ : TopologicalSimplex 0 ↦ PUnit.unit) continuous_const).mono
      (V := O ×ˢ univ) fun q hq ↦ ⟨hq.1, mem_univ _⟩).comp
        (IsSmoothAlongFibres.of_contDiff (g := fun x ↦ (ε • A) x) (ε • A).contDiff)
        (isOpen_ball.prod isOpen_univ) (hO.prod isOpen_univ)
        fun q hq ↦ ⟨(hmem1 q.1 hq.1).1, mem_univ _⟩).congr (isOpen_ball.prod isOpen_univ)
      fun q hq ↦ dif_pos hq.1
  · refine Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Subtype.ext (hAinj ?_))
    exact smul_right_injective _ hε.ne'
      (hinj (hmem1 a.2.1 a.2.2).1 (hmem1 b.2.1 b.2.2).1 (congrArg Subtype.val he))
  · simp only [Γ, ContinuousMap.coe_mk, Matrix.det_smul, Matrix.det_mul]
    exact mul_ne_zero (pow_ne_zero _ (Real.rpow_pos_of_pos hε _).ne') (mul_ne_zero
      (hQd _ (hmem _ q.1.1.2.2 q.2).1) (Matrix.isUnit_nonsing_inv_det _ hB).ne_zero)
  · simp [Γ, B, Matrix.mul_nonsing_inv _ (hQd 0 h0).isUnit]
  · have hev : (fun e ↦ discExtend (fun (x : Disc n) (_ : TopologicalSimplex 0) ↦
        χ ((ε • A) x.1)) (e, s)) =ᶠ[𝓝 x.1] fun e ↦ χ ((ε • A) e) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds x.2) fun e he ↦ dif_pos he
    have hx := (hmem1 x.1 x.2).1
    have hd : HasFDerivAt (fun e ↦ χ ((ε • A) e))
        ((fderiv ℝ χ ((ε • A) x.1)).comp (ε • A)) x.1 :=
      (hχ.hasFDerivAt (q := ((ε • A) x.1, PUnit.unit)) ⟨hx, mem_univ _⟩).comp x.1
        (ε • A).hasFDerivAt
    show fderiv ℝ _ x.1 _ = _
    rw [(hd.congr_of_eventuallyEq hev).fderiv, ContinuousLinearMap.comp_apply]
    conv_lhs => arg 2; rw [smul_apply, BallDiscs.toEuclideanCLM_single]
    simp only [map_sum, map_smul, hder _ (hM _ hx) hx, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_smul]
    refine congrArg (· • _) ?_
    simp only [Γ, ContinuousMap.coe_mk, Set.Icc.coe_one, one_smul, Real.rpow_one, Matrix.smul_apply,
      Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  · refine Subtype.ext ?_
    show χ ((ε • A) 0) = _
    rw [map_zero, hχ0]
  · have h : (⟨(ε • A) x.1, (hmem1 x.1 x.2).1⟩ : O) ∈ Subtype.val ⁻¹' U := (hmem1 x.1 x.2).2
    rwa [hUW] at h

/-- Finitely many points of an open subset are the centres of a framed embedding into it. -/
theorem exists_range_subset_of_finite {V : Set M.carrier} (hV : IsOpen V) {F : Set M.carrier}
    (hF : F.Finite) (hFV : F ⊆ V) :
    ∃ (m : ℕ) (j : FramedEmbeddingFamily M m 0),
      (∀ i x s, j.toFun i x s ∈ V) ∧
        F ⊆ range fun i : Fin m ↦ j.toFun i ⟨0, mem_ball_self one_pos⟩ base := by
  obtain ⟨m, p, hp, rfl⟩ := hF.fin_param
  obtain ⟨U, hU, hdis⟩ := (finite_range p).t2_separation
  choose j hj hj' using fun i ↦ exists_disc_centre_eq (p i) ((hU (p i)).2.inter hV)
    ⟨(hU (p i)).1, hFV ⟨i, rfl⟩⟩
  refine ⟨m, {
    toFun := fun i x s ↦ (j i).toFun (0 : Fin 1) x s
    homotopy := ⟨fun q ↦ (j q.1.1.1).homotopy ((((0 : Fin 1), q.1.1.2), q.1.2), q.2), ?_⟩
    smooth := fun i ↦ (j i).smooth (0 : Fin 1)
    injective := fun s a b he ↦ ?_
    det_ne_zero := fun q ↦ (j q.1.1.1).det_ne_zero _
    homotopy_zero := fun q ↦ (j q.1.1).homotopy_zero _
    homotopy_one := fun i x s a ↦ (j i).homotopy_one (0 : Fin 1) x s a },
    fun i x s ↦ (hj' i x s).2, range_subset_iff.2 fun i ↦ ⟨i, hj i⟩⟩
  · exact ((continuous_prod_of_discrete_left (f := fun q : Fin m ×
      ((Disc n × TopologicalSimplex 0) × I) ↦
        (j q.1).homotopy ((((0 : Fin 1), q.2.1.1), q.2.1.2), q.2.2))).2 fun i ↦
      (j i).homotopy.continuous.comp (by fun_prop)).comp
      (by fun_prop : Continuous fun q : ((Fin m × Disc n) × TopologicalSimplex 0) × I ↦
        (q.1.1.1, ((q.1.1.2, q.1.2), q.2)))
  · obtain ⟨i, x⟩ := a
    obtain ⟨i', y⟩ := b
    obtain rfl : i = i' := by
      by_contra hne
      exact disjoint_left.1 (hdis ⟨i, rfl⟩ ⟨i', rfl⟩ fun e ↦ hne (hp e)) (hj' i x s).1
        (show (j i).toFun (0 : Fin 1) x s ∈ U (p i') from
          (show (j i).toFun (0 : Fin 1) x s = (j i').toFun (0 : Fin 1) y s from he)
          ▸ (hj' i' y s).1)
    obtain rfl : x = y :=
      (Prod.ext_iff.1 ((j i).injective s (a₁ := ((0 : Fin 1), x)) (a₂ := ((0 : Fin 1), y)) he)).2
    rfl

end Canon.FramedEmbeddingFamily
