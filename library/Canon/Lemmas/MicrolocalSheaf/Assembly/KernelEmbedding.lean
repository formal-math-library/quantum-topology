import Canon.Lemmas.MicrolocalSheaf.Assembly.KernelClasses
import Canon.Lemmas.MicrolocalSheaf.Assembly.Transport
import Canon.MicrolocalSheaf.HamiltonianIsotopy

/-!
# The inclusions of the products that exhaust the domain of a kernel

The inclusions of `M × W` in `M × M` and of `M × (W × T)` in `M × (M × J)`, for open sets `W` and
`T ⊆ J`, are smooth open embeddings with differential the identity. Along them the conormal of the
diagonal and the lifted graph of an isotopy pull back to the covectors of the kernels.

## Main statements

* `MicrolocalSheaf.isSmoothOpenEmbedding_kernelInclusion`,
  `MicrolocalSheaf.isSmoothOpenEmbedding_parameterInclusion`.
* `MicrolocalSheaf.restrictCovectors_isotopyLagrangian`,
  `MicrolocalSheaf.restrictCovectors_conormalBundle_diag`.
-/

universe u

open TopologicalSpace Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace MicrolocalSheaf

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The inclusion of an open subset has the identity as differential. -/
theorem hasMFDerivAt_subtypeVal (U : Opens M) (x : U) :
    HasMFDerivAt I I (Subtype.val : U → M) x (ContinuousLinearMap.id ℝ E) := by
  suffices he : writtenInExtChartAt I I x (Subtype.val : U → M) =ᶠ[𝓝[range I] (extChartAt I x x)]
      id from ⟨continuous_subtype_val.continuousAt, (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq
        he (he.self_of_nhdsWithin (mem_range_self _))⟩
  have h := (Opens.chartAt_subtype_val_symm_eventuallyEq (H := H) U (x := x)).and
    ((chartAt H x.1).open_target.mem_nhds ((chartAt H x.1).map_source (mem_chart_source H x.1)))
  have hx : I.symm ((extChartAt I x) x) = chartAt H x.1 x.1 := by
    simp [Opens.chartAt_eq]
  filter_upwards [(I.continuous_symm.continuousWithinAt (s := range I)).preimage_mem_nhdsWithin
    (hx ▸ h), self_mem_nhdsWithin] with y hy hyI
  simp only [mem_preimage, mem_ofPred_eq] at hy
  rw [writtenInExtChartAt, Function.comp_apply, Function.comp_apply]
  have e : ((extChartAt I x).symm y : M) = (chartAt H x.1).symm (I.symm y) := hy.1.symm
  rw [e]
  simp [(chartAt H x.1).right_inv hy.2, I.right_inv hyI]

variable [IsManifold I ∞ M]

/-- The inclusion of an open subset in a larger one is a smooth open embedding. -/
theorem IsSmoothOpenEmbedding.inclusion {U V : Opens M} (h : U ≤ V) :
    IsSmoothOpenEmbedding I I (Opens.inclusion h : U → V) where
  isOpenEmbedding := Opens.isOpenEmbedding_of_le h
  contMDiff := contMDiff_inclusion h
  exists_leftInverse hU := by
    obtain ⟨r, hr, hrv⟩ := (IsSmoothOpenEmbedding.subtypeVal (I := I) U).exists_leftInverse hU
    refine ⟨r ∘ Subtype.val, hr.comp (contMDiff_subtype_val.contMDiffOn) ?_, fun x => hrv x⟩
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩

omit [IsManifold I ∞ M] in
/-- The inclusion of an open subset in a larger one has the identity as differential. -/
theorem hasMFDerivAt_inclusion {U V : Opens M} (h : U ≤ V) (x : U) :
    HasMFDerivAt I I (Opens.inclusion h : U → V) x (ContinuousLinearMap.id ℝ E) := by
  have hd := ((contMDiff_inclusion (I := I) (n := 1) h) x).mdifferentiableAt one_ne_zero
  have h₁ := (hasMFDerivAt_subtypeVal (I := I) V (Opens.inclusion h x)).comp x hd.hasMFDerivAt
  have h₂ := hasMFDerivAt_subtypeVal (I := I) U x
  have e := hasMFDerivAt_unique h₁ h₂
  have e' : (mfderiv I I (Opens.inclusion h : U → V) x : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E :=
    (ContinuousLinearMap.id_comp _).symm.trans e
  exact e' ▸ hd.hasMFDerivAt

/-- A product of maps with identity differentials has identity differential. -/
theorem hasMFDerivAt_prodMap_id {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {A A' : Type*}
    [TopologicalSpace A] [ChartedSpace H A] [TopologicalSpace A'] [ChartedSpace H A'] {B B' : Type*}
    [TopologicalSpace B] [ChartedSpace H' B] [TopologicalSpace B'] [ChartedSpace H' B']
    {f : A → A'} {g : B → B'} {z : A × B}
    (hf : HasMFDerivAt I I f z.1 (ContinuousLinearMap.id ℝ E))
    (hg : HasMFDerivAt I' I' g z.2 (ContinuousLinearMap.id ℝ E')) :
    HasMFDerivAt (I.prod I') (I.prod I') (Prod.map f g) z (ContinuousLinearMap.id ℝ (E × E')) := by
  have h := hf.prodMap hg
  rw [hf.mfderiv, hg.mfderiv] at h
  exact h

end General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The inclusion of `M × W` in `M × M` is a smooth open embedding. -/
theorem isSmoothOpenEmbedding_parameterInclusion (W : Opens M) :
    IsSmoothOpenEmbedding (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (parameterInclusion W) :=
  IsSmoothOpenEmbedding.refl.prodMap (.subtypeVal W)

omit [FiniteDimensional ℝ E] in
/-- The inclusion of `M × (W × T)` in `M × (M × J)` is a smooth open embedding. -/
theorem isSmoothOpenEmbedding_kernelInclusion {T J : Opens ℝ} (W : Opens M) (h : T ≤ J) :
    IsSmoothOpenEmbedding (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) (kernelInclusion W h) :=
  IsSmoothOpenEmbedding.refl.prodMap ((IsSmoothOpenEmbedding.subtypeVal W).prodMap (.inclusion h))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The differential of the inclusion of `M × W` in `M × M` is the identity. -/
theorem mfderiv_parameterInclusion (W : Opens M) (z : M × W) :
    (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (parameterInclusion W) z :
      E × E →L[ℝ] E × E) = ContinuousLinearMap.id ℝ (E × E) :=
  (hasMFDerivAt_prodMap_id (hasMFDerivAt_id (I := 𝓘(ℝ, E)) z.1)
    (hasMFDerivAt_subtypeVal W z.2)).mfderiv

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The differential of the inclusion of `M × (W × T)` in `M × (M × J)` is the identity. -/
theorem mfderiv_kernelInclusion {T J : Opens ℝ} (W : Opens M) (h : T ≤ J) (z : M × (W × T)) :
    (mfderiv (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)))
        (kernelInclusion W h) z : E × E × ℝ →L[ℝ] E × E × ℝ) =
      ContinuousLinearMap.id ℝ (E × E × ℝ) := by
  exact (hasMFDerivAt_prodMap_id (hasMFDerivAt_id (I := 𝓘(ℝ, E)) z.1)
    (hasMFDerivAt_prodMap_id (hasMFDerivAt_subtypeVal W z.2.1)
      (hasMFDerivAt_inclusion h z.2.2))).mfderiv

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The conormal bundle of the diagonal pulls back to the conormal of the diagonal over `W`,
together with zero covectors. -/
theorem restrictCovectors_conormalBundle_diag (W : Opens M) :
    restrictCovectors (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (parameterInclusion W)
        (Manifold.conormalBundle (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) fun x : M => (x, x)) ⊆
      conormalDiagonal W ∪ {p | p.2 = 0} := by
  rintro Q ⟨P, ⟨x, hx, hv⟩, hP, hQ⟩
  rw [mfderiv_parameterInclusion] at hQ
  have hQ : (Q.2 : E × E →L[ℝ] ℝ) = P.2 := hQ.trans (ContinuousLinearMap.comp_id _)
  have hd : (mfderiv 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (fun x : M => (x, x)) x : E →L[ℝ] E × E) =
      (ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E) :=
    ((hasMFDerivAt_id (I := 𝓘(ℝ, E)) x).prodMk (hasMFDerivAt_id (I := 𝓘(ℝ, E)) x)).mfderiv
  set ξ : E →L[ℝ] ℝ := (Q.2 : E × E →L[ℝ] ℝ).comp (.inl ℝ E E) with hξ
  have h' : (Q.2 : E × E →L[ℝ] ℝ).comp (.inr ℝ E E) = -ξ := by
    ext v
    obtain ⟨L, hL⟩ : ∃ L : E × E →L[ℝ] ℝ, L = Q.2 := ⟨_, rfl⟩
    have hv' : L (v, v) = 0 := by
      rw [hL, hQ]
      exact (congrArg (P.2 : E × E →L[ℝ] ℝ) (DFunLike.congr_fun hd v)).symm.trans (hv v)
    have e : (v, v) = ((v, (0 : E)) : E × E) + (0, v) := by simp
    rw [e, map_add] at hv'
    show (Q.2 : E × E →L[ℝ] ℝ) (0, v) = -(Q.2 : E × E →L[ℝ] ℝ) (v, 0)
    rw [← hL]
    exact eq_neg_of_add_eq_zero_right hv'
  have heq : (Q.2 : E × E →L[ℝ] ℝ) = ξ.coprod (-ξ) := by
    rw [hξ, ← h']
    exact (ContinuousLinearMap.coprod_comp_inl_inr _).symm
  have h₁ : x = Q.proj.1 := congrArg Prod.fst (hx.trans hP)
  have h₂ : x = (Q.proj.2 : M) := congrArg Prod.snd (hx.trans hP)
  by_cases h0 : ξ = 0
  · exact .inr (show (Q.2 : E × E →L[ℝ] ℝ) = 0 by rw [heq, h0, neg_zero]; exact ContinuousLinearMap.ext fun w => (add_zero (0 : ℝ)))
  · exact .inl ⟨⟨Q.proj.1, ξ⟩, h0, Q.proj.2, h₂.symm.trans h₁, rfl, heq⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The lifted graph of an isotopy pulls back to the lift of a family that agrees with it on the
covectors over `W` at the times in `T`. -/
theorem restrictCovectors_isotopyLagrangian {J T : Opens ℝ} (W : Opens M) (hTJ : T ≤ J)
    {Φ : ℝ → Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M}
    {A : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M}
    (hA : ∀ t ∈ T, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E), q.proj ∈ W → A (t, q) = Φ t q ∧
      timeCovariable A (t, q) = -generatingHamiltonian 𝓘(ℝ, E) Φ t (Φ t q)) :
    restrictCovectors (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)))
      (kernelInclusion W hTJ) (isotopyLagrangian 𝓘(ℝ, E) J Φ) = kernelLift A W T := by
  ext Q
  constructor
  · rintro ⟨P, ⟨q, hq, t, hP₁, hP₂⟩, hP, hQ⟩
    rw [mfderiv_kernelInclusion] at hQ
    have hQ : (Q.2 : E × E × ℝ →L[ℝ] ℝ) = P.2 := hQ.trans (ContinuousLinearMap.comp_id _)
    have e := hP₁.symm.trans hP
    have ey : (Q.proj.2.1 : M) = q.proj := (congrArg (fun z => z.2.1) e).symm
    have et : (Q.proj.2.2 : ℝ) = t := (congrArg (fun z => (z.2.2 : ℝ)) e).symm
    obtain ⟨e₁, e₂⟩ := hA t (et ▸ Q.proj.2.2.2) q hq (ey ▸ Q.proj.2.1.2)
    refine ⟨q, hq, Q.proj.2.1, Q.proj.2.2, ey, ?_, ?_⟩
    · rw [et, e₁]
      exact Prod.ext (congrArg Prod.fst e).symm rfl
    · rw [et, e₁, e₂, hQ, hP₂]
      rfl
  · rintro ⟨q, hq, y, t, hy, hQ₁, hQ₂⟩
    obtain ⟨e₁, e₂⟩ := hA t t.2 q hq (hy ▸ y.2)
    rw [e₁] at hQ₁ hQ₂
    rw [e₂] at hQ₂
    refine ⟨⟨kernelInclusion W hTJ Q.proj, Q.2⟩, ⟨q, hq, Opens.inclusion hTJ t, ?_, hQ₂⟩, rfl, ?_⟩
    · show kernelInclusion W hTJ Q.proj = _
      rw [hQ₁]
      exact Prod.ext rfl (Prod.ext hy rfl)
    · rw [mfderiv_kernelInclusion]
      exact (ContinuousLinearMap.comp_id _).symm

end MicrolocalSheaf
