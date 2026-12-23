/-
The normal bundle of an immersion into a manifold with a continuous Riemannian metric is a
vector bundle.
-/
import Canon.Lemmas.Analysis.InnerProductFamily
import Canon.Lemmas.Manifold.NormalBundleTrivialization

/-!
# The normal bundle of an immersion into a Riemannian manifold

Let `f : M → N` be a map of class `C¹` between manifolds of finite dimension, where the tangent
spaces of `N` carry inner products that depend continuously on the point
(`IsContinuousRiemannianBundle`).  Near a point `x₀`, a trivialization of the tangent bundle of
`N` around `f x₀` identifies the tangent spaces `T_{f x}N` with `ℝⁿ`; the metric of `N` becomes a
continuous family of inner products `⟪S x ·, ·⟫` on `ℝⁿ`, and the normal space at `x` becomes the
orthogonal complement, for the standard inner product, of the range of a linear map `A x` that
is continuous in `x`.  Where the differential of `f` is injective, these complements form a
trivial family near `x₀`.  So the normal bundle (`Manifold.NormalBundle`) of an immersion into a
manifold with a continuous Riemannian metric is locally trivial, and a vector bundle.

## Main results

* `Manifold.exists_continuousOn_range_mfderiv_of_isContinuousRiemannianBundle`: the frame near
  `x₀` and the maps `A x`.
* `Manifold.exists_trivialization_normalBundle_of_isContinuousRiemannianBundle`: the
  trivialization near `x₀`.
* `Manifold.exists_vectorBundle_normalBundle_of_isContinuousRiemannianBundle`: the vector bundle
  structure.
-/

open Bundle Set Module Topology
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J 1 N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)] {F' : Type*}

/-- The total space of the normal bundle of a map `f : M → N` has the topology induced by the map
`(x, v) ↦ (x, (f x, v))` into the product of `M` and the tangent bundle of `N`. -/
theorem isInducing_normalBundle_prod (f : M → N) :
    IsInducing (fun p : TotalSpace F' (NormalBundle I J f) ↦
      ((p.proj, (⟨f p.proj, (OrthogonalComplement.inclusion p).2⟩ : TangentBundle J N)) :
        M × TangentBundle J N)) := by
  have hincl : @IsInducing _
      (TotalSpace F (f *ᵖ (TangentSpace J : N → Type _))) _ _
      (fun p : TotalSpace F' (NormalBundle I J f) =>
        OrthogonalComplement.inclusion (E := fun y : M => TangentSpace J (f y)) p) :=
    ⟨rfl⟩
  exact (inducing_pullbackTotalSpaceEmbedding (F := F)
    (E := (TangentSpace J : N → Type _)) f).comp hincl

/-- Every fibre of the normal bundle of a map `f : M → N` into a Riemannian manifold has the
topology of a subspace of the total space. -/
theorem isInducing_totalSpaceMk_normalBundle_of_riemannianBundle (f : M → N) (x : M) :
    IsInducing (TotalSpace.mk x :
      NormalBundle I J f x → TotalSpace F' (NormalBundle I J f)) := by
  have hk := isInducing_normalBundle_prod (I := I) (J := J) (F' := F') f
  have hval : IsInducing ((fun p : TotalSpace F' (NormalBundle I J f) ↦
      ((p.proj, (⟨f p.proj, (OrthogonalComplement.inclusion p).2⟩ : TangentBundle J N)) :
        M × TangentBundle J N)) ∘ TotalSpace.mk x) :=
    (isInducing_prodMkRight x).comp
      ((FiberBundle.totalSpaceMk_isInducing F (TangentSpace J : N → Type _) (f x)).comp
        IsInducing.subtypeVal)
  have hcont : Continuous (TotalSpace.mk x :
      NormalBundle I J f x → TotalSpace F' (NormalBundle I J f)) :=
    hk.continuous_iff.2 hval.continuous
  exact IsInducing.of_comp hcont hk.continuous hval

variable [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)] [IsManifold I 1 M]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Near a point `x₀`, the pullback by a map `f : M → N` of class `C¹` of the tangent bundle of
a manifold with a continuous Riemannian metric has a frame in which the normal spaces of `f` are
the orthogonal complements, for the standard inner product of `ℝⁿ`, of the ranges of linear maps
`A x` that are continuous in `x`: there are linear isomorphisms `ι x` of the tangent spaces
`T_{f x}N` onto `ℝⁿ`, with inverses `κ x`, that trivialize the pullback bundle over a
neighbourhood of `x₀` and carry the normal space at `x` onto the complement of the range of
`A x`. -/
theorem exists_continuousOn_range_mfderiv_of_isContinuousRiemannianBundle {f : M → N}
    (hf : ContMDiff I J 1 f) (x₀ : M) :
    ∃ (s : Set M) (A : M → EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ]
        EuclideanSpace ℝ (Fin (finrank ℝ F)))
      (ι : ∀ x : M, TangentSpace J (f x) →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)))
      (κ : ∀ x : M, EuclideanSpace ℝ (Fin (finrank ℝ F)) →L[ℝ] TangentSpace J (f x)),
      IsOpen s ∧ x₀ ∈ s ∧ ContinuousOn A s ∧
      (∀ x ∈ s, (∀ w, κ x (ι x w) = w) ∧ (∀ v, ι x (κ x v) = v) ∧
        (∀ w : TangentSpace J (f x), w ∈ normalSpace I J f x ↔
          ι x w ∈ (LinearMap.range (A x : EuclideanSpace ℝ (Fin (finrank ℝ E)) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin (finrank ℝ F))))ᗮ) ∧
        (Function.Injective (mfderiv I J f x) → Function.Injective (A x))) ∧
      ContinuousOn (fun q : TotalSpace F (f *ᵖ (TangentSpace J : N → Type _)) ↦ ι q.proj q.2)
        (TotalSpace.proj ⁻¹' s) ∧
      ContinuousOn (fun q : M × EuclideanSpace ℝ (Fin (finrank ℝ F)) ↦
        (⟨q.1, κ q.1 q.2⟩ : TotalSpace F (f *ᵖ (TangentSpace J : N → Type _)))) (s ×ˢ univ) := by
  let τ := trivializationAt E (TangentSpace I) x₀
  let σ := trivializationAt F (TangentSpace J) (f x₀)
  let φE : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  let φF : F ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let ι : ∀ x : M, TangentSpace J (f x) →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)) := fun x ↦
    (φF : F →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F))) ∘L σ.continuousLinearMapAt ℝ (f x)
  let κ : ∀ x : M, EuclideanSpace ℝ (Fin (finrank ℝ F)) →L[ℝ] TangentSpace J (f x) := fun x ↦
    σ.symmL ℝ (f x) ∘L (φF.symm : EuclideanSpace ℝ (Fin (finrank ℝ F)) →L[ℝ] F)
  have hκι : ∀ x, f x ∈ σ.baseSet → ∀ w, κ x (ι x w) = w := fun x hx w ↦ by
    simp only [κ, ι, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    exact σ.symmL_continuousLinearMapAt hx w
  have hικ : ∀ x, f x ∈ σ.baseSet → ∀ v, ι x (κ x v) = v := fun x hx v ↦ by
    simp only [κ, ι, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [σ.continuousLinearMapAt_symmL hx, ContinuousLinearEquiv.apply_symm_apply]
  let B : M → EuclideanSpace ℝ (Fin (finrank ℝ F)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (finrank ℝ F)) →ₗ[ℝ] ℝ := fun x ↦
    (innerₗ (TangentSpace J (f x))).compl₁₂
      (κ x : EuclideanSpace ℝ (Fin (finrank ℝ F)) →ₗ[ℝ] TangentSpace J (f x))
      (κ x : EuclideanSpace ℝ (Fin (finrank ℝ F)) →ₗ[ℝ] TangentSpace J (f x))
  have hsec : ∀ c : F, ContinuousOn (fun x : M ↦
      (⟨f x, σ.symm (f x) c⟩ : TotalSpace F (TangentSpace J : N → Type _)))
      (f ⁻¹' σ.baseSet) := fun c ↦
    σ.continuousOn_symm.comp (hf.continuous.continuousOn.prodMk continuousOn_const)
      fun x hx ↦ mk_mem_prod hx (mem_univ _)
  have hB : ∀ v w, ContinuousOn (fun x ↦ B x v w) (f ⁻¹' σ.baseSet) := fun v w ↦ by
    have h := ContinuousOn.inner_bundle (F := F) (E := fun y : N ↦ TangentSpace J y) (b := f)
      (v := fun x ↦ σ.symm (f x) (φF.symm v)) (w := fun x ↦ σ.symm (f x) (φF.symm w))
      (hsec _) (hsec _)
    refine h.congr fun x hx ↦ ?_
    simp only [B, κ, LinearMap.compl₁₂_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, innerₗ_apply_apply,
      σ.symmL_apply hx]
  obtain ⟨S, hS, hSB⟩ := InnerProductSpace.exists_continuousOn_inner_eq hB
  have hSinj : ∀ x, f x ∈ σ.baseSet → Function.Injective (S x) := fun x hx ↦
    (injective_iff_map_eq_zero _).2 fun v hv ↦ by
      have h1 : inner ℝ (κ x v) (κ x v) = 0 := by
        have h2 := hSB x v v
        rw [hv, inner_zero_left] at h2
        exact h2.symm
      have h3 := congrArg (ι x) (inner_self_eq_zero.1 h1)
      rwa [hικ x hx, map_zero] at h3
  let A₀ : M → EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)) :=
    fun x ↦ ι x ∘L mfderiv I J f x ∘L τ.symmL ℝ x ∘L
      (φE : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E)
  have hA₀ : ContinuousOn A₀ (τ.baseSet ∩ f ⁻¹' σ.baseSet) := by
    rw [continuousOn_clm_apply]
    intro a
    have h : ContinuousOn (fun x ↦ φF ((σ (tangentMap I J f
        (TotalSpace.mk' E x (τ.symm x (φE a))))).2)) (τ.baseSet ∩ f ⁻¹' σ.baseSet) :=
      φF.continuous.comp_continuousOn ((σ.continuousOn.comp
        ((hf.continuous_tangentMap le_rfl).comp_continuousOn (τ.continuousOn_symm.comp
          (Continuous.prodMk_left (φE a)).continuousOn fun x hx ↦ mk_mem_prod hx.1 (mem_univ _)))
        fun x hx ↦ σ.mem_source.2 hx.2).snd)
    refine h.congr fun x hx ↦ ?_
    simp only [A₀, ι, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [σ.continuousLinearMapAt_apply_of_mem ℝ hx.2, τ.symmL_apply hx.1]
    rfl
  refine ⟨τ.baseSet ∩ f ⁻¹' σ.baseSet, fun x ↦ S x ∘L A₀ x, ι, κ,
    τ.open_baseSet.inter (σ.open_baseSet.preimage hf.continuous),
    ⟨mem_baseSet_trivializationAt E (TangentSpace I) x₀,
      mem_baseSet_trivializationAt F (TangentSpace J) (f x₀)⟩,
    (hS.mono inter_subset_right).clm_comp hA₀, fun x hx ↦ ⟨hκι x hx.2, hικ x hx.2, fun w ↦ ?_,
      fun hinj ↦ ?_⟩, ?_, ?_⟩
  · unfold normalSpace Bundle.orthogonalComplement
    rw [Submodule.mem_orthogonal, Submodule.mem_orthogonal]
    have hB' : ∀ a, inner ℝ (S x (A₀ x a)) (ι x w) =
        inner ℝ (mfderiv I J f x (τ.symmL ℝ x (φE a))) w := fun a ↦ by
      rw [hSB]
      simp only [B, LinearMap.compl₁₂_apply, innerₗ_apply_apply, ContinuousLinearMap.coe_coe]
      rw [hκι x hx.2, show A₀ x a = ι x (mfderiv I J f x (τ.symmL ℝ x (φE a))) from rfl,
        hκι x hx.2]
    constructor
    · rintro h _ ⟨a, rfl⟩
      exact (hB' a).trans (h _ ⟨_, rfl⟩)
    · rintro h _ ⟨t, rfl⟩
      have ht : τ.symmL ℝ x (φE (φE.symm (τ.continuousLinearMapAt ℝ x t))) = t := by
        rw [φE.apply_symm_apply, τ.symmL_continuousLinearMapAt hx.1]
      have h1 := (hB' (φE.symm (τ.continuousLinearMapAt ℝ x t))).symm.trans (h _ ⟨_, rfl⟩)
      rw [ht] at h1
      exact h1
  · refine (hSinj x hx.2).comp fun a b hab ↦ ?_
    have h1 : mfderiv I J f x (τ.symmL ℝ x (φE a)) = mfderiv I J f x (τ.symmL ℝ x (φE b)) := by
      have h0 : κ x (ι x (mfderiv I J f x (τ.symmL ℝ x (φE a)))) =
          κ x (ι x (mfderiv I J f x (τ.symmL ℝ x (φE b)))) := congrArg (κ x) hab
      rwa [hκι x hx.2, hκι x hx.2] at h0
    have h2 := congrArg (τ.continuousLinearMapAt ℝ x) (hinj h1)
    rw [τ.continuousLinearMapAt_symmL hx.1, τ.continuousLinearMapAt_symmL hx.1] at h2
    exact φE.injective h2
  · have h : ContinuousOn (fun q : TotalSpace F (f *ᵖ (TangentSpace J : N → Type _)) ↦
        φF ((σ (Pullback.lift f q)).2)) (TotalSpace.proj ⁻¹' (τ.baseSet ∩ f ⁻¹' σ.baseSet)) :=
      φF.continuous.comp_continuousOn ((σ.continuousOn.comp
        (Pullback.continuous_lift (F := F) (E := (TangentSpace J : N → Type _)) f).continuousOn
        fun q hq ↦ σ.mem_source.2 hq.2).snd)
    refine h.congr fun q hq ↦ ?_
    obtain ⟨x, w⟩ := q
    have hx : f x ∈ σ.baseSet := hq.2
    exact congrArg φF (σ.continuousLinearMapAt_apply_of_mem ℝ hx (w : TangentSpace J (f x)))
  · rw [(inducing_pullbackTotalSpaceEmbedding (F := F)
      (E := (TangentSpace J : N → Type _)) f).continuousOn_iff]
    have h : ContinuousOn (fun q : M × EuclideanSpace ℝ (Fin (finrank ℝ F)) ↦
        ((q.1, (⟨f q.1, σ.symm (f q.1) (φF.symm q.2)⟩ :
          TotalSpace F (TangentSpace J : N → Type _))) :
          M × TotalSpace F (TangentSpace J : N → Type _)))
        ((τ.baseSet ∩ f ⁻¹' σ.baseSet) ×ˢ univ) :=
      continuousOn_fst.prodMk (σ.continuousOn_symm.comp
        ((hf.continuous.comp continuous_fst).continuousOn.prodMk
          (φF.symm.continuous.comp continuous_snd).continuousOn)
        fun q hq ↦ mk_mem_prod hq.1.2 (mem_univ _))
    refine h.congr fun q hq ↦ ?_
    simp only [Function.comp_apply, pullbackTotalSpaceEmbedding, κ,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [σ.symmL_apply hq.1.2]

/-- The normal bundle of a map `f : M → N` of class `C¹` into a manifold with a continuous
Riemannian metric is locally trivial near a point `x₀` at which the differential of `f` is
injective, with fibre `ℝᵏ` for the codimension `k`: there is a trivialization over a
neighbourhood of `x₀` with values in `M × ℝᵏ` that is linear on the fibres. -/
theorem exists_trivialization_normalBundle_of_isContinuousRiemannianBundle {f : M → N}
    (hf : ContMDiff I J 1 f) {x₀ : M} (hx₀ : Function.Injective (mfderiv I J f x₀)) {k : ℕ}
    (hk : k + finrank ℝ E = finrank ℝ F) :
    ∃ e : Trivialization (EuclideanSpace ℝ (Fin k))
        (TotalSpace.proj : TotalSpace F' (NormalBundle I J f) → M),
      x₀ ∈ e.baseSet ∧
      ∀ x ∈ e.baseSet, IsLinearMap ℝ fun v : NormalBundle I J f x ↦ (e ⟨x, v⟩).2 := by
  have : ∀ y : N, FiniteDimensional ℝ (TangentSpace J y) := fun _ ↦
    inferInstanceAs (FiniteDimensional ℝ F)
  obtain ⟨s, A, ι, κ, hs, hx₀s, hAc, hAs, hιc, hκc⟩ :=
    exists_continuousOn_range_mfderiv_of_isContinuousRiemannianBundle hf x₀
  obtain ⟨u, hu, hx₀u, hus, Ψ, hΨc, hΨ1, hΨ2⟩ :=
    ContinuousLinearMap.exists_continuousOn_orthogonal_range hs hAc hx₀s
      ((hAs x₀ hx₀s).2.2.2 hx₀)
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin (finrank ℝ F))),
      W = (LinearMap.range (A x₀ : EuclideanSpace ℝ (Fin (finrank ℝ E)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (finrank ℝ F))))ᗮ := ⟨_, rfl⟩
  have hWo : Wᗮ = LinearMap.range (A x₀ : EuclideanSpace ℝ (Fin (finrank ℝ E)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (finrank ℝ F))) := by
    rw [hW, Submodule.orthogonal_orthogonal]
  have key1 : ∀ x ∈ u, ∀ v ∈ (LinearMap.range (A x : EuclideanSpace ℝ (Fin (finrank ℝ E)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (finrank ℝ F))))ᗮ,
      Ψ x (W.orthogonalProjectionOnto v : EuclideanSpace ℝ (Fin (finrank ℝ F))) = v :=
    fun x hx v hv ↦ hΨ2 x hx v hv _ (by
      rw [← hWo, ← Submodule.starProjection_apply]
      exact Submodule.sub_starProjection_mem_orthogonal v)
  have key2 : ∀ x ∈ u, ∀ w : W, W.orthogonalProjectionOnto
      (Ψ x (w : EuclideanSpace ℝ (Fin (finrank ℝ F)))) = w := fun x hx w ↦ by
    have h1 : (w : EuclideanSpace ℝ (Fin (finrank ℝ F))) -
        Ψ x (w : EuclideanSpace ℝ (Fin (finrank ℝ F))) ∈ Wᗮ :=
      hWo ▸ (hΨ1 x hx (w : EuclideanSpace ℝ (Fin (finrank ℝ F)))).2
    have h2 := Submodule.orthogonalProjectionOnto_eq_zero_iff.2 h1
    rw [map_sub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, sub_eq_zero] at h2
    exact h2.symm
  let incl : TotalSpace F' (NormalBundle I J f) →
      TotalSpace F (f *ᵖ (TangentSpace J : N → Type _)) := fun p ↦
    OrthogonalComplement.inclusion (E := fun y : M => TangentSpace J (f y)) p
  have hincl : IsInducing incl := ⟨rfl⟩
  have hinclinj : Function.Injective incl := by
    rintro ⟨x, v⟩ ⟨x', v'⟩ h
    obtain rfl : x = x' := congrArg TotalSpace.proj h
    have hv : v = v' := Subtype.ext
      ((TotalSpace.mk_inj (F := F) (E := fun y : M ↦ TangentSpace J (f y))).1 h)
    rw [hv]
  have hinclN : ∀ p : TotalSpace F' (NormalBundle I J f),
      (incl p).2 ∈ normalSpace I J f p.proj := fun p ↦
    (p.2 : normalSpace I J f p.proj).2
  have hκN : ∀ x ∈ u, ∀ w : W, κ x (Ψ x (w : EuclideanSpace ℝ (Fin (finrank ℝ F)))) ∈
      normalSpace I J f x := fun x hx w ↦
    ((hAs x (hus hx)).2.2.1 _).2 (by
      rw [(hAs x (hus hx)).2.1]
      exact (hΨ1 x hx _).1)
  let inv : M × W → TotalSpace F' (NormalBundle I J f) := fun q ↦
    ⟨q.1, ((normalSpace I J f q.1).orthogonalProjectionOnto
      (κ q.1 (Ψ q.1 (q.2 : EuclideanSpace ℝ (Fin (finrank ℝ F))))) : normalSpace I J f q.1)⟩
  have hinv' : ∀ q : M × W, q.1 ∈ u → (incl (inv q)).2 =
      κ q.1 (Ψ q.1 (q.2 : EuclideanSpace ℝ (Fin (finrank ℝ F)))) := fun q hq ↦
    congrArg Subtype.val
      ((normalSpace I J f q.1).orthogonalProjectionOnto_mem_subspace_eq_self
        ⟨κ q.1 (Ψ q.1 (q.2 : EuclideanSpace ℝ (Fin (finrank ℝ F)))), hκN q.1 hq q.2⟩)
  have hinv : ∀ q : M × W, q.1 ∈ u → incl (inv q) =
      ⟨q.1, κ q.1 (Ψ q.1 (q.2 : EuclideanSpace ℝ (Fin (finrank ℝ F))))⟩ := fun q hq ↦
    congrArg (TotalSpace.mk q.1) (hinv' q hq)
  have hproj : Continuous (TotalSpace.proj : TotalSpace F' (NormalBundle I J f) → M) :=
    (Pullback.continuous_proj F (TangentSpace J : N → Type _) f).comp hincl.continuous
  have hleft : ∀ p : TotalSpace F' (NormalBundle I J f), p.proj ∈ u →
      κ p.proj (Ψ p.proj (W.orthogonalProjectionOnto (ι p.proj (incl p).2) :
        EuclideanSpace ℝ (Fin (finrank ℝ F)))) = (incl p).2 := fun p hp ↦ by
    rw [key1 p.proj hp _ (((hAs p.proj (hus hp)).2.2.1 _).1 (hinclN p))]
    exact (hAs p.proj (hus hp)).1 _
  have h1 := Submodule.finrank_add_finrank_orthogonal
    (LinearMap.range (A x₀ : EuclideanSpace ℝ (Fin (finrank ℝ E)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (finrank ℝ F))))
  rw [← hW, LinearMap.finrank_range_of_inj ((hAs x₀ hx₀s).2.2.2 hx₀), finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin] at h1
  have h2 : finrank ℝ W = finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
    rw [finrank_euclideanSpace_fin]
    omega
  let φ : W ≃L[ℝ] EuclideanSpace ℝ (Fin k) := ContinuousLinearEquiv.ofFinrankEq h2
  let e : Trivialization W (TotalSpace.proj : TotalSpace F' (NormalBundle I J f) → M) :=
    { toFun := fun p ↦ (p.proj, W.orthogonalProjectionOnto (ι p.proj (incl p).2))
      invFun := inv
      source := TotalSpace.proj ⁻¹' u
      target := u ×ˢ univ
      map_source' := fun p hp ↦ ⟨hp, mem_univ _⟩
      map_target' := fun q hq ↦ hq.1
      left_inv' := fun p hp ↦ hinclinj
        ((hinv (p.proj, W.orthogonalProjectionOnto (ι p.proj (incl p).2)) hp).trans
          (congrArg (TotalSpace.mk p.proj) (hleft p hp)))
      right_inv' := fun q hq ↦ Prod.ext rfl
        ((congrArg (fun v : TangentSpace J (f q.1) ↦ W.orthogonalProjectionOnto (ι q.1 v))
          (hinv' q hq.1)).trans
          ((congrArg (fun v ↦ W.orthogonalProjectionOnto v)
            ((hAs q.1 (hus hq.1)).2.1 _)).trans (key2 q.1 hq.1 q.2)))
      open_source := hu.preimage hproj
      open_target := hu.prod isOpen_univ
      continuousOn_toFun := hproj.continuousOn.prodMk
        (W.orthogonalProjectionOnto.continuous.comp_continuousOn
          (hιc.comp hincl.continuous.continuousOn fun p hp ↦ hus hp))
      continuousOn_invFun := hincl.continuousOn_iff.2
        (ContinuousOn.congr (f := fun q : M × W ↦
            (⟨q.1, κ q.1 (Ψ q.1 (q.2 : EuclideanSpace ℝ (Fin (finrank ℝ F))))⟩ :
              TotalSpace F (f *ᵖ (TangentSpace J : N → Type _))))
          (hκc.comp (continuousOn_fst.prodMk
            ((hΨc.comp continuousOn_fst fun q hq ↦ hq.1).clm_apply
              (continuous_subtype_val.comp continuous_snd).continuousOn))
            fun q hq ↦ mk_mem_prod (hus hq.1) (mem_univ _))
          fun q hq ↦ hinv q hq.1)
      baseSet := u
      open_baseSet := hu
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ ↦ rfl }
  have hl : ∀ x ∈ u, IsLinearMap ℝ fun v : NormalBundle I J f x ↦ (e ⟨x, v⟩).2 := fun x _ ↦
    ((W.orthogonalProjectionOnto : EuclideanSpace ℝ (Fin (finrank ℝ F)) →ₗ[ℝ] W) ∘ₗ
      (ι x : TangentSpace J (f x) →ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F))) ∘ₗ
      (normalSpace I J f x).subtype).isLinear
  exact ⟨e.transFiberHomeomorph φ.toHomeomorph, hx₀u, fun x hx ↦
    ⟨fun a b ↦ (congrArg φ ((hl x hx).map_add a b)).trans (map_add φ _ _),
      fun c a ↦ (congrArg φ ((hl x hx).map_smul c a)).trans (map_smul φ c _)⟩⟩

/-- The normal bundle of an immersion `f : M → N` of class `C¹` into a manifold with a continuous
Riemannian metric is a vector bundle with fibre `ℝᵏ`, `k` the codimension: with the topologies
of the normal spaces and of the total space it has the structure of a fibre bundle whose
trivializations are linear on the fibres and have continuous coordinate changes. -/
theorem exists_vectorBundle_normalBundle_of_isContinuousRiemannianBundle {f : M → N}
    (hf : ContMDiff I J 1 f) (hinj : ∀ x, Function.Injective (mfderiv I J f x)) {k : ℕ}
    (hk : k + finrank ℝ E = finrank ℝ F) :
    ∃ _ : FiberBundle (EuclideanSpace ℝ (Fin k)) (NormalBundle I J f),
      VectorBundle ℝ (EuclideanSpace ℝ (Fin k)) (NormalBundle I J f) := by
  refine exists_vectorBundle_of_trivialization
    (fun x ↦ isInducing_totalSpaceMk_normalBundle_of_riemannianBundle f x) fun x ↦ ?_
  obtain ⟨e, he, hl⟩ := exists_trivialization_normalBundle_of_isContinuousRiemannianBundle
    (F' := EuclideanSpace ℝ (Fin k)) hf (hinj x) hk
  exact ⟨e, he, ⟨hl⟩⟩

end Manifold
