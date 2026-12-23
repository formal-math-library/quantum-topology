/-
The normal bundle of an immersion into a Euclidean space is locally trivial.
-/
import Canon.Geometry.Manifold.VectorBundle.Tangent
import Canon.Lemmas.Analysis.OrthogonalRangeFamily
import Canon.Lemmas.Topology.VectorBundleOfTrivialization
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Local triviality of the normal bundle of an immersion into a Euclidean space

Let `f : M → V` be a map of class `C¹` from a manifold of finite dimension to a
finite-dimensional real inner product space.  The total space of its normal bundle
(`Manifold.NormalBundle`) is the set of the pairs `(x, v)` of `M × V` with `v` orthogonal to the
image of the differential of `f` at `x`, with the topology of a subspace.

Near a point `x₀` at which the differential of `f` is injective, the orthogonal projection onto
the normal space `ν_{x₀}` at `x₀` restricts to a linear isomorphism of every normal space `ν_x`
onto `ν_{x₀}`, and `(x, v) ↦ (x, P v)` is a trivialization of the normal bundle over a
neighbourhood of `x₀`.  So the normal bundle of an immersion is a vector bundle.

## Main results

* `Manifold.isEmbedding_normalBundle_prod`: the total space as a subspace of `M × V`.
* `Manifold.exists_continuousOn_range_mfderiv`: near `x₀`, the images of the differential are
  the ranges of a continuous family of linear maps.
* `Manifold.exists_trivialization_normalBundle`: the trivialization near `x₀`.
* `Manifold.exists_vectorBundle_normalBundle`: the normal bundle of an immersion is a vector
  bundle.
-/

open Bundle Set Module Topology
open scoped Manifold ContDiff InnerProductSpace

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F' : Type*}

/-- For a continuous map `f` of `M` into a Euclidean space `V`, the map `(x, v) ↦ (x, v)` embeds
the total space of the normal bundle in `M × V`, onto the set of the pairs `(x, v)` with `v`
normal to `f` at `x`. -/
theorem isEmbedding_normalBundle_prod (f : M → V) (hf : Continuous f) :
    Topology.IsEmbedding (fun p : TotalSpace F' (NormalBundle I 𝓘(ℝ, V) f) =>
      ((p.proj, (OrthogonalComplement.inclusion p).2) : M × V)) ∧
    range (fun p : TotalSpace F' (NormalBundle I 𝓘(ℝ, V) f) =>
      ((p.proj, (OrthogonalComplement.inclusion p).2) : M × V)) =
      {q : M × V | q.2 ∈ (normalSpace I 𝓘(ℝ, V) f q.1 : Submodule ℝ V)} := by
  have hincl : @Topology.IsInducing _
      (TotalSpace V (f *ᵖ (TangentSpace 𝓘(ℝ, V) : V → Type _))) _ _
      (fun p : TotalSpace F' (NormalBundle I 𝓘(ℝ, V) f) =>
        OrthogonalComplement.inclusion (E := fun y : M => TangentSpace 𝓘(ℝ, V) (f y)) p) :=
    ⟨rfl⟩
  have hemb := inducing_pullbackTotalSpaceEmbedding (F := V)
    (E := (TangentSpace 𝓘(ℝ, V) : V → Type _)) f
  have hk := ((Homeomorph.refl M).prodCongr
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V))).isInducing.comp (hemb.comp hincl)
  have hg : Continuous (fun p : TotalSpace F' (NormalBundle I 𝓘(ℝ, V) f) =>
      ((p.proj, (OrthogonalComplement.inclusion p).2) : M × V)) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).comp hk.continuous
  have hψ : Continuous (fun q : M × V => ((q.1, (f q.1, q.2)) : M × (V × V))) :=
    continuous_fst.prodMk ((hf.comp continuous_fst).prodMk continuous_snd)
  refine ⟨⟨Topology.IsInducing.of_comp hg hψ hk, ?_⟩, ?_⟩
  · rintro ⟨x, v⟩ ⟨x', v'⟩ h
    obtain ⟨rfl, hv⟩ := Prod.mk.inj h
    have : v = v' := Subtype.ext hv
    rw [this]
  · ext ⟨x, v⟩
    constructor
    · rintro ⟨p, hp⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact (p.2 : normalSpace I 𝓘(ℝ, V) f p.proj).2
    · intro hv
      exact ⟨⟨x, (⟨v, hv⟩ : normalSpace I 𝓘(ℝ, V) f x)⟩, rfl⟩

/-- For a continuous map `f` into a Euclidean space, every fibre of the normal bundle has the
topology of a subspace of the total space. -/
theorem isInducing_totalSpaceMk_normalBundle (f : M → V) (hf : Continuous f) (x : M) :
    IsInducing (TotalSpace.mk x :
      NormalBundle I 𝓘(ℝ, V) f x → TotalSpace F' (NormalBundle I 𝓘(ℝ, V) f)) := by
  have hg := (isEmbedding_normalBundle_prod (I := I) (F' := F') f hf).1
  have hval : IsInducing ((fun p : TotalSpace F' (NormalBundle I 𝓘(ℝ, V) f) ↦
      ((p.proj, (OrthogonalComplement.inclusion p).2) : M × V)) ∘ TotalSpace.mk x) :=
    (isInducing_prodMkRight x).comp IsInducing.subtypeVal
  have hcont : Continuous (TotalSpace.mk x :
      NormalBundle I 𝓘(ℝ, V) f x → TotalSpace F' (NormalBundle I 𝓘(ℝ, V) f)) :=
    hg.isInducing.continuous_iff.2 hval.continuous
  exact IsInducing.of_comp hcont hg.continuous hval

/-- A vector of a Euclidean space `V` is normal to a map `f` into `V` at `x` exactly when it is
orthogonal to the image of every tangent vector at `x` under the differential. -/
theorem mem_normalSpace_iff_forall_inner (f : M → V) (x : M)
    (v : TangentSpace 𝓘(ℝ, V) (f x)) :
    v ∈ normalSpace I 𝓘(ℝ, V) f x ↔
      ∀ u : TangentSpace I x, inner ℝ (mfderiv I 𝓘(ℝ, V) f x u) v = 0 := by
  unfold normalSpace Bundle.orthogonalComplement
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h u
    exact h _ ⟨u, rfl⟩
  · rintro h _ ⟨u, rfl⟩
    exact h u

variable [IsManifold I 1 M] [FiniteDimensional ℝ E]

/-- Near a point `x₀`, the normal spaces of a map `f` of class `C¹` into a Euclidean space are
the orthogonal complements of the ranges of linear maps `A x` on a fixed Euclidean space that are
continuous in `x`: the differential in the frame of the chart at `x₀`.  Where the differential is
injective, so is `A x`. -/
theorem exists_continuousOn_range_mfderiv {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) 1 f) (x₀ : M) :
    ∃ (s : Set M) (A : M → EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] V), IsOpen s ∧ x₀ ∈ s ∧
      ContinuousOn A s ∧ ∀ x ∈ s,
        (∀ v : V, v ∈ (normalSpace I 𝓘(ℝ, V) f x : Submodule ℝ V) ↔
          v ∈ (LinearMap.range (A x : EuclideanSpace ℝ (Fin (finrank ℝ E)) →ₗ[ℝ] V))ᗮ) ∧
        (Function.Injective (mfderiv I 𝓘(ℝ, V) f x) → Function.Injective (A x)) := by
  let τ := trivializationAt E (TangentSpace I) x₀
  let φ : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let D : ∀ x : M, E →L[ℝ] V := fun x ↦ mfderiv I 𝓘(ℝ, V) f x
  let A : M → EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] V := fun x ↦ D x ∘L
    ((τ.symmL ℝ x : E →L[ℝ] E) ∘L (φ : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E))
  have hA : ∀ (x : M) (y : EuclideanSpace ℝ (Fin (finrank ℝ E))),
      A x y = mfderiv I 𝓘(ℝ, V) f x (τ.symmL ℝ x (φ y)) := fun _ _ ↦ rfl
  have hsurj : ∀ x ∈ τ.baseSet, ∀ u : TangentSpace I x,
      ∃ y : EuclideanSpace ℝ (Fin (finrank ℝ E)), τ.symmL ℝ x (φ y) = u := fun x hx u ↦
    ⟨φ.symm (τ.continuousLinearMapAt ℝ x u),
      (congrArg (τ.symmL ℝ x) (φ.apply_symm_apply _)).trans (τ.symmL_continuousLinearMapAt hx u)⟩
  refine ⟨τ.baseSet, A, τ.open_baseSet, FiberBundle.mem_baseSet_trivializationAt' x₀, ?_,
    fun x hx ↦ ⟨fun v ↦ ?_, ?_⟩⟩
  · rw [continuousOn_clm_apply]
    intro y
    have h1 : ContinuousOn (fun x : M ↦ (⟨x, τ.symm x (φ y)⟩ : TangentBundle I M)) τ.baseSet :=
      τ.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, mem_univ _⟩
    have h2 : Continuous fun p : TangentBundle 𝓘(ℝ, V) V ↦ (p.2 : V) :=
      continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous
    refine ((h2.comp (hf.continuous_tangentMap le_rfl)).comp_continuousOn h1).congr fun x hx ↦ ?_
    exact (hA x y).trans (congrArg (fun u : TangentSpace I x ↦ mfderiv I 𝓘(ℝ, V) f x u)
      (τ.symmL_apply hx (φ y)))
  · refine (mem_normalSpace_iff_forall_inner f x v).trans ?_
    rw [Submodule.mem_orthogonal]
    constructor
    · rintro h _ ⟨y, rfl⟩
      exact h (τ.symmL ℝ x (φ y))
    · intro h u
      obtain ⟨y, rfl⟩ := hsurj x hx u
      exact h _ ⟨y, rfl⟩
  · intro hinj a b hab
    have h1 : τ.symmL ℝ x (φ a) = τ.symmL ℝ x (φ b) :=
      hinj (((hA x a).symm.trans hab).trans (hA x b))
    have h2 := congrArg (τ.continuousLinearMapAt ℝ x) h1
    rw [τ.continuousLinearMapAt_symmL hx, τ.continuousLinearMapAt_symmL hx] at h2
    exact φ.injective h2

variable [FiniteDimensional ℝ V]

/-- The normal bundle of a map `f` of class `C¹` into a Euclidean space `V` is locally trivial
near a point `x₀` at which the differential of `f` is injective: over a neighbourhood of `x₀`,
the orthogonal projection onto the normal space `W` at `x₀`, `(x, v) ↦ (x, P v)`, is a
trivialization that is linear on the fibres. -/
theorem exists_trivialization_normalBundle {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) 1 f) {x₀ : M}
    (hx₀ : Function.Injective (mfderiv I 𝓘(ℝ, V) f x₀)) {W : Submodule ℝ V}
    (hW : ∀ v : V, v ∈ W ↔ v ∈ (normalSpace I 𝓘(ℝ, V) f x₀ : Submodule ℝ V)) :
    ∃ e : Trivialization W (TotalSpace.proj : TotalSpace F' (NormalBundle I 𝓘(ℝ, V) f) → M),
      x₀ ∈ e.baseSet ∧
      (∀ p, e p = (p.proj,
        W.orthogonalProjectionOnto ((OrthogonalComplement.inclusion p).2 : V))) ∧
      ∀ x ∈ e.baseSet, IsLinearMap ℝ fun v : NormalBundle I 𝓘(ℝ, V) f x ↦ (e ⟨x, v⟩).2 := by
  obtain ⟨s, A, hs, hx₀s, hAc, hAs⟩ := exists_continuousOn_range_mfderiv hf x₀
  obtain ⟨u, hu, hx₀u, hus, Ψ, hΨc, hΨ1, hΨ2⟩ :=
    ContinuousLinearMap.exists_continuousOn_orthogonal_range hs hAc hx₀s ((hAs x₀ hx₀s).2 hx₀)
  let N : M → Submodule ℝ V := fun x ↦ normalSpace I 𝓘(ℝ, V) f x
  have hWA : W = (LinearMap.range (A x₀ : EuclideanSpace ℝ (Fin (finrank ℝ E)) →ₗ[ℝ] V))ᗮ :=
    Submodule.ext fun v ↦ (hW v).trans ((hAs x₀ hx₀s).1 v)
  have hWo : Wᗮ = LinearMap.range (A x₀ : EuclideanSpace ℝ (Fin (finrank ℝ E)) →ₗ[ℝ] V) := by
    rw [hWA, Submodule.orthogonal_orthogonal]
  have hΨN : ∀ x ∈ u, ∀ w : V, Ψ x w ∈ N x := fun x hx w ↦
    ((hAs x (hus hx)).1 _).2 (hΨ1 x hx w).1
  have key1 : ∀ x ∈ u, ∀ v ∈ N x, Ψ x (W.orthogonalProjectionOnto v : V) = v := fun x hx v hv ↦
    hΨ2 x hx v (((hAs x (hus hx)).1 v).1 hv) _ (by
      rw [← hWo, ← Submodule.starProjection_apply]
      exact Submodule.sub_starProjection_mem_orthogonal v)
  have key2 : ∀ x ∈ u, ∀ w : W, W.orthogonalProjectionOnto (Ψ x (w : V)) = w := fun x hx w ↦ by
    have h1 : (w : V) - Ψ x (w : V) ∈ Wᗮ := hWo ▸ (hΨ1 x hx (w : V)).2
    have h2 := Submodule.orthogonalProjectionOnto_eq_zero_iff.2 h1
    rw [map_sub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, sub_eq_zero] at h2
    exact h2.symm
  let g : TotalSpace F' (NormalBundle I 𝓘(ℝ, V) f) → M × V := fun p ↦
    (p.proj, (OrthogonalComplement.inclusion p).2)
  obtain ⟨hg, hgr⟩ := isEmbedding_normalBundle_prod (I := I) (F' := F') f hf.continuous
  have hgN : ∀ p : TotalSpace F' (NormalBundle I 𝓘(ℝ, V) f), (g p).2 ∈ N p.proj := fun p ↦
    (hgr ▸ mem_range_self p : g p ∈ {q : M × V | q.2 ∈ (normalSpace I 𝓘(ℝ, V) f q.1 :
      Submodule ℝ V)})
  let inv : M × W → TotalSpace F' (NormalBundle I 𝓘(ℝ, V) f) := fun q ↦
    ⟨q.1, ((N q.1).orthogonalProjectionOnto (Ψ q.1 (q.2 : V)) : normalSpace I 𝓘(ℝ, V) f q.1)⟩
  have hginv : ∀ q : M × W, q.1 ∈ u → g (inv q) = (q.1, Ψ q.1 (q.2 : V)) := fun q hq ↦
    Prod.ext rfl (congrArg Subtype.val
      ((N q.1).orthogonalProjectionOnto_mem_subspace_eq_self ⟨Ψ q.1 (q.2 : V), hΨN q.1 hq _⟩))
  have hproj : Continuous (TotalSpace.proj : TotalSpace F' (NormalBundle I 𝓘(ℝ, V) f) → M) :=
    continuous_fst.comp hg.continuous
  refine ⟨{ toFun := fun p ↦ (p.proj, W.orthogonalProjectionOnto (g p).2)
            invFun := inv
            source := TotalSpace.proj ⁻¹' u
            target := u ×ˢ univ
            map_source' := fun p hp ↦ ⟨hp, mem_univ _⟩
            map_target' := fun q hq ↦ hq.1
            left_inv' := fun p hp ↦ hg.injective
              ((hginv (p.proj, W.orthogonalProjectionOnto (g p).2) hp).trans
                (Prod.ext rfl (key1 p.proj hp (g p).2 (hgN p))))
            right_inv' := fun q hq ↦ Prod.ext rfl
              ((congrArg (fun v : V ↦ W.orthogonalProjectionOnto v)
                (congrArg Prod.snd (hginv q hq.1))).trans (key2 q.1 hq.1 q.2))
            open_source := hu.preimage hproj
            open_target := hu.prod isOpen_univ
            continuousOn_toFun := (hproj.prodMk (W.orthogonalProjectionOnto.continuous.comp
              (continuous_snd.comp hg.continuous))).continuousOn
            continuousOn_invFun :=
              (Topology.IsInducing.continuousOn_iff (f := inv) (g := g) hg.isInducing).2
                (ContinuousOn.congr (f := fun q : M × W ↦ ((q.1, Ψ q.1 (q.2 : V)) : M × V))
                  (continuousOn_fst.prodMk ((hΨc.comp continuousOn_fst fun q hq ↦ hq.1).clm_apply
                    (continuous_subtype_val.comp continuous_snd).continuousOn))
                  fun q hq ↦ hginv q hq.1)
            baseSet := u
            open_baseSet := hu
            source_eq := rfl
            target_eq := rfl
            proj_toFun := fun _ _ ↦ rfl }, hx₀u, fun _ ↦ rfl, fun x _ ↦ ?_⟩
  exact ((W.orthogonalProjectionOnto : V →ₗ[ℝ] W) ∘ₗ (N x).subtype).isLinear

/-- The normal bundle of a map `f` of class `C¹` into a Euclidean space `V` is locally trivial
near a point `x₀` at which the differential of `f` is injective, with fibre `ℝᵏ` for the
codimension `k`: there is a trivialization over a neighbourhood of `x₀` with values in
`M × ℝᵏ` that is linear on the fibres. -/
theorem exists_trivialization_normalBundle_euclideanSpace {f : M → V}
    (hf : ContMDiff I 𝓘(ℝ, V) 1 f) {x₀ : M}
    (hx₀ : Function.Injective (mfderiv I 𝓘(ℝ, V) f x₀)) {k : ℕ}
    (hk : k + finrank ℝ E = finrank ℝ V) :
    ∃ e : Trivialization (EuclideanSpace ℝ (Fin k))
        (TotalSpace.proj : TotalSpace F' (NormalBundle I 𝓘(ℝ, V) f) → M),
      x₀ ∈ e.baseSet ∧
      ∀ x ∈ e.baseSet, IsLinearMap ℝ fun v : NormalBundle I 𝓘(ℝ, V) f x ↦ (e ⟨x, v⟩).2 := by
  let W : Submodule ℝ V := normalSpace I 𝓘(ℝ, V) f x₀
  obtain ⟨s, A, -, hx₀s, -, hAs⟩ := exists_continuousOn_range_mfderiv hf x₀
  have hWA : W = (LinearMap.range (A x₀ : EuclideanSpace ℝ (Fin (finrank ℝ E)) →ₗ[ℝ] V))ᗮ :=
    Submodule.ext (hAs x₀ hx₀s).1
  have h1 := Submodule.finrank_add_finrank_orthogonal
    (LinearMap.range (A x₀ : EuclideanSpace ℝ (Fin (finrank ℝ E)) →ₗ[ℝ] V))
  rw [← hWA, LinearMap.finrank_range_of_inj ((hAs x₀ hx₀s).2 hx₀), finrank_euclideanSpace_fin]
    at h1
  have h2 : finrank ℝ W = finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
    rw [finrank_euclideanSpace_fin]
    omega
  let φ : W ≃L[ℝ] EuclideanSpace ℝ (Fin k) := ContinuousLinearEquiv.ofFinrankEq h2
  obtain ⟨e, he, -, hl⟩ := exists_trivialization_normalBundle (F' := F') hf hx₀
    (W := W) fun _ ↦ Iff.rfl
  exact ⟨e.transFiberHomeomorph φ.toHomeomorph, he, fun x hx ↦
    ⟨fun a b ↦ (congrArg φ ((hl x hx).map_add a b)).trans (map_add φ _ _),
      fun c a ↦ (congrArg φ ((hl x hx).map_smul c a)).trans (map_smul φ c _)⟩⟩

/-- The normal bundle of an immersion of class `C¹` into a Euclidean space is a vector bundle
with fibre `ℝᵏ`, `k` the codimension: with the topologies of the normal spaces and of the total
space it has the structure of a fibre bundle whose trivializations are linear on the fibres and
have continuous coordinate changes. -/
theorem exists_vectorBundle_normalBundle {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) 1 f)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) f x)) {k : ℕ}
    (hk : k + finrank ℝ E = finrank ℝ V) :
    ∃ _ : FiberBundle (EuclideanSpace ℝ (Fin k)) (NormalBundle I 𝓘(ℝ, V) f),
      VectorBundle ℝ (EuclideanSpace ℝ (Fin k)) (NormalBundle I 𝓘(ℝ, V) f) := by
  refine exists_vectorBundle_of_trivialization
    (fun x ↦ isInducing_totalSpaceMk_normalBundle f hf.continuous x) fun x ↦ ?_
  obtain ⟨e, he, hl⟩ := exists_trivialization_normalBundle_euclideanSpace
    (F' := EuclideanSpace ℝ (Fin k)) hf (hinj x) hk
  exact ⟨e, he, ⟨hl⟩⟩

end Manifold
