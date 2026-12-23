import Canon.Lemmas.MicrolocalSheaf.Assembly.KernelEmbedding
import Canon.Lemmas.MicrolocalSheaf.Geometry.HamiltonianFragmentation
import Canon.Lemmas.MicrolocalSheaf.Manifold.ConstantSheafMicroSupport
import Canon.Lemmas.MicrolocalSheaf.Manifold.Diagonal
import Canon.Lemmas.MicrolocalSheaf.Manifold.TubePropagation

/-!
# Locally bounded quantisations restrict to bounded kernels

Let `K` on `M × (M × J)` be locally bounded, with micro-support in the lifted graph of an isotopy
and the zero section and equal to `k_Δ` at time zero. Over a relatively compact open set `W` of
parameters and an interval `T` of times with compact closure in `J` its stalks vanish off the
compact set swept out by `W`, so its restriction is bounded and is in the class of the kernels.

## Main results

* `MicrolocalSheaf.microClass_kernelInclusion_of_isLocallyBounded`.
* `MicrolocalSheaf.microClass_parameterInclusion_diagonalConstantSheaf`: the same for `k_Δ`.
-/

universe v w u

open CategoryTheory Limits TopologicalSpace Set Topology
open TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

/-- Around two times in an open interval there is a smoothly embedded line in `J` with compact
closure in the interval. -/
theorem exists_lineEmbedding {J T : Opens ℝ} (hTJ : T ≤ J) (hT : (T : Set ℝ).OrdConnected)
    {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    ∃ (ψ : ℝ → J) (C : Set J) (a b : ℝ), IsSmoothOpenEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ψ ∧
      range ψ ⊆ C ∧ IsCompact C ∧ (∀ z ∈ C, (z : ℝ) ∈ T) ∧ (ψ a : ℝ) = s ∧ (ψ b : ℝ) = t := by
  obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 T.2 _ hs
  obtain ⟨η, hη, hηt⟩ := Metric.isOpen_iff.1 T.2 _ ht
  set ε := min δ η / 2 with hεd
  have hε : 0 < ε := by positivity
  have hεδ : ε < δ := by linarith [min_le_left δ η, hεd]
  have hεη : ε < η := by linarith [min_le_right δ η, hεd]
  have hlo : min s t - ε ∈ T := by
    rcases min_choice s t with h | h <;> rw [h]
    · exact hδs (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    · exact hηt (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hhi : max s t + ε ∈ T := by
    rcases max_choice s t with h | h <;> rw [h]
    · exact hδs (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    · exact hηt (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  set c := (min s t + max s t) / 2 with hc
  set r := (max s t - min s t) / 2 + ε with hr
  have hr0 : 0 < r := by linarith [min_le_max (a := s) (b := t)]
  set e := OpenPartialHomeomorph.univBall (E := ℝ) c r
  have het : e.target = Metric.ball c r := OpenPartialHomeomorph.univBall_target _ hr0
  have hes : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hcl : Metric.closedBall c r ⊆ T := by
    rw [Real.closedBall_eq_Icc, show c - r = min s t - ε by ring,
      show c + r = max s t + ε by ring]
    exact hT.out hlo hhi
  have hin : ∀ x, e x ∈ Metric.ball c r := fun x => het ▸ e.map_source (hes ▸ mem_univ x)
  have hmem : ∀ {x : ℝ}, s = x ∨ t = x → x ∈ Metric.ball c r := by
    intro x hx
    rw [Real.ball_eq_Ioo, mem_Ioo, show c - r = min s t - ε by ring,
      show c + r = max s t + ε by ring]
    rcases hx with rfl | rfl
    · constructor <;> linarith [min_le_left s t, le_max_left s t]
    · constructor <;> linarith [min_le_right s t, le_max_right s t]
  let ψ : ℝ → J := fun x => ⟨e x, hTJ (hcl (Metric.ball_subset_closedBall (hin x)))⟩
  have hψc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ψ := fun x =>
    (ContMDiffAt.subtypeVal_comp_iff J ψ x).1
      ((OpenPartialHomeomorph.contDiff_univBall (c := c) (r := r)).contMDiff x)
  refine ⟨ψ, Subtype.val ⁻¹' Metric.closedBall c r, e.symm s, e.symm t,
    ⟨?_, hψc.of_le (by simp), fun _ => ⟨fun z => e.symm z, ?_, fun x => ?_⟩⟩, ?_, ?_,
    fun z hz => hcl hz, e.right_inv (het ▸ hmem (Or.inl rfl)),
    e.right_inv (het ▸ hmem (Or.inr rfl))⟩
  · exact IsOpenEmbedding.of_comp _ J.2.isOpenEmbedding_subtypeVal (e.isOpenEmbedding hes)
  · refine ((OpenPartialHomeomorph.contDiffOn_univBall_symm (c := c) (r := r)).contMDiffOn.comp
      (contMDiff_subtype_val (n := ∞)).contMDiffOn ?_).of_le (by simp)
    rintro _ ⟨x, rfl⟩
    exact hin x
  · exact e.left_inv (hes ▸ mem_univ x)
  · rintro _ ⟨x, rfl⟩
    exact Metric.ball_subset_closedBall (hin x)
  · rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe,
      inter_eq_left.2 (fun z hz => hTJ (hcl hz))]
    exact isCompact_closedBall _ _

/-- The regrouping of the coordinates of a line over a product of two spaces is a diffeomorphism. -/
theorem isSmoothOpenEmbedding_assoc {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] :
    IsSmoothOpenEmbedding 𝓘(ℝ, (V × V') × ℝ) (𝓘(ℝ, V).prod (𝓘(ℝ, V').prod 𝓘(ℝ, ℝ)))
      fun p : (V × V') × ℝ => (p.1.1, p.1.2, p.2) :=
  .of_inverse (h := fun q => ((q.1, q.2.1), q.2.2))
    ((contDiff_fst.comp contDiff_fst).contMDiff.prodMk
      ((contDiff_snd.comp contDiff_fst).contMDiff.prodMk contDiff_snd.contMDiff))
    ((contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)).prodMk_space
      (contMDiff_snd.comp contMDiff_snd))
    (fun _ => rfl) fun _ => rfl

variable {k : Type u} [Ring k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

/-- The kernel of the identity is concentrated in degree zero. -/
theorem isZero_homology_diagonalConstantSheaf {M : Type u} [TopologicalSpace M] {n : ℤ}
    (hn : n ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj (diagonalConstantSheaf k M)) := by
  rcases lt_or_gt_of_ne hn with hn | hn
  · exact DerivedCategory.isZero_of_isGE ((DerivedCategory.singleFunctor _ 0).obj _) 0 n hn
  · exact DerivedCategory.isZero_of_isLE ((DerivedCategory.singleFunctor _ 0).obj _) 0 n hn

/-- The kernel of the identity has no stalks off the diagonal. -/
theorem isZero_stalk_diagonalConstantSheaf {M : Type u} [TopologicalSpace M] [T2Space M]
    {x y : M} (h : x ≠ y) (n : ℤ) :
    IsZero ((moduleStalk k (X := TopCat.of (M × M)) (x, y)).obj
      ((DerivedCategory.homologyFunctor _ n).obj (diagonalConstantSheaf k M))) := by
  by_cases hn : n = 0
  · subst hn
    refine (isZero_pushforward_stalk
      (i := (TopCat.ofHom ⟨fun x => (x, x), by fun_prop⟩ : TopCat.of M ⟶ TopCat.of (M × M)))
      (isClosedEmbedding_diag M) ?_ _).of_iso ((moduleStalk k _).mapIso
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _))
    rintro ⟨z, hz⟩
    exact h ((congrArg Prod.fst hz).symm.trans (congrArg Prod.snd hz))
  · exact (moduleStalk k _).map_isZero (isZero_homology_diagonalConstantSheaf hn)

/-- The kernel of the identity has bounded stalks. -/
theorem hasBoundedStalks_diagonalConstantSheaf (k : Type u) [Ring k]
    [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)] (M : Type u)
    [TopologicalSpace M] : HasBoundedStalks (diagonalConstantSheaf k M) :=
  ⟨0, 0, fun x i hi => (moduleStalk k (X := TopCat.of (M × M)) x).map_isZero
    (isZero_homology_diagonalConstantSheaf (by omega))⟩

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {J : Opens ℝ} {Φ : ℝ → Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M}

omit [T2Space M] in
/-- The points to which the covectors over a compact set are moved at a compact set of times lie in
a compact set. -/
theorem IsHomogeneousHamiltonianIsotopy.exists_compact_trajectory
    (hΦ : IsHomogeneousHamiltonianIsotopy 𝓘(ℝ, E) (J : Set ℝ) Φ) {S : Set ℝ} (hS : IsCompact S)
    (hSJ : S ⊆ J) {C : Set M} (hC : IsCompact C) :
    ∃ C' : Set M, IsCompact C' ∧ C ⊆ C' ∧ ∀ t ∈ S, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E),
      q.proj ∈ C → (Φ t q).proj ∈ C' := by
  obtain ⟨Q, hQ, hQne, hQray⟩ := exists_compact_covectors (E := E) hC
  refine ⟨C ∪ (fun z : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M => (Φ z.1 z.2).proj) '' (S ×ˢ Q),
    hC.union ((hS.prod hQ).image_of_continuousOn ((FiberBundle.continuous_proj _ _).comp_continuousOn
      (hΦ.contMDiffOn.continuousOn.mono (prod_mono hSJ hQne)))), subset_union_left, ?_⟩
  intro t ht q hq hqC
  obtain ⟨c, hc, r, hr, rfl⟩ := hQray q hq hqC
  rw [hΦ.homogeneous t (hSJ ht) c hc r (hQne hr)]
  exact Or.inr ⟨(t, r), ⟨ht, hr⟩, rfl⟩

variable {T : Opens ℝ} {W : Opens M} {K : SheafDerived k (TopCat.of (M × (M × J)))}

/-- Off the swept out set the stalks of a kernel that is `k_Δ` at time zero vanish. -/
theorem isZero_stalk_kernel_of_notMem (hTJ : T ≤ J) (hT : (T : Set ℝ).OrdConnected)
    (hT0 : (0 : ℝ) ∈ T) (h0 : (0 : ℝ) ∈ J) {C : Set M} (hC : IsClosed C) (hWC : (W : Set M) ⊆ C)
    (hswp : ∀ t ∈ T, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E), q.proj ∈ W → (Φ t q).proj ∈ C)
    (hK : IsLocallyBounded K)
    (hss : microSupport (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) K ⊆
      isotopyLagrangian 𝓘(ℝ, E) J Φ ∪ {q | q.2 = 0})
    (e : (derivedPullback k (timeZeroSlice M J h0)).obj K ≅ diagonalConstantSheaf k M)
    {x y : M} {t : J} (hx : x ∉ C) (hy : y ∈ W) (ht : (t : ℝ) ∈ T) (n : ℤ) :
    IsZero ((moduleStalk k (X := TopCat.of (M × (M × J))) (x, y, t)).obj
      ((DerivedCategory.homologyFunctor _ n).obj K)) := by
  obtain ⟨c₁, K₁, hc₁, h₁x, hr₁, hK₁, hK₁C⟩ := exists_ballEmbedding.{v, u} (E := E) x hC.isOpen_compl hx
  obtain ⟨c₂, K₂, hc₂, h₂y, hr₂, hK₂, hK₂W⟩ := exists_ballEmbedding.{v, u} (E := E) y W.2 hy
  obtain ⟨ψ, K₃, a, b, hψ, hr₃, hK₃, hK₃T, hψa, hψb⟩ := exists_lineEmbedding hTJ hT hT0 ht
  let g : (LiftedModel.{v, u} E × LiftedModel.{v, u} E) × ℝ → M × (M × J) :=
    fun p => (c₁ p.1.1, c₂ p.1.2, ψ p.2)
  have hg : IsSmoothOpenEmbedding 𝓘(ℝ, (LiftedModel.{v, u} E × LiftedModel.{v, u} E) × ℝ)
      (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) g :=
    (hc₁.prodMap (hc₂.prodMap hψ)).comp isSmoothOpenEmbedding_assoc
  have key := isZero_stalk_of_tube hg (C := K₁ ×ˢ (K₂ ×ˢ K₃)) (hK₁.prod (hK₂.prod hK₃))
    (by rintro _ ⟨p, rfl⟩; exact ⟨hr₁ ⟨_, rfl⟩, hr₂ ⟨_, rfl⟩, hr₃ ⟨_, rfl⟩⟩) hK ?_
    (v := (0, 0)) (s := a) b ?_ n
  · rw [show g ((0, 0), b) = (x, y, t) from
      Prod.ext h₁x (Prod.ext h₂y (Subtype.ext hψb))] at key
    exact key
  · rintro p ⟨q, hq, hqp, hp⟩
    have hq0 : (q.2 : E × E × ℝ →L[ℝ] ℝ) = 0 := by
      refine (hss hq).resolve_left ?_
      rintro ⟨r, hr, τ, hqΛ, -⟩
      have h := hqΛ.symm.trans hqp
      have e₁ : (Φ τ r).proj = c₁ p.proj.1.1 := congrArg Prod.fst h
      have e₂ : r.proj = c₂ p.proj.1.2 := congrArg (fun z => z.2.1) h
      have e₃ : τ = ψ p.proj.2 := congrArg (fun z => z.2.2) h
      exact hK₁C (hr₁ ⟨p.proj.1.1, rfl⟩) (e₁ ▸ hswp τ (e₃ ▸ hK₃T _ (hr₃ ⟨_, rfl⟩)) r hr
        (e₂ ▸ hK₂W (hr₂ ⟨_, rfl⟩)))
    exact (DFunLike.congr_fun hp _).trans (DFunLike.congr_fun hq0 _)
  · intro i
    have hxy : x ≠ y := fun h => hx (h ▸ hWC hy)
    have h := (isZero_stalk_diagonalConstantSheaf (k := k) hxy i).of_iso
      ((derivedPullbackHomologyStalkIso (timeZeroSlice M J h0) _ i K).symm ≪≫
        (moduleStalk k _).mapIso ((DerivedCategory.homologyFunctor _ i).mapIso e))
    rw [show g ((0, 0), a) = timeZeroSlice M J h0 (x, y) from
      Prod.ext h₁x (Prod.ext h₂y (Subtype.ext hψa))]
    exact h

/-- A locally bounded kernel with micro-support in the lifted graph that is `k_Δ` at time zero
restricts to a bounded kernel with micro-support in the restricted graph over relatively compact
parameters and times. -/
theorem microClass_kernelInclusion_of_isLocallyBounded
    (hΦ : IsHomogeneousHamiltonianIsotopy 𝓘(ℝ, E) (J : Set ℝ) Φ) (h0 : (0 : ℝ) ∈ J)
    {C₀ : Set M} (hC₀ : IsCompact C₀) (hWC₀ : (W : Set M) ⊆ C₀) (hTJ : T ≤ J)
    (hT : (T : Set ℝ).OrdConnected) (hT0 : (0 : ℝ) ∈ T) {S : Set ℝ} (hS : IsCompact S)
    (hTS : (T : Set ℝ) ⊆ S) (hSJ : S ⊆ J) (hK : IsLocallyBounded K)
    (hss : microSupport (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) K ⊆
      isotopyLagrangian 𝓘(ℝ, E) J Φ ∪ {q | q.2 = 0})
    (e : (derivedPullback k (timeZeroSlice M J h0)).obj K ≅ diagonalConstantSheaf k M) :
    microClass (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)))
      (restrictCovectors (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)))
        (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) (kernelInclusion W hTJ)
        (isotopyLagrangian 𝓘(ℝ, E) J Φ))
      ((derivedPullback k (kernelInclusion W hTJ)).obj K) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC, hWC, hswp⟩ := hΦ.exists_compact_trajectory hS hSJ hC₀
    have hS' : IsCompact (Subtype.val ⁻¹' S : Set J) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe,
        inter_eq_left.2 hSJ]
      exact hS
    obtain ⟨U, hU, a, b, hab⟩ := hK.exists_bounds_of_isCompact (hC.prod (hC₀.prod hS'))
    refine ⟨a, b, fun z i hi => IsZero.of_iso ?_ (derivedPullbackHomologyStalkIso _ z i K)⟩
    by_cases hz : z.1 ∈ C
    · exact hab (kernelInclusion W hTJ z) (hU ⟨hz, hWC₀ z.2.1.2, hTS z.2.2.2⟩) i hi
    · exact isZero_stalk_kernel_of_notMem hTJ hT hT0 h0 hC.isClosed (hWC₀.trans hWC)
        (fun t ht q hq hqW => hswp t (hTS ht) q hq (hWC₀ hqW)) hK hss e hz z.2.1.2 z.2.2.2 i
  · rw [(isSmoothOpenEmbedding_kernelInclusion W hTJ).microSupport_derivedPullback,
      ← restrictCovectors_zero (I := 𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)))
        (I' := 𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) (g := kernelInclusion W hTJ),
      ← restrictCovectors_union]
    exact restrictCovectors_mono hss

omit K J Φ T in
/-- The kernel of the identity restricts over open sets of parameters to the class of the conormal
of the diagonal. -/
theorem microClass_parameterInclusion_diagonalConstantSheaf (W : Opens M) :
    microClass (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (conormalDiagonal W)
      ((derivedPullback k (parameterInclusion W)).obj (diagonalConstantSheaf k M)) := by
  refine ⟨HasBoundedStalks.derivedPullback (hasBoundedStalks_diagonalConstantSheaf k M) _, ?_⟩
  rw [(isSmoothOpenEmbedding_parameterInclusion W).microSupport_derivedPullback]
  exact (restrictCovectors_mono
    (microSupport_diagonalConstantSheaf_subset_conormalBundle (E := E) k)).trans
      (restrictCovectors_conormalBundle_diag W)

end MicrolocalSheaf
