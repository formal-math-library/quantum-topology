import Canon.Lemmas.MicrolocalSheaf.Manifold.ClosedEmbedding
import Canon.Lemmas.MicrolocalSheaf.Strata.ClosedSupport
import Canon.Lemmas.MicrolocalSheaf.Strata.Cohomology
import Canon.Lemmas.MicrolocalSheaf.Strata.InverseImages
import Canon.Lemmas.MicrolocalSheaf.Strata.NoCovectors
import Canon.Lemmas.MicrolocalSheaf.Strata.ZeroSection

/-!
# Objects that are constant along a line

Let `F` be a bounded object on `N × ℝ`. If no covector of its micro-support has a component along
the line, its cohomology is constant on the fibres of the projection to `N`. Conversely, if this
holds over the complement of a point `x₀` and the cohomology is locally constant on the line over
`x₀`, it holds over `N`.

## Main results

* `MicrolocalSheaf.isLocallyConstantOn_of_forall_eq`.
* `MicrolocalSheaf.eq_zero_of_isLocallyConstantOn_fibre`.
-/

universe w u

open CategoryTheory Limits Pretriangulated TopologicalSpace Set Topology
open TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

variable {k : Type u} [Field k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type u} [TopologicalSpace N] [ChartedSpace H N]

/-- An object without micro-support along the line has locally constant cohomology on the subsets
of the fibres of the projection. -/
theorem isLocallyConstantOn_of_forall_eq [IsManifold I 1 N]
    {F : SheafDerived k (TopCat.of (N × ℝ))} (hF : HasBoundedStalks F)
    (hτ : ∀ q ∈ microSupport (I.prod 𝓘(ℝ, ℝ)) F, (q.2 : E × ℝ →L[ℝ] ℝ) (0, 1) = 0)
    {S : Set (N × ℝ)} {x₀ : N} (hS : ∀ p ∈ S, p.1 = x₀) (i : ℤ) :
    IsLocallyConstantOn (X := TopCat.of (N × ℝ)) S
      ((DerivedCategory.homologyFunctor _ i).obj F) := by
  obtain ⟨a, b, hab⟩ := hF
  obtain ⟨G, c, hG, ⟨e⟩⟩ := exists_derivedInverseImage_projMap_iso
    (isGE_of_forall_isZero_stalk F fun x i hi => hab x i (Or.inl hi)) hτ
  let f : TopCat.of S ⟶ TopCat.of (N × ℝ) := subspaceInclusion (X := TopCat.of (N × ℝ)) S
  let c₀ : TopCat.of S ⟶ TopCat.of ({x₀} : Set N) :=
    TopCat.ofHom ⟨fun _ ↦ ⟨x₀, rfl⟩, continuous_const⟩
  have hsq : c₀ ≫ subspaceInclusion (X := TopCat.of N) {x₀} = f ≫ projMap N := by
    ext s
    exact (hS s.1 s.2).symm
  have : Subsingleton (TopCat.of ({x₀} : Set N)) := inferInstanceAs (Subsingleton ({x₀} : Set N))
  refine isLocallyConstant_iff.2 fun x ↦ ⟨⊤, trivial, isConstant_pullback (Opens.inclusion' ⊤) ?_⟩
  exact isConstant_of_iso (isConstant_pullback_of_comp c₀ hsq (isConstant_of_subsingleton _))
    ((pullbackCompIso k f (projMap N)).symm.app _ ≪≫
      (TopCat.Sheaf.pullback (ModuleCat.{u} k) f).mapIso
        ((derivedPullbackHomologyIso (projMap N) i G).symm ≪≫
          (DerivedCategory.homologyFunctor _ i).mapIso e))

/-- An object that has no micro-support along the line off the line over a point, and is locally
constant on this line, has no micro-support along the line. -/
theorem eq_zero_of_isLocallyConstantOn_fibre [IsManifold I ∞ N] [T2Space N] (x₀ : N)
    {F : SheafDerived k (TopCat.of (N × ℝ))} (hF : HasBoundedStalks F)
    (hτ : ∀ q ∈ microSupport (I.prod 𝓘(ℝ, ℝ)) F, q.proj.1 ≠ x₀ →
      (q.2 : E × ℝ →L[ℝ] ℝ) (0, 1) = 0)
    (hc : ∀ i : ℤ, IsLocallyConstantOn (X := TopCat.of (N × ℝ)) {p : N × ℝ | p.1 = x₀}
      ((DerivedCategory.homologyFunctor _ i).obj F))
    {q : Manifold.CotangentBundle (I.prod 𝓘(ℝ, ℝ)) (N × ℝ)}
    (hq : q ∈ microSupport (I.prod 𝓘(ℝ, ℝ)) F) : (q.2 : E × ℝ →L[ℝ] ℝ) (0, 1) = 0 := by
  have : IsManifold I 1 N := IsManifold.of_le (n := ∞) (by simp)
  let _ := HasDerivedCategory.standard (ModuleCat.{u} k)
  let N₀ : Opens N := ⟨{x₀}ᶜ, isOpen_compl_singleton⟩
  let j' : TopCat.of N₀ ⟶ TopCat.of N := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hj' : IsSmoothOpenEmbedding I I j' := .subtypeVal N₀
  let j : TopCat.of (N₀ × ℝ) ⟶ TopCat.of (N × ℝ) :=
    TopCat.ofHom ⟨Prod.map Subtype.val id, continuous_subtype_val.prodMap continuous_id⟩
  have hj : IsSmoothOpenEmbedding (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) j := hj'.prodMap .refl
  -- the restriction to the complement comes from the base
  have h₁ : ∀ p ∈ microSupport (I.prod 𝓘(ℝ, ℝ)) ((derivedPullback k j).obj F),
      (p.2 : E × ℝ →L[ℝ] ℝ) (0, 1) = 0 := by
    intro p hp
    rw [hj.microSupport_derivedPullback] at hp
    obtain ⟨q, hq, h₂, h₃⟩ := hp
    have h₄ := hτ q hq (by rw [h₂]; exact p.proj.1.2)
    have h₅ : (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) j p.proj : E × ℝ →L[ℝ] E × ℝ) (0, 1) =
        (0, 1) := by
      have h := mfderiv_prodMap (p := p.proj) (hj'.contMDiff.mdifferentiable one_ne_zero p.proj.1)
        (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ)) (x := p.proj.2))
      have h' := DFunLike.congr_fun h ((0 : E), (1 : ℝ))
      refine h'.trans (Prod.ext ?_ ?_)
      · exact map_zero (mfderiv I I j' p.proj.1 : E →L[ℝ] E)
      · exact DFunLike.congr_fun (mfderiv_id (I := 𝓘(ℝ, ℝ)) (x := p.proj.2)) (1 : ℝ)
    rw [h₃]
    exact (congrArg (q.2 : E × ℝ →L[ℝ] ℝ) h₅).trans h₄
  obtain ⟨a, b, hab⟩ := hF.derivedPullback j
  obtain ⟨G₀, b₀, hG₀, ⟨e₀⟩⟩ := exists_derivedInverseImage_projMap_iso
    (isGE_of_forall_isZero_stalk _ fun x i hi => hab x i (Or.inl hi)) h₁
  obtain ⟨G₁, hG₁, ⟨e₁⟩⟩ := exists_hasStalksIn_extension hj'.isOpenEmbedding G₀
  have hGE : G₁.IsGE b₀ := isGE_of_forall_isZero_stalk _ fun x i hi => by
    by_cases hx : x ∈ range j'
    · obtain ⟨y, rfl⟩ := hx
      have := DerivedCategory.isZero_of_isGE G₀ b₀ i hi
      exact ((moduleStalk k (X := TopCat.of N₀) y).map_isZero
        (((DerivedCategory.homologyFunctor _ i).mapIso e₁).isZero_iff.2 this)).of_iso
          (derivedPullbackHomologyStalkIso j' y i G₁).symm
    · exact ((DerivedCategory.homologyFunctor _ i).map_isZero (hG₁ x hx)).of_iso
        (((moduleStalk k (X := TopCat.of N) x).mapDerivedHomologyIso i).symm.app G₁)
  let E₁ := (derivedPullback k (projMap N)).obj G₁
  have hE₁ : HasStalksIn (range j) E₁ := by
    refine (hG₁.derivedPullback (projMap N)).mono ?_
    rintro ⟨x, t⟩ ⟨y, hy⟩
    exact ⟨(y, t), Prod.ext hy rfl⟩
  let e : (derivedPullback k j).obj E₁ ≅ (derivedPullback k j).obj F :=
    (derivedPullbackSquareIso (R := k) (f := j) (g := projMap N) (f' := projMap N₀) (g' := j')
      rfl).app G₁ ≪≫ (derivedPullback k (projMap N₀)).mapIso e₁ ≪≫ e₀
  obtain ⟨f, hf⟩ := (derivedPullback_map_bijective (G := F) hj.isOpenEmbedding hE₁).2 e.hom
  have hfi : ∀ y, IsIso ((derivedStalk k (j y)).map f) :=
    (isIso_derivedPullback_map_iff f).1 (hf ▸ inferInstance)
  obtain ⟨C, g, δ, hT⟩ := distinguished_cocone_triangle f
  -- the cone lives on the line over the point
  let V := EuclideanSpace ℝ (ULift.{u} (Fin 1))
  let L : V ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp [V])
  let ι : V → N × ℝ := fun v ↦ (x₀, L v)
  have hιL : Function.LeftInverse (fun p : N × ℝ ↦ L.symm p.2) ι := fun v ↦ L.symm_apply_apply v
  have hιc : Continuous fun p : N × ℝ ↦ L.symm p.2 := L.symm.continuous.comp continuous_snd
  have hι : IsClosedEmbedding ι :=
    hιL.isClosedEmbedding hιc (continuous_const.prodMk L.continuous)
  let ι' : TopCat.of V ⟶ TopCat.of (N × ℝ) := TopCat.ofHom ⟨ι, hι.continuous⟩
  have hC : HasStalksIn (range ι') C := fun y hy ↦ by
    have hy' : y ∈ range j := ⟨(⟨y.1, fun h ↦ hy ⟨L.symm y.2, Prod.ext h.symm
      (L.apply_symm_apply _)⟩⟩, y.2), rfl⟩
    obtain ⟨z, rfl⟩ := hy'
    exact (Triangle.isZero₃_iff_isIso₁ _ ((derivedStalk k (j z)).map_distinguished _ hT)).2 (hfi z)
  have hg : IsIso ((derivedPullback k ι').map g) := by
    refine (isIso_derivedPullback_map_iff g).2 fun v ↦ ?_
    refine (Triangle.isZero₁_iff_isIso₂ _ ((derivedStalk k (ι' v)).map_distinguished _ hT)).1
      (hE₁ (ι' v) ?_)
    rintro ⟨z, hz⟩
    exact z.1.2 (congrArg Prod.fst hz)
  have hCc : ∀ p ∈ microSupport 𝓘(ℝ, V) ((derivedPullback k ι').obj C), p.2 = 0 := fun p hp ↦ by
    obtain ⟨i, hi⟩ := exists_mem_microSupport_homology (hF.derivedPullback ι')
      ((microSupport_congr (I := 𝓘(ℝ, V)) (asIso ((derivedPullback k ι').map g))).symm.subset hp)
    have hW : ι' ⁻¹' {p : N × ℝ | p.1 = x₀} = univ := eq_univ_of_forall fun _ ↦ rfl
    exact eq_zero_of_mem_microSupport (hW ▸ isOpen_univ)
      ((TopCat.Sheaf.locallyConstant _ k).prop_of_iso ((TopCat.Sheaf.pullback (ModuleCat.{u} k)
        _).mapIso (derivedPullbackHomologyIso ι' i F).symm) ((hc i).pullback ι')) hi rfl
  have := isIso_derivedClosedUnit (i := ι') hι hC
  rcases microSupport_obj₂_subset (I := I.prod 𝓘(ℝ, ℝ)) hT hq with h | h
  · exact ((mem_microSupport_derivedInverseImage_projMap_iff hGE q).1 h).1
  · have h₂ := (microSupport_congr (I := I.prod 𝓘(ℝ, ℝ))
      (asIso ((derivedClosedAdjunction k (i := ι') hι).unit.app C))).subset h
    have hιs : ContMDiff 𝓘(ℝ, V) (I.prod 𝓘(ℝ, ℝ)) 1 ι :=
      contMDiff_const.prodMk L.toContinuousLinearMap.contMDiff
    have h₃ := (microSupport_derivedClosedPushforward_subset hι hιs hιc hιL
      ((derivedPullback k ι').obj C) h₂).2
    have h₄ := DFunLike.congr_fun (show (q.2 : E × ℝ →L[ℝ] ℝ).comp
      (mfderiv 𝓘(ℝ, V) (I.prod 𝓘(ℝ, ℝ)) ι (L.symm q.proj.2) : V →L[ℝ] E × ℝ) = 0 from
        hCc _ h₃) (L.symm 1)
    have h₅ : (mfderiv 𝓘(ℝ, V) (I.prod 𝓘(ℝ, ℝ)) ι (L.symm q.proj.2) : V →L[ℝ] E × ℝ) (L.symm 1) =
        (0, 1) := by
      have h := mfderiv_prodMk (I := 𝓘(ℝ, V)) (I' := I) (x := L.symm q.proj.2)
        (mdifferentiableAt_const (c := x₀)) (L.toContinuousLinearMap.contMDiff.mdifferentiable
          (n := 1) one_ne_zero _)
      have h' := DFunLike.congr_fun h (L.symm 1)
      refine h'.trans (Prod.ext ?_ ?_)
      · exact DFunLike.congr_fun (mfderiv_const (I' := I) (c := x₀)) (L.symm 1)
      · exact (DFunLike.congr_fun (mfderiv_eq_fderiv.trans L.toContinuousLinearMap.fderiv)
          (L.symm 1)).trans (L.apply_symm_apply 1)
    exact (congrArg (q.2 : E × ℝ →L[ℝ] ℝ) h₅).symm.trans h₄

end MicrolocalSheaf
