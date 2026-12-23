import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.FamilyTangent
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.StructuredSiteComparison
import Canon.Geometry.Manifold.StructuredManifold.SubmersionPullback

/-!
# Submersions of the site of manifolds and surjective differentials

Over the manifolds, a map onto a cartesian space is an object of `FEmb_d` exactly when its
differential is surjective at every point and the dimension drops by `d` wherever the source has
points (`fembObj_manSite_iff`).  The local product decomposition comes from the inverse function
theorem, applied to the map completed by linear coordinates on a kernel of the differential.
-/

open CategoryTheory Limits Topology Set Function Module
open scoped Manifold ContDiff

noncomputable section

namespace StructuredManifoldSite.Sanity

open SmallSmoothManifoldCat.Sanity

/-- A product of local diffeomorphisms is a local diffeomorphism. -/
theorem isLocalDiffeomorph_prodMap
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {M₁ : Type*} [TopologicalSpace M₁]
    [ChartedSpace E₁ M₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {M₂ : Type*} [TopologicalSpace M₂]
    [ChartedSpace E₂ M₂]
    {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] {N₁ : Type*} [TopologicalSpace N₁]
    [ChartedSpace F₁ N₁]
    {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {N₂ : Type*} [TopologicalSpace N₂]
    [ChartedSpace F₂ N₂] {f : M₁ → N₁} {g : M₂ → N₂}
    (hf : _root_.IsLocalDiffeomorph 𝓘(ℝ, E₁) 𝓘(ℝ, F₁) ∞ f)
    (hg : _root_.IsLocalDiffeomorph 𝓘(ℝ, E₂) 𝓘(ℝ, F₂) ∞ g) :
    _root_.IsLocalDiffeomorph (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) (𝓘(ℝ, F₁).prod 𝓘(ℝ, F₂)) ∞
      (Prod.map f g) := by
  rintro ⟨x, y⟩
  obtain ⟨Φ, hx, hΦ⟩ := hf x
  obtain ⟨Ψ, hy, hΨ⟩ := hg y
  exact ⟨{ toPartialEquiv := Φ.toPartialEquiv.prod Ψ.toPartialEquiv
           open_source := Φ.open_source.prod Ψ.open_source
           open_target := Φ.open_target.prod Ψ.open_target
           contMDiffOn_toFun := Φ.contMDiffOn_toFun.prodMap Ψ.contMDiffOn_toFun
           contMDiffOn_invFun := Φ.contMDiffOn_invFun.prodMap Ψ.contMDiffOn_invFun },
    ⟨hx, hy⟩, fun z hz => Prod.ext (hΦ hz.1) (hΨ hz.2)⟩

/-- Manifolds related by a local diffeomorphism at some point have the same dimension. -/
theorem dim_eq_of_isLocalDiffeomorphAt {M : Type*} [TopologicalSpace M] {m n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt (𝓡 m) (𝓡 n) ∞ f x) : m = n := by
  have h : finrank ℝ (EuclideanSpace ℝ (Fin m)) = finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
    (hf.mfderivToContinuousLinearEquiv (by decide)).toLinearEquiv.finrank_eq
  simpa using h

/-- An isomorphism of manifolds is an open embedding. -/
theorem isSmoothOpenEmbedding_hom {M N : SmallSmoothManifoldCat} (e : M ≅ N) :
    Manifold.IsSmoothOpenEmbedding e.hom :=
  (manSite_isOpenEmbedding_iff e.hom).1
    (@StructuredManifoldSite.Sanity.isOpenEmbedding_of_isIso manSite M N e.hom e.isIso_hom)

/-- A Euclidean space coded by real numbers. -/
theorem exists_dim_eq_diffeomorph (n : ℕ) :
    ∃ D : SmallSmoothManifoldCat, D.dim = n ∧
      Nonempty (Diffeomorph (𝓡 D.dim) (𝓡 n) D (EuclideanSpace ℝ (Fin n)) ∞) := by
  have h : Cardinal.mk (EuclideanSpace ℝ (Fin n)) ≤ Cardinal.mk ℝ := by
    rw [Cardinal.mk_congr (EuclideanSpace.equiv (Fin n) ℝ).toEquiv, Cardinal.mk_arrow,
      Cardinal.mk_fin, Cardinal.mk_real, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.power_natCast]
    exact Cardinal.power_nat_le Cardinal.aleph0_le_continuum
  obtain ⟨ι⟩ := h
  exact ⟨ofEmbedding (𝓡 n) n (ContinuousLinearEquiv.refl ℝ _) ι ι.injective, rfl,
    ⟨ofEmbedding.diffeo _ _ _ _ _⟩⟩

/-- The product fan of the coded product, compared with the chosen product. -/
theorem exists_iso_prodObj (D U : SmallSmoothManifoldCat) :
    ∃ e : prodObj D U ≅ (D ⨯ U : SmallSmoothManifoldCat),
      e.hom ≫ prod.snd = (prodFan D U).snd :=
  ⟨(prodFanIsLimit D U).conePointUniqueUpToIso (limit.isLimit (pair D U)),
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ (⟨WalkingPair.right⟩ : Discrete WalkingPair)⟩

/-- An open embedding with non-empty source preserves the dimension. -/
theorem dim_eq_of_isSmoothOpenEmbedding {M N : SmallSmoothManifoldCat} {g : M ⟶ N}
    (hg : Manifold.IsSmoothOpenEmbedding g) (m : M) : M.dim = N.dim :=
  dim_eq_of_isLocalDiffeomorphAt (hg.2 m)

/-- A submersion of manifolds in the sense of the site lowers the dimension by `d`. -/
theorem dim_eq_of_isSubmersion {X Y : SmallSmoothManifoldCat} {d : ℕ} {f : X ⟶ Y}
    (hf : IsSubmersion (S := manSite) d f) (x : X) : X.dim = Y.dim + d := by
  obtain ⟨Z, k, ⟨V, l, a, ⟨ha, D, U, b, e, ⟨Δ⟩, -, hb, -⟩, rfl⟩, z, -⟩ :=
    exists_mem_range_of_mem hf x
  obtain ⟨i, -⟩ := exists_iso_prodObj D (manSite.reduction.obj U)
  let v : manSite.reduction.obj V := manSite.reduction.map l z
  let j : manSite.reduction.obj V ≅ prodObj D (manSite.reduction.obj U) := e ≪≫ i.symm
  let w := prodDiffeo D (manSite.reduction.obj U) (j.hom v)
  have h1 : (manSite.reduction.obj V).dim = X.dim :=
    dim_eq_of_isSmoothOpenEmbedding (ha.2) v
  have h2 : (manSite.reduction.obj V).dim = D.dim + (manSite.reduction.obj U).dim :=
    dim_eq_of_isSmoothOpenEmbedding (isSmoothOpenEmbedding_hom j) v
  have h3 : D.dim = d := dim_eq_of_isLocalDiffeomorphAt (Δ.isLocalDiffeomorph w.1)
  have h4 : (manSite.reduction.obj U).dim = Y.dim :=
    dim_eq_of_isSmoothOpenEmbedding hb.2 w.2
  omega

/-- Near a point where the differential is surjective and the dimension drops by `d`, a map of
manifolds is a projection `D × U ⟶ U` followed by an open embedding of `U`. -/
theorem exists_local_model_of_surjective_mfderiv {X Y : SmallSmoothManifoldCat} {d : ℕ}
    (f : X ⟶ Y) (x : X) (hs : Surjective (mfderiv (𝓡 X.dim) (𝓡 Y.dim) f x))
    (hd : X.dim = Y.dim + d) :
    ∃ (D U V : SmallSmoothManifoldCat) (b : U ⟶ Y) (a : V ⟶ X)
      (e : V ≅ (D ⨯ U : SmallSmoothManifoldCat)), D.IsDiffeomorphicEuclidean d ∧
        U.IsDiffeomorphicEuclidean Y.dim ∧ Manifold.IsSmoothOpenEmbedding a ∧
        x ∈ range a ∧ Manifold.IsSmoothOpenEmbedding b ∧ a ≫ f = e.hom ≫ prod.snd ≫ b := by
  -- linear coordinates on the kernel of the differential
  let L : EuclideanSpace ℝ (Fin X.dim) →L[ℝ] EuclideanSpace ℝ (Fin Y.dim) :=
    mfderiv (𝓡 X.dim) (𝓡 Y.dim) f x
  have hL : LinearMap.range L.toLinearMap = ⊤ := LinearMap.range_eq_top.2 hs
  have hker : finrank ℝ (LinearMap.ker L.toLinearMap) = d := by
    have h := L.toLinearMap.finrank_range_add_finrank_ker
    rw [hL, finrank_top] at h
    simp only [finrank_euclideanSpace_fin] at h
    omega
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker L.toLinearMap)
  let κ : LinearMap.ker L.toLinearMap ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hker, finrank_euclideanSpace_fin])
  let P : EuclideanSpace ℝ (Fin X.dim) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (κ.toLinearMap ∘ₗ Submodule.projectionOnto _ _ hC).toContinuousLinearMap
  have hbij : Bijective (L.prod P) := by
    have hinj : Injective (L.prod P) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨hv₁, hv₂⟩ := Prod.ext_iff.1 hv
      have hv' : v ∈ LinearMap.ker L.toLinearMap := hv₁
      have h0 : κ ⟨v, hv'⟩ = 0 := by
        rw [← Submodule.projectionOnto_apply_left hC ⟨v, hv'⟩]
        exact hv₂
      exact congrArg Subtype.val (κ.map_eq_zero_iff.1 h0)
    refine ⟨hinj, ((L.prod P).toLinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1
      hinj⟩
    simp [hd]
  -- the completed map is a local diffeomorphism at the point
  let F : X → Y × EuclideanSpace ℝ (Fin d) := fun y => (f y, P (extChartAt (𝓡 X.dim) x y))
  have hchart : ∀ᶠ y in 𝓝 x,
      ContMDiffAt (𝓡 X.dim) ((𝓡 Y.dim).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) ∞ F y := by
    filter_upwards [chart_source_mem_nhds (EuclideanSpace ℝ (Fin X.dim)) x] with y hy
    exact f.contMDiff.contMDiffAt.prodMk
      (P.contMDiff.contMDiffAt.comp y (contMDiffAt_extChartAt' hy))
  have hP : HasMFDerivAt (𝓡 X.dim) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun y => P (extChartAt (𝓡 X.dim) x y)) x P := by
    have h := (P.hasMFDerivAt (x := extChartAt (𝓡 X.dim) x x)).comp x
      (mdifferentiableAt_extChartAt (I := 𝓡 X.dim) (mem_chart_source _ x)).hasMFDerivAt
    rw [mfderiv_extChartAt_self] at h
    exact h
  have hF : HasMFDerivAt (𝓡 X.dim) ((𝓡 Y.dim).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) F x
      (L.prod P) :=
    ((f.contMDiff.mdifferentiable (by decide) x).hasMFDerivAt).prodMk hP
  obtain ⟨Θ, hxΘ, hΘ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by decide)
    BoundarylessManifold.isInteriorPoint hchart (hF.mfderiv ▸ hbij)
  -- small discs around the two components of the image
  obtain ⟨ψ, hψ, hψi, hψ0⟩ :=
    Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin Y.dim)) (f x)
  let c : EuclideanSpace ℝ (Fin d) := P (extChartAt (𝓡 X.dim) x x)
  have hO : IsOpen ((Prod.map ψ id) ⁻¹' Θ.target) :=
    Θ.open_target.preimage (hψ.contMDiff.continuous.prodMap continuous_id)
  have hmem : (0, c) ∈ (Prod.map ψ id) ⁻¹' Θ.target := by
    have h : Θ x = (ψ 0, c) := by rw [← hΘ hxΘ, hψ0]
    have h2 := Θ.toPartialEquiv.map_source hxΘ
    rw [show Θ.toPartialEquiv x = (ψ 0, c) from h] at h2
    exact h2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO _ hmem
  let β := Manifold.partialDiffeomorphUnivBall (0 : EuclideanSpace ℝ (Fin Y.dim)) hr
  let γ := Manifold.partialDiffeomorphUnivBall c hr
  have hβsrc : ∀ u, u ∈ β.source := fun u => by simp [β, Manifold.partialDiffeomorphUnivBall]
  have hγsrc : ∀ v, v ∈ γ.source := fun v => by simp [γ, Manifold.partialDiffeomorphUnivBall]
  have hβ : ∀ u, β u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin Y.dim)) r := fun u => by
    have h := β.toPartialEquiv.map_source (hβsrc u)
    rwa [show β.toPartialEquiv.target = Metric.ball 0 r from
      OpenPartialHomeomorph.univBall_target _ hr] at h
  have hγ : ∀ v, γ v ∈ Metric.ball c r := fun v => by
    have h := γ.toPartialEquiv.map_source (hγsrc v)
    rwa [show γ.toPartialEquiv.target = Metric.ball c r from
      OpenPartialHomeomorph.univBall_target _ hr] at h
  obtain ⟨U, -, ⟨δU⟩⟩ := exists_dim_eq_diffeomorph Y.dim
  obtain ⟨D, -, ⟨δD⟩⟩ := exists_dim_eq_diffeomorph d
  have hβd : _root_.IsLocalDiffeomorph (𝓡 Y.dim) (𝓡 Y.dim) ∞ β := fun u =>
    β.isLocalDiffeomorphAt _ _ _ (hβsrc u)
  have hbu : _root_.IsLocalDiffeomorph (𝓡 U.dim) (𝓡 Y.dim) ∞ (ψ ∘ β ∘ δU) := fun u =>
    IsLocalDiffeomorphAt.comp
      (hf := IsLocalDiffeomorphAt.comp (hf := δU.isLocalDiffeomorph u) (hg := hβd (δU u)))
      (hg := hψ _)
  have hbv : _root_.IsLocalDiffeomorph (𝓡 D.dim) (𝓡 d) ∞ (γ ∘ δD) := fun v =>
    IsLocalDiffeomorphAt.comp (hf := δD.isLocalDiffeomorph v)
      (hg := γ.isLocalDiffeomorphAt _ _ _ (hγsrc _))
  let b : U ⟶ Y := ⟨ψ ∘ β ∘ δU, hbu.contMDiff⟩
  have hbinj : Injective (ψ ∘ β ∘ δU) := hψi.comp
    (Function.Injective.comp (g := β) (fun u v h => β.toPartialEquiv.injOn (hβsrc u) (hβsrc v) h)
      δU.injective)
  have hb : Manifold.IsSmoothOpenEmbedding b :=
    ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hbu.contMDiff.continuous hbinj
      hbu.isOpenMap, hbu⟩
  -- the inverse of the completed map on the product of the discs
  let q : D × U → Y × EuclideanSpace ℝ (Fin d) := Prod.map (ψ ∘ β ∘ δU) (γ ∘ δD) ∘ Prod.swap
  have hq : ∀ w, q w ∈ Θ.target := fun w => by
    refine hball (a := (β (δU w.2), γ (δD w.1))) ?_
    rw [← ball_prod_same]
    exact ⟨hβ _, hγ _⟩
  have hqd : _root_.IsLocalDiffeomorph ((𝓡 D.dim).prod (𝓡 U.dim))
      ((𝓡 Y.dim).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) ∞ q := fun w =>
    IsLocalDiffeomorphAt.comp
      (hf := (Diffeomorph.prodComm (𝓡 D.dim) (𝓡 U.dim) D U ∞).isLocalDiffeomorph w)
      (hg := isLocalDiffeomorph_prodMap hbu hbv _)
  let g : prodObj D U → X := Θ.symm ∘ q ∘ prodDiffeo D U
  have hgd : _root_.IsLocalDiffeomorph (𝓡 (prodObj D U).dim) (𝓡 X.dim) ∞ g := fun z =>
    IsLocalDiffeomorphAt.comp
      (hf := IsLocalDiffeomorphAt.comp (hf := (prodDiffeo D U).isLocalDiffeomorph z)
        (hg := hqd _))
      (hg := Θ.symm.isLocalDiffeomorphAt _ _ _ (hq _))
  have hqinj : Injective q :=
    (Injective.prodMap hbinj
      (Function.Injective.comp (g := γ)
        (fun u v h => γ.toPartialEquiv.injOn (hγsrc u) (hγsrc v) h) δD.injective)).comp Prod.swap_injective
  have hginj : Injective g := fun z z' h =>
    (prodDiffeo D U).injective (hqinj (Θ.symm.toPartialEquiv.injOn (hq _) (hq _) h))
  let a : prodObj D U ⟶ X := ⟨g, hgd.contMDiff⟩
  have ha : Manifold.IsSmoothOpenEmbedding a :=
    ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hgd.contMDiff.continuous hginj
      hgd.isOpenMap, hgd⟩
  obtain ⟨e, he⟩ := exists_iso_prodObj D U
  refine ⟨D, U, prodObj D U, b, a, e, ⟨δD⟩, ⟨δU⟩, ha,
    ⟨(prodDiffeo D U).symm (δD.symm 0, δU.symm 0), ?_⟩, hb, ?_⟩
  · change Θ.symm (q ((prodDiffeo D U) ((prodDiffeo D U).symm _))) = x
    rw [(prodDiffeo D U).apply_symm_apply]
    have h : q (δD.symm 0, δU.symm 0) = Θ x := by
      rw [← hΘ hxΘ]
      change (ψ (β (δU (δU.symm 0))), γ (δD (δD.symm 0))) = (f x, c)
      rw [δU.apply_symm_apply, δD.apply_symm_apply]
      exact Prod.ext ((congrArg ψ (OpenPartialHomeomorph.univBall_apply_zero _ _)).trans hψ0)
        (OpenPartialHomeomorph.univBall_apply_zero _ _)
    rw [h]
    exact Θ.toPartialEquiv.left_inv hxΘ
  · rw [← Category.assoc, he]
    refine ContMDiffMap.ext fun z => ?_
    change f (g z) = b ((prodDiffeo D U z).2)
    have h1 : g z ∈ Θ.source := Θ.toPartialEquiv.map_target (hq _)
    have h2 : F (g z) = q (prodDiffeo D U z) :=
      (hΘ h1).trans (Θ.toPartialEquiv.right_inv (hq _))
    exact congrArg Prod.fst h2

/-- A map of manifolds with surjective differential everywhere that lowers the dimension by `d`
is a submersion with `d`-dimensional fibres. -/
theorem isSubmersion_of_surjective_mfderiv {X Y : SmallSmoothManifoldCat} {d : ℕ} (f : X ⟶ Y)
    (h : ∀ x, Surjective (mfderiv (𝓡 X.dim) (𝓡 Y.dim) f x) ∧ X.dim = Y.dim + d) :
    IsSubmersion (S := manSite) d f := by
  refine generate_mem_topology (S := manSite) _ (fun _ _ ha => ha.1) fun x => ?_
  obtain ⟨D, U, V, b, a, e, hD, hU, ha, hx, hb, hfac⟩ :=
    exists_local_model_of_surjective_mfderiv f x (h x).1 (h x).2
  exact ⟨V, a, ⟨(manSite_isOpenEmbedding_iff a).2 ha, D, U, b, e, hD, ⟨_, hU⟩,
    (manSite_isOpenEmbedding_iff b).2 hb, hfac⟩, hx⟩

/-- Over the manifolds, the objects of `FEmb_d` are the maps to cartesian spaces with surjective
differential at every point, the dimension of the source being that of the base plus `d`. -/
theorem fembObj_manSite_iff {X Y : SmallSmoothManifoldCat} {d : ℕ} (f : X ⟶ Y) :
    manSite.fembObj d (Arrow.mk f) ↔
      (∀ x, Surjective (mfderiv (𝓡 X.dim) (𝓡 Y.dim) f x) ∧ X.dim = Y.dim + d) ∧
        SmallSmoothManifoldCat.IsCartesian (𝟭 _) Y := by
  constructor
  · intro h
    exact ⟨fun x => ⟨Manifold.StructuredSite.FEmb.surjective_mfderiv_proj
      (toFamily (S := manSite) ⟨Arrow.mk f, h⟩) x, dim_eq_of_isSubmersion h.1 x⟩, h.2⟩
  · exact fun h => ⟨isSubmersion_of_surjective_mfderiv f h.1, h.2⟩

end StructuredManifoldSite.Sanity

end
