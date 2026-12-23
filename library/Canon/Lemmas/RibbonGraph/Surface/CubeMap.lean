/-
Maps of a thickened surface supported inside an embedded cube.
-/
import Canon.Lemmas.RibbonGraph.Surface.CubeBoundary
import Canon.Lemmas.RibbonGraph.Surface.SpaceMap
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Maps supported inside an embedded cube

Let `ε` be an embedded cube in `U × [0, 1]` over a surface. A map `g` of the open unit cube into
itself gives the map `ε ∘ g ∘ ε⁻¹` of the image of the open cube, extended by the identity. For a
smooth family of maps `g` fixed outside a compact subset of the open cube this is a smooth family
of maps of `M × ℝ`, with the differential that the chain rule gives.

## Main definitions

* `RibbonGraphB.cubeMap`: the extended map.

## Main statements

* `RibbonGraphB.IsSurfaceCube.contMDiff_cubeMap`: the family is smooth.
* `RibbonGraphB.IsSurfaceCube.spaceMapDeriv_cubeMap`: its differential.
-/

open CategoryTheory MonoidalCategory Set Function TopologicalSpace
open scoped ContDiff Topology Manifold

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M]

/-- The map `g` of the open unit cube, carried by `ε` to a map of `M × ℝ` that is the identity
off the image of the open cube. -/
def cubeMap (ε : ℝ × ℝ × ℝ → M × ℝ) (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (y : M × ℝ) : M × ℝ :=
  open Classical in
  if h : ∃ x ∈ openCube, ε x = y then ε (g h.choose) else y

omit [TopologicalSpace M] in
/-- Off the image of a set outside which `g` is the identity, the carried map is the identity. -/
theorem cubeMap_eq_self {ε : ℝ × ℝ × ℝ → M × ℝ} {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {L : Set (ℝ × ℝ × ℝ)} (hg : ∀ x ∈ openCube, x ∉ L → g x = x) {y : M × ℝ}
    (hy : y ∉ ε '' L) : cubeMap ε g y = y := by
  unfold cubeMap
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h.choose_spec
    rw [hg _ h1 fun hL => hy ⟨_, hL, h2⟩]
    exact h2
  · rfl

/-- The open unit cube is open. -/
theorem isOpen_openCube' : IsOpen openCube :=
  ((isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_fst.prodMk continuous_snd.fst)).inter
    (isOpen_Ioo.preimage continuous_snd.snd)

variable [ChartedSpace (ℝ × ℝ) M]

omit [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] in
/-- Two differentiable functions of the plane that agree on the unit square have the same
differential there. -/
theorem fderiv_eq_of_eqOn_unitSquare {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (h : EqOn f g unitSquare) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    fderiv ℝ f q = fderiv ℝ g q := by
  have hu : UniqueDiffWithinAt ℝ unitSquare q :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq
  rw [← (hf q).fderivWithin hu, ← (hg q).fderivWithin hu]
  exact fderivWithin_congr h (h hq)

namespace IsSurfaceCube

variable {U : Opens M} {ε : ℝ × ℝ × ℝ → M × ℝ} (hε : IsSurfaceCube U ε)
include hε

/-- An embedded cube is smooth. -/
theorem contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ ε :=
  hε.1.prodMk hε.2.1.contMDiff

/-- On the open cube the carried map is `ε ∘ g`. -/
theorem cubeMap_apply (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) {x : ℝ × ℝ × ℝ} (hx : x ∈ openCube) :
    cubeMap ε g (ε x) = ε (g x) := by
  have h : ∃ x' ∈ openCube, ε x' = ε x := ⟨x, hx, rfl⟩
  unfold cubeMap
  rw [dif_pos h, hε.2.2.1 (openCube_subset_Icc h.choose_spec.1) (openCube_subset_Icc hx)
    h.choose_spec.2]

/-- The carried map of an injective map of the open cube into itself is injective. -/
theorem cubeMap_injective {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hinj : InjOn g openCube)
    (hmaps : MapsTo g openCube openCube) : Injective (cubeMap ε g) := by
  intro y y' h
  have hout : ∀ {z}, z ∉ ε '' openCube → cubeMap ε g z = z := fun hz =>
    cubeMap_eq_self (L := openCube) (fun x hx hx' => absurd hx hx') hz
  by_cases hy : y ∈ ε '' openCube <;> by_cases hy' : y' ∈ ε '' openCube
  · obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨x', hx', rfl⟩ := hy'
    rw [hε.cubeMap_apply g hx, hε.cubeMap_apply g hx'] at h
    rw [hinj hx hx' (hε.2.2.1 (openCube_subset_Icc (hmaps hx))
      (openCube_subset_Icc (hmaps hx')) h)]
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [hε.cubeMap_apply g hx, hout hy'] at h
    exact absurd ⟨g x, hmaps hx, h⟩ hy'
  · obtain ⟨x', hx', rfl⟩ := hy'
    rw [hε.cubeMap_apply g hx', hout hy] at h
    exact absurd ⟨g x', hmaps hx', h.symm⟩ hy
  · rwa [hout hy, hout hy'] at h

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

/-- An embedded cube is a local diffeomorphism at the points of the closed cube. -/
theorem isLocalDiffeomorphAt {x : ℝ × ℝ × ℝ} (hx : x ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ ε x := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hε.contMDiff y) ?_
  set L : ℝ × ℝ × ℝ →L[ℝ] (ℝ × ℝ) × ℝ :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ε x with hL
  set A : ((ℝ × ℝ) × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ := ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ with hA
  have hd : ∀ v, A (L v) = spaceDeriv ε x v := fun v =>
    (spaceDeriv_eq_mfderiv (hε.contMDiff.mdifferentiableAt (by simp)) v).symm
  have hinj : Injective ((A : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ × ℝ).comp L) :=
    injective_of_det3_pos _ (by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hd]
      exact (hε.2.2.2 x hx).2.2)
  have hinjL : Injective L := fun u v h => hinj (by simp [h])
  exact ⟨hinjL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) (by simp)).1 hinjL⟩

/-- The image of the open cube is open. -/
theorem isOpen_image : IsOpen (ε '' openCube) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  have h := hε.isLocalDiffeomorphAt (openCube_subset_Icc hx)
  have hopen : IsOpen (h.localInverse.source ∩ h.localInverse ⁻¹' openCube) :=
    h.contmdiffOn_localInverse.continuousOn.isOpen_inter_preimage h.localInverse_open_source
      isOpen_openCube'
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨h.localInverse_mem_source, ?_⟩)
    fun y hy => ⟨_, hy.2, h.localInverse_right_inv hy.1⟩
  show h.localInverse (ε x) ∈ openCube
  rwa [h.localInverse_left_inv h.localInverse_mem_target]

/-- The image of the open cube lies over the surface at heights inside `(0, 1)`. -/
theorem image_subset : ε '' openCube ⊆ (U : Set M) ×ˢ Ioo (0 : ℝ) 1 := by
  have h : ε '' openCube ⊆ (U : Set M) ×ˢ Icc (0 : ℝ) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(hε.2.2.2 x (openCube_subset_Icc hx)).1, (hε.2.2.2 x (openCube_subset_Icc hx)).2.1⟩
  have := interior_maximal h hε.isOpen_image
  rwa [interior_prod_eq, interior_Icc, U.isOpen.interior_eq] at this

variable {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {L : Set (ℝ × ℝ × ℝ)}
  (hG : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) (hL : IsCompact L) (hLc : L ⊆ openCube)
  (hfix : ∀ t, ∀ x ∈ openCube, x ∉ L → G t x = x)
include hG hL hLc hfix

/-- The carried family is smooth. -/
theorem contMDiff_cubeMap [T2Space M] :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M × ℝ => cubeMap ε (G z.1) z.2) := by
  have hc : IsClosed (ε '' L) := (hL.image hε.contMDiff.continuous).isClosed
  intro z
  by_cases hz : z.2 ∈ ε '' L
  · obtain ⟨x, hx, hzx⟩ := hz
    have h := hε.isLocalDiffeomorphAt (openCube_subset_Icc (hLc hx))
    set O : Set (M × ℝ) := h.localInverse.source ∩ h.localInverse ⁻¹' openCube with hO
    have hOo : IsOpen O :=
      h.contmdiffOn_localInverse.continuousOn.isOpen_inter_preimage h.localInverse_open_source
        isOpen_openCube'
    have hzO : z.2 ∈ O := by
      rw [← hzx]
      refine ⟨h.localInverse_mem_source, ?_⟩
      show h.localInverse (ε x) ∈ openCube
      rw [h.localInverse_left_inv h.localInverse_mem_target]
      exact hLc hx
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ∞
        (fun w : ℝ × M × ℝ => ((w.1, h.localInverse w.2) : ℝ × ℝ × ℝ × ℝ)) (univ ×ˢ O) :=
      contMDiffOn_fst.prodMk_space
        (h.contmdiffOn_localInverse.comp contMDiffOn_snd fun w hw => hw.2.1)
    have h2 := (hε.contMDiff.comp hG.contMDiff).comp_contMDiffOn h1
    have hmem : z ∈ univ ×ˢ O := ⟨mem_univ _, hzO⟩
    refine (h2.contMDiffAt ((isOpen_univ.prod hOo).mem_nhds hmem)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_univ.prod hOo).mem_nhds hmem] with w hw
    show cubeMap ε (G w.1) w.2 = ε (G w.1 (h.localInverse w.2))
    conv_lhs => rw [← h.localInverse_right_inv hw.2.1]
    exact hε.cubeMap_apply _ hw.2.2
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(hc.isOpen_compl.preimage continuous_snd).mem_nhds hz] with w hw
    exact cubeMap_eq_self (hfix w.1) hw

/-- One map of the carried family is smooth. -/
theorem contMDiff_cubeMap_right [T2Space M] (t : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (cubeMap ε (G t)) :=
  (hε.contMDiff_cubeMap hG hL hLc hfix).comp (contMDiff_const.prodMk contMDiff_id)

/-- The differential of a carried map at the image of a point of the open cube. -/
theorem spaceMapDeriv_cubeMap [T2Space M] (t : ℝ) {x : ℝ × ℝ × ℝ} (hx : x ∈ openCube)
    (v : ℝ × ℝ × ℝ) :
    spaceMapDeriv (cubeMap ε (G t)) (ε x) (spaceDeriv ε x v) =
      spaceDeriv ε (G t x) (fderiv ℝ (G t) x v) := by
  have hGt : DifferentiableAt ℝ (G t) x :=
    ((hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)).differentiableAt
  rw [← spaceMapCLM_apply, ← spaceDeriv_comp_space ((hε.contMDiff_cubeMap_right hG hL hLc hfix t).mdifferentiableAt
    (by simp)) (hε.contMDiff.mdifferentiableAt (by simp))]
  have he : (fun y => cubeMap ε (G t) (ε y)) =ᶠ[𝓝 x] fun y => ε (G t y) :=
    Filter.eventually_of_mem (isOpen_openCube'.mem_nhds hx) fun y hy => hε.cubeMap_apply _ hy
  have hd := hε.contMDiff.mdifferentiableAt (n := ∞) (x := G t x) (by simp)
  rw [spaceDeriv_eq_mfderiv (g := fun y => cubeMap ε (G t) (ε y))
    (((hε.contMDiff_cubeMap_right hG hL hLc hfix t).comp hε.contMDiff).mdifferentiableAt
      (by simp)), spaceDeriv_eq_mfderiv hd, he.mfderiv_eq]
  refine congrArg (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ) ?_
  refine (mfderiv_comp_apply (g := ε) (f := G t) x hd hGt.mdifferentiableAt v).trans ?_
  rw [mfderiv_eq_fderiv]
  rfl

/-- The carried maps of maps keeping the orientation keep the orientation. -/
theorem det3_cubeMap_pos [T2Space M] (t : ℝ) (hmaps : MapsTo (G t) openCube openCube)
    (hdet : ∀ x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
      (fderiv ℝ (G t) x (0, 0, 1))) (y : M × ℝ) :
    0 < det3 (spaceMapDeriv (cubeMap ε (G t)) y (1, 0, 0))
      (spaceMapDeriv (cubeMap ε (G t)) y (0, 1, 0))
      (spaceMapDeriv (cubeMap ε (G t)) y (0, 0, 1)) := by
  by_cases hy : y ∈ ε '' openCube
  · obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨D, hsd⟩ : ∃ D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ,
        ∀ v, spaceDeriv ε (G t x) v = D v :=
      ⟨(ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ × ℝ × ℝ).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ε (G t x) :
            (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ),
        fun v => spaceDeriv_eq_mfderiv (hε.contMDiff.mdifferentiableAt (by simp)) v⟩
    have key : ∀ v, spaceMapCLM (cubeMap ε (G t)) (ε x) (spaceDeriv ε x v) =
        spaceDeriv ε (G t x) (fderiv ℝ (G t) x v) := fun v =>
      hε.spaceMapDeriv_cubeMap hG hL hLc hfix t hx v
    have h := det3_map (spaceMapCLM (cubeMap ε (G t)) (ε x)) (spaceDeriv ε x (1, 0, 0))
      (spaceDeriv ε x (0, 1, 0)) (spaceDeriv ε x (0, 0, 1))
    rw [key, key, key, hsd, hsd, hsd,
      det3_map _ (fderiv ℝ (G t) x (1, 0, 0))] at h
    have hp : 0 < det3 (spaceMapCLM (cubeMap ε (G t)) (ε x) (1, 0, 0))
        (spaceMapCLM (cubeMap ε (G t)) (ε x) (0, 1, 0))
        (spaceMapCLM (cubeMap ε (G t)) (ε x) (0, 0, 1)) := by
      refine pos_of_mul_pos_left (lt_of_lt_of_eq (mul_pos ?_ (hdet x)) h)
        (hε.2.2.2 x (openCube_subset_Icc hx)).2.2.le
      rw [← hsd, ← hsd, ← hsd]
      exact (hε.2.2.2 _ (openCube_subset_Icc (hmaps hx))).2.2
    exact hp
  · have hnot : y ∉ ε '' L := fun h => hy (image_mono hLc h)
    have hid : ∀ᶠ z in 𝓝 y, cubeMap ε (G t) z = z := by
      filter_upwards [(hL.image hε.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds hnot]
        with z hz
      exact cubeMap_eq_self (hfix t) hz
    simp only [spaceMapDeriv_of_eventually_eq_id hid]
    norm_num [det3]

end IsSurfaceCube

end RibbonGraphB

end
