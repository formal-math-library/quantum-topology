/-
Positive coordinates along a component of a decomposing surface and in interior balls.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.NoncriticalFunction
import Canon.Lemmas.Manifold.PositiveCompletion
import Canon.Lemmas.Sutured.Decomposition.Outer.NormalPart
import Canon.Lemmas.Sutured.GeneratorSpinc.BallChart

/-!
# Coordinates along a decomposing surface

Along a component with boundary of a decomposing surface there are positive coordinates whose
first entry is the part along the normal: the second one comes from a function without critical
points on the component.  A curve through an interior point of the surface moves along the normal
with the normal part of its velocity.

## Main results

* `Sutured.DecomposingSurface.exists_surfaceCoordinates`: the coordinates.
* `Sutured.DecomposingSurface.hasDerivAt_level`: the speed along the normal.
* `Sutured.BalancedDiagram.IsInteriorBall.exists_isPositiveCoordinates`: coordinates in a ball.
-/

open Set Filter Bundle Manifold Module Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace DecomposingSurface

variable (S : DecomposingSurface γ)

/-- The covector field on the product neighbourhood given by the differential of a function of
the product. -/
private def tubeCovector (ρ : M → S.Surface × ℝ) (G : S.Surface × ℝ → ℝ) (q : M) :
    TangentSpace (𝓡∂ 3) q →L[ℝ] ℝ :=
  (show E2 × ℝ →L[ℝ] ℝ from mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) G (ρ q)).comp
    (show E3 →L[ℝ] E2 × ℝ from (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (ρ q)).inverse)

private theorem continuousOn_tubeCovector {ρ : M → S.Surface × ℝ}
    (hρ : ContinuousOn ρ (range S.tube)) (hρt : ∀ q ∈ range S.tube, S.tube (ρ q) = q)
    {G : S.Surface × ℝ → ℝ} (hG : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 1 G) :
    ContinuousOn (fun p : TangentBundle (𝓡∂ 3) M => S.tubeCovector ρ G p.1 p.2)
      (TotalSpace.proj ⁻¹' range S.tube) := by
  have hp : Continuous (TotalSpace.proj : TangentBundle (𝓡∂ 3) M → M) :=
    FiberBundle.continuous_proj E3 (TangentSpace (𝓡∂ 3))
  have h := Manifold.continuousOn_inverse_mfderiv (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 3)
    (f := S.tube) (γ := fun p : TangentBundle (𝓡∂ 3) M => ρ p.1)
    (σ := fun p : TangentBundle (𝓡∂ 3) M => (p.2 : E3)) (s := TotalSpace.proj ⁻¹' range S.tube)
    (fun a _ => (S.isDecomposingTube.1.contMDiffAt).of_le (by simp))
    (fun a _ => S.isInvertible_mfderiv_tube _)
    (hρ.comp hp.continuousOn fun p hp => hp)
    (continuousOn_id.congr fun p hp => TotalSpace.ext (hρt p.1 hp) (heq_of_eq rfl))
  exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.snd.comp_continuousOn
    ((hG.continuous_tangentMap le_rfl).comp_continuousOn h)

/-- **Coordinates along a component.**  Near a component with boundary of the surface the
product neighbourhood has an inverse `ρ` and there are positive coordinates whose first entry is,
along the component, the part along the normal. -/
theorem exists_surfaceCoordinates {x₀ : S.Surface}
    (hb : (connectedComponent x₀ ∩ (𝓡∂ 2).boundary S.Surface).Nonempty) :
    ∃ (N : Set M) (ρ : M → S.Surface × ℝ) (L : ∀ q : M, TangentSpace (𝓡∂ 3) q →L[ℝ] Fin 3 → ℝ),
      Manifold.IsPositiveCoordinates finrank_euclideanSpace_fin o N L ∧ ContinuousOn ρ N ∧
        (∀ p, ρ (S.tube p) = p) ∧
        (∀ q ∈ N, S.tube (ρ q) = q ∧ (ρ q).1 ∈ connectedComponent x₀) ∧
        ∀ x ∈ connectedComponent x₀,
          S.tube (x, 0) ∈ N ∧ ∀ v, L (S.tube (x, 0)) v 0 = S.normalPart x v := by
  have : Nonempty (S.Surface × ℝ) := ⟨(x₀, 0)⟩
  have he := S.isDecomposingTube.2.1
  have : T2Space S.Surface :=
    (he.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).t2Space
  have : LocallyConnectedSpace S.Surface :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _
  obtain ⟨F, hF, hFne⟩ := Manifold.exists_contMDiff_regular_component (S := S.Surface) hb
  let ρ : M → S.Surface × ℝ := invFun S.tube
  have hρl : ∀ p, ρ (S.tube p) = p := leftInverse_invFun he.injective
  have hρt : ∀ q ∈ range S.tube, S.tube (ρ q) = q := fun q hq => invFun_eq hq
  have hρ : ContinuousOn ρ (range S.tube) := by
    rintro _ ⟨p, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, hρl, ← he.map_nhds_eq p, tendsto_map'_iff]
    exact tendsto_id.congr fun y => (hρl y).symm
  set U : Set M := S.tube '' (connectedComponent x₀ ×ˢ univ)
  have hU : IsOpen U := he.isOpenMap _ (isOpen_connectedComponent.prod isOpen_univ)
  have hUr : U ⊆ range S.tube := image_subset_range _ _
  set K : Set M := (fun x => S.tube (x, 0)) '' connectedComponent x₀
  have hK : IsCompact K := isClosed_connectedComponent.isCompact.image
    (he.continuous.comp (continuous_id.prodMk continuous_const))
  have hKU : K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(x, 0), ⟨hx, mem_univ _⟩, rfl⟩
  have hF1 : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 1 (F ∘ Prod.fst : S.Surface × ℝ → ℝ) :=
    (hF.of_le (by simp)).comp contMDiff_fst
  have hind : ∀ q ∈ K, Surjective fun v =>
      (S.tubeCovector ρ Prod.snd q v, S.tubeCovector ρ (F ∘ Prod.fst) q v) := by
    rintro _ ⟨x, hx, rfl⟩ ⟨r, s⟩
    let dF : E2 →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F x
    obtain ⟨u, hu⟩ : ∃ u, dF u ≠ 0 :=
      not_forall.1 fun h => hFne x hx (ContinuousLinearMap.ext h)
    refine ⟨mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, 0) (((s / dF u) • u, r) : E2 × ℝ), ?_⟩
    have hv : ∀ a : E2 × ℝ, (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, 0)).inverse
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, 0) a) = a :=
      fun a => (S.isInvertible_mfderiv_tube _).inverse_apply_eq.2 rfl
    refine Prod.ext ?_ ?_
    · show (show E2 × ℝ →L[ℝ] ℝ from mfderiv _ _ Prod.snd (ρ (S.tube (x, 0)))) _ = r
      rw [hρl, mfderiv_snd]
      exact congrArg Prod.snd (hv _)
    · show (show E2 × ℝ →L[ℝ] ℝ from mfderiv _ _ (F ∘ Prod.fst) (ρ (S.tube (x, 0)))) _ = s
      rw [hρl, mfderiv_comp (x, (0 : ℝ)) ((hF x).mdifferentiableAt (by simp))
        mdifferentiableAt_fst, mfderiv_fst]
      refine (congrArg (fun a : E2 × ℝ => dF a.1) (hv _)).trans ?_
      simp [hu]
  obtain ⟨N, L, hKN, hNU, hL, hLab⟩ := exists_isPositiveCoordinates_of_pair
    (hE := finrank_euclideanSpace_fin) (o := o) hU hK hKU
    ((S.continuousOn_tubeCovector hρ hρt contMDiff_snd).mono (preimage_mono hUr))
    ((S.continuousOn_tubeCovector hρ hρt hF1).mono (preimage_mono hUr)) hind
  refine ⟨N, ρ, L, hL, hρ.mono (hNU.trans hUr), hρl, fun q hq => ⟨hρt q (hUr (hNU hq)), ?_⟩,
    fun x hx => ⟨hKN ⟨x, hx, rfl⟩, fun v => ?_⟩⟩
  · obtain ⟨p, hp, rfl⟩ := hNU hq
    rw [hρl]
    exact hp.1
  · rw [(hLab _ v).1]
    show (show E2 × ℝ →L[ℝ] ℝ from mfderiv _ _ Prod.snd (ρ (S.tube (x, 0)))) _ = _
    rw [hρl, mfderiv_snd]
    rfl

variable {S}

/-- A curve that passes an interior point of the surface moves along the normal with the normal
part of its velocity. -/
theorem hasDerivAt_level {ρ : M → S.Surface × ℝ} (hρ : ∀ p, ρ (S.tube p) = p) {c : ℝ → M}
    {t : ℝ} {x : S.Surface} (hx : x ∈ (𝓡∂ 2).interior S.Surface) (hct : c t = S.tube (x, 0))
    {w : TangentSpace (𝓡∂ 3) (S.tube (x, 0))}
    (hc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (show E3 from w))) :
    HasDerivAt (fun s => (ρ (c s)).2) (S.normalPart x w) t := by
  have hi : ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).IsInteriorPoint (x, (0 : ℝ)) := by
    show (x, (0 : ℝ)) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).interior (S.Surface × ℝ)
    rw [ModelWithCorners.interior_prod]
    exact ⟨hx, BoundarylessManifold.isInteriorPoint⟩
  obtain ⟨Φ, hxΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp) hi
    (Eventually.of_forall fun y => S.isDecomposingTube.1.contMDiffAt)
    (S.isDecomposingTube.2.2.1 _)
  have hct' : c t ∈ Φ.target := by
    rw [hct, hΦ hxΦ]
    exact Φ.map_source' hxΦ
  have hev : ∀ᶠ s in 𝓝 t, ρ (c s) = Φ.symm (c s) := by
    filter_upwards [hc.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds hct')] with s hs
    have h1 : S.tube (Φ.symm (c s)) = c s :=
      (hΦ (Φ.map_target' hs)).trans (Φ.right_inv' hs)
    calc ρ (c s) = ρ (S.tube (Φ.symm (c s))) := by rw [h1]
      _ = Φ.symm (c s) := hρ _
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun s => ρ (c s)) t := by
    refine (MDifferentiableAt.comp t ?_ hc.mdifferentiableAt).congr_of_eventuallyEq hev
    exact (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hct')).mdifferentiableAt
      (by simp)
  have hback : (fun s => S.tube (ρ (c s))) =ᶠ[𝓝 t] c := by
    filter_upwards [hev, hc.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds hct')]
      with s hs hs'
    rw [hs]
    exact (hΦ (Φ.map_target' hs')).trans (Φ.right_inv' hs')
  have hp : ρ (c t) = (x, 0) := by rw [hct, hρ]
  let u : E2 × ℝ := mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun s => ρ (c s)) t (1 : ℝ)
  have hu : mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, 0) u = w := by
    have h := DFunLike.congr_fun (mfderiv_comp (g := S.tube) t
      ((S.isDecomposingTube.1 _).mdifferentiableAt (by simp)) hd) (1 : ℝ)
    rw [show S.tube ∘ (fun s => ρ (c s)) = fun s => S.tube (ρ (c s)) from rfl,
      hback.mfderiv_eq, hc.mfderiv, hp] at h
    refine Eq.trans h.symm ?_
    exact one_smul ℝ _
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => (ρ (c s)).2) t
      ((ContinuousLinearMap.snd ℝ E2 ℝ).comp
        (mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun s => ρ (c s)) t)) :=
    (hasMFDerivAt_snd (ρ (c t))).comp t hd.hasMFDerivAt
  refine hasDerivAt_iff_hasFDerivAt.2
    ((hasMFDerivAt_iff_hasFDerivAt.1 h2).congr_fderiv (ContinuousLinearMap.ext_ring ?_))
  show u.2 = (1 : ℝ) • S.normalPart x w
  rw [one_smul, ← hu, S.normalPart_mfderiv]

end DecomposingSurface

omit [CompactSpace M] [T2Space M] in
/-- Near a connected subset of an interior ball there are positive coordinates. -/
theorem BalancedDiagram.IsInteriorBall.exists_isPositiveCoordinates {B : Set M}
    (hB : BalancedDiagram.IsInteriorBall B) {R : Set M} (hR : IsPreconnected R) (hRB : R ⊆ B) :
    ∃ (V : Set M) (L : ∀ q : M, TangentSpace (𝓡∂ 3) q →L[ℝ] Fin 3 → ℝ),
      R ⊆ V ∧ Manifold.IsPositiveCoordinates finrank_euclideanSpace_fin o V L := by
  obtain ⟨Φ, c, r, -, hsub, rfl⟩ := hB.exists_flat
  have hsrc : R ⊆ Φ.source := fun q hq => by
    obtain ⟨z, hz, rfl⟩ := hRB hq
    exact Φ.map_target' (hsub hz)
  let e : E3 →L[ℝ] Fin 3 → ℝ := (EuclideanSpace.equiv (Fin 3) ℝ : E3 →L[ℝ] Fin 3 → ℝ)
  exact Manifold.exists_isPositiveCoordinates_of_isPreconnected Φ.open_source
    (D := fun q => e.comp (show E3 →L[ℝ] E3 from mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ q))
    (e.continuous.comp_continuousOn (Manifold.continuousOn_mfderiv_snd Φ.open_source
      (Φ.contMDiffOn.of_le (by simp))))
    hR hsrc fun q hq => ContinuousLinearMap.IsInvertible.comp
      ⟨EuclideanSpace.equiv (Fin 3) ℝ, rfl⟩ (Manifold.isInvertible_mfderiv_flat (hsrc hq))

end Sutured
