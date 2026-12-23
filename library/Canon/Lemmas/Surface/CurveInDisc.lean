/-
Curves off a closed subset of a surface that lie in open discs.
-/
import Canon.Lemmas.Checks.Virtual.CurveCapping
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutExistence
import Canon.Lemmas.FurtherTheory.OddTheory.SurfaceHomology.Basic
import Canon.Lemmas.Manifold.DiscNonseparating
import Canon.Lemmas.Manifold.DiscTheoremSphere
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Manifold.MoveBall
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Skein.ChebyshevFrobenius.BandCollapse
import Canon.Lemmas.Surface.FirstCohomologyRank
import Canon.Lemmas.Surface.SmoothClassification
import Canon.Lemmas.Topology.SuperlevelComponent

/-!
# Curves in discs

Let `K` be a closed subset of a closed surface that meets every component, such that one of the
sides of each simple closed curve off `K` has no point of `K`.  We show that each simple closed
curve off `K` then lies in an open disc off `K`.

The surface is cut along the curve and capped.  The component with the side off `K` is a sphere:
otherwise it has a curve off the cap that does not separate it, and both sides of this curve, in the
first surface, have points of `K`.

## Main results

* `Surface.exists_range_eq_connectedComponentIn`: a side without points of `K` is an open disc.
* `Surface.exists_disc_of_isLoop`: curves lie in discs.
-/

open Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

/-- A map moves a simple closed curve to a simple closed curve if it is injective on the curve and a
local diffeomorphism along it. -/
theorem Skein.KCF.IsLoop.comp {E E' H H' S T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S]
    [ChartedSpace H S] [TopologicalSpace T] [ChartedSpace H' T] [BoundarylessManifold J T]
    {γ : ℝ → S} (hγ : Skein.KCF.IsLoop I γ) {f : S → T}
    (hf : ∀ t, IsLocalDiffeomorphAt I J ∞ f (γ t)) (hi : InjOn f (range γ)) :
    Skein.KCF.IsLoop J (f ∘ γ) where
  contMDiff t := (hf t).contMDiffAt.comp t (hγ.contMDiff t)
  periodic t := congrArg f (hγ.periodic t)
  mfderiv_ne_zero t h := hγ.mfderiv_ne_zero t <| ContinuousLinearMap.ext fun v => by
    rw [mfderiv_comp t ((hf t).contMDiffAt.mdifferentiableAt (by simp))
      ((hγ.contMDiff t).mdifferentiableAt (by simp))] at h
    exact ((hf t).mfderivToContinuousLinearEquiv (by simp)).injective
      ((DFunLike.congr_fun h v).trans (map_zero _).symm)
  eq_add_int t t' h := hγ.eq_add_int t t' (hi (mem_range_self t) (mem_range_self t') h)
  isInteriorPoint _ := BoundarylessManifold.isInteriorPoint

namespace Surface

private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- On a sphere the complement of a closed disc is an open disc. -/
theorem exists_range_eq_compl_image_closedBall {D : E₂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hD : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ D) (hi : Injective D) :
    ∃ Θ : E₂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ Θ ∧ Injective Θ ∧ range Θ = (D '' closedBall 0 1)ᶜ := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 + 1))
  let v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨g, -, hg, -⟩ := Manifold.exists_diffeomorph_sphere_eqOn_ball hD hi
    (Manifold.isLocalDiffeomorph_sphereBall (n := 2) v) (Manifold.injective_sphereBall v)
  let b : PartialDiffeomorph (𝓡 2) (𝓡 2) E₂ E₂ ∞ :=
    { OpenPartialHomeomorph.univUnitBall (E := E₂) with
      contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
      contMDiffOn_invFun := OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn }
  have hb : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ b := fun x =>
    b.isLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (mem_univ x)
  have hbi : Injective b := fun x y h =>
    OpenPartialHomeomorph.univUnitBall.injOn (mem_univ x) (mem_univ y) h
  have hbr : range b = ball 0 1 := by
    rw [← image_univ]
    exact OpenPartialHomeomorph.univUnitBall.image_source_eq_target
  refine ⟨g.symm ∘ Manifold.sphereBall' (n := 2) v ∘ b, fun x => ?_,
    g.symm.injective.comp ((Manifold.injective_sphereBall' v).comp hbi), ?_⟩
  · exact ((hb x).comp _ _ (Manifold.isLocalDiffeomorph_sphereBall' v (b x))).comp _ _
      (g.symm.isLocalDiffeomorph _)
  · have hnorm : ∀ x : E₂, ‖EuclideanGeometry.inversion 0 1 x‖ = ‖x‖⁻¹ := fun x => by
      simpa using EuclideanGeometry.dist_inversion_center (0 : E₂) x 1
    have hcompl : Manifold.sphereBall' (n := 2) v '' ball 0 1 =
        (Manifold.sphereBall (n := 2) v '' closedBall 0 1)ᶜ := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩ ⟨x, hx, h⟩
        rw [mem_ball_zero_iff] at hw
        rw [mem_closedBall_zero_iff] at hx
        rcases eq_or_ne x 0 with rfl | h0
        · rw [Manifold.sphereBall_zero] at h
          exact (Manifold.range_sphereBall' (n := 2) v).subset ⟨w, rfl⟩ h.symm
        · rw [Manifold.sphereBall_eq_sphereBall'_inversion v h0] at h
          rw [← Manifold.injective_sphereBall' v h, hnorm] at hw
          exact hw.not_ge ((one_le_inv₀ (norm_pos_iff.2 h0)).2 hx)
      · intro hy
        obtain ⟨w, rfl⟩ : y ∈ range (Manifold.sphereBall' (n := 2) v) := by
          rw [Manifold.range_sphereBall']
          rintro rfl
          exact hy ⟨0, mem_closedBall_self zero_le_one, Manifold.sphereBall_zero v⟩
        refine ⟨w, mem_ball_zero_iff.2 (lt_of_not_ge fun hw => hy ?_), rfl⟩
        have h0 : EuclideanGeometry.inversion 0 1 w ≠ 0 := fun h => by
          have := hnorm w
          rw [h, norm_zero, eq_comm, inv_eq_zero] at this
          linarith
        refine ⟨EuclideanGeometry.inversion 0 1 w, ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, hnorm]
          exact inv_le_one_of_one_le₀ hw
        · rw [Manifold.sphereBall_eq_sphereBall'_inversion v h0,
            EuclideanGeometry.inversion_inversion _ one_ne_zero]
    rw [range_comp, range_comp, hbr, hcompl, ← image_congr hg]
    show g.symm '' ((fun x => g (D x)) '' closedBall 0 1)ᶜ = _
    refine (image_compl_eq g.symm.bijective).trans ?_
    rw [image_image]
    simp

/-- On a closed surface of positive genus some curve off a given closed disc does not separate. -/
theorem exists_isLoop_isPreconnected_compl (M : BordismB.ClosedOrientedManifold 2) {g : ℕ}
    (hg : IsOfType M.carrier g 0 0) (h0 : g ≠ 0) {D : E₂ → M.carrier}
    (hD : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ D) (hi : Injective D) :
    ∃ δ : ℝ → M.carrier, Skein.KCF.IsLoop (𝓡 2) δ ∧ Disjoint (range δ) (D '' closedBall 0 1) ∧
      IsPreconnected (range δ)ᶜ := by
  have := hg.connectedSpace
  obtain ⟨f, hf⟩ : ∃ f : C(M.carrier, Circle),
      ¬∃ θ : C(M.carrier, ℝ), ∀ x, Circle.exp (θ x) = f x := by
    by_contra! h
    have : Subsingleton (Bruschlinsky.H1 M.carrier) := subsingleton_of_forall_eq 0 fun a => by
      obtain ⟨u, rfl⟩ := Bruschlinsky.cls_surjective a
      obtain ⟨θ, hθ⟩ := h u
      exact Bruschlinsky.cls_eq_zero_iff.2 ⟨θ, fun x => (hθ x).symm⟩
    have := hg.finrank_H1.2.2 rfl
    rw [Module.finrank_zero_of_subsingleton] at this
    omega
  obtain ⟨γ, hγ, hc⟩ :=
    FarTopology.ConformalBlocks.exists_nonseparating_curve f hf (finite_singleton (D 0))
  obtain ⟨h, -, hh⟩ := Manifold.exists_diffeomorph_mapsTo_ball hD hi
    γ.isCompact_range.isClosed.isOpen_compl ⟨D 0, fun h => hγ h rfl, mem_range_self 0⟩
  have hγl : Skein.KCF.IsLoop (𝓡 2) γ.toFun := ⟨γ.contMDiff_toFun, γ.periodic,
    fun t h => γ.immersion t (DFunLike.congr_fun h 1), γ.injective_mod,
    fun _ => BoundarylessManifold.isInteriorPoint⟩
  refine ⟨h.symm ∘ γ.toFun, hγl.comp (fun t => h.symm.isLocalDiffeomorph _) h.symm.injective.injOn,
    ?_, ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨v, hv, hvt⟩
    exact hh hv ⟨t, by simp [hvt]⟩
  · have e : h.symm '' γ.rangeᶜ = (h.symm '' range γ.toFun)ᶜ := image_compl_eq h.symm.bijective
    exact range_comp h.symm γ.toFun ▸ e ▸ hc.image _ h.symm.continuous.continuousOn

/-- A closed disc does not separate a connected open set that contains it. -/
theorem isPreconnected_sdiff_of_disc {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace E₂ S] {W : Set S} (hWo : IsOpen W) (hW : IsPreconnected W) {D : E₂ → S}
    (hD : Continuous D) (hi : Injective D)
    (h : D '' closedBall 0 1 ⊆ W ∨ Disjoint W (D '' closedBall 0 1)) :
    IsPreconnected (W \ D '' closedBall 0 1) := by
  rcases h with h | h
  · let κ : ℂ ≃ₗᵢ[ℝ] E₂ := Complex.orthonormalBasisOneI.repr
    let _ : ChartedSpace ℂ E₂ :=
      κ.symm.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace rfl
    let _ : ChartedSpace ℂ S := ChartedSpace.comp ℂ E₂ S
    have e : (D ∘ κ) '' closedBall 0 1 = D '' closedBall 0 1 := by
      rw [image_comp, κ.image_closedBall, map_zero]
    rw [← e] at h ⊢
    exact Manifold.isPreconnected_sdiff_image_closedBall hWo hW
      (hD.comp κ.continuous).continuousOn (hi.comp κ.injective).injOn h
  · rwa [h.sdiff_eq_left]

section Side

variable (X : BordismB.ClosedOrientedManifold 2) {K : Set X.carrier}
  (hK : ∀ Z : Set X.carrier, IsClopen Z → Z.Nonempty → (Z ∩ K).Nonempty)
  (hcut : ∀ δ : ℝ → X.carrier, Skein.KCF.IsLoop (𝓡 2) δ → Disjoint (range δ) K →
    ∃ x ∉ range δ, Disjoint (connectedComponentIn (range δ)ᶜ x) K)
include hK hcut

/-- Let `K` meet every component of a surface, and let each curve off `K` have a side off `K`. Then
that side is an open disc. -/
theorem exists_range_eq_connectedComponentIn {γ : ℝ → X.carrier} (hγ : Skein.KCF.IsLoop (𝓡 2) γ)
    (hγK : Disjoint (range γ) K) {x : X.carrier} (hx : x ∉ range γ)
    (hxK : Disjoint (connectedComponentIn (range γ)ᶜ x) K) :
    ∃ Θ : E₂ → X.carrier, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ Θ ∧ Injective Θ ∧
      range Θ = connectedComponentIn (range γ)ᶜ x := by
  have := ChartedSpace.locallyConnectedSpace E₂ X.carrier
  obtain ⟨A, g, D, hgs, -, hDl, hDi, hgt⟩ := Checks.VerticalCut.exists_capped X hγ
  have := ChartedSpace.locallyConnectedSpace E₂ A.carrier
  set U := connectedComponentIn (range γ)ᶜ x
  set C := connectedComponent (g x)
  have hgsc : ContinuousOn g.symm g.target := g.symm.contMDiffOn.continuousOn
  have hgc : ContinuousOn g g.source := g.contMDiffOn.continuousOn
  have hxs : x ∈ g.source := hgs ▸ hx
  have hDc : ∀ k, Continuous (D k) := fun k => (hDl k).contMDiff.continuous
  have hDki : ∀ k, Injective (D k) := fun k v w h =>
    (Prod.ext_iff.1 (hDi (a₁ := (k, v)) (a₂ := (k, w)) h)).2
  have hdisj : Disjoint (D false '' closedBall 0 1) (D true '' closedBall 0 1) := by
    rw [disjoint_left]
    rintro _ ⟨v, -, rfl⟩ ⟨w, -, h⟩
    exact absurd (Prod.ext_iff.1 (hDi (a₁ := (true, w)) (a₂ := (false, v)) h)).1 (by simp)
  have hcase : ∀ k, D k '' closedBall 0 1 ⊆ C ∨ Disjoint C (D k '' closedBall 0 1) := fun k => by
    by_contra! h
    obtain ⟨y, hy, hyD⟩ := not_disjoint_iff.1 h.2
    exact h.1 ((((convex_closedBall (0 : E₂) 1).isPreconnected.image _
      (hDc k).continuousOn).subset_connectedComponent hyD).trans_eq (connectedComponent_eq hy).symm)
  -- the side in the capped surface
  have hCt : C ∩ g.target = (C \ D false '' closedBall 0 1) \ D true '' closedBall 0 1 := by
    rw [hgt, compl_union, sdiff_eq, sdiff_eq, inter_assoc]
  have hV : IsPreconnected (C ∩ g.target) := by
    rw [hCt]
    refine isPreconnected_sdiff_of_disc (isOpen_connectedComponent.sdiff
      ((isCompact_closedBall _ _).image (hDc _)).isClosed)
      (isPreconnected_sdiff_of_disc isOpen_connectedComponent isPreconnected_connectedComponent
        (hDc _) (hDki _) (hcase _)) (hDc _) (hDki _) ((hcase true).imp (fun h => ?_) fun h => ?_)
    · exact subset_sdiff.2 ⟨h, hdisj.symm⟩
    · exact h.mono_left sdiff_subset
  have hU : U = g.symm '' (C ∩ g.target) := by
    refine Subset.antisymm (fun y hy => ?_) ?_
    · have hys : y ∈ g.source := hgs ▸ connectedComponentIn_subset _ _ hy
      refine ⟨g y, ⟨?_, g.map_source hys⟩, g.left_inv hys⟩
      exact (isPreconnected_connectedComponentIn.image g (hgc.mono (hgs ▸
        connectedComponentIn_subset _ _))).subset_connectedComponent
          (mem_image_of_mem g (mem_connectedComponentIn hx)) (mem_image_of_mem g hy)
    · refine (hV.image g.symm (hgsc.mono inter_subset_right)).subset_connectedComponentIn
        ⟨g x, ⟨mem_connectedComponent, g.map_source hxs⟩, g.left_inv hxs⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hgs ▸ g.symm.map_source hy.2
  have hUo : IsOpen U := hγ.isCompact_range.isClosed.isOpen_compl.connectedComponentIn
  have hempty : ∀ Z : Set X.carrier, IsClopen Z → x ∈ Z → Z ⊆ U ∪ range γ → False := by
    intro Z hZ hxZ hsub
    obtain ⟨z, hz, hzK⟩ := hK Z hZ ⟨x, hxZ⟩
    exact (hsub hz).elim (fun h => disjoint_left.1 hxK h hzK) fun h => disjoint_left.1 hγK h hzK
  -- the side has one of the two discs
  obtain ⟨k, hkC, hkC'⟩ :
      ∃ k, D k '' closedBall 0 1 ⊆ C ∧ Disjoint C (D (!k) '' closedBall 0 1) := by
    by_contra! h
    rcases hcase false with h₀ | h₀
    · have h₁ := (hcase true).resolve_right (h false h₀)
      have hsub : Cᶜ ⊆ g.target := by
        rw [hgt]
        exact compl_subset_compl.2 (union_subset h₀ h₁)
      have hT : IsClopen (g.symm '' Cᶜ) :=
        ⟨(isOpen_connectedComponent.isClosed_compl.isCompact.image_of_continuousOn
          (hgsc.mono hsub)).isClosed, g.toOpenPartialHomeomorph.symm.isOpen_image_of_subset_source
            isClosed_connectedComponent.isOpen_compl hsub⟩
      refine hempty _ hT.compl ?_ fun z hz => ?_
      · rintro ⟨c, hc, rfl⟩
        exact hc ((g.right_inv (hsub hc)).symm ▸ mem_connectedComponent)
      · refine or_iff_not_imp_right.2 fun hzγ => ?_
        have hzs : z ∈ g.source := hgs ▸ hzγ
        exact hU ▸ ⟨g z, ⟨not_not.1 fun hzC => hz ⟨g z, hzC, g.left_inv hzs⟩, g.map_source hzs⟩,
          g.left_inv hzs⟩
    · have h₁ := (hcase true).resolve_left fun h₁ => h true h₁ h₀
      refine hempty U ⟨?_, hUo⟩ (mem_connectedComponentIn hx) subset_union_left
      have hsub : C ⊆ g.target := by
        rw [hgt]
        exact subset_compl_iff_disjoint_right.2 (h₀.union_right h₁)
      rw [hU, inter_eq_left.2 hsub]
      exact (isClosed_connectedComponent.isCompact.image_of_continuousOn (hgsc.mono hsub)).isClosed
  have hCk : C ∩ g.target = C \ D k '' closedBall 0 1 := by
    rw [hCt]
    cases k
    · exact (hkC'.mono_left sdiff_subset).sdiff_eq_left
    · exact congrArg (· \ _) hkC'.sdiff_eq_left
  -- the component as a closed surface, with the disc in it
  let O : TopologicalSpace.Opens A.carrier := ⟨C, isOpen_connectedComponent⟩
  have : CompactSpace O := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace O := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  let o := A.orientation.restrictOpens O
  have hDC : ∀ v, D k v ∈ O := by
    have h0 : D k 0 ∈ C := hkC ⟨0, mem_closedBall_self zero_le_one, rfl⟩
    intro v
    rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_mk, show C = _ from connectedComponent_eq h0]
    exact (isPreconnected_range (hDc k)).subset_connectedComponent (mem_range_self 0)
      (mem_range_self v)
  let D' : E₂ → O := fun v => ⟨D k v, hDC v⟩
  have hD' : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ D' :=
    Manifold.isLocalDiffeomorph_codRestrict_opens (hDl k) O hDC
  have hD'i : Injective D' := fun v w h => hDki k (congrArg Subtype.val h)
  have hmem : ∀ z : O, z ∉ D' '' closedBall 0 1 → z.1 ∈ C ∩ g.target := fun z hz => by
    rw [hCk]
    exact ⟨z.2, fun ⟨v, hv, h⟩ => hz ⟨v, hv, Subtype.ext h⟩⟩
  have hgl : ∀ z : O, z ∉ D' '' closedBall 0 1 →
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (fun z : O => g.symm z.1) z := fun z hz =>
    (Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 2) (n := ∞) O z).comp _ _
      (g.symm.isLocalDiffeomorphAt _ _ _ (hmem z hz).2)
  have hgi : InjOn (fun z : O => g.symm z.1) (D' '' closedBall 0 1)ᶜ := fun z hz w hw h =>
    Subtype.ext (g.symm.injOn (hmem z hz).2 (hmem w hw).2 h)
  have hgU : (fun z : O => g.symm z.1) '' (D' '' closedBall 0 1)ᶜ = U := by
    rw [hU]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hmem z hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z, hz.1⟩, ?_, rfl⟩
      rintro ⟨v, hv, h⟩
      exact (hCk.subset hz).2 ⟨v, hv, congrArg Subtype.val h⟩
  obtain ⟨n, hn⟩ := FurtherTheory.OddTheory.exists_isOfType_connectedComponent A (g x)
  rcases eq_or_ne n 0 with rfl | hn0
  · -- the component is a sphere
    have hs : IsOfType (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 0 0 :=
      isOfType_of_homeomorph_standard (Homeomorph.setCongr standard_zero_eq_sphere.symm)
    obtain ⟨e, -⟩ := exists_diffeomorph_of_isOfType o (Manifold.sphereOrientation 2) hn hs
    obtain ⟨Θ, hΘ, hΘi, hΘr⟩ := exists_range_eq_compl_image_closedBall (D := e ∘ D')
      (fun v => (hD' v).comp _ _ (e.isLocalDiffeomorph _)) (e.injective.comp hD'i)
    have hΘD : range (e.symm ∘ Θ) = (D' '' closedBall 0 1)ᶜ := by
      rw [range_comp, hΘr]
      refine (image_compl_eq e.symm.bijective).trans ?_
      simp [image_image]
    have hΘm : ∀ v, e.symm (Θ v) ∉ D' '' closedBall 0 1 := fun v => hΘD.subset (mem_range_self v)
    refine ⟨fun v => g.symm (e.symm (Θ v)).1, fun v =>
      ((hΘ v).comp _ _ (e.symm.isLocalDiffeomorph _)).comp _ _ (hgl _ (hΘm v)),
      fun v w h => hΘi (e.symm.injective (hgi (hΘm v) (hΘm w) h)), ?_⟩
    rw [← hgU, ← hΘD, ← range_comp]
    rfl
  · -- otherwise some curve in the side does not separate
    exfalso
    obtain ⟨δ, hδ, hδD, hδc⟩ := exists_isLoop_isPreconnected_compl
      { carrier := O, orientation := o } hn hn0 hD' hD'i
    have hδD' : ∀ t, δ t ∉ D' '' closedBall 0 1 := fun t =>
      disjoint_left.1 hδD (mem_range_self t)
    set G : O → X.carrier := fun z => g.symm z.1
    have hδ' : Skein.KCF.IsLoop (𝓡 2) (G ∘ δ) := hδ.comp (fun t => hgl _ (hδD' t))
      (hgi.mono (range_subset_iff.2 hδD'))
    have hδU : range (G ∘ δ) ⊆ U := by
      rw [range_comp, ← hgU]
      exact image_mono (range_subset_iff.2 hδD')
    obtain ⟨y, hy, hyK⟩ := hcut _ hδ' (hxK.mono_left hδU)
    set T := connectedComponentIn (range (G ∘ δ))ᶜ y
    have hTo : IsOpen T := hδ'.isCompact_range.isClosed.isOpen_compl.connectedComponentIn
    have hTc : closure T ∩ (range (G ∘ δ))ᶜ ⊆ T := closure_connectedComponentIn_inter_subset
    have hUδ : IsPreconnected (U \ range (G ∘ δ)) := by
      have h := (isPreconnected_sdiff_of_disc hδ.isCompact_range.isClosed.isOpen_compl hδc
        hD'.contMDiff.continuous hD'i (.inl (subset_compl_iff_disjoint_left.2 hδD))).image G
          fun z hz => (hgl z hz.2).contMDiffAt.continuousAt.continuousWithinAt
      convert h using 1
      ext z
      constructor
      · rintro ⟨hzU, hz⟩
        obtain ⟨w, hw, rfl⟩ := hgU.symm.subset hzU
        exact ⟨w, ⟨fun ⟨t, ht⟩ => hz ⟨t, congrArg G ht⟩, hw⟩, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨hgU.subset ⟨w, hw.2, rfl⟩, fun ⟨t, ht⟩ => hw.1 ⟨t, hgi (hδD' t) hw.2 ht⟩⟩
    by_cases hTU : (T ∩ U).Nonempty
    · obtain ⟨w, hwT, hwU⟩ := hTU
      have hsub : U \ range (G ∘ δ) ⊆ T := (hUδ.subset_connectedComponentIn
        ⟨hwU, connectedComponentIn_subset _ _ hwT⟩ fun _ h => h.2).trans_eq
          (connectedComponentIn_eq hwT).symm
      have hTz : ∀ z ∈ closure T, z ∈ T ∪ U := fun z hz => by
        by_cases hzδ : z ∈ range (G ∘ δ)
        · exact .inr (hδU hzδ)
        · exact .inl (hTc ⟨hz, hzδ⟩)
      obtain ⟨z, hz, hzK⟩ := hK (T ∪ U) ⟨isClosed_of_closure_subset fun z hz => by
        rw [closure_union] at hz
        refine hz.elim (hTz z) fun hz => ?_
        by_cases hzδ : z ∈ range (G ∘ δ)
        · exact .inr (hδU hzδ)
        · refine hTz z (closure_mono ?_
            (hδ'.isCompact_range.isClosed.isOpen_compl.inter_closure ⟨hzδ, hz⟩))
          exact fun v hv => hsub ⟨hv.2, hv.1⟩, hTo.union hUo⟩ ⟨w, .inl hwT⟩
      exact hz.elim (fun h => disjoint_left.1 hyK h hzK) fun h => disjoint_left.1 hxK h hzK
    · have hTU' : Disjoint (closure T) U :=
        (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hTU)).closure_left hUo
      obtain ⟨z, hz, hzK⟩ := hK T ⟨isClosed_of_closure_subset fun z hz =>
        hTc ⟨hz, fun h => disjoint_left.1 hTU' hz (hδU h)⟩, hTo⟩ ⟨y, mem_connectedComponentIn hy⟩
      exact disjoint_left.1 hyK hz hzK

/-- **Curves in discs.** Let the closed set `K` meet every component of a surface, and let each
curve off `K` have a side off `K`.  Then each curve off `K` lies in an open disc off `K`. -/
theorem exists_disc_of_isLoop (hKc : IsClosed K) {γ : ℝ → X.carrier}
    (hγ : Skein.KCF.IsLoop (𝓡 2) γ) (hγK : Disjoint (range γ) K) :
    ∃ Θ : E₂ → X.carrier, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ Θ ∧ Injective Θ ∧
      range γ ⊆ range Θ ∧ Disjoint (range Θ) K := by
  have := ChartedSpace.locallyConnectedSpace E₂ X.carrier
  obtain ⟨e, he, hper, hinj, hbij, -, hcore, heK⟩ := exists_openBand_subset
    finrank_euclideanSpace_fin X.orientation hKc.isOpen_compl hγ
      (subset_compl_iff_disjoint_right.2 hγK)
  obtain ⟨x, hx, hxK⟩ := hcut γ hγ hγK
  set U := connectedComponentIn (range γ)ᶜ x
  have hUo : IsOpen U := hγ.isCompact_range.isClosed.isOpen_compl.connectedComponentIn
  have hel : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e := fun p =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun q => he q) (hbij p)
  have heo : IsOpenMap e := hel.isOpenMap
  -- the side contains a half of the band
  obtain ⟨s, hs, hsU⟩ : ∃ s : ℝ, s * s = 1 ∧ e '' {q | 0 < s * q.2} ⊆ U := by
    obtain ⟨y, hy, hyU⟩ : ∃ y ∈ closure U, y ∉ U := by
      by_contra! h
      obtain ⟨z, hz, hzK⟩ := hK U ⟨isClosed_of_closure_subset h, hUo⟩
        ⟨x, mem_connectedComponentIn hx⟩
      exact disjoint_left.1 hxK hz hzK
    obtain ⟨t, rfl⟩ : y ∈ range γ := by
      by_contra h
      exact hyU (closure_connectedComponentIn_inter_subset ⟨hy, h⟩)
    obtain ⟨_, ⟨p, -, rfl⟩, hp⟩ := mem_closure_iff.1 hy _ (heo _ isOpen_univ)
      ⟨(t, 0), mem_univ _, hcore t⟩
    have hp0 : p.2 ≠ 0 := fun h => connectedComponentIn_subset _ _ hp
      ⟨p.1, (hcore p.1).symm.trans (by rw [← h])⟩
    have key : ∀ s : ℝ, s ≠ 0 → 0 < s * p.2 → e '' {q | 0 < s * q.2} ⊆ U := fun s hs h => by
      have hc : IsPreconnected {q : ℝ × ℝ | 0 < s * q.2} :=
        (convex_halfSpace_gt ((s • LinearMap.snd ℝ ℝ ℝ).isLinear) 0).isPreconnected
      refine ((hc.image e he.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem e h) ?_).trans_eq (connectedComponentIn_eq hp).symm
      rintro _ ⟨q, hq, rfl⟩ ⟨t', ht'⟩
      rw [← hcore, eq_comm] at ht'
      rw [mem_ofPred_eq, (hinj _ _ ht').1, mul_zero] at hq
      exact hq.false
    rcases lt_or_gt_of_ne hp0 with h | h
    · exact ⟨-1, by norm_num, key _ (by norm_num) (by linarith)⟩
    · exact ⟨1, by norm_num, key _ one_ne_zero (by linarith)⟩
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  -- the parallel curve on the other side
  set c : ℝ → X.carrier := fun t => e (t, -s)
  have hc : Skein.KCF.IsLoop (𝓡 2) c := by
    refine ⟨he.comp (contDiff_id.prodMk contDiff_const).contMDiff, fun t => hper t (-s),
      fun t h => ?_, fun t t' h => (hinj _ _ h).2, fun _ => BoundarylessManifold.isInteriorPoint⟩
    have hd : HasDerivAt (fun t : ℝ => (t, -s)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (-s))
    rw [show c = e ∘ fun t => (t, -s) from rfl, mfderiv_comp t ((he _).mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv] at h
    have h1 : deriv (fun t : ℝ => (t, -s)) t = 0 :=
      (hbij (t, -s)).1 ((DFunLike.congr_fun h (1 : ℝ)).trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.fst (hd.deriv.symm.trans h1))
  have hcK : Disjoint (range c) K :=
    subset_compl_iff_disjoint_right.1 ((range_comp_subset_range _ e).trans heK)
  have hγc : range γ ⊆ (range c)ᶜ := by
    rintro _ ⟨t, rfl⟩ ⟨t', h⟩
    rw [← hcore] at h
    exact hs0 (neg_eq_zero.1 (hinj _ _ h).1)
  have hmem : range γ ⊆ connectedComponentIn (range c)ᶜ (γ 0) :=
    (isPreconnected_range hγ.contMDiff.continuous).subset_connectedComponentIn
      (mem_range_self 0) hγc
  have hW : connectedComponentIn (range c)ᶜ (γ 0) ⊆ U ∪ e '' {q | -1 < s * q.2} := by
    set Z := (fun p : ℝ × ℝ => e (p.1, s * p.2)) '' (Icc 0 1 ×ˢ Icc (-1) 0)
    have hZ : IsClosed Z := ((isCompact_Icc.prod isCompact_Icc).image
      (he.continuous.comp (by fun_prop))).isClosed
    have hUZ : U ∪ e '' {q | -1 < s * q.2} ⊆ U ∪ Z := by
      refine union_subset subset_union_left ?_
      rintro _ ⟨q, hq, rfl⟩
      rcases lt_or_ge 0 (s * q.2) with h | h
      · exact .inl (hsU ⟨q, h, rfl⟩)
      · obtain ⟨r, hr, hqr⟩ := Function.Periodic.exists_mem_Ico₀
          (f := fun t => e (t, q.2)) (fun t => hper t q.2) one_pos q.1
        exact .inr ⟨(r, s * q.2), ⟨Ico_subset_Icc_self hr, hq.le, h⟩, by
          simp only [← mul_assoc, hs, one_mul, ← hqr]⟩
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      (hUo.union (heo _ (isOpen_lt continuous_const (by fun_prop))))
      ⟨γ 0, hmem (mem_range_self 0), .inr ⟨(0, 0), by simp, hcore 0⟩⟩ fun z hz => ?_
    have h1 := closure_mono hUZ hz.1
    rw [closure_union, hZ.closure_eq] at h1
    rcases h1 with h1 | ⟨p, hp, rfl⟩
    · refine or_iff_not_imp_left.2 fun hzU => ?_
      obtain ⟨t, rfl⟩ : z ∈ range γ := by
        by_contra h
        exact hzU (closure_connectedComponentIn_inter_subset ⟨h1, h⟩)
      exact ⟨(t, 0), by simp, hcore t⟩
    · refine .inr ⟨_, show -1 < s * (s * p.2) from lt_of_le_of_ne ?_ fun h => ?_, rfl⟩
      · simpa only [← mul_assoc, hs, one_mul] using hp.2.1
      · simp only [← mul_assoc, hs, one_mul] at h
        exact connectedComponentIn_subset _ _ hz.2 ⟨p.1, by simp [c, ← h]⟩
  obtain ⟨Θ, hΘ, hΘi, hΘr⟩ := exists_range_eq_connectedComponentIn X hK hcut hc hcK
    (hγc (mem_range_self 0)) ((hxK.union_left (subset_compl_iff_disjoint_right.1
      ((image_subset_range _ _).trans heK))).mono_left hW)
  exact ⟨Θ, hΘ, hΘi, hΘr ▸ hmem, hΘr ▸ (hxK.union_left (subset_compl_iff_disjoint_right.1
      ((image_subset_range _ _).trans heK))).mono_left hW⟩

end Side

end Surface
