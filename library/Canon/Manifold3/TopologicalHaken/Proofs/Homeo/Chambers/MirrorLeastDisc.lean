/-
A mirror surface of least measure has no disc.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.TopManifold.Basic
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.MirrorLeast
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective.Compressing
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.BoundaryCircle
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Collar
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.TorusBoundaryCircle
import Canon.Other.Proofs.Manifold.ThreeManifold.Irreducible

/-!
# Discs in mirror surfaces

A disc component parallel to the boundary is deleted with its product region, the region taking
the label beside it outside.  On the boundary of the region that label is an end of the edge of
the disc, so it lies in the sets.  In an irreducible manifold with π₁-injective boundary the rim
of any disc component bounds a disc in the boundary, and an innermost one gives a component
parallel to the boundary.  So a surface of least measure has no disc.

## Main results

* `LowDimensionalTopology.Chambers.MirrorSurface.exists_lt_of_parallel_disc`: the deletion.
* `LowDimensionalTopology.Chambers.MirrorSurface.IsLeast.isEmpty_disc`: a least surface has no disc.
-/

noncomputable section

open Set Metric Topology Filter
open scoped Manifold ContDiff unitInterval
open Canon (Labelling manifoldBoundary surfaceMeasure IsPi1Injective planeDisc UnitBall)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {x₀ : M} {V : Type*} [MulAction (FundamentalGroup M x₀) V]
  {T : SimpleGraph V} {B : BoundarySets x₀ V}

namespace MirrorSurface

/-- A disc component parallel to the boundary may be deleted. -/
theorem exists_lt_of_parallel_disc [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (S : MirrorSurface T B) {x : M} (hx : x ∈ S.surface)
    (e : planeDisc ≃ₜ connectedComponentIn S.surface x)
    (hpar : Canon.IsBoundaryParallel (connectedComponentIn S.surface x)) :
    ∃ S' : MirrorSurface T B, surfaceMeasure S'.surface < surfaceMeasure S.surface := by
  classical
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hM : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  have hS := S.isSurface
  set C := connectedComponentIn S.surface x with hC
  have hCS : C ⊆ S.surface := connectedComponentIn_subset _ x
  obtain ⟨-, hrest⟩ := hS.isClosed_component x
  have hCo : IsOpen (Subtype.val ⁻¹' C : Set S.surface) := by
    rw [show (Subtype.val ⁻¹' C : Set S.surface) = (Subtype.val ⁻¹' (S.surface \ C))ᶜ by
      ext; simp]
    exact (hrest.preimage continuous_subtype_val).isOpen_compl
  obtain ⟨c, hc, hc₀, hcS⟩ := hS.isTwoSided.exists_collar hCS hCo
  have hCman := (hS.component x).isTopologicalManifoldWithBoundary
  have hCconn : IsConnected C := isConnected_connectedComponentIn_iff.2 hx
  obtain ⟨h, hh, h0, h1, hbd⟩ := hpar
  obtain ⟨hK, hKC, hCK, -⟩ := Canon.nonempty_labelling_of_product hM hS.1 hc hc₀ hcS
    hCman hCconn hh h0 h1 hbd S.label
  set K := range h with hKdef
  have hrim : ∀ p : planeDisc, (e p : M) ∈ manifoldBoundary 3 M ↔ ‖p.1‖ = 1 := fun p => by
    rw [← (hS.component x).mem_boundary_iff (e p), ← Canon.image_manifoldBoundary e,
      e.injective.mem_set_image, Canon.mem_manifoldBoundary_closedBall_iff]
  have hinner : (e ⟨0, by simp⟩ : M) ∉ manifoldBoundary 3 M := fun hb => by
    simpa using (hrim _).1 hb
  -- the region as a ball
  let φ : planeDisc × I ≃ₜ K :=
    (e.prodCongr (Homeomorph.refl I)).trans hh.isEmbedding.toHomeomorph
  have hφ : ∀ p t, (φ (p, t) : M) = h (e p, t) := fun _ _ => rfl
  obtain ⟨Θ, hΘ⟩ := Canon.exists_homeomorph_cylinder_closedBall
  let ψ : UnitBall ≃ₜ K := Θ.symm.trans φ
  have hψ : ∀ p t, (ψ (Θ (p, t)) : M) = h (e p, t) := fun p t => by
    show (φ (Θ.symm (Θ (p, t))) : M) = _
    rw [Θ.symm_apply_apply, hφ]
  have hopen : ∀ v : UnitBall, ‖v.1‖ ≠ 1 → (ψ v : M) ∉ manifoldBoundary 3 M := fun v hv => by
    let F : EuclideanSpace ℝ (Fin 3) → M := fun w =>
      if hw : w ∈ closedBall 0 1 then (ψ ⟨w, hw⟩ : M) else ψ ⟨0, by simp⟩
    have hF : ∀ w : UnitBall, F w = ψ w := fun w => dif_pos w.2
    have hFc : ContinuousOn F (ball 0 1) := by
      refine ContinuousOn.mono ?_ ball_subset_closedBall
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp ψ.continuous).congr fun w => (hF w).symm
    have hFi : InjOn F (ball 0 1) := fun a ha b hb hab => by
      rw [hF ⟨a, ball_subset_closedBall ha⟩, hF ⟨b, ball_subset_closedBall hb⟩] at hab
      exact congrArg Subtype.val (ψ.injective (Subtype.ext hab))
    have h' := (Canon.isOpen_image_and_subset_manifoldInterior hM isOpen_ball hFc hFi).2
      ⟨v.1, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 v.2).lt_of_ne hv), hF v⟩
    exact fun hb => hb h'
  have hint : ¬ C ⊆ interior K := fun hint => by
    have hKo : IsOpen K := by
      rw [show K = K \ C ∪ interior K from subset_antisymm
        (fun y hy => (em (y ∈ C)).elim (fun hyC => Or.inr (hint hyC)) fun hyC => Or.inl ⟨hy, hyC⟩)
        (union_subset sdiff_subset interior_subset)]
      exact hKC.union isOpen_interior
    have hKu : K = univ := IsClopen.eq_univ ⟨hK, hKo⟩ ⟨x, hCK (mem_connectedComponentIn hx)⟩
    let χ : UnitBall ≃ₜ M := ψ.trans ((Homeomorph.setCongr hKu).trans (Homeomorph.Set.univ M))
    refine hinner ?_
    rw [← h0 (e _), ← hψ, ← Canon.image_manifoldBoundary χ]
    exact ⟨_, Canon.mem_manifoldBoundary_closedBall_iff.2 ((hΘ _).2 (Or.inr (Or.inl rfl))), rfl⟩
  have hhC : ∀ u (t : I), h (u, t) ∈ C → t = 0 := fun u t ht =>
    ((Prod.mk.injEq _ _ _ _).mp (hh.injective (h0 ⟨_, ht⟩).symm)).2
  have hcl : C ⊆ closure (K \ C) := fun y hy => by
    have hlim : Tendsto (fun n : ℕ => h (⟨y, hy⟩, projIcc 0 1 zero_le_one (1 / ((n : ℝ) + 1))))
        atTop (𝓝 y) := by
      have hg : Continuous fun r : ℝ => h ((⟨y, hy⟩ : C), projIcc 0 1 zero_le_one r) :=
        hh.continuous.comp (continuous_const.prodMk continuous_projIcc)
      have := (hg.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def, h0, projIcc_left] using this
    refine mem_closure_of_tendsto hlim
      (Eventually.of_forall fun n => ⟨mem_range_self _, fun hn => ?_⟩)
    have hval := congrArg Subtype.val (hhC _ _ hn)
    have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [projIcc_of_mem zero_le_one ⟨hn0.le, by
      rw [div_le_one (by positivity)]; exact le_add_of_nonneg_left n.cast_nonneg⟩] at hval
    exact hn0.ne' hval
  -- the labels of the rest
  have : ContractibleSpace UnitBall :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have hKsc : IsSimplyConnected K := ψ.toHomotopyEquiv.simplyConnectedSpace_iff.1 inferInstance
  have : PathConnectedSpace planeDisc := isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall _ _).isPathConnected (nonempty_closedBall.2 zero_le_one))
  have : PathConnectedSpace C := e.surjective.pathConnectedSpace e.continuous
  have hdrop : ∀ u (t : I), ∃ η : Path (h (u, t)) (u : M),
      ∀ s, η s = h (u, t * unitInterval.symm s) := fun u t =>
    ⟨{ toFun := fun s => h (u, t * unitInterval.symm s)
       continuous_toFun := hh.continuous.comp (by fun_prop)
       source' := by simp
       target' := by simp [h0] }, fun _ => rfl⟩
  obtain ⟨L', hL'⟩ := Canon.exists_labelling_of_region hc hc₀ S.label hK hS.1 hCK hKC hcS hcl hint
    hCconn.isPreconnected
    (fun y hy => by
      obtain ⟨⟨u, t⟩, rfl⟩ := hy
      obtain ⟨η, hη⟩ := hdrop u t
      exact ⟨u, u.2, η, fun s => hη s ▸ mem_range_self _⟩)
    fun a b ha hb ζ hζ => by
      let ζ' : Path a b :=
        (PathConnectedSpace.somePath (⟨a, ha⟩ : C) ⟨b, hb⟩).map continuous_subtype_val
      exact ⟨ζ', fun s => Subtype.coe_prop _, hKsc.path_homotopic (range_subset_iff.2 hζ)
        (range_subset_iff.2 fun s => hCK (Subtype.coe_prop _))⟩
  -- one half of the collar lies outside the region
  have hhalf : ∀ J : Set ℝ, IsPreconnected J → (0 : ℝ) ∉ J →
      c '' (univ ×ˢ J) ⊆ K ∨ c '' (univ ×ˢ J) ⊆ Kᶜ := fun J hJ hJ0 => by
    have : PreconnectedSpace C := Subtype.preconnectedSpace hCconn.isPreconnected
    refine ((isPreconnected_univ.prod hJ).image c hc.continuous.continuousOn
      |>.subset_or_subset hKC hK.isOpen_compl
        (disjoint_left.2 fun y hy hy' => hy' hy.1) ?_).imp_left
        fun h => h.trans sdiff_subset
    rintro _ ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
    by_cases hK' : c (u, t) ∈ K
    · refine Or.inl ⟨hK', fun hC' => hJ0 ?_⟩
      obtain rfl : 0 = t := congrArg Prod.snd (hc.injective (hc₀ ⟨_, hC'⟩))
      exact ht
    · exact Or.inr hK'
  obtain ⟨s, hs, hout⟩ : ∃ s : ℝ, |s| = 1 ∧ ∀ (u : C) (t : ℝ), 0 < s * t → c (u, t) ∉ K := by
    rcases hhalf (Ioi 0) isPreconnected_Ioi (by simp) with hp | hp
    · rcases hhalf (Iio 0) isPreconnected_Iio (by simp) with hn | hn
      · refine absurd (fun y hy => mem_interior.2 ⟨range c, ?_, hc.isOpen_range,
          ⟨_, hc₀ ⟨y, hy⟩⟩⟩) hint
        rintro _ ⟨⟨u, t⟩, rfl⟩
        rcases lt_trichotomy t 0 with ht | rfl | ht
        exacts [hn (mem_image_of_mem c (mk_mem_prod (mem_univ u) ht)), hc₀ u ▸ hCK u.2,
          hp (mem_image_of_mem c (mk_mem_prod (mem_univ u) ht))]
      · exact ⟨-1, by simp, fun u t ht =>
          hn (mem_image_of_mem c (mk_mem_prod (mem_univ u) (show t < 0 by linarith)))⟩
    · exact ⟨1, by simp, fun u t ht =>
        hp (mem_image_of_mem c (mk_mem_prod (mem_univ u) (show 0 < t by linarith)))⟩
  have hsub : K ⊆ (S.surface \ K)ᶜ := fun y hy h => h.2 hy
  -- the label at a rim point
  have hrimmem : ∀ y (hy : y ∈ C) (hb : y ∈ manifoldBoundary 3 M) hy' q,
      L'.toFun y hy' q ∈ B.toFun y hb q := fun y hy hb hy' q => by
    obtain ⟨O, hO, hyO, hnear⟩ := S.near y (hCS hy) q
    have hline : Continuous fun t : ℝ => c (⟨y, hy⟩, t) :=
      hc.continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hO.preimage hline) 0
      (show c (⟨y, hy⟩, 0) ∈ O by rw [hc₀]; exact hyO)
    set t₀ := s * (r / 2) with ht₀
    have hzK : c (⟨y, hy⟩, t₀) ∉ K := hout _ _ (by
      rw [ht₀, ← mul_assoc, ← abs_mul_abs_self s, hs, one_mul, one_mul]
      exact half_pos hr)
    have hzS : c (⟨y, hy⟩, t₀) ∈ S.surfaceᶜ := fun h =>
      hzK (hCK (hcS ⟨mem_range_self _, h⟩))
    let η : Path y (c (⟨y, hy⟩, t₀)) :=
      { toFun := fun t => c (⟨y, hy⟩, t * t₀)
        continuous_toFun := hline.comp (continuous_subtype_val.mul continuous_const)
        source' := by simp [hc₀]
        target' := by simp }
    rw [← L'.map_path y _ hy' (fun h => hzS h.1) q η
      (fun t ht => ht.2 (hCK (hcS ⟨mem_range_self _, ht.1⟩))), hL' _ _ hzS hzK]
    rcases hnear _ hzS η fun t => hball (by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, ht₀, abs_mul, hs, one_mul,
        abs_of_nonneg t.2.1, abs_of_pos (half_pos hr)]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (half_pos hr).le t.2.2) (half_lt_self hr))
      with he | he
    · exact he.symm ▸ (S.edge_mem y (hCS hy) hb q).1
    · exact he.symm ▸ (S.edge_mem y (hCS hy) hb q).2
  -- every boundary point of the region leads to a rim point along the boundary
  have hvert : ∀ u : C, (u : M) ∈ manifoldBoundary 3 M → ∀ t : I,
      JoinedIn (K ∩ manifoldBoundary 3 M) (h (u, t)) u := fun u hu t => by
    obtain ⟨η, hη⟩ := hdrop u t
    exact ⟨η, fun s => hη s ▸
      ⟨mem_range_self _, hbd u (((hS.component x).mem_boundary_iff u).2 hu) _⟩⟩
  let u₀ : C := e ⟨EuclideanSpace.single 0 1, by simp⟩
  have hu₀ : (u₀ : M) ∈ manifoldBoundary 3 M := (hrim _).2 (by simp)
  have hreach : ∀ y ∈ K, y ∈ manifoldBoundary 3 M →
      ∃ z ∈ C, JoinedIn (K ∩ manifoldBoundary 3 M) y z := by
    rintro _ ⟨⟨u, t⟩, rfl⟩ hb
    obtain ⟨p, rfl⟩ := e.surjective u
    by_cases hp : ‖p.1‖ = 1
    · exact ⟨e p, (e p).2, hvert _ ((hrim p).2 hp) t⟩
    rcases eq_or_ne t 1 with rfl | ht1
    · refine ⟨u₀, u₀.2, JoinedIn.trans ?_ (hvert u₀ hu₀ 1)⟩
      let P := PathConnectedSpace.somePath (e p) u₀
      exact ⟨P.map (hh.continuous.comp (continuous_id.prodMk continuous_const)),
        fun s => ⟨mem_range_self _, h1 _⟩⟩
    rcases eq_or_ne t 0 with rfl | ht0
    · exact absurd ((hrim p).1 (h0 (e p) ▸ hb)) hp
    rw [← hψ] at hb
    exact absurd hb (hopen _ fun hn => ((hΘ (p, t)).1 hn).elim hp fun h' => h'.elim ht0 ht1)
  obtain ⟨hS', hlt⟩ := hS.surfaceMeasure_diff_lt hx hK hKC hCK
  obtain ⟨S', hS'eq⟩ := S.exists_diff hK hS' L' hL' fun y hy hb hy' q => by
    obtain ⟨z, hz, η, hη⟩ := hreach y hy hb
    have hzb : z ∈ manifoldBoundary 3 M := η.target ▸ (hη 1).2
    rw [← L'.map_path y z hy' (hsub (hCK hz)) q η fun t => hsub (hη t).1,
      ← B.map_path y z hb hzb q η fun t => (hη t).2]
    exact hrimmem z hz hzb _ _
  exact ⟨S', hS'eq ▸ hlt⟩

/-- In an irreducible manifold with π₁-injective boundary no component of a mirror surface of
least measure is a disc. -/
theorem IsLeast.isEmpty_disc [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {S : MirrorSurface T B} (h : S.IsLeast) (hM : Canon.IsIrreducible M)
    (hbinj : IsPi1Injective (manifoldBoundary 3 M)) (x : M) :
    IsEmpty (planeDisc ≃ₜ connectedComponentIn S.surface x) := by
  refine ⟨fun e => ?_⟩
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hsur : Canon.IsTopologicalManifoldWithBoundary 2 (manifoldBoundary 3 M) := by
    have hTM : TopManifold.IsTopologicalManifold 3 M := .ofOther hM.1
    exact (TopManifold.boundary_eq_other_of_chartedSpace (n := 3) (X := M)) ▸
      hTM.isTopologicalManifold_boundary.toOther
  have hC := S.isSurface.component x
  let f₀ : planeDisc → M := fun p => e p
  have hf₀ : IsEmbedding f₀ := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hrim : ∀ p, f₀ p ∈ manifoldBoundary 3 M ↔ ‖p.1‖ = 1 := fun p => by
    rw [← hC.mem_boundary_iff (e p), ← Canon.image_manifoldBoundary e,
      e.injective.mem_set_image, Canon.mem_manifoldBoundary_closedBall_iff]
  -- the rim bounds a disc in the boundary
  obtain ⟨g₀, hg₀, hg₀b, hg₀r⟩ : Canon.BoundsDiscIn (manifoldBoundary 3 M)
      (f₀ '' {p | ‖p.1‖ = 1}) :=
    by_contra fun hno => hbinj.not_isCompressingDisc hsur f₀ ⟨hf₀, Set.ext hrim, hno⟩
  let ι := Complex.orthonormalBasisOneI.repr
  have hι : ∀ u : Circle, ι (u : ℂ) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun u => by
    rw [mem_closedBall_zero_iff, ι.norm_map, Circle.norm_coe]
  let γ : C(Circle, manifoldBoundary 3 M) :=
    ⟨fun u => ⟨f₀ ⟨ι (u : ℂ), hι u⟩, (hrim _).2 (by rw [ι.norm_map, Circle.norm_coe])⟩,
      (hf₀.continuous.comp ((ι.continuous.comp continuous_subtype_val).subtype_mk _)).subtype_mk
        _⟩
  have hγ : Function.Injective γ := fun u v huv => Subtype.ext (ι.injective
    (congrArg (fun z : planeDisc => (z : EuclideanSpace ℝ (Fin 2)))
      (hf₀.injective (congrArg (fun z : manifoldBoundary 3 M => (z : M)) huv))))
  have hγS : ∀ u, (γ u : M) ∈ S.surface := fun u =>
    connectedComponentIn_subset _ _ (e _).2
  have hγr : Subtype.val '' range γ = f₀ '' {p | ‖p.1‖ = 1} := by
    ext y
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨⟨ι (u : ℂ), hι u⟩, show ‖ι (u : ℂ)‖ = 1 by rw [ι.norm_map, Circle.norm_coe], rfl⟩
    · rintro ⟨p, hp, rfl⟩
      let u : Circle := ⟨ι.symm p.1, mem_sphere_zero_iff_norm.2 (by rw [ι.symm.norm_map]; exact hp)⟩
      exact ⟨_, ⟨u, rfl⟩, congrArg f₀ (Subtype.ext (ι.apply_symm_apply _))⟩
  have hdisc : Canon.BoundsDiscIn univ (connectedComponentIn (Subtype.val ⁻¹' S.surface) (γ 1)) :=
    ⟨fun p => ⟨g₀ p, hg₀b (mem_range_self p)⟩,
      hg₀.codRestrict _ fun p => hg₀b (mem_range_self p), subset_univ _, by
      rw [← S.isSurface.range_eq_connectedComponentIn γ hγ hγS]
      refine image_injective.2 Subtype.val_injective ?_
      rw [hγr, ← hg₀r, ← image_comp]
      rfl⟩
  -- an innermost such disc
  obtain ⟨g, hg⟩ := S.isSurface.exists_isBoundaryDisc hsur (hγS 1) hdisc
  obtain ⟨f, hf, hfS, hfrim⟩ : Canon.BoundsDiscIn S.surface (Canon.discRim g) :=
    by_contra fun hno => S.isPi1Injective.not_isCompressingDisc
      S.isSurface.isTopologicalManifoldWithBoundary g ⟨hg.isEmbedding, hg.preimage_eq, hno⟩
  obtain ⟨hcl, U, φ, hU, hφ, hSφ, hreg⟩ := S.isSurface
  obtain ⟨c, ρ, τ, W, hc, -⟩ :=
    Canon.IsSmoothTwoSidedSurface.exists_boundaryCollar hcl hU hφ hSφ hreg
  obtain ⟨hcomp, hpar⟩ := hg.isBoundaryParallel_range S.isSurface hM hc hf hfS hfrim
  obtain ⟨S', hlt⟩ := S.exists_lt_of_parallel_disc (hfS (mem_range_self ⟨0, by simp⟩))
    (hf.toHomeomorph.trans (Homeomorph.setCongr hcomp.symm)) (hcomp.symm ▸ hpar)
  exact h.not_lt S' hlt

end MirrorSurface

end LowDimensionalTopology.Chambers
