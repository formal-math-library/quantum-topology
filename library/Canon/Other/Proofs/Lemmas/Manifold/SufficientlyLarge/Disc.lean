import Canon.Other.Proofs.Lemmas.Manifold.Bicollar.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Surface
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective
import Canon.Other.Proofs.Lemmas.Manifold.ProjectivePlane
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.LevelDisc
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ParallelBoundary
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.SmoothDiscChart
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc
import Canon.Other.Proofs.Manifold.ThreeManifold.Haken

/-!
# A compressible boundary makes a manifold sufficiently large

A two-sided properly embedded disc whose rim is essential in the boundary is incompressible and
boundary incompressible. When the boundary of a compact smooth 3-manifold is not π₁-injective the
loop theorem gives such a disc: a singular disc is pushed into the interior, onto the side of a
parallel copy of the boundary, and the smooth disc found there is pulled back.

## Main results

* `Canon.isSufficientlyLarge_of_disc`;
* `Canon.exists_disc_of_not_isPi1Injective_boundary`: the disc;
* `Canon.isSufficientlyLarge_of_not_isPi1Injective_boundary`.
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff unitInterval

namespace Canon

/-- A two-sided disc whose rim lies in the boundary and is not null-homotopic there makes a
3-manifold sufficiently large. -/
theorem isSufficientlyLarge_of_disc {M : Type*} [TopologicalSpace M] [T2Space M]
    (hM : IsTopologicalManifoldWithBoundary 3 M)
    {φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M} (hφ : IsEmbedding φ)
    (h2 : IsTwoSided (range φ))
    (R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, manifoldBoundary 3 M))
    (hR : ∀ z, (R z : M) = φ ⟨z, sphere_subset_closedBall z.2⟩) (hRn : ¬ R.Nullhomotopic) :
    IsSufficientlyLarge M := by
  let B := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  set D := range φ
  let e : B ≃ₜ D := hφ.toHomeomorph
  have : CompactSpace B := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : ContractibleSpace B := (convex_closedBall
    (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
    ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace D := e.symm.contractibleSpace
  have hc : IsCompact D := isCompact_range hφ.continuous
  have hsurf : IsTopologicalManifoldWithBoundary 2 D :=
    isTopologicalManifoldWithBoundary_closedBall.of_homeomorph e
  have hbd : ∀ p : B, e p ∈ manifoldBoundary 2 D ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    fun p => by
      rw [← image_manifoldBoundary e, e.injective.mem_set_image]
      exact mem_manifoldBoundary_closedBall_iff
  have hne : (manifoldBoundary 2 D).Nonempty :=
    ⟨e ⟨EuclideanSpace.single 0 1, by simp [B]⟩, (hbd _).2 (by simp)⟩
  have hnoclosed : ∀ {Y : Type} [TopologicalSpace Y], manifoldBoundary 2 Y = ∅ → IsEmpty (D ≃ₜ Y) :=
    fun {Y} _ hY => ⟨fun f => hne.ne_empty (by
      rw [← image_manifoldBoundary f.symm, hY, image_empty])⟩
  have hcomp : ∀ x ∈ D, connectedComponentIn D x = D := fun x hx =>
    (isPreconnected_range hφ.continuous).connectedComponentIn hx
  have hne3 : manifoldBoundary 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = ∅ := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    exact manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace
  have hprop : IsProperlyEmbeddedSurface D :=
    ⟨hc.isClosed, hsurf, h2.isLocallyBicollared.image_manifoldBoundary_eq hsurf,
      h2.isLocallyBicollared⟩
  refine ⟨hM, D, range_nonempty φ, hc, h2, ⟨hprop, IsPi1Injective.of_simplyConnected,
    fun x hx => by rw [hcomp x hx]; exact hnoclosed hne3,
    fun x hx => by
      rw [hcomp x hx]
      exact hnoclosed (manifoldBoundary_eq_empty_iff.2
        RealProjectivePlane.isClosedTopologicalManifold.interior_eq_univ),
    fun x hx _ => by
      rw [hcomp x hx]
      rintro ⟨h, hh, h0, h1, hside⟩
      -- pushed into the boundary, the rim would bound there
      let top : C(B, manifoldBoundary 3 M) :=
        ⟨fun p => ⟨h (e p, 1), h1 _⟩, (hh.continuous.comp (by fun_prop)).subtype_mk _⟩
      let i : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, B) :=
        ⟨inclusion sphere_subset_closedBall, continuous_inclusion _⟩
      have hmem : ∀ z, e (i z) ∈ manifoldBoundary 2 D := fun z =>
        (hbd _).2 (mem_sphere_zero_iff_norm.1 z.2)
      have hhom : R.Homotopic (top.comp i) := ⟨{
        toFun := fun q => ⟨h (e (i q.2), q.1), hside _ (hmem _) _⟩
        continuous_toFun := (hh.continuous.comp (by fun_prop)).subtype_mk _
        map_zero_left := fun z => Subtype.ext ((h0 _).trans (hR z).symm)
        map_one_left := fun z => rfl }⟩
      obtain ⟨y, hy⟩ := ((id_nullhomotopic B).comp_left i).comp_right top
      exact hRn ⟨y, hhom.trans hy⟩⟩, hprop, fun a b ha hb α _ _ => ?_⟩
  -- the rim is a path between two of its points
  obtain ⟨p, rfl⟩ := e.surjective a
  obtain ⟨q, rfl⟩ := e.surjective b
  rw [hbd] at ha hb
  have hsph := isPathConnected_sphere (E := EuclideanSpace ℝ (Fin 2))
    (by rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one
  obtain ⟨w, hw⟩ := hsph.joinedIn p (mem_sphere_zero_iff_norm.2 ha) q
    (mem_sphere_zero_iff_norm.2 hb)
  let w' : Path p q :=
    { toFun := fun t => ⟨w t, sphere_subset_closedBall (hw t)⟩
      source' := Subtype.ext w.source
      target' := Subtype.ext w.target }
  exact ⟨w'.map e.continuous, fun t => (hbd _).2 (mem_sphere_zero_iff_norm.1 (hw t)),
    SimplyConnectedSpace.paths_homotopic _ _⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- A boundary that is not π₁-injective contains the essential rim of a two-sided disc. -/
theorem exists_disc_of_not_isPi1Injective_boundary
    (hinj : ¬ IsPi1Injective (manifoldBoundary 3 M)) :
    ∃ φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M, IsEmbedding φ ∧
      IsTwoSided (range φ) ∧ ∃ R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, manifoldBoundary 3 M),
        (∀ z, (R z : M) = φ ⟨z, sphere_subset_closedBall z.2⟩) ∧ ¬ R.Nullhomotopic := by
  classical
  obtain ⟨push, H, hpush, -, -, -, -, hint, -, hH, hnonneg, hzero, hreg⟩ :=
    exists_push_level (M := M)
  have hsub : range push ⊆ (𝓡∂ 3).interior M := fun x hx => by
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff, ← manifoldBoundary_eq_boundary]
    exact fun h => h (hint hx)
  -- a singular disc
  simp only [IsPi1Injective, not_forall] at hinj
  obtain ⟨y, hy⟩ := hinj
  rw [fundamentalGroup_map_injective_iff] at hy
  push Not at hy
  obtain ⟨q, hq, hq1⟩ := hy
  induction q using Path.Homotopic.Quotient.ind with | mk γ =>
  obtain ⟨K⟩ := Path.Homotopic.Quotient.exact hq
  let Q : C(I × I, M) := ⟨fun p => K (σ p.1, p.2), by fun_prop⟩
  obtain ⟨F, hF⟩ := exists_disc_lift Q (fun θ => by simp [Q]) (fun ρ => by simp [Q])
  have hrim : ∀ θ, F (discPolar (1, θ)) = γ θ := fun θ => by
    rw [hF]
    simp [Q]
  have hrimB : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      F ⟨z, sphere_subset_closedBall z.2⟩ ∈ manifoldBoundary 3 M := fun z => by
    obtain ⟨⟨ρ, θ⟩, hρ⟩ := surjective_discPolar ⟨z, sphere_subset_closedBall z.2⟩
    have h1 : (ρ : ℝ) = 1 := by
      have := congrArg (fun w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 => ‖w.1‖) hρ
      simpa [coe_discPolar, norm_turnPolar, abs_of_nonneg ρ.2.1] using this
    obtain rfl : ρ = 1 := Subtype.ext h1
    rw [← hρ, hrim]
    exact (γ θ).2
  -- the interior read as a manifold without boundary, with the pushed disc
  obtain ⟨N, _, _, _, _, ι, hι, he, hrange⟩ := exists_interiorManifold (𝓡∂ 3) M
  have hFι : ∀ z, push (F z) ∈ range ι := fun z => hrange ▸ hsub (mem_range_self _)
  choose F' hF' using hFι
  have hF'c : Continuous F' := by
    rw [he.isInducing.continuous_iff, show ι ∘ F' = push ∘ F from funext hF']
    exact push.continuous.comp F.continuous
  have : Nonempty N := ⟨F' ⟨0, by simp⟩⟩
  let FN : EuclideanSpace ℝ (Fin 2) → N := fun p =>
    if h : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then F' ⟨p, h⟩ else Classical.arbitrary N
  have hFN : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, FN p = F' p := fun p => dif_pos p.2
  have hlev : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      F' ⟨z, sphere_subset_closedBall z.2⟩ ∈ (univ : Set N) ∧
        (H ∘ ι) (F' ⟨z, sphere_subset_closedBall z.2⟩) = 0 := fun z =>
    ⟨trivial, by rw [comp_apply, hF', hzero]; exact mem_image_of_mem _ (hrimB z)⟩
  let γN : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // x ∈ (univ : Set N) ∧ (H ∘ ι) x = 0}) :=
    ⟨fun z => ⟨_, hlev z⟩, (hF'c.comp (by fun_prop)).subtype_mk _⟩
  let eS := hpush.homeomorphImage (manifoldBoundary 3 M)
  let j : C({x // x ∈ (univ : Set N) ∧ (H ∘ ι) x = 0}, manifoldBoundary 3 M) :=
    ⟨fun x => eS.symm ⟨ι x.1, (hzero _).1 x.2.2⟩, eS.symm.continuous.comp
      ((he.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  have hj : ∀ x, push (j x) = ι x.1 := fun x => congrArg Subtype.val (eS.apply_symm_apply _)
  have hγn : ¬ γN.Nullhomotopic := fun h => hq1 <| Path.Homotopic.Quotient.eq.2
    (homotopic_refl_of_rim_nullhomotopic (h.comp_right j) fun θ => Subtype.ext
      (hpush.injective <| by
      show push (j (γN (rimLoop θ))) = push (γ θ)
      rw [hj, show ((γN (rimLoop θ)).1 : N) = F' (discPolar (1, θ)) from rfl, hF', hrim]))
  -- the smooth disc
  obtain ⟨O, G, φ, δ, hO, -, hG, hφc, hφi, hφr, hφrim, hdG, hind, hδ, hδn⟩ :=
    exists_smooth_levelDisc (W := univ) isOpen_univ (H := H ∘ ι)
      (hH.comp hι.contMDiff).contMDiffOn (fun x _ hx hd => by
        obtain ⟨v, hv⟩ := hreg (ι x) hx
        let l := hι.mfderivToContinuousLinearEquiv (by simp) x
        refine hv ?_
        have h := hι.mfderiv_comp_eq ((hH (ι x)).mdifferentiableAt (by simp)) (l.symm v)
        rw [hd] at h
        exact (congrArg (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) H (ι x)) (l.apply_symm_apply v)).symm.trans h.symm)
      (F := FN)
      (continuousOn_iff_continuous_domRestrict.2 (hF'c.congr fun p => (hFN p).symm))
      (fun p hp => ⟨trivial, by
        rw [show FN p = F' ⟨p, hp⟩ from hFN ⟨p, hp⟩, comp_apply, hF']
        exact (hnonneg _).2 (mem_range_self _)⟩)
      γN (fun z => (hFN ⟨z, sphere_subset_closedBall z.2⟩).symm) hγn
  -- in the manifold
  have hιO : IsOpen (ι '' O) := he.isOpenMap _ hO
  obtain ⟨G', hG', hGι⟩ := hι.exists_contMDiffOn_image he.injective hO hG
  have hG'e : ∀ x, G' (ι x) = G x := congrFun hGι
  have hφO : ∀ p, φ p ∈ O := fun p => (hφr.le ⟨p, rfl⟩).1
  have hd : ∀ {f : M → ℝ} {f₀ : N → ℝ}, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f (ι '' O) → f ∘ ι = f₀ →
      ∀ x ∈ O, ∀ v : EuclideanSpace ℝ (Fin 3), (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f₀ x v : ℝ) =
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (ι x) (hι.mfderivToContinuousLinearEquiv (by simp) x v) :=
    fun hf hf₀ x hx v => hf₀ ▸ hι.mfderiv_comp_eq
      ((hf.contMDiffAt (hιO.mem_nhds ⟨x, hx, rfl⟩)).mdifferentiableAt (by simp)) v
  have hranger : range (ι ∘ φ) = {x | x ∈ ι '' O ∧ G' x = 0 ∧ 0 ≤ H x} := by
    rw [range_comp, hφr]
    ext x
    constructor
    · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨mem_image_of_mem ι h1, (hG'e z).trans h2, h3⟩
    · rintro ⟨⟨z, hz, rfl⟩, h2, h3⟩
      exact ⟨z, ⟨hz, (hG'e z).symm.trans h2, h3⟩, rfl⟩
  obtain ⟨c, -, hchart, -, hmid, hside, -⟩ := exists_compressionChart_of_levelDisc
    (S := push '' manifoldBoundary 3 M) hιO ((image_subset_range _ _).trans hrange.le) hG'
    hH.contMDiffOn (fun x _ => (hzero x).symm) (φ₀ := ι ∘ φ) (he.continuous.comp hφc)
    (he.injective.comp hφi) hranger hφrim (by
      rintro _ ⟨p, rfl⟩
      obtain ⟨v, hv⟩ := hdG _ ⟨p, rfl⟩
      exact ⟨_, fun h => hv ((hd hG' hGι _ (hφO p) v).trans h)⟩)
    (fun x _ => hreg x) (by
      rintro _ ⟨p, rfl⟩ h0
      obtain ⟨v, hv0, hv⟩ := hind _ ⟨p, rfl⟩ h0
      exact ⟨_, (hd hH.contMDiffOn rfl _ (hφO p) v).symm.trans hv0,
        fun h => hv ((hd hG' hGι _ (hφO p) v).trans h)⟩)
  -- the part of the chart on the image side, pulled back
  let B := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hsrc : ∀ (p : B) (t : Ioo (-1 : ℝ) 1), ((p : EuclideanSpace ℝ (Fin 2)),
    (t : ℝ)) ∈ c.source :=
    fun p t => by
      rw [hchart.source_eq]
      exact ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 p.2).trans_lt one_lt_two), t.2⟩
  have hmem : ∀ (p : B) (t : Ioo (-1 : ℝ) 1),
      c ((p : EuclideanSpace ℝ (Fin 2)), (t : ℝ)) ∈ range push := fun p t =>
    (hnonneg _).1 ((hside _ (hsrc p t)).2 (mem_closedBall_zero_iff.1 p.2))
  let eP : M ≃ₜ range push := hpush.toHomeomorph
  let d : B × Ioo (-1 : ℝ) 1 → M := fun q => eP.symm ⟨_, hmem q.1 q.2⟩
  have hpd : ∀ q, push (d q) = c ((q.1 : EuclideanSpace ℝ (Fin 2)), (q.2 : ℝ)) := fun q =>
    congrArg Subtype.val (eP.apply_symm_apply _)
  have hde : IsOpenEmbedding d := by
    have hcr : IsOpenEmbedding ((range push).restrictPreimage
        fun z : c.source => c z) := c.isOpenEmbedding_restrict.restrictPreimage _
    let f : B × Ioo (-1 : ℝ) 1 → ↥((fun z : c.source => c z) ⁻¹' range push) :=
      fun q => ⟨⟨_, hsrc q.1 q.2⟩, hmem q.1 q.2⟩
    have hfc : Continuous f := by fun_prop
    have hfe : IsOpenEmbedding f := by
      refine ⟨IsEmbedding.of_comp hfc
        (continuous_subtype_val.comp continuous_subtype_val :
          Continuous ((Subtype.val : c.source → _) ∘ Subtype.val))
        (show IsEmbedding (Prod.map (Subtype.val : B → _) (Subtype.val : Ioo (-1 : ℝ) 1 → ℝ)) from
          IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal), ?_⟩
      rw [show range f = univ from eq_univ_of_forall fun z => ?_]
      · exact isOpen_univ
      have hz := hchart.source_eq.le z.1.2
      exact ⟨(⟨z.1.1.1, mem_closedBall_zero_iff.2 ((hside _ z.1.2).1 ((hnonneg _).2 z.2))⟩,
        ⟨z.1.1.2, hz.2⟩), rfl⟩
    exact eP.symm.isOpenEmbedding.comp (hcr.comp hfe)
  let m : Ioo (-1 : ℝ) 1 := ⟨0, by simp⟩
  let ψ : B → M := fun p => d (p, m)
  have hψ : IsEmbedding ψ := hde.isEmbedding.comp (isEmbedding_prodMkLeft m)
  refine ⟨ψ, hψ, ⟨fun q => d (hψ.toHomeomorph.symm q.1, q.2),
    hde.comp (hψ.toHomeomorph.symm.isOpenEmbedding.prodMap IsOpenEmbedding.id),
    fun x => congrArg Subtype.val (hψ.toHomeomorph.apply_symm_apply x)⟩, j.comp δ,
    fun z => hpush.injective ?_, fun h => hδn ?_⟩
  · rw [ContinuousMap.comp_apply, hj, hpd, hδ]
    exact (hmid ⟨z, sphere_subset_closedBall z.2⟩).symm
  · have hι' : ∀ a : manifoldBoundary 3 M, push a ∈ range ι := fun a =>
      hrange ▸ hsub (mem_range_self _)
    choose k hk using hι'
    let kc : C(manifoldBoundary 3 M, {x // x ∈ (univ : Set N) ∧ (H ∘ ι) x = 0}) :=
      ⟨fun a => ⟨k a, trivial, by rw [comp_apply, hk, hzero]; exact mem_image_of_mem _ a.2⟩,
        (he.isInducing.continuous_iff.2 (by
          rw [show ι ∘ k = push ∘ Subtype.val from funext hk]
          fun_prop)).subtype_mk _⟩
    rw [show δ = kc.comp (j.comp δ) from ContinuousMap.ext fun z => Subtype.ext (he.injective
      ((hk _).trans (hj _)).symm)]
    exact h.comp_right kc

/-- A compact 3-manifold whose boundary is not π₁-injective is sufficiently large. -/
theorem isSufficientlyLarge_of_not_isPi1Injective_boundary
    (hinj : ¬ IsPi1Injective (manifoldBoundary 3 M)) : IsSufficientlyLarge M := by
  obtain ⟨φ, hφ, h2, R, hR, hRn⟩ := exists_disc_of_not_isPi1Injective_boundary hinj
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  exact isSufficientlyLarge_of_disc isTopologicalManifoldWithBoundary_of_chartedSpace hφ h2 R hR hRn

end Canon

end
