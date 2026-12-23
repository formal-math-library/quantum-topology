import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.RadialExtension
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Filling a sphere of the three-sphere away from a connected set

An embedding in the three-sphere of a neighbourhood of the frontier of a three-dimensional convex
body extends from the frontier to an embedding of the body, and its image can be taken to avoid
any given connected set off the image of the frontier. Seen from a point of that set the frontier
is a bicollared sphere of three-space, so Brown's theorem applies.

## Main results

* `Canon.exists_injOn_extension_of_frontier`
-/

noncomputable section

open Set Metric Topology

namespace Canon

/-- Three-space, where the ball lives. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- An embedding of a neighbourhood of the unit sphere of three-space in the three-sphere extends
from the sphere over the ball, avoiding a given connected set off the image of the sphere. -/
theorem exists_injOn_extension_of_sphere {N : Set Space} (hN : IsOpen N)
    (hsub : sphere (0 : Space) 1 ⊆ N) {G : Space → SphereThree} (hG : ContinuousOn G N)
    (hGi : InjOn G N) {C : Set SphereThree} (hC : IsPreconnected C) (hCne : C.Nonempty)
    (hCS : Disjoint C (G '' sphere (0 : Space) 1)) :
    ∃ ψ : Space → SphereThree, ContinuousOn ψ (closedBall 0 1) ∧ InjOn ψ (closedBall 0 1) ∧
      EqOn ψ G (sphere 0 1) ∧ Disjoint (ψ '' closedBall 0 1) C := by
  classical
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  obtain ⟨p, hp⟩ := hCne
  let e := stereographic' 3 p
  have hes : e.source = {p}ᶜ := stereographic'_source p
  have het : e.target = univ := stereographic'_target p
  -- a shell about the sphere that stays in the source of the projection
  set N' := N ∩ G ⁻¹' {p}ᶜ
  have hN' : IsOpen N' := hG.isOpen_inter_preimage hN isOpen_compl_singleton
  have hSN' : sphere (0 : Space) 1 ⊆ N' := fun u hu =>
    ⟨hsub hu, fun h => hCS.notMem_of_mem_left hp ⟨u, hu, h⟩⟩
  obtain ⟨δ, hδ, hδN⟩ := (isCompact_sphere (0 : Space) 1).exists_cthickening_subset_open hN' hSN'
  obtain ⟨η, hη, hηδ, hη1⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧ η < 1 :=
    ⟨min δ (1 / 2), lt_min hδ (by norm_num), min_le_left _ _,
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  let sh : Ioo (-1 : ℝ) 1 → Ioi (0 : ℝ) := fun t =>
    ⟨1 + η * t, by show 0 < 1 + η * (t : ℝ); nlinarith [t.2.1, t.2.2]⟩
  have hsh : IsOpenEmbedding sh := by
    refine IsOpenEmbedding.of_comp _ isOpen_Ioi.isOpenEmbedding_subtypeVal ?_
    exact ((Homeomorph.mulLeft₀ η hη.ne').trans (Homeomorph.addLeft (1 : ℝ))).isOpenEmbedding.comp
      isOpen_Ioo.isOpenEmbedding_subtypeVal
  let ι : sphere (0 : Space) 1 × Ioo (-1 : ℝ) 1 → Space := fun q =>
    ((homeomorphUnitSphereProd Space).symm (q.1, sh q.2)).1
  have hι : IsOpenEmbedding ι := isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    ((homeomorphUnitSphereProd _).symm.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hsh))
  have hιeq : ∀ q, ι q = (1 + η * (q.2 : ℝ)) • (q.1 : Space) := fun q =>
    homeomorphUnitSphereProd_symm_apply_coe _ _
  have hιN : ∀ q, ι q ∈ N' := fun q => hδN (mem_cthickening_of_dist_le _ (q.1 : Space) δ _ q.1.2 (by
    rw [hιeq, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
      mem_sphere_zero_iff_norm.1 q.1.2, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hη]
    nlinarith [abs_lt.2 q.2.2]))
  have hsrc : ∀ q, G (ι q) ∈ e.source := fun q => by rw [hes]; exact (hιN q).2
  -- the collar of the sphere seen from `p`
  let c : sphere (0 : Space) 1 × Ioo (-1 : ℝ) 1 → Space := fun q => e (G (ι q))
  have hc : IsOpenEmbedding c := by
    refine .of_continuous_injective_isOpenMap ?_ (fun q q' h => hι.injective
      (hGi (hιN q).1 (hιN q').1 (e.injOn (hsrc q) (hsrc q') h))) fun V hV => ?_
    · exact e.continuousOn.comp_continuous (hG.comp_continuous hι.continuous fun q => (hιN q).1)
        hsrc
    · rw [show c '' V = (e ∘ G) '' (ι '' V) from (image_image (e ∘ G) ι V).symm]
      have hsubN : ι '' V ⊆ N' := image_subset_iff.2 fun q _ => hιN q
      refine isOpen_image_of_continuousOn_injOn (hι.isOpenMap V hV)
        (e.continuousOn.comp (hG.mono (hsubN.trans inter_subset_left)) fun v hv => ?_)
        fun v hv w hw h => hGi (hsubN hv).1 (hsubN hw).1 ?_
      · rw [hes]; exact (hsubN hv).2
      · exact e.injOn (by rw [hes]; exact (hsubN hv).2) (by rw [hes]; exact (hsubN hw).2) h
  obtain ⟨B, hBc, hfr, -, -, -, φ, hφ⟩ := exists_ball_of_collar one_lt_rank_euclideanSpace_three hc
  have hc0 : ∀ u : sphere (0 : Space) 1, c (u, ⟨0, by simp⟩) = e (G u) := fun u => by
    simp [c, hιeq]
  have hfrB : frontier B ⊆ B := hBc.isClosed.frontier_subset
  have hmem : ∀ u : sphere (0 : Space) 1, e (G u) ∈ frontier B := fun u => hfr ▸ ⟨u, hc0 u⟩
  -- the ball, parametrised so as to agree with `G` on the sphere
  let s₀ : sphere (0 : Space) 1 → sphere (0 : Space) 1 := fun u =>
    ⟨φ ⟨e (G u), hfrB (hmem u)⟩, mem_sphere_zero_iff_norm.2 ((hφ _).2 (hmem u))⟩
  have hs₀c : Continuous s₀ := by
    refine Continuous.subtype_mk (continuous_subtype_val.comp (φ.continuous.comp
      (Continuous.subtype_mk ?_ _))) _
    exact e.continuousOn.comp_continuous
      (hG.comp_continuous continuous_subtype_val fun u => hsub u.2) fun u => by
        rw [hes]; exact (hSN' u.2).2
  have hs₀b : Function.Bijective s₀ := by
    refine ⟨fun u v h => ?_, fun v => ?_⟩
    · have h' := congrArg (fun z : sphere (0 : Space) 1 => (z : Space)) h
      have he : e (G u) = e (G v) := congrArg Subtype.val (φ.injective (Subtype.ext h'))
      exact Subtype.ext (hGi (hsub u.2) (hsub v.2) (e.injOn (by rw [hes]; exact (hSN' u.2).2)
        (by rw [hes]; exact (hSN' v.2).2) he))
    · obtain ⟨x, hx⟩ := φ.surjective ⟨v, sphere_subset_closedBall v.2⟩
      obtain ⟨u, hu⟩ : (x : Space) ∈ range fun u : sphere (0 : Space) 1 => c (u, ⟨0, by simp⟩) :=
        hfr ▸ (hφ x).1 (by rw [hx]; exact mem_sphere_zero_iff_norm.1 v.2)
      refine ⟨u, Subtype.ext ?_⟩
      have : (⟨e (G u), hfrB (hmem u)⟩ : B) = x := Subtype.ext ((hc0 u).symm.trans hu)
      simp [s₀, this, hx]
  have : CompactSpace (sphere (0 : Space) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  let s : sphere (0 : Space) 1 ≃ₜ sphere (0 : Space) 1 :=
    hs₀c.homeoOfEquivCompactToT2 (f := Equiv.ofBijective s₀ hs₀b)
  have hR : ∀ x, x ∈ closedBall (0 : Space) 1 → radialHomeomorph s x ∈ closedBall (0 : Space) 1 :=
    fun x hx => by simpa using hx
  let b : Space → Space := fun x =>
    if h : x ∈ closedBall (0 : Space) 1 then φ.symm ⟨radialHomeomorph s x, hR x h⟩ else 0
  have hb : ∀ x (h : x ∈ closedBall (0 : Space) 1),
      b x = φ.symm ⟨radialHomeomorph s x, hR x h⟩ := fun x h => dif_pos h
  have hbB : MapsTo b (closedBall 0 1) B := fun x hx => hb x hx ▸ (φ.symm _).2
  have hbc : ContinuousOn b (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (φ.symm.continuous.comp (Continuous.subtype_mk
      ((radialHomeomorph s).continuous.comp continuous_subtype_val) fun x => hR _ x.2))).congr
      fun x => (hb x x.2).symm
  have hsymm : ∀ x, x ∈ e.target := fun x => by rw [het]; trivial
  refine ⟨fun x => e.symm (b x), e.continuousOn_symm.comp hbc fun x _ => hsymm _,
    fun x hx y hy h => ?_, fun x hx => ?_, ?_⟩
  · have := e.symm.injOn (hsymm _) (hsymm _) h
    rw [hb x hx, hb y hy] at this
    exact (radialHomeomorph s).injective
      (congrArg Subtype.val (φ.symm.injective (Subtype.ext this)))
  · have hxs : radialHomeomorph s x = s ⟨x, hx⟩ := radialHomeomorph_coe s ⟨x, hx⟩
    have : φ.symm ⟨radialHomeomorph s x, hR x (sphere_subset_closedBall hx)⟩ =
        (⟨e (G x), hfrB (hmem ⟨x, hx⟩)⟩ : B) :=
      φ.injective (by rw [φ.apply_symm_apply]; exact Subtype.ext hxs)
    show e.symm (b x) = G x
    rw [hb x (sphere_subset_closedBall hx), this]
    exact e.left_inv (by rw [hes]; exact (hSN' hx).2)
  -- the given set is outside
  · set K := e.symm '' B
    have hK : IsClosed K :=
      (hBc.image_of_continuousOn (e.continuousOn_symm.mono fun x _ => hsymm x)).isClosed
    have hpK : p ∉ K := fun ⟨x, _, hx⟩ => by
      have := e.symm.map_source (hsymm x)
      rw [hx, e.symm_target, hes] at this
      exact this rfl
    have hint : IsOpen (e.symm '' interior B) :=
      e.symm.isOpen_image_of_subset_source isOpen_interior fun x _ => hsymm x
    have hcover : C ⊆ Kᶜ ∪ e.symm '' interior B := fun y hy => by
      rcases em (y ∈ K) with ⟨x, hx, rfl⟩ | h
      · refine Or.inr ⟨x, ?_, rfl⟩
        by_contra hxi
        obtain ⟨u, hu⟩ : x ∈ range fun u : sphere (0 : Space) 1 => c (u, ⟨0, by simp⟩) := by
          rw [← hfr, hBc.isClosed.frontier_eq]; exact ⟨hx, hxi⟩
        refine hCS.notMem_of_mem_left hy ⟨u, u.2, ?_⟩
        rw [← hu]
        show G u = e.symm (c (u, _))
        rw [hc0, e.left_inv (by rw [hes]; exact (hSN' u.2).2)]
      · exact Or.inl h
    have hdisj : Disjoint Kᶜ (e.symm '' interior B) :=
      disjoint_left.2 fun y hy hy' => hy (image_mono interior_subset hy')
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ hxC
    exact hC.subset_left_of_subset_union hK.isOpen_compl hint hdisj hcover ⟨p, hp, hpK⟩ hxC
      ⟨b x, hbB hx, rfl⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- An embedding of a neighbourhood of the frontier of a three-dimensional convex body in the
three-sphere extends from the frontier over the body, avoiding a given connected set off the image
of the frontier. -/
theorem exists_injOn_extension_of_frontier (hF : Module.finrank ℝ F = 3) {K : Set F}
    (hKc : IsCompact K) (hKv : Convex ℝ K) (hKi : (interior K).Nonempty) {N : Set F}
    (hN : IsOpen N) (hsub : frontier K ⊆ N) {G : F → SphereThree} (hG : ContinuousOn G N)
    (hGi : InjOn G N) {C : Set SphereThree} (hC : IsPreconnected C) (hCne : C.Nonempty)
    (hCK : Disjoint C (G '' frontier K)) :
    ∃ ψ : F → SphereThree, ContinuousOn ψ K ∧ InjOn ψ K ∧ EqOn ψ G (frontier K) ∧
      Disjoint (ψ '' K) C := by
  let L : F ≃L[ℝ] Space := ContinuousLinearEquiv.ofFinrankEq (by rw [hF]; simp)
  have hLc : IsCompact (L '' K) := hKc.image L.continuous
  have hLi : (interior (L '' K)).Nonempty := by
    rw [show L '' K = L.toHomeomorph '' K from rfl, ← L.toHomeomorph.image_interior]
    exact hKi.image _
  obtain ⟨k, -, hk1, hk2⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (hKv.linear_image (L : F →ₗ[ℝ] Space)) hLi hLc.isBounded
  let h : F ≃ₜ Space := L.toHomeomorph.trans k
  have hhK : h '' K = closedBall 0 1 := by
    rw [← hk1, show closure ((L : F →ₗ[ℝ] Space) '' K) = L '' K from hLc.isClosed.closure_eq]
    exact image_comp k L K
  have hhfr : h '' frontier K = sphere 0 1 := by
    rw [← hk2, show (L : F →ₗ[ℝ] Space) '' K = L.toHomeomorph '' K from rfl,
      ← L.toHomeomorph.image_frontier, image_image]
    rfl
  obtain ⟨ψ, hψc, hψi, hψG, hψC⟩ := exists_injOn_extension_of_sphere
    (h.isOpenMap N hN) (hhfr ▸ image_mono hsub) (G := G ∘ h.symm)
    (hG.comp h.symm.continuous.continuousOn (by rintro _ ⟨x, hx, rfl⟩; simpa using hx))
    (hGi.comp h.symm.injective.injOn (by rintro _ ⟨x, hx, rfl⟩; simpa using hx)) hC hCne
    (by rw [← hhfr, image_image]; simpa using hCK)
  have hmem : MapsTo h K (closedBall 0 1) := fun x hx => hhK ▸ mem_image_of_mem h hx
  refine ⟨ψ ∘ h, hψc.comp h.continuous.continuousOn hmem, hψi.comp h.injective.injOn hmem,
    fun x hx => ?_, ?_⟩
  · exact (hψG (hhfr ▸ mem_image_of_mem h hx)).trans (congrArg G (h.symm_apply_apply x))
  · rwa [image_comp, hhK]

end Canon

end
