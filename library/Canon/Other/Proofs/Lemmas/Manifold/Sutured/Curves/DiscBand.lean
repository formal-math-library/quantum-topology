import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.GlueAnnulus
import Canon.Other.Proofs.Lemmas.Manifold.DiscProductRegion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.SurfaceDisc
import Canon.Other.Proofs.Lemmas.Topology.StarShapedBody

/-!
# Circles in discs and discs joined by a band

A circle in a disc bounds a disc in it, a connected set off the rim with a limit point inside is
inside, and two disjoint discs with a band that joins their rims form a sphere.

## Main results

* `Canon.IsDiscMap.exists_disc_of_circle`
* `Canon.IsDiscMap.subset_image_ball_of_meets_closure`
* `Canon.IsDiscMap.nonempty_homeomorph_sphere_of_band`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace Canon.IsDiscMap

variable {X : Type*} [TopologicalSpace X] [T2Space X] {f g : ℂ → X}

/-- A circle in a disc bounds a disc in it. -/
theorem exists_disc_of_circle (hf : IsDiscMap f) {γ : Circle → X} (hγ : Continuous γ)
    (hγi : Injective γ) (hsub : range γ ⊆ f '' closedBall 0 1) :
    ∃ G : ℂ → X, IsDiscMap G ∧ G '' sphere 0 1 = range γ ∧
      G '' closedBall 0 1 ⊆ f '' closedBall 0 1 := by
  set δ : Circle → ℂ := fun θ => invFunOn f (closedBall 0 1) (γ θ)
  have hmem : ∀ θ, γ θ ∈ f '' closedBall 0 1 := fun θ => hsub (mem_range_self θ)
  have hδ : ∀ θ, f (δ θ) = γ θ ∧ δ θ ∈ closedBall (0 : ℂ) 1 := fun θ =>
    ⟨invFunOn_eq (hmem θ), invFunOn_mem (hmem θ)⟩
  have hδc : Continuous δ := (continuousOn_invFunOn (isCompact_closedBall _ _) hf.continuousOn
    hf.injOn).comp_continuous hγ hmem
  have hδi : Injective δ := fun a b h => hγi (by rw [← (hδ a).1, h, (hδ b).1])
  obtain ⟨F, hFc, hFi, hFS, hFo, hFb, -, hFf⟩ := exists_jordan_disc hδc hδi
  have hFs : F '' closedBall 0 1 ⊆ closedBall 0 1 := by
    refine Subset.trans ?_ (subset_of_frontier_subset hFb.isCompact_closure
      (convex_closedBall (0 : ℂ) 1) isClosed_closedBall (frontier_closure_subset.trans
        (hFf.trans_subset (range_subset_iff.2 fun θ => (hδ θ).2))))
    rintro _ ⟨v, hv, rfl⟩
    refine ((hFc v hv).mono ball_subset_closedBall).mem_closure_image ?_
    rwa [closure_ball _ one_ne_zero]
  refine ⟨f ∘ F, hf.comp ⟨hFc, hFi⟩ fun v hv => hFs (mem_image_of_mem F hv), ?_, ?_⟩
  · rw [image_comp, hFS, ← range_comp]
    exact congrArg range (funext fun θ => (hδ θ).1)
  · rw [image_comp]
    exact image_mono hFs

/-- A connected set of the surface that misses the rim and has a limit point inside the disc lies
inside it. -/
theorem subset_image_ball_of_meets_closure {S C : Set X} (hf : IsDiscMap f) (hS : HasPlaneCharts S)
    (hm : MapsTo f (closedBall 0 1) S) (hC : IsPreconnected C) (hCS : C ⊆ S)
    (hd : Disjoint C (f '' sphere 0 1)) (hne : (closure C ∩ f '' ball 0 1).Nonempty) :
    C ⊆ f '' ball 0 1 := by
  refine (hf.subset_or_disjoint_of_disjoint_rim hS hm hC hCS hd).resolve_right fun h => ?_
  obtain ⟨O, hO, hOe⟩ := hf.exists_isOpen_inter_eq hS hm
  obtain ⟨y, hy, hyf⟩ := hne
  obtain ⟨z, hzO, hz⟩ := mem_closure_iff.1 hy O hO (hOe.ge hyf).2
  exact disjoint_left.1 h hz (image_mono ball_subset_closedBall (hOe.le ⟨hCS hz, hzO⟩))

/-- Two disjoint discs with a band that joins their rims form a sphere. -/
theorem nonempty_homeomorph_sphere_of_band (hf : IsDiscMap f) (hg : IsDiscMap g)
    (hd : Disjoint (f '' closedBall 0 1) (g '' closedBall 0 1)) {B : Circle × I → X}
    (hB : Continuous B) (hBi : Injective B) (hBf : B '' {x | x.2 = 1} = f '' sphere 0 1)
    (hBg : B '' {x | x.2 = 0} = g '' sphere 0 1)
    (hfB : f '' closedBall 0 1 ∩ range B ⊆ f '' sphere 0 1)
    (hgB : g '' closedBall 0 1 ∩ range B ⊆ g '' sphere 0 1) :
    Nonempty ((f '' closedBall 0 1 ∪ range B ∪ g '' closedBall 0 1 : Set X) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  set L := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  have : CompactSpace planeDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let ι : planeDisc → ℂ := fun p => L.symm p.1
  have hι : ∀ p, ι p ∈ closedBall (0 : ℂ) 1 := fun p =>
    mem_closedBall_zero_iff.2 ((L.symm.norm_map p.1).trans_le (mem_closedBall_zero_iff.1 p.2))
  have hιs : ∀ {k : ℂ → X}, range (k ∘ ι) = k '' closedBall 0 1 ∧
      (k ∘ ι) '' {p | ‖p.1‖ = 1} = k '' sphere 0 1 := fun {k} => by
    refine ⟨?_, ?_⟩
    · rw [range_comp]
      refine congrArg (k '' ·) (Subset.antisymm (range_subset_iff.2 hι) fun w hw => ?_)
      exact ⟨⟨L w, mem_closedBall_zero_iff.2 ((L.norm_map w).trans_le
        (mem_closedBall_zero_iff.1 hw))⟩, L.symm_apply_apply w⟩
    · rw [image_comp]
      refine congrArg (k '' ·) (Set.ext fun w => ⟨?_, fun hw => ?_⟩)
      · rintro ⟨p, hp, rfl⟩
        exact mem_sphere_zero_iff_norm.2 ((L.symm.norm_map p.1).trans hp)
      · exact ⟨⟨L w, mem_closedBall_zero_iff.2 ((L.norm_map w).trans
          (mem_sphere_zero_iff_norm.1 hw)).le⟩, (L.norm_map w).trans
          (mem_sphere_zero_iff_norm.1 hw), L.symm_apply_apply w⟩
  have hemb : ∀ {k : ℂ → X}, IsDiscMap k → Continuous (k ∘ ι) ∧ Injective (k ∘ ι) := fun hk =>
    ⟨hk.continuousOn.comp_continuous (by fun_prop) hι,
      fun a b h => Subtype.ext (L.symm.injective (hk.injOn (hι a) (hι b) h))⟩
  -- the band as an annulus over the unit circle of the plane
  let κ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → Circle := fun u =>
    ⟨L.symm u.1, mem_sphere_zero_iff_norm.2
      ((L.symm.norm_map u.1).trans (mem_sphere_zero_iff_norm.1 u.2))⟩
  have hκc : Continuous κ := Continuous.subtype_mk (by fun_prop) _
  have hκi : Injective κ := fun u v h =>
    Subtype.ext (L.symm.injective (congrArg Subtype.val h))
  have hκs : Surjective κ := fun θ => ⟨⟨L θ, mem_sphere_zero_iff_norm.2
    ((L.norm_map θ.1).trans (Circle.norm_coe θ))⟩, Subtype.ext (L.symm_apply_apply θ.1)⟩
  let B' : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × I → X := fun x => B (κ x.1, x.2)
  have hB' : ∀ t, B' '' {x | x.2 = t} = B '' {x | x.2 = t} := fun t => by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(κ x.1, x.2), hx, rfl⟩
    · rintro ⟨⟨θ, s⟩, hs, rfl⟩
      obtain ⟨u, rfl⟩ := hκs θ
      exact ⟨(u, s), hs, rfl⟩
  have hB'r : range B' = range B := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(κ x.1, x.2), rfl⟩
    · rintro ⟨⟨θ, s⟩, rfl⟩
      obtain ⟨u, rfl⟩ := hκs θ
      exact ⟨(u, s), rfl⟩
  obtain ⟨k, hkc, hki, hkr, hku⟩ := exists_disc_union_annulus (hemb hf).1 (hemb hf).2
    (B := B') (hB.comp ((hκc.comp continuous_fst).prodMk continuous_snd))
    (fun x y h => Prod.ext (hκi (congrArg Prod.fst (hBi h))) (congrArg (fun v => v.2) (hBi h) :))
    (by rw [hιs.2, hB', hBf]) (by rw [hιs.1, hB'r, hB', hBf]; exact hfB)
  have hrim : k '' {p | ‖p.1‖ = 1} = g '' sphere 0 1 := by
    rw [← hBg, ← hB']
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      let u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩
      exact ⟨(u, 0), rfl, (hku u).symm⟩
    · rintro ⟨⟨u, t⟩, (rfl : t = 0), rfl⟩
      have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
      exact ⟨⟨u.1, sphere_subset_closedBall u.2⟩, hu, hku u⟩
  have hke : @IsEmbedding planeDisc X _ _ k :=
    (hkc.isClosedEmbedding (f := (k : planeDisc → X)) hki).isEmbedding
  have hge : @IsEmbedding planeDisc X _ _ (g ∘ ι) :=
    ((hemb hg).1.isClosedEmbedding (hemb hg).2).isEmbedding
  have hint : range k ∩ range (g ∘ ι) ⊆ k '' {p | ‖p.1‖ = 1} := by
    rw [hkr, hιs.1, hιs.1, hB'r, hrim]
    rintro y ⟨hy | hy, hyg⟩
    · exact (disjoint_left.1 hd hy hyg).elim
    · exact hgB ⟨hyg, hy⟩
  obtain ⟨s⟩ := nonempty_homeomorph_sphere_of_discs (f := k) (g := g ∘ ι) hke hge
    (hrim.trans hιs.2.symm) hint
  exact ⟨(Homeomorph.setCongr (by rw [hkr, hιs.1, hιs.1, hB'r])).trans s⟩

end Canon.IsDiscMap

end
