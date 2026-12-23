import Canon.Other.Proofs.Lemmas.Manifold.Regular.PairArcs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.SurfaceDisc
import Canon.Other.Proofs.Lemmas.Topology.CircleInjective
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies
import Canon.Other.Proofs.Lemmas.Topology.StarShapedBody

/-!
# Innermost discs with rims in a one-manifold

The rim of a disc that lies in a compact one-manifold is a whole circle of it. In a surface, if
some curve of the one-manifold bounds a singular disc, one bounds a disc free of it inside.

## Main results

* `Canon.IsDiscMap.rim_eq_component`
* `Canon.exists_innermost_rim`
-/

noncomputable section

open Set Metric Function Filter Topology

namespace Canon

variable {N : Type} [TopologicalSpace N] [T2Space N] {C : Set N}

/-- The rim of a disc in a compact one-manifold is one of its circles, apart from the rest. -/
theorem IsDiscMap.rim_eq_component {g : ℂ → N} (hg : IsDiscMap g) (hC : IsCompact C)
    (hA : HasArcs C) (hgC : g '' sphere 0 1 ⊆ C) :
    g '' sphere 0 1 = connectedComponentIn C (g 1) ∧
      ∀ p ∈ g '' sphere 0 1, ∀ᶠ y in 𝓝 p, y ∈ C → y ∈ g '' sphere 0 1 := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  set x : C := ⟨g 1, hgC (mem_image_of_mem g h1)⟩
  obtain ⟨hclo, ⟨e⟩⟩ := hA.connectedComponent_circle x
  have hmem : ∀ u : Circle, (u : ℂ) ∈ sphere (0 : ℂ) 1 := fun u =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)
  set γ : Circle → C := fun u => ⟨g u, hgC (mem_image_of_mem g (hmem u))⟩
  have hγ : Continuous γ := (hg.continuousOn.comp_continuous continuous_subtype_val
    fun u => sphere_subset_closedBall (hmem u)).subtype_mk _
  have hγi : Injective γ := fun u v h => Subtype.ext (hg.injOn
    (sphere_subset_closedBall (hmem u)) (sphere_subset_closedBall (hmem v))
    (congrArg Subtype.val h))
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hin : ∀ u, γ u ∈ connectedComponent x := fun u =>
    (isPreconnected_range hγ).subset_connectedComponent ⟨1, rfl⟩ (mem_range_self u)
  have hsurj := surjective_of_injective_circle
    (h := fun u => e ⟨γ u, hin u⟩) (e.continuous.comp (hγ.subtype_mk _))
    fun u v h => hγi (congrArg Subtype.val (e.injective h))
  have heq : g '' sphere 0 1 = Subtype.val '' connectedComponent x := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, hin ⟨z, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hz)⟩, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨u, hu⟩ := hsurj (e ⟨z, hz⟩)
      exact ⟨u, hmem u, congrArg (fun w : connectedComponent x => ((w : C) : N)) (e.injective hu)⟩
  refine ⟨heq.trans (connectedComponentIn_eq_image x.2).symm, fun p hp => ?_⟩
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 hclo.isOpen
  obtain ⟨z, hz, rfl⟩ := heq.subset hp
  filter_upwards [hO.mem_nhds (hOe.superset hz)] with y hy hyC
  exact heq.superset ⟨⟨y, hyC⟩, hOe.subset hy, rfl⟩

/-- **An innermost disc.** If a curve in a compact one-manifold bounds a singular disc in a
surface, one bounds a disc in it that is free of the one-manifold inside. -/
theorem exists_innermost_rim {X : Set N} (hX : HasPlaneCharts X) (hC : IsCompact C)
    (hA : HasArcs C) (hCX : C ⊆ X) {f : ℂ → N} (hf : ContinuousOn f (closedBall 0 1))
    (hfX : MapsTo f (closedBall 0 1) X) (hfi : InjOn f (sphere 0 1))
    (hfC : MapsTo f (sphere 0 1) C) :
    ∃ g : ℂ → N, IsDiscMap g ∧ MapsTo g (closedBall 0 1) X ∧ g '' sphere 0 1 ⊆ C ∧
      Disjoint (g '' ball 0 1) C := by
  classical
  let F : ℂ → X := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then ⟨f z, hfX hz⟩
    else ⟨f 0, hfX (mem_closedBall_self zero_le_one)⟩
  have hF : ∀ z ∈ closedBall (0 : ℂ) 1, (F z : N) = f z := fun z hz => by
    simp only [F, dif_pos hz]
  obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_injOn_sphere hX
    (IsInducing.subtypeVal.continuousOn_iff.2 (hf.congr fun z hz => hF z hz))
    fun z hz w hw e => hfi hz hw (by
      rw [← hF z (sphere_subset_closedBall hz), e, hF w (sphere_subset_closedBall hw)])
  set comps : Set N → Set (Set N) := fun B => connectedComponentIn C '' (C ∩ B)
  have hfin : (connectedComponentIn C '' C).Finite := finite_image_connectedComponentIn hC hA
  suffices key : ∀ (n : ℕ) (g : ℂ → N), IsDiscMap g → MapsTo g (closedBall 0 1) X →
      g '' sphere 0 1 ⊆ C → (comps (g '' ball 0 1)).ncard = n →
      ∃ g : ℂ → N, IsDiscMap g ∧ MapsTo g (closedBall 0 1) X ∧ g '' sphere 0 1 ⊆ C ∧
        Disjoint (g '' ball 0 1) C by
    refine key _ (fun z => (G z : N)) ⟨continuous_subtype_val.comp_continuousOn hG.continuousOn,
      Subtype.val_injective.comp_injOn hG.injOn⟩ (fun z _ => (G z).2) ?_ rfl
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, e⟩ := hGs.subset (mem_image_of_mem G hz)
    show (G z : N) ∈ C
    rw [← e, hF w (sphere_subset_closedBall hw)]
    exact hfC hw
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g hg hgX hgC hn
    by_cases hfree : Disjoint (g '' ball 0 1) C
    · exact ⟨g, hg, hgX, hgC, hfree⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, hvC⟩ := not_disjoint_iff.1 hfree
    set A := connectedComponentIn C (g v)
    have hrim : Disjoint A (g '' sphere 0 1) := disjoint_left.2 fun z hzA hzs => by
      have hv' : g v ∈ g '' sphere 0 1 := by
        rw [(hg.rim_eq_component hC hA hgC).1] at hzs ⊢
        rw [connectedComponentIn_eq hzs, ← connectedComponentIn_eq hzA]
        exact mem_connectedComponentIn hvC
      obtain ⟨w, hw, hwv⟩ := hv'
      have := hg.injOn (sphere_subset_closedBall hw) (ball_subset_closedBall hv) hwv
      exact (mem_ball_zero_iff.1 hv).ne (this ▸ mem_sphere_zero_iff_norm.1 hw)
    -- the circle lies inside and bounds there
    obtain ⟨γ, hγi, hγr⟩ := exists_circle_range_eq hC hA hvC
    set δ : Circle → ℂ := fun u => invFunOn g (closedBall 0 1) (γ u)
    have hAball : A ⊆ g '' ball 0 1 :=
      (hg.subset_or_disjoint_of_disjoint_rim hX hgX isPreconnected_connectedComponentIn
        ((connectedComponentIn_subset _ _).trans hCX) hrim).resolve_right fun h =>
        disjoint_left.1 h (mem_connectedComponentIn hvC)
          (mem_image_of_mem g (ball_subset_closedBall hv))
    have hmem : ∀ u, γ u ∈ g '' ball 0 1 := fun u => hAball (hγr.subset (mem_range_self u))
    have hδ : ∀ u, δ u ∈ ball (0 : ℂ) 1 ∧ g (δ u) = γ u := fun u => by
      obtain ⟨w, hw, hwu⟩ := hmem u
      have : δ u = w := by
        simp only [δ, ← hwu]
        exact hg.injOn.leftInvOn_invFunOn (ball_subset_closedBall hw)
      exact ⟨this ▸ hw, this.symm ▸ hwu⟩
    obtain ⟨T, hTc, hTi, hTS, hTo, hTb, -, hTf⟩ := exists_jordan_disc
      (γ := δ) ((continuousOn_invFunOn (isCompact_closedBall _ _) hg.continuousOn
        hg.injOn).comp_continuous γ.continuous fun u =>
          image_mono ball_subset_closedBall (hmem u))
      fun a b h => hγi (by rw [← (hδ a).2, h, (hδ b).2])
    have hTsub : T '' closedBall 0 1 ⊆ closedBall 0 1 := by
      refine Subset.trans ?_ (subset_of_frontier_subset hTb.isCompact_closure
        (convex_closedBall (0 : ℂ) 1) isClosed_closedBall (frontier_closure_subset.trans
          (hTf.trans_subset (range_subset_iff.2 fun u => ball_subset_closedBall (hδ u).1))))
      rintro _ ⟨w, hw, rfl⟩
      refine ((hTc w hw).mono ball_subset_closedBall).mem_closure_image ?_
      rwa [closure_ball _ one_ne_zero]
    have hTball : T '' ball 0 1 ⊆ ball 0 1 := by
      have h := interior_maximal ((image_mono ball_subset_closedBall).trans hTsub) hTo
      rwa [interior_closedBall _ one_ne_zero] at h
    have hgT : IsDiscMap (g ∘ T) := hg.comp ⟨hTc, hTi⟩ fun w hw => hTsub (mem_image_of_mem T hw)
    have hTA : (g ∘ T) '' sphere 0 1 = A := by
      rw [image_comp, hTS, ← range_comp, show A = range γ from hγr.symm]
      exact congrArg range (funext fun u => (hδ u).2)
    have hsub : (g ∘ T) '' ball 0 1 ⊆ g '' ball 0 1 := by
      rw [image_comp]
      exact image_mono hTball
    refine ih _ (hn ▸ ncard_lt_ncard ?_ (hfin.subset (image_mono inter_subset_left))) (g ∘ T) hgT
      (fun w hw => hgX (hTsub (mem_image_of_mem T hw)))
      (hTA.trans_subset (connectedComponentIn_subset _ _)) rfl
    refine ⟨image_mono (inter_subset_inter_right _ hsub), fun hle => ?_⟩
    obtain ⟨z, ⟨hzC, p, hp, rfl⟩, hzA⟩ := hle (mem_image_of_mem _ ⟨hvC, mem_image_of_mem g hv⟩)
    obtain ⟨q, hq, hqe⟩ := hTA.superset
      ((show connectedComponentIn C ((g ∘ T) p) = A from hzA) ▸ mem_connectedComponentIn hzC :
      (g ∘ T) p ∈ A)
    have := hgT.injOn (sphere_subset_closedBall hq) (ball_subset_closedBall hp) hqe
    exact (mem_ball_zero_iff.1 hp).ne (this ▸ mem_sphere_zero_iff_norm.1 hq)

end Canon
