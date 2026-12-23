import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.BallPiece
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.BallSide
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSideTopology
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.SwapBall
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideComponent
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.SurfaceDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.HandleRegion

/-!
# The ball split off by a cut along a trivial rim

When the rim of a cut bounds a disc in the edge and spheres bound balls in the cut side, one cap
and a part of that disc make a sphere in the cut edge, and its component of the cut side is a
ball. The rest of the cut side is closed, and the handle meets the ball in the one cap and the
rest in the other.

## Main results

* `Canon.Chartwise.IsHandleCut.mem_cap_of_mem_handleRegion`
* `Canon.Chartwise.IsHandleCut.exists_splitBall`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h h₁ : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ s : ℝ}

/-- A point of the handle in the cut side is on one of the caps. -/
theorem IsHandleCut.mem_cap_of_mem_handleRegion (hc : IsHandleCut h e τ h₁) (hs : s = 1 ∨ s = -1)
    {p : ℂ × ℝ} (hp : p ∈ handleRegion τ) (h0 : 0 ≤ h₁ (e p)) :
    e p ∈ capMap e τ s '' closedBall 0 1 ∨ e p ∈ capMap e τ (-s) '' closedBall 0 1 := by
  have hps : p ∈ slab τ := ⟨mem_closedBall_zero_iff.2
    (hp.1.trans (le_add_of_nonneg_right hc.pos.le)), abs_le.1 hp.2.1⟩
  refine hc.mem_caps_of_eq_zero hs hps (le_antisymm (not_lt.1 fun hlt => ?_) h0)
  exact hp.2.2.not_gt ((hc.pos_iff_chart p (hc.slab_subset hps)).1 hlt)

variable [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- A cut along a trivial rim in a side where spheres bound balls splits off a ball: a closed part
of the cut side with simply connected inside, with one cap and without the other, and closed
rest. -/
theorem IsHandleCut.exists_splitBall (hc : IsHandleCut h e τ h₁) (hh : IsCompactSide h)
    (hh₁ : IsCompactSide h₁) (hb : SpheresBoundBalls {x | 0 < h₁ x}) (he : IsMeridianChart h e)
    (hrim : BoundsDiscIn {x | h x = 0} ((fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ K : Set N, K ⊆ {x | 0 ≤ h₁ x} ∧ IsClosed K ∧
      IsClosed ({x | 0 ≤ h₁ x} \ K) ∧ IsSimplyConnected (K ∩ {x | 0 < h₁ x}) ∧
      capMap e τ s '' closedBall 0 1 ⊆ K ∧
      Disjoint (capMap e τ (-s) '' closedBall 0 1) K := by
  have hτ := hc.pos
  have hmem : ∀ u : ℂ, ∀ t : ℝ, ‖u‖ = 1 → |t| ≤ τ → (u, t) ∈ e.source := fun u t hu ht =>
    hc.slab_subset ⟨mem_closedBall_zero_iff.2 (by linarith), abs_le.1 ht⟩
  have hX : HasPlaneCharts {x // h x = 0} := hasPlaneCharts_of_manifoldInterior_eq_univ
    (compl_empty_iff.1 (manifoldBoundary_zeros_eq_empty hh.contMDiff hh.regular))
  have hX₁ : HasPlaneCharts {x // h₁ x = 0} := hasPlaneCharts_of_manifoldInterior_eq_univ
    (compl_empty_iff.1 (manifoldBoundary_zeros_eq_empty hh₁.contMDiff hh₁.regular))
  obtain ⟨q, hq, hqz, hqs⟩ := hrim.exists_discMap
  obtain ⟨s, hs, g, hg, hgz, hgs, hg0, hgle⟩ :=
    he.exists_nestedDisc hX hτ le_rfl hmem hq hqz hqs
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hss : s * s = 1 := by rw [← abs_mul_abs_self, hs1, one_mul]
  have habs : ∀ t : ℝ, |t| = |s * t| := fun t => by rw [abs_mul, hs1, one_mul]
  -- the band below the height `τ` misses the disc
  have hband : ∀ u t, ‖u‖ = 1 → |t| ≤ τ → e (u, t) ∈ g '' closedBall 0 1 → t = s * τ := by
    intro u t hu ht hm
    have h0 := hgle u t hu ht hm
    have h1 : s * t ≤ τ := (le_abs_self _).trans ((habs t).symm.trans_le ht)
    rcases h1.lt_or_eq with hlt | heq
    · exfalso
      set J : Set ℝ := {r | s * r ∈ Ico 0 τ}
      have hJc : IsPreconnected J := by
        have : J = (fun r => s * r) '' Ico 0 τ := by
          ext r
          exact ⟨fun hr => ⟨s * r, hr, show s * (s * r) = r by rw [← mul_assoc, hss, one_mul]⟩,
            by
              rintro ⟨r', hr', rfl⟩
              show s * (s * r') ∈ Ico 0 τ
              rwa [← mul_assoc, hss, one_mul]⟩
        rw [this]
        exact isPreconnected_Ico.image _ (continuous_const.mul continuous_id).continuousOn
      have hJ : ∀ r ∈ J, |r| ≤ τ := fun r hr => by
        rw [habs r, abs_of_nonneg hr.1]
        exact hr.2.le
      set C := e '' (sphere (0 : ℂ) 1 ×ˢ J)
      have hCsrc : sphere (0 : ℂ) 1 ×ˢ J ⊆ e.source := fun p hp =>
        hmem p.1 p.2 (mem_sphere_zero_iff_norm.1 hp.1) (hJ _ hp.2)
      have hC : IsPreconnected C :=
        ((isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1).prod hJc).image _
          (e.continuousOn.mono hCsrc)
      have hCX : C ⊆ {x | h x = 0} := by
        rintro _ ⟨p, hp, rfl⟩
        exact (he.eq_zero_iff p (hCsrc hp)).2 (mem_sphere_zero_iff_norm.1 hp.1)
      have hCd : Disjoint C (g '' sphere 0 1) := by
        rw [hgs]
        refine disjoint_left.2 ?_
        rintro _ ⟨p, hp, rfl⟩ ⟨v, hv, hve⟩
        have h2 : s * τ = p.2 := congrArg Prod.snd (e.injOn (hmem v _
          (mem_sphere_zero_iff_norm.1 hv) (by rw [← habs, abs_of_pos hτ])) (hCsrc hp) hve)
        have h3 : s * p.2 < τ := hp.2.2
        rw [← h2, ← mul_assoc, hss, one_mul] at h3
        exact lt_irrefl _ h3
      have hin : ∀ {u r}, ‖u‖ = 1 → r ∈ J → e (u, r) ∈ C := fun hu hr =>
        mem_image_of_mem e ⟨mem_sphere_zero_iff_norm.2 hu, hr⟩
      rcases hg.subset_or_disjoint_of_disjoint_rim hX hgz hC hCX hCd with hsub | hdis
      · exact hg0 1 (by simp) (image_mono ball_subset_closedBall
          (hsub (hin (u := 1) (by simp) (show s * 0 ∈ Ico 0 τ by simpa using hτ))))
      · exact disjoint_left.1 hdis (hin hu ⟨h0, hlt⟩) hm
    · rw [← one_mul t, ← hss, mul_assoc, heq]
  -- the sphere
  set Z := g '' closedBall 0 1 ∪ capMap e τ s '' closedBall 0 1
  have hrimeq : g '' sphere 0 1 = capMap e τ s '' sphere 0 1 := hgs.trans capMap_image_sphere.symm
  have hcap : ∀ {σ : ℝ} {w : ℂ}, |σ| = 1 → w ∈ closedBall (0 : ℂ) 1 →
      h (capMap e τ σ w) = 0 → ‖w‖ = 1 := fun hσ hw h0 =>
    (he.eq_zero_iff _ (hc.slab_subset
      (mem_slab_of_height hτ (mem_closedBall_zero_iff.1 hw) hσ.le))).1 h0
  obtain ⟨φ⟩ := (isDiscMap_capMap hτ hc.slab_subset hs1).nonempty_homeomorph_sphere_union hg
    hrimeq.symm fun w hw ⟨z, hz, hzw⟩ => hcap hs1 hw (hzw ▸ hgz hz)
  have hZk : Z ⊆ {x | h₁ x = 0} := by
    rintro x (hx | ⟨w, hw, rfl⟩)
    swap
    · exact hc.apply_capMap hs1 (mem_closedBall_zero_iff.1 hw)
    have h0 : h x = 0 := by
      obtain ⟨z, hz, rfl⟩ := hx
      exact hgz hz
    by_cases hxs : x ∈ e '' slab τ
    swap
    · exact (hc.eq_zero_iff x hxs).2 h0
    obtain ⟨⟨u, t⟩, hp, rfl⟩ := hxs
    have hu : ‖u‖ = 1 := (he.eq_zero_iff _ (hc.slab_subset hp)).1 h0
    have ht := hband u t hu (abs_le.2 hp.2) hx
    refine (hc.eq_zero_iff_chart _ (hc.slab_subset hp)).2 ?_
    rw [handleModel_of_le hτ (show τ ≤ |t| by rw [ht, ← habs, abs_of_pos hτ]), hu]
    norm_num
  let φ' : Z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (Homeomorph.setCongr (union_comm _ _)).trans φ
  have hZne : Z.Nonempty :=
    ⟨g 0, .inl (mem_image_of_mem g (mem_closedBall_self zero_le_one))⟩
  obtain ⟨z₀, hz₀⟩ := hZne
  have hZpre : IsPreconnected Z := by
    refine IsPreconnected.union' ?_ hg.isPreconnected_image
      (isDiscMap_capMap hτ hc.slab_subset hs1).isPreconnected_image
    obtain ⟨x, hx⟩ := (hrimeq ▸ ((NormedSpace.sphere_nonempty (x := (0 : ℂ)) (r := 1)).2
      zero_le_one).image g : (capMap e τ s '' sphere 0 1).Nonempty)
    exact ⟨x, image_mono sphere_subset_closedBall (hrimeq ▸ hx),
      image_mono sphere_subset_closedBall hx⟩
  have hZc : IsCompact Z :=
    hg.isCompact_image.union (isDiscMap_capMap hτ hc.slab_subset hs1).isCompact_image
  have hcomp : connectedComponentIn {x | h₁ x = 0} z₀ = Z := by
    refine Subset.antisymm ?_ (hZpre.subset_connectedComponentIn hz₀ hZk)
    set T : Set {x // h₁ x = 0} := Subtype.val ⁻¹' Z
    have hTo : IsOpen T := isOpen_of_homeomorph_sphere hX₁
      (({ toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hZk x.2⟩, x.2⟩
          left_inv := fun x => rfl
          right_inv := fun x => rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop } : T ≃ₜ Z).trans φ')
    have hTc : IsClopen T := ⟨hZc.isClosed.preimage continuous_subtype_val, hTo⟩
    rw [connectedComponentIn_eq_image (show z₀ ∈ {x | h₁ x = 0} from hZk hz₀)]
    rintro _ ⟨x, hx, rfl⟩
    exact hTc.connectedComponent_subset (show (⟨z₀, hZk hz₀⟩ : {x // h₁ x = 0}) ∈ T from hz₀) hx
  -- its component of the cut side
  obtain ⟨E⟩ := hh₁.nonempty_homeomorph_closedBall hb (hZk hz₀)
    ⟨(Homeomorph.setCongr hcomp).trans φ'⟩
  have := hh₁.locallyPathConnectedSpace
  have hz₁ : 0 ≤ h₁ z₀ := (hZk hz₀).ge
  obtain ⟨k, hk, hkK, hkpos, hkzero⟩ := hh₁.exists_component hz₁
  set K := connectedComponentIn {x | 0 ≤ h₁ x} z₀
  let Ek : {x // 0 ≤ k x} ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (Homeomorph.setCongr hkK).trans E
  have hKZ : K ∩ {x | h₁ x = 0} ⊆ Z := by
    rw [← hkzero, ← hcomp]
    refine (hk.isPreconnected_zeros_of_homeomorph Ek).subset_connectedComponentIn ?_ ?_
    · rw [hkzero]
      exact ⟨mem_connectedComponentIn hz₁, hZk hz₀⟩
    · rw [hkzero]
      exact inter_subset_right
  have hKsub : K ⊆ {x | 0 ≤ h₁ x} := connectedComponentIn_subset _ _
  have hclosed : IsClosed {x | 0 ≤ h₁ x} :=
    isClosed_le continuous_const hh₁.contMDiff.continuous
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1
    (isOpen_connectedComponent (x := (⟨z₀, hz₁⟩ : {x | 0 ≤ h₁ x})))
  refine ⟨s, hs, K, hKsub, hkK ▸ isClosed_le continuous_const hk.contMDiff.continuous, ?_,
    hkpos ▸ hk.isSimplyConnected_pos_of_homeomorph Ek, ?_, ?_⟩
  · have : {x | 0 ≤ h₁ x} \ K = {x | 0 ≤ h₁ x} \ O := by
      refine Set.ext fun x => and_congr_right fun hx => not_congr ?_
      have := Set.ext_iff.1 hOe ⟨x, hx⟩
      simp only [K, connectedComponentIn_eq_image (show z₀ ∈ {x | 0 ≤ h₁ x} from hz₁)]
      exact ⟨fun ⟨y, hy, hyx⟩ => this.2 (by rwa [← Subtype.ext (a1 := y) (a2 := ⟨x, hx⟩) hyx]),
        fun hxO => ⟨_, this.1 hxO, rfl⟩⟩
    rw [this]
    exact hclosed.sdiff hO
  · exact (subset_union_right.trans (hcomp.ge.trans (connectedComponentIn_mono z₀
      (fun x (hx : h₁ x = 0) => hx.ge)))).trans subset_rfl
  · refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ hxK
    have hs1' : |(-s)| = 1 := by rw [abs_neg, hs1]
    have hw1 := mem_closedBall_zero_iff.1 hw
    rcases hKZ ⟨hxK, hc.apply_capMap hs1' hw1⟩ with hx | ⟨v, hv, hve⟩
    · have hn : ‖w‖ = 1 := hcap hs1' hw (by
        obtain ⟨z, hz, hze⟩ := hx
        exact hze ▸ hgz hz)
      have := hband w (-s * τ) hn (by rw [abs_mul, hs1', one_mul, abs_of_pos hτ])
        (by simpa [capMap, handleHeight_of_norm_eq hn] using hx)
      rcases hs with rfl | rfl <;> linarith
    · have h2 := e.injOn (hc.slab_subset (mem_slab_of_height hτ (mem_closedBall_zero_iff.1 hv)
        hs1.le)) (hc.slab_subset (mem_slab_of_height hτ hw1 hs1'.le)) hve
      have h3 : v = w := congrArg Prod.fst h2
      subst h3
      have h4 : s * handleHeight τ v = -s * handleHeight τ v := congrArg Prod.snd h2
      have hH := (handleHeight_mem hτ hw1).1
      rcases hs with rfl | rfl <;> linarith

end Canon.Chartwise
