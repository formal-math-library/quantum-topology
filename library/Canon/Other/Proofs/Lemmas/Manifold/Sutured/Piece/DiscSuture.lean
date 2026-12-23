import Canon.Other.Proofs.Lemmas.Manifold.Regular.PairArcs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.DiscPart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Bigon
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band
import Canon.Other.Proofs.Lemmas.Topology.StarShapedBody

/-!
# Sutures in discs of the edge of a taut piece

An innermost suture in a disc of the edge bounds a disc component of one half of the edge, which
a taut piece has only if that disc and the other half make up a sphere, the whole edge. Then the
suture is all of the sutures. With a filled suture no other bounds a disc in the edge off the
filled ones.

## Main results

* `Canon.Sutured.Piece.IsTaut.suture_of_disc`, `Canon.Sutured.Piece.IsTaut.noTrivialCircle_sutures`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {P : Piece N}

/-- In a disc of the edge that holds a suture component an innermost one bounds a disc free of
sutures inside. -/
private theorem exists_innermost {f : ℂ → N} (hf : IsDiscMap f)
    (hfE : MapsTo f (closedBall 0 1) P.edge) [SigmaCompactSpace N] {x : N} (hx : x ∈ P.sutures)
    (hsub : connectedComponentIn P.sutures x ⊆ f '' closedBall 0 1) :
    ∃ y ∈ P.sutures, ∃ G : ℂ → N, IsDiscMap G ∧ G '' closedBall 0 1 ⊆ f '' closedBall 0 1 ∧
      G '' sphere 0 1 = connectedComponentIn P.sutures y ∧ ∀ v ∈ ball 0 1, G v ∉ P.sutures := by
  -- each component in the disc bounds a disc there
  have hdisc : ∀ y ∈ P.sutures, connectedComponentIn P.sutures y ⊆ f '' closedBall 0 1 →
      ∃ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1) ∧ InjOn F (closedBall 0 1) ∧
        F '' closedBall 0 1 ⊆ closedBall 0 1 ∧ IsOpen (F '' ball 0 1) ∧
        Bornology.IsBounded (F '' ball 0 1) ∧ IsPreconnected (F '' ball 0 1)ᶜ ∧
        frontier (F '' ball 0 1) = F '' sphere 0 1 ∧
        f '' (F '' sphere 0 1) = connectedComponentIn P.sutures y := by
    intro y hy hyD
    obtain ⟨γ, hγi, hγr⟩ := exists_circle_range_eq P.isCompact_sutures P.hasArcs_sutures hy
    set δ : Circle → ℂ := fun θ => invFunOn f (closedBall 0 1) (γ θ)
    have hmem : ∀ θ, γ θ ∈ f '' closedBall 0 1 := fun θ => hyD (hγr.subset (mem_range_self θ))
    have hδ : ∀ θ, f (δ θ) = γ θ ∧ δ θ ∈ closedBall (0 : ℂ) 1 := fun θ =>
      ⟨invFunOn_eq (hmem θ), invFunOn_mem (hmem θ)⟩
    have hδc : Continuous δ := (continuousOn_invFunOn (isCompact_closedBall _ _) hf.continuousOn
      hf.injOn).comp_continuous γ.continuous hmem
    have hδi : Injective δ := fun a b h => hγi (by rw [← (hδ a).1, h, (hδ b).1])
    obtain ⟨F, hFc, hFi, hFS, hFo, hFb, hFp, hFf⟩ := exists_jordan_disc hδc hδi
    refine ⟨F, hFc, hFi, ?_, hFo, hFb, hFp, hFf.trans hFS.symm, ?_⟩
    · refine Subset.trans ?_ (subset_of_frontier_subset hFb.isCompact_closure
        (convex_closedBall (0 : ℂ) 1) isClosed_closedBall (frontier_closure_subset.trans
          (hFf.trans_subset (range_subset_iff.2 fun θ => (hδ θ).2))))
      rintro _ ⟨v, hv, rfl⟩
      refine ((hFc v hv).mono ball_subset_closedBall).mem_closure_image ?_
      rwa [closure_ball _ one_ne_zero]
    · rw [hFS, ← range_comp, ← hγr]
      exact congrArg range (funext fun θ => (hδ θ).1)
  set comps := {C | ∃ z ∈ P.sutures, C = connectedComponentIn P.sutures z}
  suffices H : ∀ (k : ℕ) (y : N) (F : ℂ → ℂ), y ∈ P.sutures → ContinuousOn F (closedBall 0 1) →
      InjOn F (closedBall 0 1) → F '' closedBall 0 1 ⊆ closedBall 0 1 →
      IsPreconnected (F '' ball 0 1)ᶜ → Bornology.IsBounded (F '' ball 0 1) →
      f '' (F '' sphere 0 1) = connectedComponentIn P.sutures y →
      {C ∈ comps | C ⊆ f '' (F '' ball 0 1)}.ncard = k →
      ∃ y ∈ P.sutures, ∃ G : ℂ → N, IsDiscMap G ∧ G '' closedBall 0 1 ⊆ f '' closedBall 0 1 ∧
        G '' sphere 0 1 = connectedComponentIn P.sutures y ∧ ∀ v ∈ ball 0 1, G v ∉ P.sutures by
    obtain ⟨F, hFc, hFi, hFs, -, hFb, hFp, -, hFS⟩ := hdisc x hx hsub
    exact H _ x F hx hFc hFi hFs hFp hFb hFS rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro y F hy hFc hFi hFs hFp hFb hFS hk
    have hG : IsDiscMap (f ∘ F) := hf.comp ⟨hFc, hFi⟩ fun v hv => hFs (mem_image_of_mem F hv)
    by_cases hfree : ∀ v ∈ ball 0 1, f (F v) ∉ P.sutures
    · exact ⟨y, hy, f ∘ F, hG, by rw [image_comp]; exact image_mono hFs,
        by rw [image_comp]; exact hFS, hfree⟩
    push Not at hfree
    obtain ⟨v, hv, hvS⟩ := hfree
    set C := connectedComponentIn P.sutures (f (F v))
    have hGE : MapsTo (f ∘ F) (closedBall 0 1) P.edge :=
      fun w hw => hfE (hFs (mem_image_of_mem F hw))
    have hne : Disjoint C ((f ∘ F) '' sphere 0 1) := by
      rw [image_comp, hFS]
      refine disjoint_left.2 fun z hz hz' => ?_
      have hvy : f (F v) ∈ connectedComponentIn P.sutures y :=
        connectedComponentIn_eq hz' ▸ connectedComponentIn_eq hz ▸ mem_connectedComponentIn hvS
      rw [← hFS, ← image_comp] at hvy
      obtain ⟨w, hw, hwv⟩ := hvy
      have := hG.injOn (sphere_subset_closedBall hw) (ball_subset_closedBall hv) hwv
      rw [this, mem_sphere_zero_iff_norm] at hw
      exact (mem_ball_zero_iff.1 hv).ne hw
    have hCball : C ⊆ f '' (F '' ball 0 1) := by
      rw [← image_comp]
      refine (hG.subset_or_disjoint_of_disjoint_rim P.hasPlaneCharts_edge hGE
        isPreconnected_connectedComponentIn
        ((connectedComponentIn_subset _ _).trans fun z hz => hz.1) hne).resolve_right fun h => ?_
      exact disjoint_left.1 h (mem_connectedComponentIn hvS)
        (mem_image_of_mem (f ∘ F) (ball_subset_closedBall hv))
    have hFball : F '' ball 0 1 ⊆ closedBall 0 1 := (image_mono ball_subset_closedBall).trans hFs
    obtain ⟨F', hFc', hFi', hFs', hFo', hFb', hFp', hFf', hFS'⟩ :=
      hdisc (f (F v)) hvS (hCball.trans (image_mono hFball))
    have hin : F' '' closedBall 0 1 ⊆ F '' ball 0 1 := by
      have hfr : frontier (F' '' ball 0 1) ⊆ F '' ball 0 1 := by
        rw [hFf']
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨p, hp, hpe⟩ := hCball (hFS'.subset (mem_image_of_mem f (mem_image_of_mem F' hw)))
        exact hf.injOn (hFball hp) (hFs' (mem_image_of_mem F' (sphere_subset_closedBall hw))) hpe
          ▸ hp
      refine Subset.trans ?_ (closure_subset_of_frontier_subset hFb hFp hFo' hFb' hfr)
      rintro _ ⟨w, hw, rfl⟩
      refine ((hFc' w hw).mono ball_subset_closedBall).mem_closure_image ?_
      rwa [closure_ball _ one_ne_zero]
    refine ih _ (hk ▸ ncard_lt_ncard ⟨fun D hD => ⟨hD.1, hD.2.trans (image_mono
        ((image_mono ball_subset_closedBall).trans hin))⟩, fun hle => ?_⟩
      (P.finite_sutures_components.subset fun D hD => hD.1)) _ F' hvS hFc' hFi' hFs' hFp' hFb'
      hFS' rfl
    obtain ⟨-, hC'⟩ := hle (⟨⟨f (F v), hvS, rfl⟩, hCball⟩ :
      C ∈ {C ∈ comps | C ⊆ f '' (F '' ball 0 1)})
    obtain ⟨-, ⟨p, hp, rfl⟩, hpe⟩ := hC' (mem_connectedComponentIn hvS)
    obtain ⟨-, ⟨q, hq, rfl⟩, hqe⟩ :=
      hFS'.symm.subset (mem_connectedComponentIn hvS)
    have h := hFi' (ball_subset_closedBall hp) (sphere_subset_closedBall hq)
      (hf.injOn (hFs' (mem_image_of_mem F' (ball_subset_closedBall hp)))
        (hFs' (mem_image_of_mem F' (sphere_subset_closedBall hq))) (hpe.trans hqe.symm))
    rw [h, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hq] at hp
    exact lt_irrefl _ hp

variable [SigmaCompactSpace N]

/-- In a taut piece a disc of the edge free of filled sutures holds no whole suture component,
unless the edge is a sphere with one suture and nothing to fill. -/
theorem IsTaut.suture_of_disc (hN : IsOrientableManifold 3 N) (hP : P.IsTaut) {f : ℂ → N}
    (hd : IsDiscMap f) (hf : MapsTo f (closedBall 0 1) (P.edge \ P.filled)) {x : N}
    (hx : x ∈ P.sutures)
    (hsub : connectedComponentIn P.sutures x ⊆ f '' closedBall 0 1) :
    IsConnected P.sutures ∧ P.filled = ∅ ∧
      Nonempty (P.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  classical
  obtain ⟨y, hy, G, hG, hGsub, hGS, hGfree⟩ := exists_innermost hd (fun v hv => (hf hv).1) hx hsub
  have hGU : MapsTo G (closedBall 0 1) (P.edge \ P.filled) := fun v hv => by
    obtain ⟨w, hw, e⟩ := hGsub (mem_image_of_mem G hv)
    exact e ▸ hf hw
  have hGE : MapsTo G (closedBall 0 1) P.edge := fun v hv => (hGU hv).1
  have hS0 : ∀ v ∈ sphere (0 : ℂ) 1, P.sign (G v) = 0 := fun v hv =>
    (connectedComponentIn_subset P.sutures y (hGS.subset (mem_image_of_mem G hv))).2
  -- the inside has one sign
  obtain ⟨a, ha, hpos⟩ : ∃ a : ℝ, |a| = 1 ∧ ∀ v ∈ ball (0 : ℂ) 1, 0 < a * P.sign (G v) := by
    have hne : ∀ v ∈ ball (0 : ℂ) 1, P.sign (G v) ≠ 0 := fun v hv h =>
      hGfree v hv ⟨hGE (ball_subset_closedBall hv), h⟩
    have hpc : IsPreconnected ((fun v => P.sign (G v)) '' ball (0 : ℂ) 1) :=
      (convex_ball _ _).isPreconnected.image _ (P.continuous_sign.comp_continuousOn
        (hG.continuousOn.mono ball_subset_closedBall))
    by_cases h : ∀ v ∈ ball (0 : ℂ) 1, 0 < P.sign (G v)
    · exact ⟨1, abs_one, fun v hv => by rw [one_mul]; exact h v hv⟩
    push Not at h
    obtain ⟨v₀, hv₀, hle⟩ := h
    refine ⟨-1, by simp, fun v hv => ?_⟩
    by_contra hcon
    rw [neg_one_mul, not_lt, neg_nonpos] at hcon
    obtain ⟨w, hw, hw0⟩ := hpc.Icc_subset (mem_image_of_mem _ hv₀) (mem_image_of_mem _ hv)
      (show (0 : ℝ) ∈ Icc _ _ from ⟨hle, hcon⟩)
    exact hne w hw hw0
  set R := {z | P.height z = 0 ∧ a * P.sign z ≤ 0}
  set E := G '' closedBall 0 1
  have hrim : MapsTo G (sphere 0 1) P.sutures := fun v hv => ⟨hGE (sphere_subset_closedBall hv),
    hS0 v hv⟩
  have hsub' : R ∪ E ⊆ P.edge := union_subset (fun z hz => hz.1) (mapsTo_iff_image_subset.1 hGE)
  obtain ⟨q, hq, ⟨φ⟩⟩ : ∃ q ∈ R ∪ E, Nonempty (connectedComponentIn (R ∪ E) q ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    by_contra hne
    have hs : SphereFree (R ∪ E) := fun q hq => ⟨fun φ => hne ⟨q, hq, ⟨φ⟩⟩⟩
    exact hP.not_sphereFree_union_disc hN ha hG.continuousOn hG.injOn hGE hrim hpos
      (hP.sphereFree_anti subset_union_left hsub' hs)
      (hP.sphereFree_anti subset_union_right hsub' hs) hs
  have heq := hP.eq_edge_of_sphere hsub' hq ⟨φ⟩
  have hcov : P.edge ⊆ R ∪ E := heq.ge.trans (connectedComponentIn_subset _ _)
  have hsut : P.sutures = connectedComponentIn P.sutures y := by
    refine (connectedComponentIn_subset _ _).antisymm' fun s hs => ?_
    obtain ⟨U, hU, S, hSE, -, hSpos, -, hcl⟩ := P.exists_nhds_isPreconnected_part ha hs
    -- the edge near a suture on the side of the disc is in it
    have hsE : s ∈ E := hG.isCompact_image.isClosed.closure_subset_iff.2
      (fun z hz => (hcov (hSE hz)).resolve_left fun h => (hSpos z hz).not_ge h.2)
      (hcl s (mem_of_mem_nhds hU) hs.1 (by rw [hs.2, mul_zero]))
    obtain ⟨v, hv, rfl⟩ := hsE
    rw [← ball_union_sphere] at hv
    exact hv.elim (fun hv => absurd hs (hGfree v hv)) fun hv => hGS.subset (mem_image_of_mem G hv)
  refine ⟨hsut ▸ isConnected_connectedComponentIn_iff.2 hy,
    eq_empty_of_forall_notMem fun z hz => ?_, ⟨(Homeomorph.setCongr heq.symm).trans φ⟩⟩
  have hzs : z ∈ P.sutures := P.filled_subset hz
  obtain ⟨v, hv, rfl⟩ := hGS.symm.subset (hsut.subset hzs)
  exact (hGU (sphere_subset_closedBall hv)).2 hz

/-- With a filled suture no other suture of a taut piece bounds a disc in the edge off the filled
ones. -/
theorem IsTaut.noTrivialCircle_sutures (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hf : P.filled.Nonempty) :
    NoTrivialCircle (P.edge \ P.filled) (P.sutures \ P.filled) := fun g hg hgU hgS => by
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have hx := (hgS h1).1
  obtain ⟨e⟩ := P.nonempty_homeomorph_circle_of_mem_sutures hx
  have hrim : g '' sphere 0 1 ⊆ connectedComponentIn P.sutures (g 1) :=
    ((isPreconnected_sphere (by simp) _ _).image _
      (hg.continuousOn.mono sphere_subset_closedBall)).subset_connectedComponentIn
        (mem_image_of_mem g h1) (hgS.mono_right sdiff_subset).image_subset
  have hc : ∀ z : Circle, (z : ℂ) ∈ sphere (0 : ℂ) 1 := fun z => by simp [Circle.norm_coe]
  let i : Circle → connectedComponentIn P.sutures (g 1) := fun z =>
    ⟨g z, hrim (mem_image_of_mem g (hc z))⟩
  have hi : Continuous i := Continuous.subtype_mk (hg.continuousOn.comp_continuous
    continuous_subtype_val fun z => sphere_subset_closedBall (hc z)) _
  have hsur := surjective_of_injective_circle (e.continuous.comp hi)
    (e.injective.comp fun z w h => Subtype.ext (hg.injOn (sphere_subset_closedBall
      (hc z)) (sphere_subset_closedBall (hc w)) (congrArg Subtype.val h)))
  refine hf.ne_empty (hP.suture_of_disc hN hg hgU hx fun y hy => ?_).2.1
  obtain ⟨z, hz⟩ := hsur (e ⟨y, hy⟩)
  exact ⟨z, sphere_subset_closedBall (hc z),
    congrArg Subtype.val (e.injective hz)⟩

end Canon.Sutured.Piece
