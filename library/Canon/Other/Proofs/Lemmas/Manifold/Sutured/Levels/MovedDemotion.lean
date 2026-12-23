import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Demotion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.MovedLevels
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.DiscSuture
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.SameSets
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.Demotion
import Canon.Other.Proofs.Lemmas.Topology.Plane.Caratheodory

/-!
# Moved levels after a demotion

A curve of a level that is trivial only when fewer sutures are filled bounds a disc through which
a filled suture runs. The suture does not lie in the disc, as the demoted piece is taut and still
has filled sutures, and crosses the rim transversally, so meets it twice, and these two crossings
stay in all moves of the curve. So the index does not rise in a demotion, and a piece that has
levels in a window up to a move that fixes the knot has them after a demotion.

## Main results

* `Canon.Sutured.Piece.IsRegularLevel.two_le_minCrossing_of_trivial`
* `Canon.Sutured.IsLevelChain.of_filled_subset`
* `Canon.Sutured.HasMovedLevels.of_isDemotion`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

namespace Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P P' : Piece N} {z : N → ℝ} {r : ℝ}

/-- A transverse level meets the sutures in finitely many points. -/
theorem finite_level_inter_sutures [T2Space N] (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hst : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x)) :
    (P.sutures ∩ z ⁻¹' {r}).Finite := by
  have hc : IsCompact (P.sutures ∩ z ⁻¹' {r}) :=
    P.isCompact_sutures.inter_right (isClosed_singleton.preimage hz.continuous)
  refine hc.finite (isDiscrete_iff_discreteTopology.2 (discreteTopology_iff_isOpen_singleton.2
    fun ⟨p, hp, hpz⟩ => ?_))
  obtain ⟨e, hpe, he⟩ := exists_submersionChart
    (P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space hz))
    (hst p hp.1 hp.2 hpz) (k := 0) (by simp)
  rw [show ({⟨p, hp, hpz⟩} : Set ↥(P.sutures ∩ z ⁻¹' {r})) = Subtype.val ⁻¹' e.source from ?_]
  · exact e.open_source.preimage continuous_subtype_val
  refine Subset.antisymm (fun x hx => ?_) fun ⟨x, hxs, hxz⟩ hx => Subtype.ext ?_
  · rw [mem_singleton_iff.1 hx]; exact hpe
  · refine e.injOn hx hpe (Prod.ext ?_ (Subsingleton.elim _ _))
    rw [he x hx, he p hpe]
    simp [show P.height x = 0 from hxs.1, show P.height p = 0 from hp.1,
      show P.sign x = 0 from hxs.2, show P.sign p = 0 from hp.2, show z x = r from hxz,
      show z p = r from hpz]

variable [T2Space N]

/-- A suture that crosses a curve of a transverse level in one point only and meets the inside of
a disc bounded by the curve lies in the disc. -/
private theorem subset_disc_of_subsingleton (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hst : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x))
    {f : ℂ → N} (hd : IsDiscMap f) (hfE : MapsTo f (closedBall 0 1) P.edge)
    (hc : f '' sphere 0 1 ∈ P.levelCurves z r) {p : N} (hp : p ∈ P.sutures)
    (hpc : p ∈ f '' sphere 0 1)
    (honly : ∀ q ∈ connectedComponentIn P.sutures p, q ∈ f '' sphere 0 1 → q = p) :
    connectedComponentIn P.sutures p ⊆ f '' closedBall 0 1 := by
  set c := f '' sphere 0 1
  set ℓ := connectedComponentIn P.sutures p
  have hpz : z p = r := (Pattern.subset_of_mem_curves _ hc hpc).2
  have hcomp : connectedComponentIn (P.edge ∩ z ⁻¹' {r}) p = c := by
    obtain ⟨a, -, ha⟩ := hc
    have hpa : p ∈ connectedComponentIn (P.pattern.edge ∩ z ⁻¹' {r}) a := ha.symm ▸ hpc
    exact (connectedComponentIn_eq hpa).symm.trans ha
  obtain ⟨e, hpe, he⟩ := exists_submersionChart
    (P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space hz))
    (hst p hp.1 hp.2 hpz) (k := 0) (by simp)
  have hep : (e p).1 = (0, 0, r) := by
    rw [he p hpe, show P.height p = 0 from hp.1, show P.sign p = 0 from hp.2, hpz]
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (e.map_source hpe))
  set B : Set (ℝ × ℝ × ℝ) := ball (0, 0, r) R
  set ψ : ℝ × ℝ × ℝ → N := fun w => e.symm (w, (e p).2)
  have hψt : ∀ w ∈ B, (w, (e p).2) ∈ e.target := fun w hw => hball (by
    rw [Metric.mem_ball, Prod.dist_eq, hep, dist_self, max_eq_left dist_nonneg]
    exact hw)
  have hG : ∀ w ∈ B, P.height (ψ w) = w.1 ∧ P.sign (ψ w) = w.2.1 ∧ z (ψ w) = w.2.2 :=
    fun w hw => by
      have h := he _ (e.map_target (hψt w hw))
      rw [e.right_inv (hψt w hw)] at h
      have h' : (w : ℝ × ℝ × ℝ) = (P.height (ψ w), P.sign (ψ w), z (ψ w)) := h
      exact ⟨(congrArg Prod.fst h').symm, (congrArg (fun v => v.2.1) h').symm,
        (congrArg (fun v => v.2.2) h').symm⟩
  have hψc : ContinuousOn ψ B :=
    e.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const) hψt
  have hψp : ψ (0, 0, r) = p := by
    show e.symm ((0, 0, r), (e p).2) = p
    rw [← hep]
    exact e.left_inv hpe
  have h0 : ((0 : ℝ), (0 : ℝ), r) ∈ B := mem_ball_self hR
  -- convex pieces of the edge in the chart
  have hpiece : ∀ I : Set ℝ, Convex ℝ I →
      IsPreconnected (ψ '' {w ∈ B | w.1 = 0 ∧ w.2.2 ∈ I}) := fun I hI =>
    ((convex_ball _ _).inter ((convex_singleton (0 : ℝ)).linear_preimage
      (LinearMap.fst ℝ ℝ (ℝ × ℝ)) |>.inter (hI.linear_preimage
        ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ)))))).isPreconnected.image ψ
      (hψc.mono fun w hw => hw.1)
  have hpieceE : ∀ I : Set ℝ, ψ '' {w ∈ B | w.1 = 0 ∧ w.2.2 ∈ I} ⊆ P.edge := by
    rintro I _ ⟨w, ⟨hw, hw0, -⟩, rfl⟩
    exact (hG w hw).1.trans hw0
  have hmid : ψ '' {w ∈ B | w.1 = 0 ∧ w.2.2 ∈ ({r} : Set ℝ)} ⊆ c := by
    rw [← hcomp]
    refine (hpiece _ (convex_singleton r)).subset_connectedComponentIn
      ⟨_, ⟨h0, rfl, rfl⟩, hψp⟩ (subset_inter (hpieceE _) ?_)
    rintro _ ⟨w, ⟨hw, -, hwr⟩, rfl⟩
    exact (hG w hw).2.2.trans hwr
  -- a point of the inside near `p`
  obtain ⟨y, hy, hyB⟩ : ∃ y ∈ f '' ball 0 1, y ∈ e.source ∩ e ⁻¹' (B ×ˢ univ) := by
    obtain ⟨v, hv, hvp⟩ := hpc
    have hU : IsOpen (e.source ∩ e ⁻¹' (B ×ˢ univ)) :=
      e.isOpen_inter_preimage (isOpen_ball.prod isOpen_univ)
    have hcl : f v ∈ closure (f '' ball 0 1) :=
      ((hd.continuousOn v (sphere_subset_closedBall hv)).mono
        ball_subset_closedBall).mem_closure_image (by
          rw [closure_ball _ one_ne_zero]; exact sphere_subset_closedBall hv)
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hcl _ hU
      ⟨hvp ▸ hpe, hvp ▸ show (e p).1 ∈ B from hep.symm ▸ h0, mem_univ _⟩
    exact ⟨y, hy', hy⟩
  obtain ⟨hye, hyw, -⟩ := hyB
  have hψy : ψ (e y).1 = y := by
    show e.symm ((e y).1, (e p).2) = y
    rw [show ((e y).1, (e p).2) = e y from Prod.ext rfl (Subsingleton.elim _ _)]
    exact e.left_inv hye
  have hy0 : (e y).1.1 = 0 := by
    rw [← (hG _ hyw).1, hψy]
    obtain ⟨v, hv, rfl⟩ := hy
    exact hfE (ball_subset_closedBall hv)
  have hyr : (e y).1.2.2 ≠ r := fun h => by
    obtain ⟨v, hv, hvy⟩ := hy
    obtain ⟨u, hu, huy⟩ := hmid ⟨_, ⟨hyw, hy0, h⟩, hψy⟩
    have h' := hd.injOn (sphere_subset_closedBall hu) (ball_subset_closedBall hv)
      (huy.trans hvy.symm)
    rw [h', mem_sphere_zero_iff_norm] at hu
    exact (mem_ball_zero_iff.1 hv).ne hu
  -- the half of the chart on the side of `y` lies inside, with a part of the suture
  obtain ⟨I, hI, hrI, hyI, t, htI, htR, hseg⟩ :
      ∃ I : Set ℝ, Convex ℝ I ∧ r ∉ I ∧ (e y).1.2.2 ∈ I ∧
        ∃ t ∈ I, |t - r| < R ∧ ∀ s ∈ segment ℝ r t, |s - r| < R := by
    have hseg : ∀ t : ℝ, |t - r| < R → ∀ s ∈ segment ℝ r t, |s - r| < R := fun t ht s hs => by
      have h := (convex_ball r R).segment_subset (mem_ball_self hR)
        (show t ∈ ball r R by rwa [mem_ball, Real.dist_eq]) hs
      rwa [mem_ball, Real.dist_eq] at h
    rcases lt_or_gt_of_ne hyr with h | h
    · have ht : |r - R / 2 - r| < R := by
        rw [abs_of_nonpos (by linarith)]; linarith
      exact ⟨Iio r, convex_Iio r, self_notMem_Iio, h, _, sub_lt_self r (by linarith), ht,
        hseg _ ht⟩
    · have ht : |r + R / 2 - r| < R := by
        rw [abs_of_nonneg (by linarith)]; linarith
      exact ⟨Ioi r, convex_Ioi r, self_notMem_Ioi, h, _, lt_add_of_pos_right r (by linarith), ht,
        hseg _ ht⟩
  have haxis : ∀ s : ℝ, |s - r| < R → ((0 : ℝ), (0 : ℝ), s) ∈ B := fun s hs => by
    simpa [B, Prod.dist_eq, Real.dist_eq, hR] using hs
  set H := ψ '' {w ∈ B | w.1 = 0 ∧ w.2.2 ∈ I}
  have hHc : Disjoint H c := disjoint_left.2 fun x hxH hxc => by
    obtain ⟨w, ⟨hw, -, hwI⟩, rfl⟩ := hxH
    exact hrI ((hG w hw).2.2.symm.trans (Pattern.subset_of_mem_curves _ hc hxc).2 ▸ hwI)
  have hH : H ⊆ f '' ball 0 1 :=
    (hd.subset_or_disjoint_of_disjoint_rim P.hasPlaneCharts_edge hfE (hpiece I hI) (hpieceE I)
      hHc).resolve_right fun h => disjoint_left.1 h ⟨_, ⟨hyw, hy0, hyI⟩, hψy⟩
        (image_mono ball_subset_closedBall hy)
  set q := ψ (0, 0, t)
  have hqℓ : q ∈ ℓ := by
    set S := (fun s : ℝ => ψ (0, 0, s)) '' segment ℝ r t
    have hS : IsPreconnected S := (convex_segment r t).isPreconnected.image _ (hψc.comp
      (Continuous.continuousOn (by fun_prop)) fun s hs => haxis s (hseg s hs))
    refine hS.subset_connectedComponentIn ⟨r, left_mem_segment ℝ r t, hψp⟩ ?_
      ⟨t, right_mem_segment ℝ r t, rfl⟩
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨(hG _ (haxis s (hseg s hs))).1, (hG _ (haxis s (hseg s hs))).2.1⟩
  have hqD : q ∈ f '' ball 0 1 := hH ⟨_, ⟨haxis t htR, rfl, htI⟩, rfl⟩
  have hqp : q ≠ p := fun h => hrI <| by
    have := (hG _ (haxis t htR)).2.2
    rw [show ψ (0, 0, t) = p from h, hpz] at this
    exact this.symm ▸ htI
  -- the rest of the suture is connected and misses the rim
  have hrest : IsPreconnected (ℓ \ {p}) := by
    obtain ⟨h⟩ := P.nonempty_homeomorph_circle_of_mem_sutures hp
    have hl : ℓ \ {p} =
        (fun θ => (h.symm θ : N)) '' {h ⟨p, mem_connectedComponentIn hp⟩}ᶜ := by
      ext x
      constructor
      · rintro ⟨hx, hxp⟩
        exact ⟨h ⟨x, hx⟩, fun hh => hxp (congrArg Subtype.val (h.injective hh)), by simp⟩
      · rintro ⟨θ, hθ, rfl⟩
        refine ⟨(h.symm θ).2, fun hx => hθ ?_⟩
        rw [mem_singleton_iff, ← h.apply_symm_apply θ]
        exact congrArg h (Subtype.ext hx)
    exact hl ▸ (isConnected_compl_singleton_circle _).isPreconnected.image _
      (continuous_subtype_val.comp h.symm.continuous).continuousOn
  have hin : ℓ \ {p} ⊆ f '' ball 0 1 :=
    (hd.subset_or_disjoint_of_disjoint_rim P.hasPlaneCharts_edge hfE hrest
      (fun x hx => (connectedComponentIn_subset _ _ hx.1).1)
      (disjoint_left.2 fun x hx hxc => hx.2 (honly x hx.1 hxc))).resolve_right fun h =>
        disjoint_left.1 h ⟨hqℓ, hqp⟩ (image_mono ball_subset_closedBall hqD)
  intro x hx
  by_cases hxp : x = p
  · exact hxp ▸ image_mono sphere_subset_closedBall hpc
  · exact image_mono ball_subset_closedBall (hin ⟨hx, hxp⟩)

/-- A curve of a transverse level that is trivial only with the fewer filled sutures of a taut
piece crosses at least twice in all its moves. -/
theorem IsRegularLevel.two_le_minCrossing_of_trivial [SigmaCompactSpace N]
    (hN : IsOrientableManifold 3 N) (hP' : P'.IsTaut) (hf' : P'.filled.Nonempty)
    (hh : P'.height = P.height) (hs : P'.sign = P.sign)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) (hl : P.IsRegularLevel z r)
    (hst : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x))
    {c : Set N} (hc : c ∈ P.essentialCurves z r) (ht : P'.IsTrivialCurve c) :
    2 ≤ P.minCrossing c := by
  obtain ⟨f, hd, hm, hfc⟩ := ht
  have hsut : P'.sutures = P.sutures := by simp only [sutures, hh, hs]
  have hedge : P'.edge = P.edge := by simp only [edge, hh]
  have hfE : MapsTo f (closedBall 0 1) P.edge := fun v hv => hedge ▸ (hm hv).1
  -- a filled suture meets the disc, so does not lie in it
  obtain ⟨x, hxD, hxF⟩ : ∃ x ∈ f '' closedBall 0 1, x ∈ P.filled := by
    by_contra h
    push Not at h
    exact hc.2 ⟨f, hd, fun v hv => ⟨hfE hv, h _ (mem_image_of_mem f hv)⟩, hfc⟩
  set ℓ := connectedComponentIn P.sutures x
  have hxS : x ∈ P.sutures := P.filled_subset hxF
  have hℓF : ℓ ⊆ P.filled := P.filled_components x hxF
  have hℓD : ¬ ℓ ⊆ f '' closedBall 0 1 := fun h => hf'.ne_empty
    (hP'.suture_of_disc hN hd hm (hsut.symm ▸ hxS) (hsut.symm ▸ h)).2.1
  -- so it crosses the rim twice
  obtain ⟨p, hp, q, hq, hpq⟩ : ∃ p ∈ ℓ ∩ c, ∃ q ∈ ℓ ∩ c, p ≠ q := by
    obtain ⟨p, hpℓ, hpc⟩ : (ℓ ∩ c).Nonempty := by
      rw [← not_disjoint_iff_nonempty_inter]
      intro h
      refine hℓD ?_
      exact ((hd.subset_or_disjoint_of_disjoint_rim P.hasPlaneCharts_edge hfE
        isPreconnected_connectedComponentIn ((connectedComponentIn_subset _ _).trans fun y hy =>
          hy.1) (hfc ▸ h)).resolve_right fun h' =>
            disjoint_left.1 h' (mem_connectedComponentIn hxS) hxD).trans
        (image_mono ball_subset_closedBall)
    by_contra! h
    have hℓp : ℓ = connectedComponentIn P.sutures p := connectedComponentIn_eq hpℓ
    refine hℓD (hℓp ▸ subset_disc_of_subsingleton hz hst hd hfE (hfc ▸ hc.1)
      (connectedComponentIn_subset _ _ hpℓ) (hfc ▸ hpc) fun q hq hqc => ?_)
    exact (h p ⟨hpℓ, hpc⟩ q ⟨hℓp ▸ hq, hfc ▸ hqc⟩).symm
  -- which stay in a least move
  obtain ⟨γ, hγ, hγc⟩ := hl.exists_circle hz hc.1
  have h₀ := Pattern.isMoved_self hγ hγc fun y hy => (Pattern.subset_of_mem_curves _ hc.1 hy).1
  have hfin₀ : (γ ⁻¹' P.sutures).Finite := by
    refine Finite.of_finite_image ?_ hγ.injOn
    rw [image_preimage_eq_inter_range, hγc]
    exact (finite_level_inter_sutures hz hst).subset fun y hy =>
      ⟨hy.1, (Pattern.subset_of_mem_curves _ hc.1 hy.2).2⟩
  obtain ⟨δ, hδ, hδf, hδn⟩ := Pattern.exists_isMoved_minCrossing h₀ hfin₀
  obtain ⟨H, -, hH, hH1, hHf⟩ := hδ
  have hfix : ∀ y ∈ ℓ ∩ c, ∃ θ, δ θ = y ∧ θ ∈ δ ⁻¹' P.pattern.sutures := fun y hy => by
    obtain ⟨θ, rfl⟩ := hH.symm.subset hy.2
    have hθ : δ θ = H (0, θ) := (hH1 θ).symm.trans ((hHf 1 θ).2.2 (hℓF hy.1))
    exact ⟨θ, hθ, show δ θ ∈ P.sutures from hθ ▸ connectedComponentIn_subset _ _ hy.1⟩
  obtain ⟨θ₁, h₁, h₁'⟩ := hfix p hp
  obtain ⟨θ₂, h₂, h₂'⟩ := hfix q hq
  have hne : θ₁ ≠ θ₂ := fun h => hpq (h₁.symm.trans (h ▸ h₂))
  calc 2 = ({θ₁, θ₂} : Set Circle).ncard := (ncard_pair hne).symm
    _ ≤ (δ ⁻¹' P.pattern.sutures).ncard :=
      ncard_le_ncard (insert_subset h₁' (singleton_subset_iff.2 h₂')) hδf
    _ = P.minCrossing c := hδn

end Piece

variable {K : Knot} {W : Window K} {P P' : Piece SphereThree}

/-- A piece in a window stays there when fewer sutures are filled. -/
theorem IsInWindow.of_filled_subset (h : IsInWindow W P) (hh : P'.height = P.height)
    (hs : P'.sign = P.sign) (hf : P'.filled ⊆ P.filled) : IsInWindow W P' := by
  classical
  obtain ⟨points, V, H, S, hV, hsub, hfill, hprod, hrad, hout, e, he⟩ := h
  refine ⟨points.filter fun w => W.tube (1, w) ∈ P'.filled, V, H, S, hV,
    (Finset.coe_subset.2 (Finset.filter_subset _ _)).trans hsub, ?_,
    fun θ w hw => by rw [hh, hs]; exact hprod θ w hw,
    fun w hw => hrad w (Finset.mem_filter.1 hw).1,
    fun θ w hw s hs' => by
      rw [show P'.side = P.side by simp only [Piece.side, hh]]
      exact hout θ w (Finset.mem_filter.1 hw).1 s hs',
    e, fun w hw => he w (Finset.mem_filter.1 hw).1⟩
  have hsut : P'.sutures = P.sutures := by simp only [Piece.sutures, hh, hs]
  have hline : ∀ θ θ', ∀ w ∈ points, W.tube (θ, w) ∈ P'.filled → W.tube (θ', w) ∈ P'.filled := by
    intro θ θ' w hw hθ
    refine P'.filled_components _ hθ ?_
    refine (isPreconnected_range (f := fun a => W.tube (a, w)) (W.contMDiff_tube.continuous.comp
      (continuous_id.prodMk continuous_const))).subset_connectedComponentIn ⟨θ, rfl⟩ ?_
      ⟨θ', rfl⟩
    rintro _ ⟨a, rfl⟩
    exact hsut.symm.subset (P.filled_subset (hfill.symm.subset ⟨(a, w), ⟨mem_univ _, hw⟩, rfl⟩))
  ext x
  constructor
  · intro hx
    obtain ⟨⟨θ, w⟩, ⟨-, hw⟩, rfl⟩ := hfill.subset (hf hx)
    exact ⟨(θ, w), ⟨mem_univ _, Finset.mem_filter.2 ⟨hw, hline θ 1 w hw hx⟩⟩, rfl⟩
  · rintro ⟨⟨θ, w⟩, ⟨-, hw⟩, rfl⟩
    obtain ⟨hw, hw'⟩ := Finset.mem_filter.1 hw
    exact hline 1 θ w hw hw'

/-- The levels of a chain stay one when fewer sutures are filled and the piece stays taut. -/
theorem IsLevelChain.of_filled_subset {n : ℕ} {t : ℕ → ℝ} (h : IsLevelChain W P n t)
    (hh : P'.height = P.height) (hs : P'.sign = P.sign) (hf : P'.filled ⊆ P.filled)
    (ht : P'.IsTaut) (hne : P'.filled.Nonempty) : IsLevelChain W P' n t where
  bottom_lt := h.bottom_lt
  lt_top := h.lt_top
  lt_succ := h.lt_succ
  regular i hi := ⟨(h.regular i hi).regular, hh ▸ (h.regular i hi).transverse⟩
  sutures_transverse i hi := by rw [hh, hs]; exact h.sutures_transverse i hi
  index_le i hi := by
    have hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ levelHeight :=
      PropertyR.SurgerySphere.contMDiff_sphereHeight
    refine (Piece.levelIndex_le_of_filled_subset hz (h.regular i hi) hh hs hf
      (fun c hc => (Piece.finite_level_inter_sutures hz (h.sutures_transverse i hi)).subset
        fun y hy => ⟨hy.2, (Pattern.subset_of_mem_curves _ hc hy.1).2⟩)
      fun c hc htriv => ?_).trans (h.index_le i hi)
    exact (h.regular i hi).two_le_minCrossing_of_trivial isOrientableManifold_sphere ht hne hh hs
      hz (h.sutures_transverse i hi) hc htriv
  slab i hi := hh ▸ h.slab i hi
  slab_low := hh ▸ h.slab_low
  slab_high := hh ▸ h.slab_high

/-- Moved levels of a taut piece are kept by a demotion with filled sutures. -/
theorem HasMovedLevels.of_isDemotion (h : HasMovedLevels W P) (ht : P.IsTaut)
    (hf : P'.filled.Nonempty) (hd : IsDemotion P P') : HasMovedLevels W P' := by
  obtain ⟨Ψ, Q, hΨ, hPQ, hwin, n, t, hchain⟩ := h
  have hd' := hd.comap Ψ
  have hsut : (P'.comap Ψ).sutures = Q.sutures := by
    rw [hPQ.sutures_eq]; simp only [Piece.sutures, hd'.1, hd'.2.1]
  let Q' : Piece SphereThree :=
    { Q with
      filled := (P'.comap Ψ).filled
      filled_subset := fun x hx => hsut.subset ((P'.comap Ψ).filled_subset hx)
      filled_components := fun x hx => by
        show connectedComponentIn Q.sutures x ⊆ (P'.comap Ψ).filled
        exact hsut ▸ (P'.comap Ψ).filled_components x hx }
  have hsame : (P'.comap Ψ).HasSameSets Q' :=
    ⟨hPQ.side_eq.trans (by simp only [Piece.side, hd'.1]),
      hPQ.rPlus_eq.trans (by simp only [Piece.rPlus, hd'.1, hd'.2.1]),
      hPQ.rMinus_eq.trans (by simp only [Piece.rMinus, hd'.1, hd'.2.1]), rfl⟩
  have hsub : Q'.filled ⊆ Q.filled := hPQ.filled_eq.symm ▸ hd'.2.2.subset
  exact ⟨Ψ, Q', hΨ, hsame, hwin.of_filled_subset rfl rfl hsub, n, t,
    hchain.of_filled_subset rfl rfl hsub (hsame.isTaut (hd'.isTaut (ht.comap Ψ)))
      (hf.preimage Ψ.toHomeomorph.surjective)⟩

end Canon.Sutured

end
