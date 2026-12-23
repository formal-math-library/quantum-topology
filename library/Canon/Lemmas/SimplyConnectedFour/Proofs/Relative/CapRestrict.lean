/-
Diffeomorphisms of capped fillings restricted to the fillings.
-/
import Canon.Bordism.ProjectivePlaneStable.Proofs.Pieces
import Canon.Bordism.StablyDiffeomorphic.Proofs.DiscTheorem
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SumDiffeo
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SumMoves
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.CapChart
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.GlueHomology

/-!
# Diffeomorphisms of capped fillings

Two balls in a connected closed four-manifold correspond under a positive diffeomorphism homotopic
to the identity.  So a positive diffeomorphism of two fillings capped by a ball in a chart may be
made to carry cap to cap, and then it restricts to the fillings.

## Main results

* `SimplyConnectedFour.exists_homotopic_ball_eqOn`: the disc theorem up to homotopy.
* `SimplyConnectedFour.exists_cap`: the cap and the restriction of diffeomorphisms.
-/

open Set Function Metric Manifold
open BordismB (IsDomain glue glueInl glueInr)
open HandleCalculus.Wall (ClosedFour H₂ exists_movePoint exists_homotopic_eqOn_ball)
open scoped Manifold ContDiff

noncomputable section

/-- Four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The empty three-manifold. -/
private abbrev E3 : BordismB.ClosedOrientedManifold 3 := BordismB.ClosedOrientedManifold.empty 3

/-- The three-sphere as a closed oriented manifold. -/
private abbrev B3 : BordismB.ClosedOrientedManifold 3 :=
  BordismB.ClosedOrientedManifold.sphere 3

namespace SimplyConnectedFour

/-- A ball followed by a positive diffeomorphism is a ball. -/
private theorem isBall_diffeomorph_comp {W W' : ClosedFour} {i : R4 → W.carrier} (hi : W.IsBall i)
    (φ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W'.carrier) (hφ : W.orientation.Preserves W'.orientation φ) :
    W'.IsBall (φ ∘ i) :=
  ⟨fun v => IsLocalDiffeomorphAt.comp _ _ (hi.1 v) (φ.isLocalDiffeomorph _),
    φ.injective.comp hi.2.1, fun v => Manifold.Orientation.PreservesAt.comp (hφ _) (hi.2.2 v)
      (φ.contMDiff.mdifferentiableAt (by simp))
      ((hi.1 v).contMDiffAt.mdifferentiableAt (by simp))⟩

/-- **The disc theorem up to homotopy**: two balls of a connected closed four-manifold correspond
on their closed unit balls under a positive diffeomorphism homotopic to the identity. -/
theorem exists_homotopic_ball_eqOn {W : ClosedFour} [ConnectedSpace W.carrier]
    {i i' : R4 → W.carrier} (hi : W.IsBall i) (hi' : W.IsBall i') :
    ∃ g : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W.carrier, W.orientation.Preserves W.orientation g ∧
      (∀ v ∈ closedBall (0 : R4) 1, g (i v) = i' v) ∧
      (⟨g, g.continuous⟩ : C(W.carrier, W.carrier)).Homotopic (ContinuousMap.id W.carrier) := by
  obtain ⟨τ, hτ, hτ0, hτh⟩ := exists_movePoint (i 0) (i' 0)
  have hj : W.IsBall (τ ∘ i) := isBall_diffeomorph_comp hi τ hτ
  obtain ⟨p, hp, hpi⟩ := hj.exists_move_eqOn hi'
  have hp0 : p ((τ ∘ i) 0) = (τ ∘ i) 0 :=
    (hpi 0 (mem_closedBall_self zero_le_one)).trans hτ0.symm
  obtain ⟨q, hq, hqi, hqh⟩ := exists_homotopic_eqOn_ball hj.1 hj.2.1 p hp.1 hp0
  refine ⟨(τ.trans q.symm).trans p,
    fun x => ((hτ.diffeomorph_trans hq.diffeomorph_symm).diffeomorph_trans hp.1) x,
    fun v hv => ?_, ?_⟩
  · have hqv : q.symm (τ (i v)) = τ (i v) := by
      conv_lhs => rw [← show q (τ (i v)) = τ (i v) from hqi v
        (closedBall_subset_ball one_lt_two hv)]
      exact q.symm_apply_apply _
    show p (q.symm (τ (i v))) = i' v
    rw [hqv]
    exact hpi v hv
  · let pc : C(W.carrier, W.carrier) := ⟨p, p.continuous⟩
    let qc : C(W.carrier, W.carrier) := ⟨q, q.continuous⟩
    let qs : C(W.carrier, W.carrier) := ⟨q.symm, q.symm.continuous⟩
    have h1 : (pc.comp qs).Homotopic (ContinuousMap.id W.carrier) := by
      have h := ContinuousMap.Homotopic.comp hqh.symm (ContinuousMap.Homotopic.refl qs)
      rwa [show qc.comp qs = ContinuousMap.id W.carrier from
        ContinuousMap.ext q.apply_symm_apply] at h
    have h2 := ContinuousMap.Homotopic.comp h1 hτh
    rw [ContinuousMap.comp_id] at h2
    exact h2

/-- A diffeomorphism of gluings which carries second piece to second piece restricts to the first
pieces. -/
theorem exists_diffeomorph_restrict {A L C : BordismB.ClosedOrientedManifold 3}
    {M M' : BordismB A L} {D : BordismB L C}
    (ρ : (glue M D).carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ (glue M' D).carrier)
    (hρ : (glue M D).orientation.Preserves (glue M' D).orientation ρ)
    (h : ∀ x, ρ (glueInr M D x) = glueInr M' D x) :
    ∃ u : M.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ M'.carrier, M.orientation.Preserves M'.orientation u ∧
      (∀ z, u (M.outEnd z) = M'.outEnd z) ∧ ∀ w, glueInl M' D (u w) = ρ (glueInl M D w) := by
  have hend : ∀ (N : BordismB A L) z, glueInl N D (N.outEnd z) = glueInr N D (D.inEnd z) :=
    fun N z => (BordismB.glueInl_eq_glueInr_iff N D _ _).2 ⟨z, rfl, rfl⟩
  have key : ∀ {N N' : BordismB A L} (σ : (glue N D).carrier → (glue N' D).carrier),
      Injective σ → (∀ x, σ (glueInr N D x) = glueInr N' D x) →
      range (σ ∘ glueInl N D) ⊆ range (glueInl N' D) := by
    rintro N N' σ hi hσ _ ⟨w, rfl⟩
    rcases (BordismB.range_glueInl_union_range_glueInr N' D).symm.subset (mem_univ (σ (glueInl N D w)))
      with hw | ⟨x, hx⟩
    · exact hw
    · obtain ⟨z, hz, -⟩ := (BordismB.glueInl_eq_glueInr_iff N D _ _).1
        (hi (hx.symm.trans (hσ x).symm))
      exact ⟨N'.outEnd z, ((hend N' z).trans ((hσ _).symm.trans (congrArg σ (hend N z).symm))).trans
        (congrArg (fun a => σ (glueInl N D a)) hz.symm)⟩
  have hs : ∀ x, ρ.symm (glueInr M' D x) = glueInr M D x := fun x =>
    (congrArg ρ.symm (h x).symm).trans (ρ.symm_apply_apply _)
  obtain ⟨u, hu, hud⟩ := (isDomain_glueInl M' D).exists_lift
    ((isDomain_glueInl M D).comp_diffeomorph ρ hρ) (key ρ ρ.injective h)
  obtain ⟨v, hv, hvd⟩ := (isDomain_glueInl M D).exists_lift
    ((isDomain_glueInl M' D).comp_diffeomorph ρ.symm hρ.diffeomorph_symm)
    (key ρ.symm ρ.symm.injective hs)
  refine ⟨{ toFun := u
            invFun := v
            left_inv := fun w => BordismB.injective_glueInl M D
              ((hv _).trans ((congrArg ρ.symm (hu w)).trans (ρ.symm_apply_apply _)))
            right_inv := fun w => BordismB.injective_glueInl M' D
              ((hu _).trans ((congrArg ρ (hv w)).trans (ρ.apply_symm_apply _)))
            contMDiff_toFun := hud.2.1
            contMDiff_invFun := hvd.2.1 }, hud.2.2.2, fun z => ?_, fun w => hu w⟩
  exact BordismB.injective_glueInl M' D
    ((hu _).trans ((congrArg ρ (hend M z)).trans ((h _).trans (hend M' z).symm)))

/-- **A cap.**  There is a four-ball capping the three-sphere such that every positive
diffeomorphism of two capped fillings is homotopic on the first filling to a positive
diffeomorphism of the fillings which fixes the ends. -/
theorem exists_cap :
    ∃ D : BordismB B3 E3, SimplyConnectedSpace D.carrier ∧ Subsingleton (H₂ D.carrier) ∧
      ∀ (M M' : BordismB E3 B3), ConnectedSpace (glue M' D).carrier →
      ∀ φ : (glue M D).carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ (glue M' D).carrier,
        (glue M D).orientation.Preserves (glue M' D).orientation φ →
        ∃ u : M.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ M'.carrier,
          M.orientation.Preserves M'.orientation u ∧ (∀ z, u (M.outEnd z) = M'.outEnd z) ∧
          ((inlMap M' D).comp (⟨u, u.continuous⟩ : C(M.carrier, M'.carrier))).Homotopic
            ((⟨φ, φ.continuous⟩ : C((glue M D).carrier, (glue M' D).carrier)).comp
              (inlMap M D)) := by
  obtain ⟨D, e, hsc, hH, he, hi⟩ := exists_capChart
  refine ⟨D, hsc, hH, fun M M' hc φ hφ => ?_⟩
  obtain ⟨i, hib, hix⟩ := hi M
  obtain ⟨i', hib', hix'⟩ := hi M'
  obtain ⟨g, hg, hgi, hgh⟩ := exists_homotopic_ball_eqOn (isBall_diffeomorph_comp hib φ hφ) hib'
  have hr : ∀ x, (φ.trans g) (glueInr M D x) = glueInr M' D x := fun x => by
    show g (φ (glueInr M D x)) = _
    rw [hix, hix']
    exact hgi (e x) (he ▸ mem_range_self x)
  obtain ⟨u, hu, huo, huw⟩ := exists_diffeomorph_restrict (φ.trans g)
    (fun x => (hφ.diffeomorph_trans hg) x) hr
  refine ⟨u, hu, huo, ?_⟩
  have h2 := ContinuousMap.Homotopic.comp hgh (ContinuousMap.Homotopic.refl
    ((⟨φ, φ.continuous⟩ : C((glue M D).carrier, (glue M' D).carrier)).comp (inlMap M D)))
  rw [ContinuousMap.id_comp] at h2
  refine (ContinuousMap.Homotopic.trans ?_ h2)
  rw [show (inlMap M' D).comp (⟨u, u.continuous⟩ : C(M.carrier, M'.carrier)) =
    (⟨g, g.continuous⟩ : C((glue M' D).carrier, (glue M' D).carrier)).comp
      ((⟨φ, φ.continuous⟩ : C((glue M D).carrier, (glue M' D).carrier)).comp (inlMap M D)) from
    ContinuousMap.ext huw]

end SimplyConnectedFour

end
