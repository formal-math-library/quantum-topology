import Canon.Other.Proofs.Lemmas.Knot.SphereCurves
import Canon.Other.Proofs.Lemmas.Manifold.DomainComplement
import Canon.Other.Proofs.Lemmas.Manifold.Radial.Collar
import Canon.Other.Proofs.Lemmas.Manifold.SumOrientation

/-!
# A domain of space without a small ball

A collared domain of space whose collar stays away from the ball of radius `2ρ` about the origin,
which lies in its interior, remains a collared domain without the open ball of radius `ρ`. If the
collar of the domain reverses orientation, it is a bordism from the sphere to the boundary.

## Main definitions

* `Canon.Manifold.CollaredDomain.puncture`, `Canon.Manifold.CollaredDomain.punctured`.

## Main results

* `Canon.Manifold.CollaredDomain.exists_isPunctureRadius`: such a radius exists when the origin is
  inside and off the closure of the collar;
* `Canon.Manifold.CollaredDomain.connectedSpace_punctured`: the bordism is connected with the
  domain.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Canon.Manifold

/-- A connected set stays connected without an open ball whose sphere it contains. -/
theorem isConnected_sdiff_ball {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsConnected K)
    {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r)
    (hs : sphere c r ⊆ K) : IsConnected (K \ ball c r) := by
  have hsph : IsConnected (sphere c r) := isConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) c hr.le
  have hsub : sphere c r ⊆ K \ ball c r := fun x hx =>
    ⟨hs hx, fun h => (mem_ball.1 h).ne (mem_sphere.1 hx)⟩
  refine ⟨hsph.nonempty.mono hsub, isPreconnected_closed_iff.2 fun t t' ht ht' hcov h1 h2 => ?_⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hno : ∀ x ∈ K \ ball c r, x ∈ t → x ∈ t' → False := fun x hx hxt hxt' =>
    eq_empty_iff_forall_notMem.1 hne x ⟨hx, hxt, hxt'⟩
  wlog hside : sphere c r ⊆ t generalizing t t'
  · obtain ⟨x, hx, hxt⟩ := not_subset.1 hside
    refine this t' t ht' ht (hcov.trans (union_comm _ _).le) h2 h1
      (eq_empty_iff_forall_notMem.2 fun y hy => hno y hy.1 hy.2.2 hy.2.1)
      (fun y hy a b => hno y hy b a) fun y hy => ?_
    by_contra hy'
    obtain ⟨z, hz, hzt, hzt'⟩ := isPreconnected_closed_iff.1 hsph.isPreconnected t t' ht ht'
      (hsub.trans hcov) ⟨y, hy, (hcov (hsub hy)).resolve_right hy'⟩
      ⟨x, hx, (hcov (hsub hx)).resolve_left hxt⟩
    exact hno z (hsub hz) hzt hzt'
  obtain ⟨y, hy, hy'⟩ := h2
  obtain ⟨z, hzK, hzt, hzd, hzt'⟩ := isPreconnected_closed_iff.1 hK.isPreconnected
    (t ∪ closedBall c r) ((ball c r)ᶜ ∩ t') (ht.union isClosed_closedBall)
    (isOpen_ball.isClosed_compl.inter ht') (fun x hx => by
      by_cases hb : x ∈ ball c r
      · exact .inl (.inr (ball_subset_closedBall hb))
      · rcases hcov ⟨hx, hb⟩ with h | h
        exacts [.inl (.inl h), .inr ⟨hb, h⟩])
    (h1.imp fun x hx => ⟨hx.1.1, .inl hx.2⟩) ⟨y, hy.1, hy.2, hy'⟩
  rcases hzt with h | h
  · exact hno z ⟨hzK, hzd⟩ h hzt'
  · exact hno z ⟨hzK, hzd⟩ (hside (mem_sphere.2 (le_antisymm (mem_closedBall.1 h)
      (not_lt.1 fun hlt => hzd (mem_ball.2 hlt))))) hzt'

namespace CollaredDomain

open SphereCurves (sphere₂)

variable {S : ClosedOrientedManifold 2} (D : CollaredDomain 2 S.carrier) {ρ : ℝ}

/-- The origin has the ball of radius `2ρ` inside the domain and away from its collar. -/
structure IsPunctureRadius (ρ : ℝ) : Prop where
  pos : 0 < ρ
  ball_subset : ball 0 (2 * ρ) ⊆ D.inside
  le_norm_collarMap : ∀ p, 2 * ρ ≤ ‖D.collarMap p‖

/-- A point inside and off the closure of the collar has such a radius. -/
theorem exists_isPunctureRadius (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ D.inside)
    (h0' : (0 : EuclideanSpace ℝ (Fin 3)) ∉ closure (range D.collarMap)) :
    ∃ ρ, D.IsPunctureRadius ρ := by
  obtain ⟨ε, hε, hin⟩ := Metric.isOpen_iff.1 D.isOpen_diff 0 h0
  obtain ⟨δ, hδ, hout⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl 0 h0'
  refine ⟨min ε δ / 2, by positivity, ?_, fun p => ?_⟩
  · rw [show 2 * (min ε δ / 2) = min ε δ by ring]
    exact (ball_subset_ball (min_le_left _ _)).trans hin
  · rw [show 2 * (min ε δ / 2) = min ε δ by ring]
    exact (min_le_right _ _).trans (not_lt.1 fun hlt =>
      hout (mem_ball_zero_iff.2 hlt) (subset_closure ⟨p, rfl⟩))

variable {D} (h : D.IsPunctureRadius ρ)

/-- The collar of the small sphere and the collar of the domain. -/
def punctureCollarMap (D : CollaredDomain 2 S.carrier) (ρ : ℝ)
    (p : (UnitSphere 2 ⊕ S.carrier) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Sum.elim (fun y => RadialCollar.collarMap 0 1 ρ (y, p.2)) (fun x => D.collarMap (x, p.2)) p.1

include h in
theorem IsPunctureRadius.norm_inner_lt (y : UnitSphere 2) (t : ℝ) :
    ‖RadialCollar.collarMap 0 1 ρ (y, t)‖ < 2 * ρ := by
  rw [← sub_zero (RadialCollar.collarMap 0 1 ρ _), RadialCollar.norm_collarMap_sub h.pos]
  refine (RadialCollar.radius_lt h.pos one_pos t).trans_le ?_
  have hexp : Real.exp (1 / 8 : ℝ) ≤ 2 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (show |(1 / 8 : ℝ)| ≤ 1 by norm_num)
    have := abs_le.1 h1
    linarith
  nlinarith [h.pos]

include h in
theorem IsPunctureRadius.injective : Injective (punctureCollarMap D ρ) := by
  rintro ⟨y | x, s⟩ ⟨z | w, t⟩ e
  · have := RadialCollar.injective_collarMap h.pos one_ne_zero e
    simpa using this
  · exact absurd ((congrArg norm e).symm.trans_lt (h.norm_inner_lt y s))
      (h.le_norm_collarMap (w, t)).not_gt
  · exact absurd ((h.le_norm_collarMap (x, s)).trans_eq (congrArg norm e))
      (h.norm_inner_lt z t).not_ge
  · have := D.injective_collarMap e
    simpa using this

include h in
theorem IsPunctureRadius.mem_iff (p : (UnitSphere 2 ⊕ S.carrier) × ℝ) :
    punctureCollarMap D ρ p ∈ D.carrier ∩ {v | ρ ≤ ‖v‖} ↔ 0 ≤ p.2 := by
  rcases p with ⟨y | x, t⟩
  · have hn : ‖RadialCollar.collarMap 0 1 ρ (y, t)‖ = RadialCollar.radius 1 ρ t := by
      rw [← sub_zero (RadialCollar.collarMap 0 1 ρ _), RadialCollar.norm_collarMap_sub h.pos]
    rw [mem_inter_iff, and_iff_right, mem_ofPred_eq]
    · exact (iff_of_eq (congrArg (ρ ≤ ·) hn)).trans (RadialCollar.le_radius_iff h.pos one_pos)
    · exact (h.ball_subset (mem_ball_zero_iff.2 (h.norm_inner_lt y t))).1
  · rw [mem_inter_iff, and_iff_left]
    · exact D.mem_carrier_iff (x, t)
    · exact (show ρ ≤ 2 * ρ by linarith [h.pos]).trans (h.le_norm_collarMap (x, t))

include h in
theorem IsPunctureRadius.image_zero :
    punctureCollarMap D ρ '' {p | p.2 = 0} = {v | ‖v‖ = ρ} ∪ D.collarMap '' {p | p.2 = 0} := by
  have e := RadialCollar.image_zero (c := 0) (σ := 1) h.pos one_ne_zero
  simp only [sub_zero] at e
  rw [← e]
  ext v
  constructor
  · rintro ⟨⟨y | x, t⟩, ht, rfl⟩
    · exact .inl ⟨(y, t), ht, rfl⟩
    · exact .inr ⟨(x, t), ht, rfl⟩
  · rintro (⟨⟨y, t⟩, ht, rfl⟩ | ⟨⟨x, t⟩, ht, rfl⟩)
    · exact ⟨(Sum.inl y, t), ht, rfl⟩
    · exact ⟨(Sum.inr x, t), ht, rfl⟩

/-- The domain without the open ball of radius `ρ`. -/
def puncture : CollaredDomain 2 (UnitSphere 2 ⊕ S.carrier) where
  carrier := D.carrier ∩ {v | ρ ≤ ‖v‖}
  collarMap := punctureCollarMap D ρ
  isCompact_carrier :=
    D.isCompact_carrier.inter_right (isClosed_le continuous_const continuous_norm)
  injective_collarMap := h.injective
  isLocalDiffeomorph_collarMap := by
    have hid : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (id : ℝ → ℝ) :=
      (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph
    rintro ⟨y | x, s⟩
    · exact ((isLocalDiffeomorph_inl (M' := S.carrier) y).prodMap (hid s)).of_comp_right
        (f := Prod.map Sum.inl id) (h := punctureCollarMap D ρ)
        (RadialCollar.isLocalDiffeomorph_collarMap h.pos one_ne_zero (y, s))
    · exact ((isLocalDiffeomorph_inr (M' := UnitSphere 2) x).prodMap (hid s)).of_comp_right
        (f := Prod.map Sum.inr id) (h := punctureCollarMap D ρ)
        (D.isLocalDiffeomorph_collarMap (x, s))
  mem_carrier_iff := h.mem_iff
  isOpen_diff := by
    rw [h.image_zero,
      show (D.carrier ∩ {v | ρ ≤ ‖v‖}) \ ({v | ‖v‖ = ρ} ∪ D.collarMap '' {p | p.2 = 0}) =
          D.inside ∩ (fun v => ‖v‖) ⁻¹' Ioi ρ by
        ext v
        simp only [inside, mem_sdiff, mem_inter_iff, mem_union, mem_ofPred_eq, mem_preimage,
          mem_Ioi, lt_iff_le_and_ne, not_or, ne_comm]
        tauto]
    exact D.isOpen_diff.inter (isOpen_Ioi.preimage continuous_norm)

/-- The collar of the small sphere. -/
def punctureInCollar (p : sphere₂.Collar) : (D.puncture h).Space :=
  (D.puncture h).collar (Sum.inl p.1, p.2)

/-- The collar of the boundary of the domain. -/
def punctureOutCollar (p : S.Collar) : (D.puncture h).Space :=
  (D.puncture h).collar (Sum.inr p.1, p.2)

theorem isLocalDiffeomorph_punctureInCollar :
    IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ (punctureInCollar h) := fun p =>
  ((isLocalDiffeomorph_inl (M' := S.carrier) p.1).prodMap
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.2)).comp _ _
    ((D.puncture h).isLocalDiffeomorph_collar _)

theorem isLocalDiffeomorph_punctureOutCollar :
    IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ (punctureOutCollar h) := fun p =>
  ((isLocalDiffeomorph_inr (M' := UnitSphere 2) p.1).prodMap
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.2)).comp _ _
    ((D.puncture h).isLocalDiffeomorph_collar _)

variable (hD : IsOrientationReversing (S.orientation.prod ManifoldOrientation.real)
  (standardOrientation 3) D.collarMap)

/-- The domain without a small ball as a bordism from the sphere to the boundary. -/
def punctured : Bordism sphere₂ S where
  carrier := (D.puncture h).Space
  orientation := (D.puncture h).orientation
  inCollar := punctureInCollar h
  outCollar := punctureOutCollar h
  isOpenEmbedding_inCollar := (D.puncture h).isOpenEmbedding_collar.comp
    (Topology.IsOpenEmbedding.inl.prodMap Topology.IsOpenEmbedding.id)
  isOpenEmbedding_outCollar := (D.puncture h).isOpenEmbedding_collar.comp
    (Topology.IsOpenEmbedding.inr.prodMap Topology.IsOpenEmbedding.id)
  isLocalDiffeomorph_inCollar := isLocalDiffeomorph_punctureInCollar h
  isLocalDiffeomorph_outCollar := isLocalDiffeomorph_punctureOutCollar h
  isOrientationPreserving_inCollar := fun p => by
    have e := RadialCollar.preservesOrientationAt_halfCollar (c := 0) (σ := 1) h.pos one_ne_zero p
    rw [if_pos one_pos] at e
    exact PreservesOrientationAt.of_comp_left (g := (D.puncture h).val)
      (o'' := standardOrientation 3) ((D.puncture h).isOrientationPreserving_val _) e
      (((D.puncture h).contMDiff_val _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_punctureInCollar h p).mdifferentiableAt (by simp))
  isOrientationReversing_outCollar := fun p =>
    PreservesOrientationAt.of_comp_left (g := (D.puncture h).val)
      (o'' := -standardOrientation 3)
      (isOrientationPreserving_neg_neg_iff.2 (D.puncture h).isOrientationPreserving_val _)
      (PreservesOrientationAt.comp (g := D.collarMap) (f := Prod.map id halfLineCoord)
        (hD _) (isOrientationPreserving_map_halfLineCoord p)
        ((D.isLocalDiffeomorph_collarMap _).mdifferentiableAt (by simp))
        (mdifferentiableAt_id.prodMap
          ((contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero)))
      (((D.puncture h).contMDiff_val _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_punctureOutCollar h p).mdifferentiableAt (by simp))
  disjoint_collars := disjoint_left.2 fun z ⟨_, hp⟩ ⟨_, hq⟩ => by
    cases congrArg Prod.fst ((D.puncture h).isOpenEmbedding_collar.injective (hp.trans hq.symm))
  boundary_eq := by
    rw [(D.puncture h).boundary_eq]
    ext z
    constructor
    · rintro ⟨⟨y | x, s⟩, hs, rfl⟩
      · exact .inl ⟨(y, s), hs, rfl⟩
      · exact .inr ⟨(x, s), hs, rfl⟩
    · rintro (⟨⟨y, s⟩, hs, rfl⟩ | ⟨⟨x, s⟩, hs, rfl⟩)
      · exact ⟨(Sum.inl y, s), hs, rfl⟩
      · exact ⟨(Sum.inr x, s), hs, rfl⟩

/-- The punctured domain is connected with the domain. -/
theorem connectedSpace_punctured [ConnectedSpace D.Space] :
    ConnectedSpace (punctured h hD).carrier := by
  have hK : IsConnected D.carrier := D.range_val ▸ isConnected_range D.continuous_val
  have e : D.carrier \ ball 0 ρ = (D.puncture h).carrier := by
    ext v
    simp [puncture, not_lt]
  exact isConnected_iff_connectedSpace.1 (e ▸ isConnected_sdiff_ball hK
    h.pos fun v hv => (h.ball_subset (mem_ball_zero_iff.2
      ((mem_sphere_zero_iff_norm.1 hv).trans_lt (by linarith [h.pos])))).1)

end Canon.Manifold.CollaredDomain

end
