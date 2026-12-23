/-
Diffeomorphisms of capped surfaces that agree with the charts on large half discs.
-/
import Canon.Lemmas.Manifold.DiscreteCopies
import Canon.Lemmas.Manifold.SupportedConj
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Basic
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.HalfPlaneShrink

/-!
# Classification of capped surfaces rel large half discs

A diffeomorphism of the half plane which is the identity far out moves the points of the half plane
charts of a capped surface. With one that shrinks a half disc, the classification of connected
capped surfaces rel small neighbourhoods of the segments becomes one rel half discs of any radius.

## Main results

* `StatementNotions.OpenModuli.CappedSurface.exists_move`: moving the points of the charts.
* `StatementNotions.OpenModuli.CappedSurface.exists_diffeomorph_of_norm_le`: the classification.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

open OpenClosedTFT Manifold

namespace CappedSurface

variable {ι : Type} (M : CappedSurface ι)

/-- All half plane charts in one map. -/
def caps (p : ι × EuclideanHalfSpace 2) : M.carrier := M.cap p.1 p.2

/-- The half plane charts are disjoint embeddings. -/
theorem injective_caps : Injective M.caps := by
  rintro ⟨i, y⟩ ⟨j, z⟩ h
  obtain rfl | hij := eq_or_ne i j
  · exact congrArg _ (M.injective_cap i h)
  · exact absurd ⟨z, h.symm⟩ (disjoint_left.1 (M.disjoint_cap hij) ⟨y, rfl⟩)

/-- The points of norm at most `R` of the half plane are compact. -/
theorem isCompact_halfPlane (R : ℝ) : IsCompact {y : EuclideanHalfSpace 2 | ‖y.1‖ ≤ R} := by
  have h : IsClosedEmbedding (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).isClosedEmbedding_subtypeVal
  have h1 : {y : EuclideanHalfSpace 2 | ‖y.1‖ ≤ R} =
      Subtype.val ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R :=
    Set.ext fun y => mem_closedBall_zero_iff.symm
  rw [h1]
  exact h.isCompact_preimage (isCompact_closedBall 0 R)

/-- A diffeomorphism of the half plane which is the identity far out moves the points of all half
plane charts and leaves the rest of the surface fixed. -/
theorem exists_move [Finite ι] (P : EuclideanHalfSpace 2 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2)
    {R : ℝ} (hP : ∀ y, R ≤ ‖y.1‖ → P y = y) :
    ∃ Ψ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M.carrier, ∀ i y, Ψ (M.cap i y) = M.cap i (P y) := by
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let _ := copiesChartedSpace ι (EuclideanHalfSpace 2) (EuclideanHalfSpace 2)
  have hev : ∀ p : ι × EuclideanHalfSpace 2, ∀ᶠ q in 𝓝 p, p.1 = q.1 := fun p =>
    (continuous_fst.continuousAt.eventually_mem (isOpen_discrete {p.1} |>.mem_nhds rfl)).mono
      fun q hq => hq.symm
  have hc : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ M.caps := fun p => by
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_snd_copies p)
        (M.isLocalDiffeomorph_cap p.1 p.2)) ?_
    filter_upwards [hev p] with q hq
    show M.cap p.1 q.2 = M.cap q.1 q.2
    rw [hq]
  have hK : IsClosed (M.caps '' {p | ‖p.2.1‖ ≤ R}) := by
    have h : M.caps '' {p | ‖p.2.1‖ ≤ R} =
        ⋃ i, M.cap i '' {y : EuclideanHalfSpace 2 | ‖y.1‖ ≤ R} := by
      ext x
      simp [caps]
    rw [h]
    exact isClosed_iUnion_of_finite fun i =>
      ((isCompact_halfPlane R).image (M.isLocalDiffeomorph_cap i).contMDiff.continuous).isClosed
  have hs : ∀ P : EuclideanHalfSpace 2 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2,
      (∀ y, R ≤ ‖y.1‖ → P y = y) →
        ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (collarConj M.caps (Prod.map id P)) := by
    intro P hP
    refine contMDiff_collarConj_of_isClosed hc M.injective_caps (fun p => ?_) hK
      fun q hq => Prod.ext rfl (hP _ (not_le.1 hq).le)
    refine (((contMDiff_copy p.1).comp (P.contMDiff.comp contMDiff_snd_copies)) p
      ).congr_of_eventuallyEq ?_
    filter_upwards [hev p] with q hq
    exact Prod.ext hq.symm rfl
  have hinv : ∀ P Q : EuclideanHalfSpace 2 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2,
      (∀ y, P (Q y) = y) → ∀ x,
        collarConj M.caps (Prod.map id P) (collarConj M.caps (Prod.map id Q) x) = x := by
    intro P Q h x
    rw [collarConj_collarConj M.injective_caps]
    exact collarConj_of_forall_eq (Θ := Prod.map id P ∘ Prod.map id Q) M.injective_caps
      (fun q => Prod.ext rfl (h q.2)) x
  exact ⟨
    { toFun := collarConj M.caps (Prod.map id P)
      invFun := collarConj M.caps (Prod.map id P.symm)
      left_inv := hinv _ _ P.symm_apply_apply
      right_inv := hinv _ _ P.apply_symm_apply
      contMDiff_toFun := hs P hP
      contMDiff_invFun := hs P.symm fun y hy => by
        conv_lhs => rw [← hP y hy]
        exact P.symm_apply_apply y }, fun i y => collarConj_apply M.injective_caps _ (i, y)⟩

/-- **The classification of connected capped surfaces**, rel the points of norm at most `R` of the
charts. -/
theorem exists_diffeomorph_of_norm_le [Finite ι] (M M' : CappedSurface ι)
    [ConnectedSpace M.carrier] [ConnectedSpace M'.carrier] (hs : M.arcs.succ = M'.arcs.succ)
    (hw : Nat.card M.arcs.Window = Nat.card M'.arcs.Window)
    (hχ : AlgebraicTopology.eulerCharacteristic M.carrier =
      AlgebraicTopology.eulerCharacteristic M'.carrier) (R : ℝ) :
    ∃ Φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M'.carrier, M.orientation.Preserves M'.orientation Φ ∧
      ∀ i y, ‖y.1‖ ≤ R → Φ (M.cap i y) = M'.cap i y := by
  obtain ⟨Φ, hΦ, h⟩ := M.exists_diffeomorph M' hs hw hχ
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨Φ, hΦ, fun i => isEmptyElim i⟩
  have h0 : edgePoint 0 ∈ planeSegment := by
    simp [planeSegment, planeCoord_edgePoint]
  have hz : (edgePoint 0).1 = 0 := by
    rw [edgePoint_val, zero_smul]
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ y : EuclideanHalfSpace 2, ‖y.1‖ ≤ δ →
      ∀ i, Φ (M.cap i y) = M'.cap i y := by
    have h1 := eventually_all.2 fun i => (h i).filter_mono (nhds_le_nhdsSet h0)
    obtain ⟨U, hU, h2⟩ := mem_nhds_induced Subtype.val (edgePoint 0) _ |>.1 h1
    rw [hz] at hU
    obtain ⟨δ, hδ, h3⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
    exact ⟨δ, hδ, fun y hy => h2 (h3 (mem_closedBall_zero_iff.2 hy))⟩
  have hR : 0 < max R 1 := one_pos.trans_le (le_max_right R 1)
  obtain ⟨κ, hκ, hκ1, hκδ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ κ * max R 1 ≤ δ :=
    ⟨min 1 (δ / max R 1), lt_min one_pos (div_pos hδ hR), min_le_left _ _,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le).trans_eq (div_mul_cancel₀ _ hR.ne')⟩
  obtain ⟨P, hP, hP'⟩ := exists_halfPlane_shrink hκ hκ1 hR.le (lt_add_one _)
  obtain ⟨Ψ, hΨ⟩ := M.exists_move P hP'
  obtain ⟨Ψ', hΨ'⟩ := M'.exists_move P hP'
  have key : ∀ i y, ‖y.1‖ ≤ max R 1 → Ψ'.symm (Φ (Ψ (M.cap i y))) = M'.cap i y := fun i y hy => by
    rw [hΨ, hδ', ← hΨ', Ψ'.symm_apply_apply]
    rw [hP _ hy, norm_smul, Real.norm_of_nonneg hκ.le]
    exact (mul_le_mul_of_nonneg_left hy hκ.le).trans hκδ
  refine ⟨(Ψ.trans Φ).trans Ψ'.symm, fun x => ?_,
    fun i y hy => key i y (hy.trans (le_max_left _ _))⟩
  refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    isPreconnected_univ (fun y _ => ((Ψ.trans Φ).trans Ψ'.symm).isLocalDiffeomorph y)
    (mem_univ (M.cap i₀ (edgePoint 0))) ?_ (mem_univ x)
  refine (M.preserves_cap i₀ _).of_comp_right ?_
    (((Ψ.trans Φ).trans Ψ'.symm).contMDiff.mdifferentiable (by simp) _)
    ((M.isLocalDiffeomorph_cap i₀).mdifferentiable (by simp) _)
  refine (M'.preserves_cap i₀ _).congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ y : EuclideanHalfSpace 2 in 𝓝 (edgePoint 0), ‖y.1‖ < 1 :=
    continuous_subtype_val.norm.continuousAt.eventually_lt_const
      (((congrArg norm hz).trans norm_zero).trans_lt one_pos)
  filter_upwards [h1] with y hy
  exact (key i₀ y (hy.le.trans (le_max_right _ _))).symm

end CappedSurface

end StatementNotions.OpenModuli
