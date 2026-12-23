import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.TautCap.Handle

/-!
# The filling of the first piece in the zero surgery

The cut of the capped manifold along the extended map is the first piece moved by the gluing and
one handle at its suture, crossed by the new core.

## Main results

* `Canon.Sutured.IsCappedExterior.isFilling`
-/

noncomputable section

open Set Metric Function Topology Filter Real
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured.IsCappedExterior

variable {K : Knot} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {F : SeifertSurface K.1}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E P : Piece SphereThree} {φ : SphereThree → ℂ}
  {o : ManifoldOrientation (𝓡 3) M} {σ : Circle × ℂ → M} {ψ : SphereThree → M}
  {Φ : M → ℂ} {H : M → ℝ}

/-- A piece with the sets and signs of the cut of width `ε` of the capped manifold is a filling of
the first piece, crossed by the new core. -/
theorem isFilling (hC : IsCappedExterior F τ E φ o σ ψ Φ H) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε < 1 / 300) (hP : P.height = E.cutHeight φ ε)
    (hsg : ∀ x ∈ P.edge, (0 < P.sign x ↔ 0 < E.cutSign φ x) ∧
      (P.sign x = 0 ↔ E.cutSign φ x = 0))
    (hfill : P.filled = P.sutures) {w₀ : ℂ} (h₁ : 1 < ‖w₀‖) (h₂ : ‖w₀‖ < 2)
    (hsut : P.sutures = range fun z => toSphereThree (τ (z, w₀)))
    {Q : Piece M} (hQf : Q.filled = ∅)
    (hQs : Q.side = {y | ε ≤ Complex.normSq (Φ y - 1) * capProfile (H y)})
    (hQe : Q.edge = {y | Complex.normSq (Φ y - 1) * capProfile (H y) = ε})
    (hQsg : ∀ y ∈ Q.edge, (0 < Q.sign y ↔ (Φ y).im < 0) ∧ (Q.sign y < 0 ↔ 0 < (Φ y).im)) :
    IsFilling ψ (fun s => σ (Circle.exp (2 * π * s), 0)) P Q := by
  have hX := hC.exterior
  have hσc := (hC.gluing.newTube_isOpenEmbedding ()).continuous
  obtain ⟨θ₀, hθ₀, h4, hs₀, hsutθ⟩ := hX.exists_suture_angle hε hP hε' hsg h₁ h₂ hsut
  have hcirc : IsPreconnected (univ : Set Circle) := by
    rw [← Circle.exp_surjective.range_eq]
    exact isPreconnected_range Circle.exp.continuous
  have hcomp : ∀ x ∈ P.filled, connectedComponentIn P.filled x = P.filled := fun x hx => by
    refine (connectedComponentIn_subset _ _).antisymm
      (IsPreconnected.subset_connectedComponentIn ?_ hx subset_rfl)
    rw [hfill, hsut, ← image_univ]
    exact hcirc.image _ (continuous_toSphereThree.comp (hX.isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).continuousOn
  have hS := hC.mem_image_piece_iff hε hP
  obtain ⟨e, T, hchart, hcover⟩ := hC.exists_isHandleChart hε hP hε' hsg hθ₀ h4 hs₀ hQs hQe hQsg
  refine {
    filled := hQf
    continuous_core := hσc.comp ((Circle.exp.continuous.comp
      (continuous_const.mul continuous_id)).prodMk continuous_const)
    periodic_core := fun s => congrArg (fun u => σ (u, 0))
      ((congrArg Circle.exp (show 2 * π * (s + 1) = 2 * π * s + 2 * π by ring)).trans
        (Circle.exp_add_two_pi _))
    core_notMem := fun s h => ?_
    exists_nhds := ⟨(⋃ _ : Unit, coreCircle (toSphereThree ∘ τ))ᶜ, hC.gluing.isOpen_compl_core,
      ?_, ?_, hC.gluing.contMDiffOn, fun y hy => ?_⟩
    subset := fun y hy => ?_
    exists_charts := ⟨fun _ => e, fun _ => T,
      fun x hx => hchart x ((hcomp x hx).trans (hfill.trans hsutθ)),
      fun _ _ _ _ => ⟨rfl, rfl⟩, fun x hx y hy hn => absurd ((hcomp x hx).ge hy) hn,
      fun y hy => ?_⟩
    sign := fun x hx hxQ => ?_ }
  · have := (hS _).1 h
    rw [hC.height_newTube _ _ (by simp), norm_zero] at this
    nlinarith [Complex.normSq_nonneg (Φ (σ (Circle.exp (2 * π * s), 0)) - 1)]
  · exact fun x hx => hX.side_subset_compl_core (show 0 ≤ E.height x from
      (E.cutHeight_nonneg_subset hε ((congrFun hP x).symm ▸ (show 0 ≤ P.height x from hx) :
        0 ≤ E.cutHeight φ ε x)).1.le)
  · have hO := hC.gluing.isOpen_compl_core
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuousOn_iff_continuous_domRestrict.1 hC.gluing.contMDiffOn.continuousOn)
      hC.gluing.injOn.injective (isOpenMap_iff_nhds_le.2 fun p => le_of_eq ?_)
    rw [show (⋃ _ : Unit, coreCircle (toSphereThree ∘ τ))ᶜ.domRestrict ψ = ψ ∘ Subtype.val from
      rfl, ← Filter.map_map, hO.isOpenEmbedding_subtypeVal.map_nhds_eq,
      (IsLocalDiffeomorphOn.isLocalHomeomorphOn fun q =>
        hC.gluing.isLocalDiffeomorphAt q.2).map_nhds_eq p.2]
    rfl
  · rw [← (hC.gluing.isLocalDiffeomorphAt hy).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ContinuousLinearEquiv.bijective _
  · rw [hQs]
    exact ((hS y).1 hy).trans
      (mul_le_mul_of_nonneg_left (le_capProfile _) (Complex.normSq_nonneg _))
  · obtain ⟨x, hx⟩ : P.filled.Nonempty := hfill ▸ hsut ▸ ⟨_, 1, rfl⟩
    rw [hQs, Set.mem_sdiff, hS, not_le] at hy
    exact ⟨x, hx, hcover y hy.1 hy.2⟩
  · have he : Piece.cutGauge φ x * E.height x = ε :=
      sub_eq_zero.1 ((congrFun hP x).symm.trans (show P.height x = 0 from hx))
    have hE : x ∈ E.side :=
      show 0 ≤ E.height x from (pos_of_mul_pos_right (he ▸ hε) (Complex.normSq_nonneg _)).le
    have heQ : Complex.normSq (Φ (ψ x) - 1) * capProfile (H (ψ x)) = ε := hQe.le hxQ
    rw [hC.map_image x hE, hC.height_image x hE] at heQ
    have hhalf : 1 / 2 ≤ E.height x := not_lt.1 fun h => by
      have hG : 0 < Complex.normSq (φ x - 1) := (Complex.normSq_nonneg _).lt_of_ne' fun h0 => by
        rw [Piece.cutGauge, h0, zero_mul] at he
        exact hε.ne he
      exact ((mul_lt_mul_of_pos_left (lt_capProfile h) hG).trans_le heQ.le).ne he
    obtain ⟨him, hne, hpos⟩ :=
      pos_iff_im_neg_of_half_le (hX.isSheet.norm_eq_one x hE) hε hε' hhalf he
    obtain ⟨hp, hn⟩ := hQsg _ hxQ
    rw [hC.map_image x hE] at hp hn
    rw [(hsg x hx).1, (hsg x hx).2, hp, hX.cutSign_eq]
    refine ⟨hpos, iff_of_false hne fun h0 => ?_⟩
    rcases him.lt_or_gt with h | h
    · exact (hp.2 h).ne' h0
    · exact (hn.2 h).ne h0

end Canon.Sutured.IsCappedExterior

end
