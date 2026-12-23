import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Leaf
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.CutSphere

/-!
# Cuts of the exchanged piece

Exchanging the two parts of the edge and conjugating the sheet map turns the children of a cut
into their exchanges, keeps them taut, and keeps leaves good.

## Main results

* `Canon.Sutured.Piece.IsChildOfWidth.neg`, `Canon.Sutured.Piece.IsTaut.neg`
* `Canon.Sutured.Piece.HasNoBadLeaf.neg`, `Canon.Sutured.Piece.eventually_isTaut_neg`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff Topology

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P P' : Piece N} {φ : N → ℂ} {ε : ℝ}

theorem neg_neg (P : Piece N) : P.neg.neg = P := by
  cases P
  simp [neg]

theorem rMinus_neg (P : Piece N) : P.neg.rMinus = P.rPlus := by
  conv_rhs => rw [← P.neg_neg]
  exact (rPlus_neg (P := P.neg)).symm

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem conj_conj_comp (φ : N → ℂ) : starRingEnd ℂ ∘ (starRingEnd ℂ ∘ φ) = φ :=
  funext fun _ => Complex.conj_conj _

theorem sheet_neg (P : Piece N) (φ : N → ℂ) :
    P.neg.sheet (starRingEnd ℂ ∘ φ) = P.sheet φ :=
  Set.ext fun x => and_congr Iff.rfl
    (by rw [comp_apply, ← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one])

theorem rim_neg (P : Piece N) (φ : N → ℂ) : P.neg.rim (starRingEnd ℂ ∘ φ) = P.rim φ :=
  Set.ext fun x => and_congr Iff.rfl
    (by rw [comp_apply, ← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one])

theorem cutHeight_neg (P : Piece N) (φ : N → ℂ) (ε : ℝ) :
    P.neg.cutHeight (starRingEnd ℂ ∘ φ) ε = P.cutHeight φ ε :=
  funext fun x => by simp only [cutHeight, cutGauge_conj]; rfl

theorem cutSign_neg (P : Piece N) (φ : N → ℂ) (x : N) :
    P.neg.cutSign (starRingEnd ℂ ∘ φ) x = -P.cutSign φ x := by
  simp only [cutSign, cutGauge_conj, comp_apply, Complex.conj_im]
  rw [show P.neg.sign x = -P.sign x from rfl, show P.neg.height x = P.height x from rfl]
  ring

/-- The exchange of a child is a child of the exchanged piece and the conjugate map. -/
theorem IsChildOfWidth.neg [IsManifold (𝓡 3) ∞ N] [T2Space N] (hφ : P.IsSheet φ)
    (h : P.IsChildOfWidth φ ε P') :
    P.neg.IsChildOfWidth (starRingEnd ℂ ∘ φ) ε P'.neg := by
  obtain ⟨hadm, hside, hht, hsgn, hfill⟩ := h
  have hfilm : P.neg.sutureFilm (starRingEnd ℂ ∘ φ) ε = P.sutureFilm φ ε := Set.ext fun x => by
    show _ ∧ P.neg.cutSign (starRingEnd ℂ ∘ φ) x = 0 ↔ _ ∧ P.cutSign φ x = 0
    rw [cutSign_neg, neg_eq_zero, cutGauge_conj]
    rfl
  have hpar : ∀ y, P.neg.IsParallelToFilled (starRingEnd ℂ ∘ φ) y ↔ P.IsParallelToFilled φ y :=
    fun y => by
      simp only [IsParallelToFilled, rim_neg, show ∀ z, P.neg.sign z = -P.sign z from fun _ => rfl,
        ne_eq, neg_eq_zero]
      rfl
  refine ⟨hadm.neg hφ, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [cutHeight_neg]
    exact hside
  · rw [cutHeight_neg]
    exact hht
  · obtain ⟨h1, h2⟩ := hsgn x hx
    show (0 < -P'.sign x ↔ _) ∧ (-P'.sign x = 0 ↔ _)
    rw [cutSign_neg, neg_eq_zero, neg_eq_zero, neg_pos, neg_pos]
    refine ⟨?_, h2⟩
    rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq, h1, eq_comm, h2,
      @eq_comm _ (P.cutSign φ x)]
  · rw [hfilm]
    simp only [hpar]
    exact hfill x ⟨hx.1, neg_eq_zero.1 hx.2⟩

/-- The exchange of a competitor of the exchanged piece is a competitor. -/
theorem IsCompetitor.of_neg {g : N → ℝ} (hg : P.neg.IsCompetitor g) :
    P.IsCompetitor fun x => -g x where
  contMDiff := hg.contMDiff.neg
  regular x hx h0 hd := by
    refine hg.regular x hx (neg_eq_zero.1 h0) (ContinuousLinearMap.ext fun w => ?_)
    have hcomp := (-ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.hasMFDerivAt.comp x
      ((hg.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt
    have hd' : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ((-ContinuousLinearMap.id ℝ ℝ) ∘ g) x = 0 := hd
    erw [hcomp.mfderiv] at hd'
    exact neg_eq_zero.1 (DFunLike.congr_fun hd' w)
  transverse x hx h0 := surjective_mfderiv_clm_comp
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ))
    (fun v => ⟨(v.1, -v.2), Prod.ext rfl (_root_.neg_neg v.2)⟩)
    ((P.isCompactSide.contMDiff.prodMk_space hg.contMDiff x).mdifferentiableAt (by simp))
    (hg.transverse x hx (neg_eq_zero.1 h0))
  zero_iff x hx := by
    rw [neg_eq_zero, hg.zero_iff x hx]
    exact neg_eq_zero
  pos_iff x hx := by
    rw [neg_pos, ← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq, hg.pos_iff x hx, eq_comm,
      hg.zero_iff x hx]
    show ¬(0 < -P.sign x ∨ -P.sign x = 0) ↔ _
    rw [neg_pos, neg_eq_zero]
  not_sphere x hx := by
    have hset : P.side ∩ (fun y => -g y) ⁻¹' {0} = P.neg.side ∩ g ⁻¹' {0} :=
      Set.ext fun y => and_congr Iff.rfl (show -g y = 0 ↔ g y = 0 from neg_eq_zero)
    rw [hset] at hx ⊢
    exact hg.not_sphere x hx

/-- The exchange of a taut piece is taut. -/
theorem IsTaut.neg (h : P.IsTaut) : P.neg.IsTaut where
  spheresBoundBalls := h.spheresBoundBalls
  balanced := by rw [rPlus_neg, rMinus_neg]; exact h.balanced.symm
  chi_le g hg := by
    rw [rPlus_neg, ← h.balanced,
      show P.neg.side ∩ g ⁻¹' {0} = P.side ∩ (fun y => -g y) ⁻¹' {0} from
        Set.ext fun y => and_congr Iff.rfl (show g y = 0 ↔ -g y = 0 from neg_eq_zero.symm)]
    exact h.chi_le _ hg.of_neg

/-- If the children of small width are taut, so are those of the exchanged piece. -/
theorem eventually_isTaut_neg [IsManifold (𝓡 3) ∞ N] [T2Space N] (hφ : P.IsSheet φ)
    (h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ Q, P.IsChildOfWidth φ δ Q → Q.IsTaut) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ Q,
      P.neg.IsChildOfWidth (starRingEnd ℂ ∘ φ) δ Q → Q.IsTaut := by
  filter_upwards [h] with δ hδ Q hQ
  have hc := hQ.neg hφ.neg
  rw [P.neg_neg, conj_conj_comp] at hc
  rw [← Q.neg_neg]
  exact (hδ _ hc).neg

/-- Without bad leaves the exchanged piece has none along the conjugate map. -/
theorem HasNoBadLeaf.neg (h : P.HasNoBadLeaf φ) :
    P.neg.HasNoBadLeaf (starRingEnd ℂ ∘ φ) := by
  intro L hL
  have hL' : P.IsLeaf φ L := by
    obtain ⟨x, hx, hd, hne⟩ := hL
    rw [rPlus_neg, rMinus_neg, rim_neg] at hx
    exact ⟨x, hx.symm, by rwa [show P.sutures = P.neg.sutures from
      Set.ext fun y => and_congr Iff.rfl neg_eq_zero.symm], by rwa [rim_neg] at hne⟩
  refine (h L hL').imp id fun ⟨h0, ⟨p, hp, hp'⟩, q, hq, hq'⟩ => ⟨h0, ?_⟩
  refine ⟨⟨q, by rwa [rim_neg], ?_⟩, p, by rwa [rim_neg], ?_⟩
  · exact hq'.mono fun y hy => by simpa using hy
  · exact hp'.mono fun y hy => by simpa using hy

end Canon.Sutured.Piece

end
