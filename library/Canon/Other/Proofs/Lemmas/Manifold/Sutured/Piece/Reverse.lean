import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Reversing a taut piece

With the sign reversed the parts of the edge change places and the competitors change sign, so a
taut piece stays taut, as its parts have one Euler characteristic.

## Main results

* `Canon.Sutured.Piece.IsTaut.exists_reverse`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {P : Piece N}

/-- A taut piece with the sign reversed is taut. -/
theorem IsTaut.exists_reverse (hP : P.IsTaut) : ∃ Q : Piece N, Q.IsTaut ∧ Q.height = P.height ∧
    Q.sign = fun y => -P.sign y := by
  let Q : Piece N :=
    { height := P.height
      sign := fun y => -P.sign y
      filled := P.filled
      isCompactSide := P.isCompactSide
      contMDiff_sign := P.contMDiff_sign.neg
      transverse := fun y hy hys => by
        have hd : ∀ {u : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
            MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u y := fun hu => (hu y).mdifferentiableAt (by simp)
        intro w
        obtain ⟨v, hv⟩ := P.transverse y hy (by rwa [abs_neg] at hys) (w.1, -w.2)
        refine ⟨v, (mfderiv_pair_apply (hd P.isCompactSide.contMDiff)
          (hd P.contMDiff_sign.neg) v).trans ?_⟩
        have hv' := (mfderiv_pair_apply (hd P.isCompactSide.contMDiff)
          (hd P.contMDiff_sign) v).symm.trans hv
        refine Prod.ext (congrArg Prod.fst hv' :) ?_
        show mvfderiv (𝓡 3) (-P.sign) y v = w.2
        rw [mvfderiv_neg, _root_.neg_apply,
          show mvfderiv (𝓡 3) P.sign y v = -w.2 from congrArg Prod.snd hv',
          neg_neg]
      isConnected := P.isConnected
      filled_subset := fun y hy => ⟨(P.filled_subset hy).1, neg_eq_zero.2 (P.filled_subset hy).2⟩
      filled_components := fun y hy => by
        simp only [neg_eq_zero]
        exact P.filled_components y hy }
  have hp : Q.rPlus = P.rMinus := Set.ext fun y =>
    ⟨fun h => ⟨h.1, neg_nonneg.1 h.2⟩, fun h => ⟨h.1, neg_nonneg.2 h.2⟩⟩
  have hm : Q.rMinus = P.rPlus := Set.ext fun y =>
    ⟨fun h => ⟨h.1, neg_nonpos.1 h.2⟩, fun h => ⟨h.1, neg_nonpos.2 h.2⟩⟩
  refine ⟨Q, ⟨hP.spheresBoundBalls, by rw [hp, hm]; exact hP.balanced.symm, fun g hg => ?_⟩,
    rfl, rfl⟩
  have hz : P.side ∩ (fun y => -g y) ⁻¹' {0} = Q.side ∩ g ⁻¹' {0} :=
    Set.ext fun y => ⟨fun h => ⟨h.1, neg_eq_zero.1 h.2⟩, fun h => ⟨h.1, neg_eq_zero.2 h.2⟩⟩
  have hcomp : P.IsCompetitor fun y => -g y := by
    refine ⟨hg.contMDiff.neg, fun y hy h0 hd => hg.regular y hy (neg_eq_zero.1 h0) ?_,
      fun y hy h0 => ?_, fun y hy => ?_, fun y hy => ?_, by rw [hz]; exact hg.not_sphere⟩
    · rw [show (fun z => -g z) = -g from rfl, mfderiv_neg] at hd
      exact neg_eq_zero.1 hd
    · intro w
      have hd : ∀ {u : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
          MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u y := fun hu => (hu y).mdifferentiableAt (by simp)
      obtain ⟨v, hv⟩ := hg.transverse y hy (neg_eq_zero.1 h0) (w.1, -w.2)
      refine ⟨v, (mfderiv_pair_apply (hd P.isCompactSide.contMDiff)
        (hd hg.contMDiff.neg) v).trans ?_⟩
      have hv' := (mfderiv_pair_apply (hd P.isCompactSide.contMDiff)
        (hd hg.contMDiff) v).symm.trans hv
      refine Prod.ext (congrArg Prod.fst hv' :) ?_
      show mvfderiv (𝓡 3) (-g) y v = w.2
      rw [mvfderiv_neg, _root_.neg_apply,
        show mvfderiv (𝓡 3) g y v = -w.2 from congrArg Prod.snd hv', neg_neg]
    · exact neg_eq_zero.trans ((hg.zero_iff y hy).trans neg_eq_zero)
    · have h1 := hg.pos_iff y hy
      have h2 := hg.zero_iff y hy
      simp only [Q, Left.neg_pos_iff, neg_eq_zero] at h1 h2 ⊢
      constructor <;> intro h
      · exact (lt_trichotomy (P.sign y) 0).elim (fun h' => absurd (h1.2 h') h.not_gt)
          fun h' => h'.elim (fun h' => absurd (h2.2 h') h.ne) id
      · exact (lt_trichotomy (g y) 0).elim id fun h' =>
          h'.elim (fun h' => absurd (h2.1 h') h.ne') fun h' => absurd (h1.1 h') h.not_gt
  have hle := hP.chi_le _ hcomp
  rw [hz, hP.balanced] at hle
  rwa [hp]

end Canon.Sutured.Piece

end
