/-
Bounds for the difference of two rotated jets of configurations.
-/
import Canon.Lemmas.SeibergWitten.FrameRotation.BoundedJets
import Canon.Lemmas.SeibergWitten.FrameRotation.Jets

/-!
# Bounds for rotated jets

A rotation of frames keeps the norm of spinors.  Where its angular velocity is bounded, two jets
of configurations, read in the rotated frame, differ by at most a multiple of their difference.

## Main results

* `SeibergWitten.norm_rotQ`: rotations keep the norm of spinors.
* `SeibergWitten.norm_rotatedJet_sub_le`: the difference of two rotated jets.
-/

open scoped Manifold ContDiff Matrix Quaternion
open Set Quaternion Manifold

noncomputable section

namespace SeibergWitten

/-- A rotation keeps the norm of a spinor. -/
theorem norm_rotQ {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1) (q : ℍ[ℝ]) :
    ‖rotQ A q‖ = ‖q‖ := by
  have h : ∀ r : ℍ[ℝ], ‖r‖ ^ 2 = r.re ^ 2 + imVec r ⬝ᵥ imVec r := fun r => by
    rw [sq ‖r‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [imVec, dotProduct, Fin.sum_univ_three]
    ring
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [h, h, rotQ_re, imVec_rotQ, dotProduct_mulVec_mulVec (mul_eq_one_comm.1 hA)]

/-- A sum of three products. -/
private theorem abs_sum_mul_le {a b : Fin 3 → ℝ} {α β : ℝ} (ha : ∀ l, |a l| ≤ α)
    (hb : ∀ l, |b l| ≤ β) : |∑ l, a l * b l| ≤ 3 * (α * β) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (α * β)
    fun l _ => ?_).trans (le_of_eq (by simp)))
  rw [abs_mul]
  exact mul_le_mul (ha l) (hb l) (abs_nonneg _) ((abs_nonneg _).trans (ha l))

/-- A component of an imaginary quaternion is at most its norm, which is at most their sum. -/
private theorem abs_le_norm_imQ (v : Fin 3 → ℝ) (m : Fin 3) :
    |v m| ≤ ‖imQ v‖ ∧ ‖imQ v‖ ≤ |v 0| + |v 1| + |v 2| := by
  have h : ‖imQ v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [sq ‖imQ v‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  refine ⟨abs_le_of_sq_le_sq ?_ (norm_nonneg _), le_of_sq_le_sq ?_ (by positivity)⟩
  · rw [h]
    fin_cases m <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  · rw [h]
    nlinarith [sq_abs (v 0), sq_abs (v 1), sq_abs (v 2), mul_nonneg (abs_nonneg (v 0))
      (abs_nonneg (v 1)), mul_nonneg (abs_nonneg (v 1)) (abs_nonneg (v 2)),
      mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 2))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- **Two rotated jets** differ by at most a multiple of the difference of the jets. -/
theorem norm_rotatedJet_sub_le (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    {u : (x : M) → TangentSpace I x} {x : M} {W : ℝ}
    (hW : ∀ k, ‖frameAngularVelocity he e' k x‖ ≤ W)
    (J J' : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    ‖(rotatedJet he e' u x J).1 - (rotatedJet he e' u x J').1‖ ≤
        (9 + 18 * W) * (‖J.1 - J'.1‖ + ∑ k, ‖J.2 k - J'.2 k‖) ∧
      ∀ i, ‖(rotatedJet he e' u x J).2 i - (rotatedJet he e' u x J').2 i‖ ≤
        (9 + 18 * W) * (‖J.1 - J'.1‖ + ∑ k, ‖J.2 k - J'.2 k‖) := by
  set A := frameMatrix he e' x
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 0)
  set p := J.1 - J'.1
  set S := ∑ k, ‖J.2 k - J'.2 k‖
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hp1 : ‖J.1.1 - J'.1.1‖ ≤ ‖p‖ := norm_fst_le p
  have hp2 : ∀ l, |J.1.2 l - J'.1.2 l| ≤ ‖p‖ := fun l =>
    (norm_le_pi_norm (J.1.2 - J'.1.2) l).trans (norm_snd_le p)
  have hq1 : ∀ k, ‖(J.2 k).1 - (J'.2 k).1‖ ≤ ‖J.2 k - J'.2 k‖ := fun k =>
    norm_fst_le (J.2 k - J'.2 k)
  have hq2 : ∀ k l, |(J.2 k).2 l - (J'.2 k).2 l| ≤ ‖J.2 k - J'.2 k‖ := fun k l =>
    (norm_le_pi_norm ((J.2 k).2 - (J'.2 k).2) l).trans (norm_snd_le (J.2 k - J'.2 k))
  have hA1 := abs_apply_le_one_of_orthogonal (hA x)
  set w := fun k => frameAngularVelocity he e' k x
  have hK : ‖p‖ ≤ (9 + 18 * W) * (‖p‖ + S) ∧ 3 * ‖p‖ ≤ (9 + 18 * W) * (‖p‖ + S) ∧
      S + 9 * W * ‖p‖ ≤ (9 + 18 * W) * (‖p‖ + S) ∧
      3 * (6 * W * ‖p‖ + 3 * S) ≤ (9 + 18 * W) * (‖p‖ + S) := by
    have h1 := mul_nonneg hW0 hS0
    have h2 := mul_nonneg hW0 (norm_nonneg p)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [norm_nonneg p]
  have hval : ∀ m, |∑ l, A m l * (J.1.2 l - J'.1.2 l)| ≤ 3 * ‖p‖ := fun m =>
    (abs_sum_mul_le (hA1 m) hp2).trans_eq (by ring)
  have hwn : ∀ k, ‖imQ (w k)‖ ≤ 3 * W := fun k => by
    have h := fun m => (norm_le_pi_norm (w k) m).trans (hW k)
    simp only [Real.norm_eq_abs] at h
    exact (abs_le_norm_imQ _ 0).2.trans (by linarith [h 0, h 1, h 2])
  have hspin : ∀ i, ‖∑ k, A i k • rotQ A (((J.2 k).1 - (J'.2 k).1) + (1 / 2 : ℝ) •
      (imQ (w k) * (J.1.1 - J'.1.1) - (J.1.1 - J'.1.1) * imQ (w k)))‖ ≤ S + 9 * W * ‖p‖ := by
    intro i
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun k => ‖J.2 k - J'.2 k‖ + 3 * W * ‖p‖) fun k _ => ?_).trans
      (le_of_eq (by simp [Finset.sum_add_distrib, S]; ring))
    rw [norm_smul, norm_rotQ (hA x), Real.norm_eq_abs]
    refine ((mul_le_mul_of_nonneg_right (hA1 i k) (norm_nonneg _)).trans_eq (one_mul _)).trans
      ((norm_add_le _ _).trans (add_le_add (hq1 k) ?_))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h2 := mul_le_mul (hwn k) hp1 (norm_nonneg _) (by linarith)
    have h3 := (norm_sub_le (imQ (w k) * (J.1.1 - J'.1.1))
      ((J.1.1 - J'.1.1) * imQ (w k))).trans_eq
        (by rw [norm_mul, norm_mul, mul_comm ‖J.1.1 - J'.1.1‖])
    linarith
  have hd : ∀ i j l, |frameDeriv e' i (fun y => frameMatrix he e' y j l) x| ≤ 6 * W := fun i j l => by
    rw [frameDeriv_frameMatrix_of_rotation he he' hA]
    refine (abs_sum_mul_le (a := A i) (β := 2 * W) (hA1 i) fun k => ?_).trans_eq (by ring)
    have h := fun m n => mul_le_mul (hA1 j m) ((norm_le_pi_norm (w k) n).trans (hW k))
      (norm_nonneg _) zero_le_one
    simp only [Real.norm_eq_abs, one_mul] at h
    rw [abs_le]
    have h' := fun m n => abs_le.1 ((abs_mul _ _).trans_le (h m n))
    show -(2 * W) ≤ (A j ⨯₃ w k) l ∧ (A j ⨯₃ w k) l ≤ 2 * W
    fin_cases l <;> simp [cross_apply] <;> constructor <;>
      linarith [(h' 0 1).1, (h' 0 1).2, (h' 0 2).1, (h' 0 2).2, (h' 1 0).1, (h' 1 0).2,
        (h' 1 2).1, (h' 1 2).2, (h' 2 0).1, (h' 2 0).2, (h' 2 1).1, (h' 2 1).2]
  have hform : ∀ i j l, |frameDeriv e' i (fun y => frameMatrix he e' y j l) x *
      (J.1.2 l - J'.1.2 l) + A j l * ∑ k, A i k * ((J.2 k).2 l - (J'.2 k).2 l)| ≤
        6 * W * ‖p‖ + 3 * S := fun i j l => by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul (hd i j l) (hp2 l) (abs_nonneg _) (by linarith)
    · rw [abs_mul]
      refine (mul_le_mul (hA1 j l) (abs_sum_mul_le (hA1 i) (β := S) fun k => (hq2 k l).trans
        (Finset.single_le_sum (f := fun k => ‖J.2 k - J'.2 k‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ k))) (abs_nonneg _) zero_le_one).trans_eq (by ring)
  refine ⟨norm_prod_le_iff.2 ⟨?_, ?_⟩, fun i => norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · show ‖rotQ A J.1.1 - rotQ A J'.1.1‖ ≤ _
    rw [← rotQ_sub, norm_rotQ (hA x)]
    exact hp1.trans hK.1
  · refine (pi_norm_le_iff_of_nonneg ((norm_nonneg p).trans hK.1)).2 fun m => ?_
    refine le_trans (le_of_eq ?_) ((hval m).trans hK.2.1)
    rw [Real.norm_eq_abs]
    refine congrArg abs ?_
    simp only [rotatedJet, Prod.snd_sub, Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  · refine le_trans (le_of_eq (congrArg (‖·‖) ?_)) ((hspin i).trans hK.2.2.1)
    simp only [rotatedJet, Prod.fst_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← smul_sub, ← rotQ_sub]
    refine congrArg (fun q => A i k • rotQ A q) ?_
    simp only [w, mul_sub, sub_mul, smul_sub]
    abel
  · refine (pi_norm_le_iff_of_nonneg ((norm_nonneg p).trans hK.1)).2 fun j => ?_
    refine le_trans (le_of_eq ?_) ((((Finset.abs_sum_le_sum_abs _ Finset.univ).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun l _ => hform i j l).trans_eq (nsmul_eq_mul _ _)))).trans
        hK.2.2.2)
    rw [Real.norm_eq_abs]
    refine congrArg abs ?_
    simp only [rotatedJet, Prod.snd_sub, Pi.sub_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [A, Fin.sum_univ_three]
    ring

end SeibergWitten

end
