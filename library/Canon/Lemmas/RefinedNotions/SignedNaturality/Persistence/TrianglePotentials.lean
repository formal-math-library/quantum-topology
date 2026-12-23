/-
Potentials on the triangle that move with their ends.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.MovingEnds

/-!
# Potentials on the triangle that depend linearly on their ends

Any three ends belong to a potential on the triangle that is constant near the corners.  The
potentials of a basis of the triples of ends combine to a choice that is linear in the triple.

## Main results

* `RefinedNotions.isTrianglePotential_of_static`: smooth static fields are potentials.
* `RefinedNotions.exists_moving_trianglePotential`: potentials for all ends at once.
-/

open scoped ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleWeight)
open FarFloer.Signs

noncomputable section

namespace RefinedNotions

variable {d : ℕ} {a b c : Fin d → ℝ} {R : ℝ} {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The constant potentials are linear in the end. -/
theorem diagI_sum_smul {ι : Type*} [Fintype ι] (x : ι → ℝ) (v : ι → Fin d → ℝ) :
    diagI (∑ j, x j • v j) = ∑ j, x j • diagI (v j) := by
  ext w k
  simp [diagI, Finset.sum_mul, mul_assoc]

/-- A smooth field that is constant near the corners is a potential. -/
theorem isTrianglePotential_of_static (hS : ContDiffOn ℝ ∞ S triangleStrip)
    (h : IsTriangleStaticPotential a b c R S) : IsTrianglePotential a b c S := by
  refine ⟨hS, ?_, ?_, ?_⟩
  · refine convergesAtEnd_congr_tail
      ((EndLimit.const (diagI a) (-1)).convergesAtEnd) (R₀ := R) fun q _ hq => ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hq
    exact (h.2 q.1 q.2).1 (by linarith)
  · refine convergesAtEnd_congr_tail
      ((EndLimit.const (diagI b) (-1)).convergesAtEnd) (R₀ := R) fun q hs hq => ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hq
    exact (h.2 q.1 q.2).2.2 hs.1 (by linarith)
  · refine convergesAtEnd_congr_tail
      ((EndLimit.const (diagI c) 1).convergesAtEnd) (R₀ := R) fun q _ hq => ?_
    simp only [Units.val_one, Int.cast_one] at hq
    exact (h.2 q.1 q.2).2.1 (by linarith)

/-- **Potentials on the triangle for all ends at once**, constant near the corners from one time on,
depending Lipschitz continuously on the ends. -/
theorem exists_moving_trianglePotential (d : ℕ) : ∃ (R C : ℝ)
    (S : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
    (∀ e, IsTrianglePotential e.1 e.2.1 e.2.2 (S e) ∧
      IsTriangleStaticPotential e.1 e.2.1 e.2.2 R (S e)) ∧
    (∀ e e', IsTriangleNear (C * dist e e') (S e) (S e')) ∧
    ContinuousOn (fun q : ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) × (ℝ × ℝ) => S q.1 q.2)
      (univ ×ˢ triangleStrip) := by
  let b := Module.finBasis ℝ ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ))
  choose R P hP hR using fun j => exists_static_trianglePotential (b j).1 (b j).2.1 (b j).2.2
  choose M hM using fun j => (hP j).exists_bound
  let φ := b.equivFunL.toContinuousLinearMap
  have hφ e : ∑ j, φ e j • b j = e := b.sum_equivFun e
  have hst e : IsTriangleStaticPotential e.1 e.2.1 e.2.2 (1 + ∑ j, |R j|)
      fun p => ∑ j, φ e j • P j p := by
    have hle j : R j ≤ 1 + ∑ j, |R j| :=
      (le_abs_self _).trans ((Finset.single_le_sum (fun j _ => abs_nonneg (R j))
        (Finset.mem_univ j)).trans (by linarith))
    have h1 : ∑ j, φ e j • (b j).1 = e.1 := by simpa [Prod.fst_sum] using congrArg Prod.fst (hφ e)
    have h2 : ∑ j, φ e j • (b j).2.1 = e.2.1 := by
      simpa [Prod.fst_sum, Prod.snd_sum] using congrArg (fun e => e.2.1) (hφ e)
    have h3 : ∑ j, φ e j • (b j).2.2 = e.2.2 := by
      simpa [Prod.snd_sum] using congrArg (fun e => e.2.2) (hφ e)
    refine ⟨by simpa using Finset.sum_nonneg fun j _ => abs_nonneg (R j), fun s t =>
      ⟨fun ht => ?_, fun ht => ?_, fun hs ht => ?_⟩⟩
    · rw [← h1, diagI_sum_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [((hR j).2 s t).1 (by linarith [hle j])]
    · rw [← h3, diagI_sum_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [((hR j).2 s t).2.1 (by linarith [hle j])]
    · rw [← h2, diagI_sum_smul]
      refine Eq.trans ?_ (Finset.sum_congr rfl fun j _ => by
        rw [← ((hR j).2 s t).2.2 hs (by linarith [hle j])])
      ext v k
      simp [cornerPotential]
  refine ⟨1 + ∑ j, |R j|, ‖φ‖ * ∑ j, |M j|, fun e p => ∑ j, φ e j • P j p,
    fun e => ⟨isTrianglePotential_of_static (ContDiffOn.sum fun j _ =>
      (hP j).contDiffOn.const_smul _) (hst e), hst e⟩, fun e e' p hp => ?_, ?_⟩
  · rw [← Finset.sum_sub_distrib, Finset.smul_sum, Finset.mul_sum, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [show triangleWeight p • (φ e j • P j p - φ e' j • P j p) =
      φ (e - e') j • triangleWeight p • P j p by rw [map_sub, Pi.sub_apply]; module,
      norm_smul, mul_right_comm, dist_eq_norm]
    exact mul_le_mul ((norm_le_pi_norm _ j).trans (φ.le_opNorm _))
      ((hM j p hp).trans (le_abs_self _)) (norm_nonneg _) (by positivity)
  · exact continuousOn_finsetSum _ fun j _ =>
      ((continuous_apply j).comp (φ.continuous.comp continuous_fst)).continuousOn.smul
        ((hP j).contDiffOn.continuousOn.comp continuous_snd.continuousOn fun q hq => hq.2)

end RefinedNotions
