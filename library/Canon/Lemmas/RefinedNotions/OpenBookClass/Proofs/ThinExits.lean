/-
The exits from the crossings of thin arcs with lower circles.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ExitAngles
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinArcs

/-!
# Exits on tunnels

Over a tunnel a lower circle and a thin arc cross.  From the crossing a curve leads between them on
the side of the tunnel away from the belt.  It crosses only legs from feet in later positions.

## Main results

* `RefinedNotions.OpenBookClass.exists_of_thinArc_eq_exit`: the crossings with thin arcs.
-/

open Set Function Topology FarFloer.LensSpace Manifold3
open FloerAnalysis.Surgery hiding endHeight
open FurtherProofs.ContactClass
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {d : ℕ} {T : Knot.Tube K} {θ : M → ℂ} {H : ℝ → M ≃ₜ M}
  {G : Fin d → ℝ × ℝ → M} {b δ R : ℝ} {a : Fin d × Bool → ℝ → ℝ} {f : Fin d → ℝ → ℝ}
  {κ : Fin d → ℝ} {A : Fin d × Bool → ℝ}

/-- **The crossings of an exit with thin arcs** are on legs from feet in later positions. -/
theorem exists_of_thinArc_eq_exit (h : IsPageTunnels θ H T G)
    (ha : ∀ (k : Fin d × Bool) x, G k.1 (x, endHeight k.2) = rimPoint T (a k x, 0))
    (hD : IsLegData b δ R a fun j => thinAngle (f j) (κ j) R fun s => A (j, s))
    (hfeet : ∀ p : ℝ × ℝ, |p.1 - b| ≤ 2 * δ → rimPoint T p ∉ ⋃ i, pageTunnel H G i '' closedFeet)
    (hκ : ∀ j, κ j ^ 2 = 1) (hf : ∀ j, ∀ z ∈ Icc 0 (R / 2), |f j z| ≤ 1 / 8)
    (hA : ∀ k, A k ∈ Icc (1 : ℝ) (11 / 8)) (hA4 : ∀ k, 1 / 4 < Real.cos (A k))
    (ho : ∀ k : Fin d × Bool, StrictAnti fun x => κ k.1 * endHeight k.2 * a k x)
    {i j : Fin d} {t t' : ℝ} (ht : t ≠ 1 / 8) (ht' : t' ∈ Icc (-3 : ℝ) 3)
    (he : thinArc T H G b δ R a (fun j => thinAngle (f j) (κ j) R fun s => A (j, s)) i t' =
      pageTunnel H G j (sidePoint (R * t)
        (Circle.exp (exitAngle (f j) (κ j) R (fun s => A (j, s)) t)))) :
    ∃ k k', 1 < endHeight k * t' ∧ 1 / 4 < endHeight k' * t ∧ a (j, k') 0 < a (i, k) 0 ∧
      endHeight k' * t * Real.cos (exitAngle (f j) (κ j) R (fun s => A (j, s)) t) =
        Real.cos (A (i, k)) := by
  have hp := Real.pi_gt_three
  have hR := hD.radius_mem
  have hκk : ∀ k : Fin d × Bool, (κ k.1 * endHeight k.2) ^ 2 = 1 := fun k => by
    rw [mul_pow, hκ]
    cases k.2 <;> simp [endHeight]
  have hend : ∀ k, endHeight k * endHeight k = 1 := fun k => by cases k <;> simp [endHeight]
  have hg : ∀ i k, thinAngle (f i) (κ i) R (fun s => A (i, s)) (endHeight k) =
      κ i * endHeight k * A (i, k) := fun i k => by
    cases k
    · rw [thinAngle_of_nonpos (by simp [endHeight])]
      simp [endHeight]
    · rw [thinAngle_of_le (by norm_num [endHeight])]
      simp [endHeight]
  have hcs : ∀ (k : Fin d × Bool) x, Real.cos (κ k.1 * endHeight k.2 * x) = Real.cos x ∧
      Real.sin (κ k.1 * endHeight k.2 * x) = κ k.1 * endHeight k.2 * Real.sin x := fun k x => by
    have h1 := hκk k
    generalize κ k.1 * endHeight k.2 = τ at h1 ⊢
    rcases mul_self_eq_one_iff.1 (sq τ ▸ h1) with rfl | rfl <;> simp
  have hm := abs_exitAngle_lt (t := t) (hκ j) hR.1 (hf j) (fun k => hA (j, k)) hR.2
  rcases eq_or_of_thinArc_eq h ha hD hfeet ht' he with ⟨rfl, h1, h2, h3⟩ | ⟨k, k', h1, r, hr, h2,
    h3, h4⟩
  · obtain rfl := mul_left_cancel₀ hR.1.ne' h2
    have h4 := (exitAngle_sub_pos (hκ i) hR.1 (hf i) (fun k => hA (i, k)) ht).2
    have h5 := hD.abs_lt i t h1
    have h6 : exitAngle (f i) (κ i) R (fun s => A (i, s)) t =
        thinAngle (f i) (κ i) R (fun s => A (i, s)) t := by
      rw [abs_lt] at hm h5
      rw [← Circle.arg_exp (x := exitAngle _ _ _ _ _) (by linarith) (by linarith), h3,
        Circle.arg_exp (by linarith) (by linarith)]
    rw [h6] at h4
    simp at h4
  · have h5 : endHeight k' * t = r / R := by
      rw [eq_div_iff hR.1.ne']
      linear_combination endHeight k' * h2 + r * hend k'
    have h6 : t = endHeight k' * (r / R) := by rw [← h5, ← mul_assoc, hend, one_mul]
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, hg, (hcs (i, k) _).1] at h3
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, hg, (hcs (i, k) _).2] at h4
    have h7 : endHeight k' * t * Real.cos (exitAngle (f j) (κ j) R (fun s => A (j, s)) t) =
        Real.cos (A (i, k)) := by
      rw [h5, div_mul_eq_mul_div, h3, mul_div_cancel_left₀ _ hR.1.ne']
    have h8 : 1 / 4 < endHeight k' * t := by
      refine (hA4 (i, k)).trans_le (h7 ▸ ?_)
      exact mul_le_of_le_one_right (h5 ▸ div_nonneg hr.1.le hR.1.le) (Real.cos_le_one _)
    refine ⟨k, k', h1, h8, ?_, h7⟩
    rcases eq_or_ne (j, k') (i, k) with hk | hk
    · exfalso
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      have e : endHeight k' * (endHeight k' * t) = t := by rw [← mul_assoc, hend, one_mul]
      have h9 := mul_sin_exitAngle_lt (hκ j) hR.1 (hf j) (fun k => hA (j, k)) k'
        (y := endHeight k' * t) (by cases k' <;> simp only [cond_true, cond_false] <;> linarith)
        (by rwa [e])
      rw [e, h5, div_mul_eq_mul_div, mul_div_assoc', div_lt_iff₀ hR.1] at h9
      have h10 := hκk (j, k')
      have h11 := ho (j, k')
      simp only at h4 h9 h10 h11
      generalize κ j * endHeight k' = τ at h4 h9 h10 h11
      refine h4.not_gt ?_
      rcases mul_self_eq_one_iff.1 (sq τ ▸ h10) with rfl | rfl
      · simpa using h11 (show r * _ < R * (1 * Real.sin (A (j, k'))) by linarith)
      · simpa using h11 (show R * (-1 * Real.sin (A (j, k'))) < r * _ by linarith)
    · refine lt_of_le_of_ne (not_lt.1 fun h9 => ?_) (hD.position_ne _ _ hk)
      exact h4.not_gt (hD.position_lt _ _ h9 _ _)

end RefinedNotions.OpenBookClass

end
