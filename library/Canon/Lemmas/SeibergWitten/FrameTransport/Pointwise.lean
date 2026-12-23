/-
The Seiberg-Witten map of another frame in the variables of a reference frame.
-/
import Canon.Lemmas.Manifold.FrameComparison.ExteriorDerivative
import Canon.SeibergWitten.Monopole
import Mathlib.Tactic.Module

/-!
# The equations of another frame in the variables of a reference frame

Let `e'` be a second frame, with the matrix `A` in `e`, and let `u'` be a field whose coordinates
in `e'` have the same direction `n` as those of `u` in `e`.  The spinors of the two structures are
the same quaternions and a one-form has the components `A a` in `e'`.  The form row, contracted
with the transpose of `A` and multiplied by the ratio of the volumes, is one half of the quadratic
map of `e'` minus the curvature and the perturbation read in `e`: only the quadratic map depends
on the frame.

## Main results

* `SeibergWitten.sum_mul_twoForm`: cofactors of two-forms in dimension three.
* `SeibergWitten.transported_form_row`: the form row in the variables of `e`.
-/

open scoped Manifold ContDiff Matrix
open Set Quaternion Manifold

noncomputable section

namespace SeibergWitten

/-- A skew matrix read in the rows of `A`, contracted with `A`, is multiplied by the determinant. -/
theorem sum_mul_twoForm (A : Matrix (Fin 3) (Fin 3) ℝ) {β : Fin 3 → Fin 3 → ℝ}
    (hβ : ∀ a b, β b a = -β a b) (l : Fin 3) :
    ∑ k, A k l * ∑ a, ∑ b, A (k + 1) a * A (k + 2) b * β a b = A.det * β (l + 1) (l + 2) := by
  have h0 : ∀ a, β a a = 0 := fun a => by linarith [hβ a a]
  have h01 := hβ 0 1
  have h12 := hβ 1 2
  have h02 := hβ 0 2
  fin_cases l <;>
    simp [Fin.sum_univ_three, Matrix.det_fin_three, h0, h01, h12, h02] <;> ring

/-- The value of an alternating two-form on combinations of a family of vectors. -/
theorem alternatingForm_sum_sum {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (η : V [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 3 → V) (r s : Fin 3 → ℝ) :
    η ![∑ a, r a • v a, ∑ b, s b • v b] = ∑ a, ∑ b, r a * s b * η ![v a, v b] := by
  have h1 : ∀ p q w : V, η ![p + q, w] = η ![p, w] + η ![q, w] := fun p q w =>
    η.toContinuousMultilinearMap.cons_add ![w] p q
  have h2 : ∀ (c : ℝ) (p w : V), η ![c • p, w] = c * η ![p, w] := fun c p w =>
    η.toContinuousMultilinearMap.cons_smul ![w] c p
  have h3 : ∀ p w : V, η ![p, w] = -η ![w, p] := fun p w => by
    have := η.toAlternatingMap.map_swap ![w, p] (show (0 : Fin 2) ≠ 1 by decide)
    have hsw : (![w, p] : Fin 2 → V) ∘ Equiv.swap 0 1 = ![p, w] := by
      funext i; fin_cases i <;> simp
    rw [hsw] at this
    exact this
  have h4 : ∀ p q w : V, η ![w, p + q] = η ![w, p] + η ![w, q] := fun p q w => by
    rw [h3, h1, h3 w p, h3 w q]; ring
  have h5 : ∀ (c : ℝ) (p w : V), η ![w, c • p] = c * η ![w, p] := fun c p w => by
    rw [h3, h2, h3 w p]; ring
  simp only [Fin.sum_univ_three, h1, h2, h4, h5]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- The jet in `e'` of a configuration given by its jet in `e`. -/
def transportJet (he : IsLocalFrameOn I E ∞ e univ)
    (e' : Fin 3 → (x : M) → TangentSpace I x) (x : M)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)) :=
  ((J.1.1, fun m => ∑ n, frameMatrix he e' x m n * J.1.2 n),
    fun i => (∑ k, frameMatrix he e' x i k • (J.2 k).1,
      fun j => ∑ l, (frameDeriv e' i (fun y => frameMatrix he e' y j l) x * J.1.2 l
        + frameMatrix he e' x j l * ∑ k, frameMatrix he e' x i k * (J.2 k).2 l)))

/-- The curvature two-form does not depend on the frame. -/
theorem curvature_transportJet [FiniteDimensional ℝ E] (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {u u' : (x : M) → TangentSpace I x}
    (hdir : direction he' u' = direction he u) (x : M) (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ)
    (i j : Fin 3) :
    curvature he' u' x (fun m => ∑ n, frameMatrix he e' x m n * a n)
      (fun i j => ∑ l, (frameDeriv e' i (fun y => frameMatrix he e' y j l) x * a l
        + frameMatrix he e' x j l * ∑ k, frameMatrix he e' x i k * da k l)) i j =
      ∑ k, ∑ l, frameMatrix he e' x i k * frameMatrix he e' x j l * curvature he u x a da k l := by
  have h := frameExteriorDerivative_of_frames he he' a da i j x
  simp only [curvature, hdir, frameDeriv_eq_sum_frameMatrix_smul he e' i (direction he u) x,
    frameDeriv_eq_sum_frameMatrix_smul he e' j (direction he u) x] at h ⊢
  rw [h]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, dotProduct_sum,
    dotProduct_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- **The form row in the variables of `e`.**  Contracted with the transpose of the matrix of `e'`
and multiplied by the ratio of the volumes it depends on the frame only through the quadratic
map. -/
theorem transported_form_row [FiniteDimensional ℝ E] (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {u u' : (x : M) → TangentSpace I x}
    (hdir : direction he' u' = direction he u)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (hdet : 0 < (frameMatrix he e' x).det)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) (l : Fin 3) :
    frameRatio he e' x * ∑ k, frameMatrix he e' x k l *
        (seibergWittenAt he' u' η x (transportJet he e' x J)).2 k =
      frameRatio he e' x * ∑ k, frameMatrix he e' x k l *
          ((1 / 2) * (quadratic (direction he u x) J.1.1 (Pi.single k 1)).im)
        - (curvature he u x J.1.2 (fun i => (J.2 i).2) (l + 1) (l + 2)
            + η x ![e (l + 1) x, e (l + 2) x]) := by
  set β : Fin 3 → Fin 3 → ℝ := fun a b =>
    curvature he u x J.1.2 (fun i => (J.2 i).2) a b + η x ![e a x, e b x] with hβ
  have hskew : ∀ a b, β b a = -β a b := by
    intro a b
    have hs : ∀ n, structureFunction he b a n x = -structureFunction he a b n x := fun n => by
      simp only [structureFunction]
      rw [VectorField.mlieBracket_swap]
      simp
    have hη : η x ![e b x, e a x] = -η x ![e a x, e b x] := by
      have h2 := (η x).toAlternatingMap.map_swap ![e a x, e b x] (show (0 : Fin 2) ≠ 1 by decide)
      have hsw : (![e a x, e b x] : Fin 2 → TangentSpace I x) ∘ Equiv.swap 0 1 =
          ![e b x, e a x] := by
        funext i; fin_cases i <;> simp
      rw [hsw] at h2
      exact h2
    simp only [hβ, curvature, hs, hη, neg_mul, Finset.sum_neg_distrib]
    rw [← cross_anticomm, dotProduct_neg]
    ring
  have hrow : ∀ k, curvature he' u' x (transportJet he e' x J).1.2
        (fun i => ((transportJet he e' x J).2 i).2) (k + 1) (k + 2)
      + η x ![e' (k + 1) x, e' (k + 2) x] =
      ∑ a, ∑ b, frameMatrix he e' x (k + 1) a * frameMatrix he e' x (k + 2) b * β a b := by
    intro k
    rw [← sum_frameMatrix_smul he e' (k + 1) x, ← sum_frameMatrix_smul he e' (k + 2) x,
      alternatingForm_sum_sum]
    refine (congrArg (· + _) (curvature_transportJet he he' hdir x J.1.2
      (fun i => (J.2 i).2) (k + 1) (k + 2))).trans ?_
    simp only [hβ, mul_add, Finset.sum_add_distrib]
  simp only [seibergWittenAt, hdir, transportJet] at hrow ⊢
  simp only [hrow, mul_sub, Finset.sum_sub_distrib, sum_mul_twoForm _ hskew]
  have hone : frameRatio he e' x * (frameMatrix he e' x).det = 1 := by
    rw [frameRatio, abs_of_pos hdet, inv_mul_cancel₀ hdet.ne']
  rw [← mul_assoc, hone, one_mul]

end SeibergWitten
