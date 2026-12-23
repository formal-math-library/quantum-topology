/-
The curvature form of the base gauge field of a smooth vector field on the flat three-torus.
-/
import Canon.Lemmas.SeibergWitten.GaugeOrthogonality
import Canon.Lemmas.SeibergWitten.ChernFormClosed
import Canon.Lemmas.SeibergWitten.ChernFormClosed.Basic
import Canon.Lemmas.SeibergWitten.TorusExactForms
import Canon.Lemmas.SeibergWitten.SpinRotation

/-!
# The base curvature form on the flat three-torus

For a smooth nowhere zero vector field `u` on the flat three-torus the direction `n = u / |u|` is
a smooth map to the unit sphere, and the curvature `F_{A₀} = i F` of the base gauge field of the
spin-c structure of `u` has the components `F (e i, e j) = -n · (e i n × e j n)`, the pull-back
by `n` of minus the area form.  These are smooth functions, and `F` is closed in the weak sense
(`SeibergWitten.integral_sum_frameDeriv_mul_curvature_zero`), so `F` is a closed
two-form of every Sobolev class
(`SeibergWitten.frameTwoForm_curvature_mem_closedTwoForms_torusFrame`).
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Matrix

noncomputable section

namespace SeibergWitten

open FlatTorus

/-- **The curvature form of the base gauge field of the flat three-torus is a closed two-form.**
For every smooth nowhere zero vector field `u` on the flat three-torus, the curvature form
`F = F_{A₀} / i` of the base gauge field of its spin-c structure, with the components
`F (e (i + 1), e (i + 2))` in the coordinate frame, is a closed two-form of every Sobolev
class. -/
theorem frameTwoForm_curvature_mem_closedTwoForms_torusFrame
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) (FlatTorus 3))))
    (hu0 : ∀ x, u x ≠ 0) (k : ℕ) :
    frameTwoForm he (fun x i => curvature he u x 0 0 (i + 1) (i + 2)) ∈ closedTwoForms he k := by
  set n := direction he u with hndef
  have hnsm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n := contMDiff_direction he u hu hu0
  have hdir : ContDiff ℝ ∞ (n ∘ proj) := (contMDiff_iff_contDiff_comp_proj n).1 hnsm
  have hD : ∀ j, ContDiff ℝ ∞ (frameDeriv torusFrame j n ∘ proj) :=
    fun j => contDiff_frameDeriv_torusFrame hdir j
  have hnl : ∀ l : Fin 3, ContDiff ℝ ∞ fun y => n (proj y) l := fun l => (contDiff_pi.1 hdir) l
  have hDl : ∀ (j l : Fin 3), ContDiff ℝ ∞ fun y => frameDeriv torusFrame j n (proj y) l :=
    fun j l => (contDiff_pi.1 (hD j)) l
  have hcomp : ∀ i j : Fin 3,
      ContDiff ℝ ∞ ((fun x => curvature he u x 0 0 i j) ∘ proj) := by
    intro i j
    have h0 : ((fun x => curvature he u x 0 0 i j) ∘ proj) = fun y =>
        -(n (proj y) 0 * (frameDeriv torusFrame i n (proj y) 1 *
              frameDeriv torusFrame j n (proj y) 2
            - frameDeriv torusFrame i n (proj y) 2 * frameDeriv torusFrame j n (proj y) 1)
          + n (proj y) 1 * (frameDeriv torusFrame i n (proj y) 2 *
              frameDeriv torusFrame j n (proj y) 0
            - frameDeriv torusFrame i n (proj y) 0 * frameDeriv torusFrame j n (proj y) 2)
          + n (proj y) 2 * (frameDeriv torusFrame i n (proj y) 0 *
              frameDeriv torusFrame j n (proj y) 1
            - frameDeriv torusFrame i n (proj y) 1 * frameDeriv torusFrame j n (proj y) 0)) := by
      funext y
      simp only [Function.comp_apply, curvature, dotProduct, cross_apply, Fin.sum_univ_three,
        Pi.zero_apply, mul_zero, add_zero, sub_zero, zero_sub, ← hndef]
      simp
    rw [h0]
    exact ((((hnl 0).mul (((hDl i 1).mul (hDl j 2)).sub ((hDl i 2).mul (hDl j 1)))).add
      ((hnl 1).mul (((hDl i 2).mul (hDl j 0)).sub ((hDl i 0).mul (hDl j 2))))).add
      ((hnl 2).mul (((hDl i 0).mul (hDl j 1)).sub ((hDl i 1).mul (hDl j 0))))).neg
  refine ⟨fun i l => memFrameL2Sobolev_frameTwoForm _ (fun i =>
    memFrameL2Sobolev_torusFrame k ((hcomp (i + 1) (i + 2)).of_le (by exact_mod_cast le_top))) i l,
    fun w hw hcs => ?_⟩
  simp only [frameTwoForm_apply_succ]
  have hmd : ∀ q, MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) n q :=
    fun q => (hnsm q).mdifferentiableAt (by simp)
  exact integral_sum_frameDeriv_mul_curvature_zero (u := u) he hnsm
    (fun q => by
      have h1 := sum_direction_sq he u (hu0 q)
      rw [Fin.sum_univ_three] at h1
      exact h1)
    (fun i q => sum_direction_mul_mfderiv he u hu0 (hmd q) (torusFrame i q)) hw hcs

end SeibergWitten
