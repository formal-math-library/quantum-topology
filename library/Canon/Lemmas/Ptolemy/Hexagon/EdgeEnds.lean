/-
The ends of the six edges of a family of decorated triangles.
-/
import Canon.Lemmas.Ptolemy.Hexagon.CubeIntegral
import Canon.Lemmas.Ptolemy.Hexagon.Edges
import Canon.Lemmas.Ptolemy.Hexagon.JetCalculus

/-!
# The ends of the edges

For a path `lam` of logarithms and a path `g` in `SL(n, ℂ)` the model at `s lam u`, translated by
`g u`, is a family of decorated triangles in `(u, s)`. Its edges, swept in a third parameter, have
end terms which at the far end are the pairings of the jets of consecutive corner frames, so their
signed sum is the hexagon form: `-2` times the face form plus the side form of the derivatives of
`s lam u`.

## Main results

* `Ptolemy.sum_sign_smul_endTerm`.
-/

noncomputable section

open Matrix Finset
open scoped ContDiff Matrix.Norms.L2Operator

namespace Ptolemy

open Jet

variable {n : ℕ}

lemma antiDiag_apply {R : Type*} [Zero R] (v : Fin n → R) (i k : Fin n) :
    antiDiag v i k = if Fin.rev i = k then v k else 0 := by
  by_cases h : Fin.rev i = k <;> simp [antiDiag, h]

lemma isAntiDiagonal_antiDiag {R : Type*} [Zero R] (v : Fin n → R) :
    IsAntiDiagonal (antiDiag v) := fun i k hik => by
  rw [antiDiag_apply, if_neg]
  rintro rfl
  have := i.2
  simp only [Fin.val_rev] at hik
  omega

lemma antiDiag_mul_antiDiag_inv {K : Type*} [Field K] (v : Fin n → K) (hv : ∀ k, v k ≠ 0) :
    antiDiag v * antiDiag (fun k => (v (Fin.rev k))⁻¹) = 1 := by
  ext i j
  rw [mul_apply, Finset.sum_eq_single (Fin.rev i)]
  · rw [antiDiag_apply, antiDiag_apply, if_pos rfl, Fin.rev_rev, Matrix.one_apply]
    split_ifs with h
    · rw [← h, mul_inv_cancel₀ (hv _)]
    · rw [mul_zero]
  · intro k _ hk
    rw [antiDiag_apply, if_neg hk.symm, zero_mul]
  · simp

namespace Jet

/-- At a point with last coordinate one the jets in the first two coordinate directions depend
only on the values where that coordinate is one. -/
lemma jetAt_congr_of_last_eq_one {f f' : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ} (hx : x 2 = 1)
    (hf : DifferentiableAt ℝ f x) (hf' : DifferentiableAt ℝ f' x)
    (h : ∀ y, y 2 = 1 → f y = f' y) :
    jetAt x (Cubic.coordVec 0) (Cubic.coordVec 1) f =
      jetAt x (Cubic.coordVec 0) (Cubic.coordVec 1) f' := by
  have hd : ∀ i : Fin 3, i ≠ 2 →
      fderiv ℝ f x (Cubic.coordVec i) = fderiv ℝ f' x (Cubic.coordVec i) := fun i hi => by
    rw [Cubic.fderiv_apply_coordVec hf, Cubic.fderiv_apply_coordVec hf']
    refine congrArg (fun φ => deriv φ (x i)) (funext fun r => h _ ?_)
    rw [Function.update_of_ne hi.symm, hx]
  refine TrivSqZeroExt.ext (by simp [h x hx]) (funext fun i => ?_)
  fin_cases i <;> simp [hd]

end Jet

/-- **The ends of the edges give the hexagon form.** -/
theorem sum_sign_smul_endTerm (g : Family n 1) (lam : ℝ → FaceIndex n → ℂ)
    (hlam : ContDiff ℝ ∞ lam) (A γ : Edge → Family n 3)
    (hA : ∀ e x, (A e).val x = g.val ![x 0] * edgeBase (x 1 • lam (x 0)) e)
    (hγ : ∀ e x, (γ e).val x = edgeFactor (x 1 • lam (x 0)) e (x 2)) (u s : ℝ) :
    ∑ e : Edge, e.sign • Cubic.endTerm (Gauge.traceCLM n) (A e).val (A e).inv (γ e).val (γ e).inv
        ![u, s, 1] =
      -2 * faceForm (fun a b c => ![(s : ℂ) * deriv (fun r => faceLog (lam r) ![a, b, c]) u,
          faceLog (lam u) ![a, b, c]]) n +
        sideForm (fun a b c => ![(s : ℂ) * deriv (fun r => faceLog (lam r) ![a, b, c]) u,
          faceLog (lam u) ![a, b, c]]) n := by
  set x : Fin 3 → ℝ := ![u, s, 1] with hx
  set v : Fin 3 → ℝ := Cubic.coordVec 0
  set w : Fin 3 → ℝ := Cubic.coordVec 1
  set L : (Fin 3 → ℝ) → FaceIndex n → ℂ := fun y => y 1 • lam (y 0) with hLdef
  have hL : ContDiff ℝ ∞ L :=
    (contDiff_apply ℝ ℝ (1 : Fin 3)).smul (hlam.comp (contDiff_apply ℝ ℝ (0 : Fin 3)))
  set Φ : Fin 3 → Fin 3 → (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ := fun i j y =>
    g.val ![y 0] * faceFrame (L y) i j
  have hent : ∀ {F : (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ}, ContDiff ℝ ∞ F → ∀ r c,
      DifferentiableAt ℝ (fun y => F y r c) x := fun {F} hF r c =>
    (((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ r c)).contDiff.comp hF
      ).differentiable (by simp)).differentiableAt
  have hg : ContDiff ℝ ∞ fun y : Fin 3 → ℝ => g.val ![y 0] :=
    g.contDiff.comp (contDiff_pi.2 fun k => by fin_cases k; exact contDiff_apply ℝ ℝ (0 : Fin 3))
  have hdetg : ∀ y, (g.val y).det = 1 := fun y => (g.toMap y).2
  have hΦ : ∀ {i j}, i ≠ j → ∀ r c, DifferentiableAt ℝ (fun y => Φ i j y r c) x :=
    fun hij => hent (hg.mul (contDiff_faceFrame_comp hL hij))
  have hend : ∀ e : Edge,
      Cubic.endTerm (Gauge.traceCLM n) (A e).val (A e).inv (γ e).val (γ e).inv x =
        traceWedge (matJetAt x v w (Φ e.tail.1 e.tail.2))
          (matJetAt x v w (Φ e.head.1 e.head.2)) := fun e => by
    have hhead : matJetAt x v w (fun y => (A e).val y * (γ e).val y) =
        matJetAt x v w (Φ e.head.1 e.head.2) := by
      refine Matrix.ext fun r c => Jet.jetAt_congr_of_last_eq_one (by simp [hx])
        (hent ((A e).contDiff.mul (γ e).contDiff) r c) (hΦ e.head_ne r c) fun y hy => ?_
      rw [hA, hγ, hy, Matrix.mul_assoc, ← edgeMat, edgeMat_one]
    rw [← hhead, show Φ e.tail.1 e.tail.2 = (A e).val from funext fun y => (hA e y).symm,
      traceWedge_matJetAt_mul x v w (A e).isInversePair (γ e).isInversePair, Cubic.endTerm,
      Gauge.traceCLM_apply, Gauge.traceCLM_apply]
  set R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ :=
    fun i j k l y => (faceFrame (L y) i j)⁻¹ * faceFrame (L y) k l
  have hR : ∀ {i j k l}, i ≠ j → k ≠ l → ∀ r c, DifferentiableAt ℝ (fun y => R i j k l y r c) x :=
    fun hij hkl => hent ((contDiff_inv_of_det_eq_one (contDiff_faceFrame_comp hL hij)
      fun _ => det_faceFrame _ _ _).mul (contDiff_faceFrame_comp hL hkl))
  have hΦR : ∀ i j k l y, Φ k l y = Φ i j y * R i j k l y := fun i j k l y => by
    simp only [Φ, R]
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnit_det_faceFrame _ _ _)]
  have hU : ∀ i j k y, IsUnitriangular (R i j i k y) := fun i j k y => by
    obtain ⟨U, hU, e⟩ := sameCoset_faceFrame (L y) i j k
    simp only [R, e, nonsing_inv_mul_cancel_left _ _ (isUnit_det_faceFrame _ _ _)]
    exact hU
  have hZ : ∀ {i j : Fin 3}, i < j → ∀ y,
      IsAntiDiagonal (R i j j i y) ∧ IsAntiDiagonal (R j i i j y) := fun {i j} hij y => by
    have e := faceFrame_swap (L y) hij
    have e' : faceFrame (L y) i j = faceFrame (L y) j i *
        antiDiag fun k => (sideRatio (L y) i j (Fin.rev k))⁻¹ := by
      rw [e, Matrix.mul_assoc, antiDiag_mul_antiDiag_inv _ (sideRatio_ne_zero _ _ _), Matrix.mul_one]
    constructor
    · simp only [R]
      rw [e, nonsing_inv_mul_cancel_left _ _ (isUnit_det_faceFrame _ _ _)]
      exact isAntiDiagonal_antiDiag _
    · simp only [R]
      rw [e', nonsing_inv_mul_cancel_left _ _ (isUnit_det_faceFrame _ _ _)]
      exact isAntiDiagonal_antiDiag _
  have key := Hexagon.form_matJetAt_eq (x := x) (v := v) (w := w)
    ![Φ 0 1, Φ 1 0, Φ 1 2, Φ 2 1, Φ 2 0, Φ 0 2] ![R 0 1 0 2, R 1 0 1 2, R 2 1 2 0]
    ![R 0 1 1 0, R 1 2 2 1, R 2 0 0 2] (fun a b c y => faceLog (L y) ![a, b, c])
    (fun k r c => by fin_cases k <;> exact hΦ (by decide) r c)
    (fun k r c => by fin_cases k <;> exact hR (by decide) (by decide) r c)
    (fun k r c => by fin_cases k <;> exact hR (by decide) (by decide) r c)
    (fun k y => by fin_cases k <;> exact hU _ _ _ y)
    (fun k y => by
      fin_cases k
      · exact (hZ (by decide) y).1
      · exact (hZ (by decide) y).1
      · exact (hZ (by decide) y).2)
    (hΦR _ _ _ _) (hΦR _ _ _ _) (hΦR _ _ _ _) (hΦR _ _ _ _) (hΦR _ _ _ _) (hΦR _ _ _ _)
    fun a b c habc => ⟨(((contDiff_faceLog ![a, b, c]).comp hL).differentiable (by simp)
      ).differentiableAt, fun y => by
      have hsum : ∑ i, ![a, b, c] i = n := by simp [Fin.sum_univ_three, habc]
      have h := hasLogMinors_faceFrame (L y) ![1, 2, 0] ![a, b, c] hsum
      unfold tripleDet at h
      refine Eq.trans ?_ (by rw [← h, hdetg, one_mul] :
        (g.val ![y 0]).det * blockDet _ _ = _)
      rw [← blockDet_map (g.val ![y 0]) _ (by simp [Fin.sum_univ_four, habc])]
      refine blockDet_congr (by simp [Fin.sum_univ_four, habc]) fun i k hk => ?_
      fin_cases i <;> simp_all [Φ, colSeq_mul]⟩
  have hlog : (fun a b c => ![fderiv ℝ (fun y => faceLog (L y) ![a, b, c]) x v,
      fderiv ℝ (fun y => faceLog (L y) ![a, b, c]) x w]) =
      fun a b c => ![(s : ℂ) * deriv (fun r => faceLog (lam r) ![a, b, c]) u,
        faceLog (lam u) ![a, b, c]] := by
    funext a b c
    have hd : DifferentiableAt ℝ (fun y => faceLog (L y) ![a, b, c]) x :=
      (((contDiff_faceLog ![a, b, c]).comp hL).differentiable (by simp)).differentiableAt
    have hmul : ∀ (r : ℝ) (l : FaceIndex n → ℂ),
        faceLog (r • l) ![a, b, c] = (r : ℂ) * faceLog l ![a, b, c] := fun r l => by
      simp only [faceLog]
      split_ifs
      · simp
      · simp
    rw [Cubic.fderiv_apply_coordVec hd, Cubic.fderiv_apply_coordVec hd]
    simp only [hLdef, hx, Function.update_self, hmul]
    simp [show deriv Complex.ofReal s = 1 from
      Complex.ofRealCLM.hasDerivAt.deriv.trans Complex.ofReal_one]
  rw [hlog] at key
  rw [← key, Finset.sum_congr rfl fun e _ => congrArg (e.sign • ·) (hend e)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, Edge.sign, Edge.head,
    Edge.tail,
    show (0 : Fin 3).succAbove (0 : Fin 2) = 1 from rfl,
    show (0 : Fin 3).succAbove (1 : Fin 2) = 2 from rfl,
    show (1 : Fin 3).succAbove (0 : Fin 2) = 0 from rfl,
    show (1 : Fin 3).succAbove (1 : Fin 2) = 2 from rfl,
    show (2 : Fin 3).succAbove (0 : Fin 2) = 0 from rfl,
    show (2 : Fin 3).succAbove (1 : Fin 2) = 1 from rfl, Hexagon.form]
  simp [traceWedge_swap (matJetAt x v w (Φ 2 0)) (matJetAt x v w (Φ 0 2)),
    traceWedge_swap (matJetAt x v w (Φ 0 2)) (matJetAt x v w (Φ 0 1))]
  rw [traceWedge_swap (matJetAt x v w (Φ 2 0)) (matJetAt x v w (Φ 2 1))]
  ring

end Ptolemy

end
