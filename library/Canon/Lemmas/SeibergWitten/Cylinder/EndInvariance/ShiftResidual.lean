/-
A monopole of a frame moved along a field, read in the equations of the frame.
-/
import Canon.Lemmas.SeibergWitten.Compactness.SpinorSquare
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.FrameShift
import Canon.Lemmas.SeibergWitten.Cylinder.NeckEnergy
import Canon.Lemmas.SeibergWitten.Cylinder.RotatedParallel
import Canon.Lemmas.SeibergWitten.FrameTransport.Jets

/-!
# The residual of a monopole of a moved frame

Let the matrix of a frame `e'` in `e` be `1 + w ⊗ m` at a point, and let the fields `u`, `u'` have
one direction function in the two frames.  A configuration which solves the equations of `e'`
there, read in `e`, solves those of `e` up to an error which is `w` times the covariant
derivatives and the quadratic map, the difference of the spin connections times the spinor, and
the difference of the perturbations.  Multiples of `m` may be added to the quadratic map, so over
an end, where that map tends to such a multiple, the error is as small as the energy.

## Main results

* `SeibergWitten.Cylinder.transportJet_frameDeriv`: the jet of a configuration read in `e`.
* `SeibergWitten.Cylinder.spinorDeriv_transportJet`: the covariant derivatives in `e'`.
* `SeibergWitten.Cylinder.norm_sq_seibergWittenAt_shift_le`: the residual at a point.
* `SeibergWitten.Cylinder.IsRotatedFlatRegion.spinCoeff_eq_sum`: the connections of two frames
  which are flat up to rotation.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion
open Set Quaternion Manifold Filter

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}

section Jet

/-- The one-form of a configuration of `e'` read in `e`, and back. -/
theorem frameMatrix_mulVec_mulVec (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (x : M) (a : Fin 3 → ℝ) :
    frameMatrix he e' x *ᵥ (frameMatrix he' e x *ᵥ a) = a := by
  rw [Matrix.mulVec_mulVec, show frameMatrix he e' x * frameMatrix he' e x = 1 from
    Matrix.ext fun i k => by
      rw [Matrix.mul_apply, frameMatrix_mul_frameMatrix he' he, Matrix.one_apply],
    Matrix.one_mulVec]

/-- A configuration of `e'` read in `e` is smooth. -/
theorem contMDiff_read (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {f' : M → C₇} (hf' : ContMDiff I 𝓘(ℝ, C₇) ∞ f') :
    ContMDiff I 𝓘(ℝ, C₇) ∞ fun y => ((f' y).1, frameMatrix he' e y *ᵥ (f' y).2) := by
  refine ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hf').prodMk_space (contMDiff_pi_space.2 fun j => ?_)
  simp only [Matrix.mulVec, dotProduct]
  exact contMDiff_finsetSum fun l _ => (contMDiff_frameMatrix he' he j l).mul
    (contMDiff_pi_space.1
      ((ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hf') l)

/-- **The jet in `e`** of a configuration of `e'` is carried to its jet. -/
theorem transportJet_frameDeriv (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {f' : M → C₇} (hf' : ContMDiff I 𝓘(ℝ, C₇) ∞ f')
    (x : M) :
    transportJet he e' x (((f' x).1, frameMatrix he' e x *ᵥ (f' x).2),
        fun i => frameDeriv e i (fun y => ((f' y).1, frameMatrix he' e y *ᵥ (f' y).2)) x) =
      (f' x, fun i => frameDeriv e' i f' x) := by
  set f : M → C₇ := fun y => ((f' y).1, frameMatrix he' e y *ᵥ (f' y).2)
  have hf : MDifferentiableAt I 𝓘(ℝ, C₇) f x :=
    (contMDiff_read he he' hf').mdifferentiableAt (by simp)
  have hd' : MDifferentiableAt I 𝓘(ℝ, C₇) f' x := hf'.mdifferentiableAt (by simp)
  have hback : ∀ y, (fun j => ∑ l, frameMatrix he e' y j l * (f y).2 l) = (f' y).2 := fun y =>
    frameMatrix_mulVec_mulVec he he' y (f' y).2
  refine Prod.ext (Prod.ext rfl (hback x)) (funext fun i => Prod.ext ?_ (funext fun j => ?_))
  · show ∑ k, frameMatrix he e' x i k • (frameDeriv e k f x).1 = (frameDeriv e' i f' x).1
    have h1 : (frameDeriv e' i f' x).1 = frameDeriv e' i (fun y => (f' y).1) x :=
      (frameDeriv_clm_apply e' i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) hd').symm
    rw [h1, frameDeriv_eq_sum_frameMatrix_smul he]
    refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
    exact (frameDeriv_clm_apply e k (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) hf).symm
  · set A := fun l y => frameMatrix he e' y j l
    set a := fun l y => (f y).2 l
    have hA : ∀ l, MDifferentiableAt I 𝓘(ℝ) (A l) x := fun l =>
      (contMDiff_frameMatrix he he' j l).mdifferentiableAt (by simp)
    have ha : ∀ l, MDifferentiableAt I 𝓘(ℝ) (a l) x := fun l =>
      (contMDiff_pi_space.1 ((ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp
        (contMDiff_read he he' hf')) l).mdifferentiableAt (by simp)
    have hcl : ∀ k l, (frameDeriv e k f x).2 l = frameDeriv e k (a l) x := fun k l =>
      (frameDeriv_clm_apply e k ((ContinuousLinearMap.proj (R := ℝ) l).comp
        (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))) hf).symm
    have h1 : (frameDeriv e' i f' x).2 j = frameDeriv e' i (fun y => ∑ l, A l y * a l y) x := by
      rw [show (fun y => ∑ l, A l y * a l y) = fun y => (f' y).2 j from
        funext fun y => congrFun (hback y) j]
      exact (frameDeriv_clm_apply e' i ((ContinuousLinearMap.proj (R := ℝ) j).comp
        (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))) hd').symm
    show ∑ l, (frameDeriv e' i (A l) x * a l x
      + A l x * ∑ k, frameMatrix he e' x i k * (frameDeriv e k f x).2 l) =
        (frameDeriv e' i f' x).2 j
    refine Eq.trans ?_ ((h1.trans (frameDeriv_finsetSum e' i Finset.univ
      (f := fun l y => A l y * a l y) fun l _ => (hA l).mul (ha l))).symm)
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [frameDeriv_fun_mul e' i (hA l) (ha l), frameDeriv_eq_sum_frameMatrix_smul he e' i (a l),
      add_comm]
    simp [hcl]

end Jet

/-- The difference of the spin connections, that of `e` carried by the matrix of the frames. -/
private abbrev spinDefect (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (x : M) (i : Fin 3) : ℍ[ℝ] :=
  spinCoeff he' i x - ∑ k, frameMatrix he e' x i k • spinCoeff he k x

variable {u u' : (x : M) → TangentSpace I x}

/-- **The covariant derivatives in `e'`** of a configuration read in `e`. -/
theorem spinorDeriv_transportJet (hdir : direction he' u' = direction he u) (x : M)
    (J : C₇ × (Fin 3 → C₇)) (i : Fin 3) :
    spinorDeriv he' u' x (transportJet he e' x J).1.2 (transportJet he e' x J).1.1
        (fun j => ((transportJet he e' x J).2 j).1) i =
      (∑ k, frameMatrix he e' x i k • spinorDeriv he u x J.1.2 J.1.1 (fun j => (J.2 j).1) k) +
        (1 / 2 : ℝ) • ((spinCoeff he' i x - ∑ k, frameMatrix he e' x i k • spinCoeff he k x) *
          J.1.1) := by
  have hN : frameDeriv e' i (fun y => imQ (direction he u y)) x = ∑ k, frameMatrix he e' x i k •
      frameDeriv e k (fun y => imQ (direction he u y)) x :=
    frameDeriv_eq_sum_frameMatrix_smul he e' i _ x
  simp only [spinorDeriv, transportJet, hdir, hN, Fin.sum_univ_three, smul_add, smul_sub,
    add_mul, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, add_div, add_smul]
  module

/-- A multiple of `m` does not enter the change of the quadratic map. -/
private theorem shift_bracket (m w Q : Fin 3 → ℝ) (s : ℝ) (l : Fin 3) :
    (m ⬝ᵥ w) * Q l - m l * (w ⬝ᵥ Q) =
      (m ⬝ᵥ w) * (Q l + s * m l) - m l * ∑ k, w k * (Q k + s * m k) := by
  simp only [dotProduct, Fin.sum_univ_three]
  ring

/-- **The residual at a point.** -/
theorem norm_sq_seibergWittenAt_shift_le [FiniteDimensional ℝ E]
    (hdir : direction he' u' = direction he u)
    {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {x : M} {m w : Fin 3 → ℝ} {δ κ : ℝ}
    (hA : frameMatrix he e' x = shiftMatrix m w) (hm : ∀ i, |m i| ≤ 1) (hδ : δ ≤ 1 / 24)
    (hw : ∀ i, |w i| ≤ δ)
    (hK : ∀ i, ‖spinCoeff he' i x - ∑ k, frameMatrix he e' x i k • spinCoeff he k x‖ ≤ κ)
    {J : C₇ × (Fin 3 → C₇)}
    (hJ : seibergWittenAt he' u' η' x (transportJet he e' x J) = 0) (s : ℝ) :
    ‖seibergWittenAt he u η x J‖ ^ 2 ≤
      96 * δ ^ 2 * (∑ i, ‖spinorDeriv he' u' x (transportJet he e' x J).1.2
          (transportJet he e' x J).1.1 (fun j => ((transportJet he e' x J).2 j).1) i‖ ^ 2) +
        8 * κ ^ 2 * ‖J.1.1‖ ^ 2 +
        72 * δ ^ 2 * (∑ k, (cliffordCLM k J.1.1 (J.1.1 * imQ (direction he u x)) + s * m k) ^ 2) +
        2 * ∑ k : Fin 3,
          (η' x ![e (k + 1) x, e (k + 2) x] - η x ![e (k + 1) x, e (k + 2) x]) ^ 2 := by
  set T' : Fin 3 → ℍ[ℝ] := fun i => spinorDeriv he' u' x (transportJet he e' x J).1.2
    (transportJet he e' x J).1.1 (fun j => ((transportJet he e' x J).2 j).1) i
  set T : Fin 3 → ℍ[ℝ] := spinorDeriv he u x J.1.2 J.1.1 (fun j => (J.2 j).1)
  set ψ := J.1.1
  set K := spinDefect he he' x
  set Q : Fin 3 → ℝ := fun k => cliffordCLM k ψ (ψ * imQ (direction he u x))
  set r := seibergWittenAt he u η x J
  set N := ∑ k, m k • T k
  set p := ‖ψ‖
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hw 0)
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans (hK 0)
  have hT' : ∀ i, T' i = T i + w i • N + (1 / 2 : ℝ) • (K i * ψ) := fun i => by
    show spinorDeriv he' u' x _ _ _ i = _
    rw [spinorDeriv_transportJet hdir]
    exact congrArg (· + _) (hA ▸ sum_shiftMatrix_smul m w T i)
  have hKψ : ∀ i, ‖(1 / 2 : ℝ) • (K i * ψ)‖ ≤ κ * p / 2 := fun i => by
    rw [norm_smul, norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [mul_le_mul_of_nonneg_right (hK i) (norm_nonneg ψ)]
  have hmw : |m ⬝ᵥ w| ≤ 3 * δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
      (le_of_eq (by simp : ∑ _i : Fin 3, δ = 3 * δ)))
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hm i)).trans (hw i)
  have hpos : 0 < 1 + m ⬝ᵥ w := by linarith [(abs_le.1 hmw).1]
  -- the Dirac row
  have hN : ‖N‖ * (1 - 3 * δ) ≤ ‖T' 0‖ + ‖T' 1‖ + ‖T' 2‖ + 3 * κ * p / 2 := by
    have e : (1 + m ⬝ᵥ w) • N = ∑ i, m i • (T' i - (1 / 2 : ℝ) • (K i * ψ)) := by
      simp only [hT', add_sub_cancel_right, smul_add, Finset.sum_add_distrib, smul_smul,
        ← Finset.sum_smul, add_smul, one_smul]
      rfl
    have h1 : (1 + m ⬝ᵥ w) * ‖N‖ ≤ ∑ i, (‖T' i‖ + κ * p / 2) := by
      rw [← abs_of_pos hpos, ← Real.norm_eq_abs, ← norm_smul, e]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hm i)).trans
        ((norm_sub_le _ _).trans (add_le_add le_rfl (hKψ i)))
    simp only [Fin.sum_univ_three] at h1
    nlinarith [norm_nonneg N, (abs_le.1 hmw).1]
  have hr1 : ‖r.1‖ ≤ 4 * δ * (‖T' 0‖ + ‖T' 1‖ + ‖T' 2‖) + 2 * κ * p := by
    have h0 : ∑ i, clifford (Pi.single i 1) (T' i) = 0 := congrArg Prod.fst hJ
    have e : r.1 = ∑ i, clifford (Pi.single i 1) (-(w i • N) - (1 / 2 : ℝ) • (K i * ψ)) := by
      calc r.1 = ∑ i, clifford (Pi.single i 1) (T i) - ∑ i, clifford (Pi.single i 1) (T' i) := by
            rw [h0, sub_zero]; rfl
        _ = _ := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [clifford, ← mul_sub, hT']
            congr 1
            abel
    rw [e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
      (le_trans (le_of_eq (by simp [mul_add] : ∑ _i : Fin 3, (δ * ‖N‖ + κ * p / 2) =
        3 * (δ * ‖N‖ + κ * p / 2))) ?_))
    · rw [clifford, norm_mul, norm_imQ_single, one_mul]
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hKψ i))
      rw [norm_neg, norm_smul]
      exact mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)
    · have hp : 0 ≤ κ * p := mul_nonneg hκ0 (norm_nonneg _)
      have hN' : ‖N‖ ≤ 8 / 7 * (‖T' 0‖ + ‖T' 1‖ + ‖T' 2‖ + 3 * κ * p / 2) := by
        nlinarith [norm_nonneg N]
      nlinarith [mul_le_mul_of_nonneg_left hN' hδ0, mul_le_mul_of_nonneg_right hδ hp,
        mul_nonneg hδ0 (add_nonneg (add_nonneg (norm_nonneg (T' 0)) (norm_nonneg (T' 1)))
          (norm_nonneg (T' 2)))]
  -- the row of forms
  have hr2 : ∀ l, |r.2 l| ≤ 2 * δ * (|Q 0 + s * m 0| + |Q 1 + s * m 1| + |Q 2 + s * m 2|) +
      |η' x ![e (l + 1) x, e (l + 2) x] - η x ![e (l + 1) x, e (l + 2) x]| := fun l => by
    have hdet : (frameMatrix he e' x).det = 1 + m ⬝ᵥ w := by rw [hA, det_shiftMatrix]
    have h := transported_form_row he he' hdir η' x (hdet ▸ hpos) J l
    rw [hJ] at h
    simp only [Prod.snd_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      im_quadratic_eq_cliffordCLM, frameRatio, hdet, abs_of_pos hpos] at h
    have hsum : ∑ k, frameMatrix he e' x k l * ((1 / 2) * (-(1 / 2) * Q k)) =
        -(1 / 4) * (Q l + m l * (w ⬝ᵥ Q)) := by
      simp only [hA, shiftMatrix_apply, add_mul, Finset.sum_add_distrib, Matrix.one_apply, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, dotProduct,
        Fin.sum_univ_three]
      ring
    rw [hsum] at h
    have er : r.2 l = -((m ⬝ᵥ w) * Q l - m l * (w ⬝ᵥ Q)) / (4 * (1 + m ⬝ᵥ w)) +
        (η' x ![e (l + 1) x, e (l + 2) x] - η x ![e (l + 1) x, e (l + 2) x]) := by
      have hv : r.2 l = (1 / 2) * (-(1 / 2) * Q l) -
          (curvature he u x J.1.2 (fun i => (J.2 i).2) (l + 1) (l + 2) +
            η x ![e (l + 1) x, e (l + 2) x]) := by
        simp [r, seibergWittenAt, im_quadratic_eq_cliffordCLM, Q, ψ]
      rw [hv]
      field_simp at h ⊢
      linarith
    rw [er]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [shift_bracket m w Q s, abs_div, abs_neg, abs_of_pos (by linarith : 0 < 4 * (1 + m ⬝ᵥ w)),
      div_le_iff₀ (by linarith)]
    set q := fun k => Q k + s * m k
    show |(m ⬝ᵥ w) * q l - m l * ∑ k, w k * q k| ≤ 2 * δ * (|q 0| + |q 1| + |q 2|) * _
    have hl : |q l| ≤ |q 0| + |q 1| + |q 2| :=
      (Finset.single_le_sum (f := fun k => |q k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ l)).trans_eq (Fin.sum_univ_three _)
    have hwq : |∑ k, w k * q k| ≤ δ * (|q 0| + |q 1| + |q 2|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans
        (le_of_eq (by simp [Fin.sum_univ_three, mul_add] : ∑ k, δ * |q k| = _)))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hw k) (abs_nonneg _)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h3 := mul_le_mul hmw hl (abs_nonneg _) (by linarith)
    have h4 := (mul_le_of_le_one_left (abs_nonneg _) (hm l)).trans hwq
    have hS : 0 ≤ δ * (|q 0| + |q 1| + |q 2|) := by positivity
    nlinarith [(abs_le.1 hmw).1, mul_le_mul_of_nonneg_left hδ hS]
  -- the squares
  have h4 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => add_sq_le.trans_eq
    (by ring)
  have h3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  set X := 96 * δ ^ 2 * ∑ i, ‖T' i‖ ^ 2 + 8 * κ ^ 2 * p ^ 2 with hX
  set Y := 72 * δ ^ 2 * ∑ k, (Q k + s * m k) ^ 2 + 2 * ∑ k : Fin 3,
    (η' x ![e (k + 1) x, e (k + 2) x] - η x ![e (k + 1) x, e (k + 2) x]) ^ 2 with hY
  show ‖r‖ ^ 2 ≤ X + _ + _
  rw [add_assoc X, ← hY]
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have b1 : ‖r.1‖ ^ 2 ≤ X := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hr1 2).trans ((h4 _ _).trans ?_)
    simp only [hX, Fin.sum_univ_three, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left (h3 ‖T' 0‖ ‖T' 1‖ ‖T' 2‖) (sq_nonneg δ)]
  have b2 : ∀ l, |r.2 l| ≤ √Y := fun l => Real.le_sqrt_of_sq_le <| by
    refine (pow_le_pow_left₀ (abs_nonneg _) (hr2 l) 2).trans ((h4 _ _).trans ?_)
    have h5 := Finset.single_le_sum (f := fun k : Fin 3 =>
      (η' x ![e (k + 1) x, e (k + 2) x] - η x ![e (k + 1) x, e (k + 2) x]) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
    have h6 := mul_le_mul_of_nonneg_left (h3 |Q 0 + s * m 0| |Q 1 + s * m 1| |Q 2 + s * m 2|)
      (sq_nonneg δ)
    simp only [sq_abs] at h6
    simp only [hY, Fin.sum_univ_three, mul_pow, sq_abs] at h5 ⊢
    nlinarith [sq_nonneg δ, sq_nonneg (Q 0 + s * m 0), sq_nonneg (Q 1 + s * m 1),
      sq_nonneg (Q 2 + s * m 2)]
  have b : ‖r‖ ≤ √(X + Y) := max_le (Real.le_sqrt_of_sq_le (by linarith))
    ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun l =>
      (b2 l).trans (Real.sqrt_le_sqrt (by linarith)))
  exact (pow_le_pow_left₀ (norm_nonneg _) b 2).trans (Real.sq_sqrt (by linarith)).le

/-- The quadratic map at a spinor near the constant one. -/
theorem sum_cliffordCLM_add_sq {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (c : ℝ)
    (p : ℍ[ℝ]) : ∑ k, (cliffordCLM k p (p * imQ n) + c * n k) ^ 2 =
      (‖p‖ ^ 2 - c) ^ 2 + 4 * c * normalBetaSq n p := by
  have h1 := sum_cliffordCLM_sq hn p
  have h2 := sum_direction_mul_cliffordCLM hn p
  simp only [Fin.sum_univ_three] at h1 h2 ⊢
  linear_combination h1 + 2 * c * h2 + c ^ 2 * hn

/-- **The spin connections of two frames** which are flat up to rotation about one direction
differ by the matrix of the frames. -/
theorem IsRotatedFlatRegion.spinCoeff_eq_sum [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    {v : (x : M) → TangentSpace I x} {U : Set M} (h : IsRotatedFlatRegion he v U)
    (h' : IsRotatedFlatRegion he' v U) (hdir : direction he' v = direction he v) {x : M}
    (hx : x ∈ U) (i : Fin 3) :
    spinCoeff he' i x = ∑ k, frameMatrix he e' x i k • spinCoeff he k x := by
  have e1 : ∀ k, spinCoeff he k x = imQ (spinVector he k x) := fun k => rfl
  have e2 : spinCoeff he' i x = imQ (spinVector he' i x) := rfl
  simp only [e1, e2, h.spinVector_eq hx, h'.spinVector_eq hx, hdir,
    frameDeriv_eq_sum_frameMatrix_smul he e' i (direction he v) x, Fin.sum_univ_three]
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

end SeibergWitten.Cylinder

end
