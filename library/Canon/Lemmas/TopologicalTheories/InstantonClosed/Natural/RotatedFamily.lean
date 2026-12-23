/-
Perturbation spaces carried to a rotated frame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.RotatedJets
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear
import Canon.Lemmas.InstantonFloer.Closed.PerturbationDense
import Canon.Lemmas.InstantonFloer.PerturbationLipschitz
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GradientDerivSmooth

/-!
# Perturbation spaces in a rotated frame

Cylinder functions do not see the frame, and their gradients in the components of a rotated frame
are the rotated gradients.  So the sequence of data and weights of a space of perturbations of
one frame is one of the other, with gradients and derivatives of gradients rotated.

## Main definitions

* `FarTopology.InstantonClosed.IsRotation.rotatedSpace h P`: the space in the rotated frame.
* `FarTopology.InstantonClosed.IsRotation.rotatedElement h π`: its elements.

## Main results

* `FarTopology.InstantonClosed.IsRotation.gradient_rotated`,
  `FarTopology.InstantonClosed.IsRotation.gradientDeriv_rotated`: the gradients.
-/

open scoped Manifold ContDiff Quaternion
open Set MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

section Linear

variable {X : Type*} (T : X → Matrix (Fin 3) (Fin 3) ℝ) (A B : Form X)

/-- A field of matrices is additive on forms. -/
theorem matForm_add : matForm T (A + B) = matForm T A + matForm T B := by
  funext a x; simp [matForm, smul_add, Finset.sum_add_distrib]

/-- A field of matrices respects differences of forms. -/
theorem matForm_sub : matForm T (A - B) = matForm T A - matForm T B := by
  funext a x; simp [matForm, smul_sub, Finset.sum_sub_distrib]

/-- A field of matrices commutes with multiples of forms. -/
theorem matForm_smul (c : ℝ) : matForm T (c • A) = c • matForm T A := by
  funext a x; simp [matForm, Finset.smul_sum, smul_comm c]

/-- A field of matrices carries zero to zero. -/
theorem matForm_zero_right : matForm T (0 : Form X) = 0 := by
  funext a x; simp [matForm]

/-- A field of matrices commutes with sums of forms. -/
theorem matForm_sum {κ : Type*} (s : Finset κ) (F : κ → Form X) :
    matForm T (∑ k ∈ s, F k) = ∑ k ∈ s, matForm T (F k) :=
  map_sum (AddMonoidHom.mk' (matForm T) (matForm_add T)) F s

end Linear

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- The iterated derivatives in time of a smooth family are smooth at every time. -/
theorem contMDiff_iteratedDeriv_time {F : ℝ → M → ℍ[ℝ]} (hF : IsSmoothFamily F) (j : ℕ) :
    IsSmoothFamily fun t x => iteratedDeriv j (fun s => F s x) t := by
  induction j with
  | zero => simpa using hF
  | succ j ih =>
    simp only [iteratedDeriv_succ]
    exact contMDiff_timeDeriv ih

variable [MeasurableSpace M] [BorelSpace M]

/-- The derivatives along lines of a gradient moved by matrices, with the direction scaled. -/
theorem derivAlong_matForm_grad (P : PerturbationFamily e) (e' : OrientedFrame o)
    (T : M → Matrix (Fin 3) (Fin 3) ℝ) (i j : ℕ)
    {A' b' : Form M} (hA : IsConnection A') (hb : IsConnection b') {c : ℝ} (hc : c ≠ 0) :
    derivAlong (fun B => matForm T (P.grad i (matForm (e'.transition e) B))) j
        A' b' =
      matForm (fun x => c ^ j • T x)
        (derivAlong (P.grad i) j (matForm (e'.transition e) A')
          (c⁻¹ • matForm (e'.transition e) b')) := by
  funext a x
  set A := matForm (e'.transition e) A'
  set b := matForm (e'.transition e) b'
  have hs : ∀ k, ContDiff ℝ ∞ fun s : ℝ => P.grad i (A + s • c⁻¹ • b) k x := fun k =>
    (P.smooth_along i A _ (isConnection_matForm e' e hA)
      ((isConnection_matForm e' e hb).smul c⁻¹)).2 k x
  have hline : (fun s : ℝ => matForm T
      (P.grad i (matForm (e'.transition e) (A' + s • b'))) a x) =
        fun s => ∑ k, T x a k • P.grad i (A + (c * s) • c⁻¹ • b) k x := by
    funext s
    rw [matForm_add, matForm_smul, smul_smul, mul_comm c, mul_assoc, mul_inv_cancel₀ hc, mul_one]
    rfl
  refine (congrArg (fun F => _root_.iteratedDeriv j F 0) hline).trans ((iteratedDeriv_fun_sum
    fun k _ => (((hs k).comp (contDiff_const.mul contDiff_id)).const_smul
      (T x a k)).contDiffAt.of_le (mod_cast le_top)).trans
    (Finset.sum_congr rfl fun k _ => ?_))
  show _ = (c ^ j • T x) a k •
    _root_.iteratedDeriv j (fun s : ℝ => P.grad i (A + s • c⁻¹ • b) k x) 0
  refine (iteratedDeriv_fun_const_smul_field _ _).trans ?_
  refine (congrArg (T x a k • ·)
    ((congrFun (iteratedDeriv_comp_const_smul ((hs k).of_le (mod_cast le_top)) c) 0).trans
      (by rw [mul_zero]))).trans ?_
  rw [smul_smul, mul_comm]
  rfl

omit [MeasurableSpace M] [BorelSpace M] in
/-- A multiple of a form has its sizes multiplied. -/
theorem hasCBound_const_smul {m : ℕ} {R c : ℝ} (hc : 0 ≤ c) {b : Form M} (hb : IsConnection b)
    (h : HasCBound e m R b) : HasCBound e m (c * R) (c • b) := fun w hw a x => by
  rw [Pi.smul_apply, e.iteratedDeriv_const_smul w c (hb a).1, Pi.smul_apply, norm_smul,
    Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (h w hw a x) hc

/-- The weights dominate the cylinder functions read in another frame. -/
theorem exists_abs_eval_rotated_le (P : PerturbationFamily e) (e' : OrientedFrame o) (j : ℕ) :
    ∃ K, ∀ i A' b', IsConnection A' → IsConnection b' → HasCBound e' 0 1 b' →
      |_root_.iteratedDeriv j (fun s : ℝ => (P.data i).eval e' (A' + s • b')) 0| ≤
        K * P.weight i := by
  have := P.compactSpace
  obtain ⟨C, hC, hCb⟩ := exists_hasCBound_matForm e' e (contMDiff_transition e' e) 0
  obtain ⟨K, hK⟩ := P.bound_eval j
  refine ⟨(C + 1) ^ j * |K|, fun i A' b' hA hb hb1 => ?_⟩
  set A := matForm (e'.transition e) A'
  set b := matForm (e'.transition e) b'
  have hA0 : IsConnection A := isConnection_matForm e' e hA
  have hb0 : IsConnection b := isConnection_matForm e' e hb
  have hC1 : (0 : ℝ) < C + 1 := by positivity
  have hb2 : HasCBound e 0 1 ((C + 1)⁻¹ • b) := fun w hw a x =>
    (hasCBound_const_smul (inv_nonneg.2 hC1.le) hb0 (hCb b' (fun k => (hb k).1) 1 hb1) w hw a
      x).trans (by rw [inv_mul_le_iff₀ hC1]; linarith)
  have hline : (fun s : ℝ => (P.data i).eval e' (A' + s • b')) =
      fun s => (P.data i).eval e (A + ((C + 1) * s) • (C + 1)⁻¹ • b) := by
    funext s
    rw [smul_smul, mul_comm (C + 1), mul_assoc, mul_inv_cancel₀ hC1.ne', mul_one,
      ← matForm_smul, ← matForm_add, eval_matForm e' e]
  rw [hline, congrFun (iteratedDeriv_comp_const_smul
    ((P.smooth_along i A _ hA0 (hb0.smul _)).1.of_le (mod_cast le_top)) (C + 1)) 0, mul_zero,
    smul_eq_mul, abs_mul, abs_of_nonneg (pow_nonneg hC1.le j), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hK i A _ hA0 (hb0.smul _) hb2).trans
    (mul_le_mul_of_nonneg_right (le_abs_self K) (P.weight_pos i).le)) (pow_nonneg hC1.le j)

/-- The weights dominate the moved gradients in the smooth norms. -/
theorem exists_hasCBound_grad_moved (P : PerturbationFamily e) (e' : OrientedFrame o)
    {T : M → Matrix (Fin 3) (Fin 3) ℝ} (hT : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => T x a b)
    (j m : ℕ) : ∃ K, ∀ i A' b' R, IsConnection A' → IsConnection b' → 0 ≤ R →
      HasCBound e' m R A' → HasCBound e' m 1 b' →
        HasCBound e' m (K * P.weight i * (1 + R) ^ m)
          (derivAlong (fun B => matForm T (P.grad i (matForm (e'.transition e) B)))
            j A' b') := by
  have := P.compactSpace
  obtain ⟨C, hC, hCb⟩ := exists_hasCBound_matForm e' e (contMDiff_transition e' e) m
  have hC1 : (0 : ℝ) < C + 1 := by positivity
  obtain ⟨D, hD, hDb⟩ := exists_hasCBound_matForm e e'
    (T := fun x => (C + 1) ^ j • T x)
    (fun a b => contMDiff_const.mul (hT a b)) m
  obtain ⟨K, hK⟩ := P.bound_grad_smooth j m
  refine ⟨D * |K| * (C + 1) ^ m, fun i A' b' R hA hb hR hAR hb1 => ?_⟩
  have hA0 := isConnection_matForm e' e hA
  have hb0 := (isConnection_matForm e' e hb).smul (C + 1)⁻¹
  have hA1 : HasCBound e m ((C + 1) * R) (matForm (e'.transition e) A') := fun w hw a x =>
    (hCb A' (fun k => (hA k).1) R hAR w hw a x).trans
      (mul_le_mul_of_nonneg_right (by linarith) hR)
  have hb2 : HasCBound e m 1 ((C + 1)⁻¹ • matForm (e'.transition e) b') := fun w hw a x =>
    (hasCBound_const_smul (inv_nonneg.2 hC1.le) (isConnection_matForm e' e hb)
      (hCb b' (fun k => (hb k).1) 1 hb1) w hw a x).trans
      (by rw [inv_mul_le_iff₀ hC1]; linarith)
  rw [derivAlong_matForm_grad P e' T i j hA hb hC1.ne']
  have hbd := hK i _ _ ((C + 1) * R) hA0 hb0 (by positivity) hA1 hb2
  have hsm : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (derivAlong (P.grad i) j
      (matForm (e'.transition e) A') ((C + 1)⁻¹ • matForm (e'.transition e) b') k) := fun k =>
    contMDiff_slice (contMDiff_iteratedDeriv_time (isSmoothFamily_grad_line P i hA0 hb0 k) j) 0
  refine fun w hw a x => (hDb _ hsm _ hbd w hw a x).trans ?_
  have hpow : (1 + (C + 1) * R) ^ m ≤ (C + 1) ^ m * (1 + R) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) m
  have hw0 := (P.weight_pos i).le
  calc D * (K * P.weight i * (1 + (C + 1) * R) ^ m)
      ≤ D * (|K| * P.weight i * ((C + 1) ^ m * (1 + R) ^ m)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul_of_nonneg_right (le_abs_self K) hw0) hpow (by positivity) ?_) hD
        positivity
    _ = D * |K| * (C + 1) ^ m * P.weight i * (1 + R) ^ m := by ring

/-- The weights dominate the moved gradients in the Sobolev norms. -/
theorem exists_sobolevNorm_grad_moved_le (P : PerturbationFamily e) (e' : OrientedFrame o)
    {T : M → Matrix (Fin 3) (Fin 3) ℝ} (hT : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => T x a b)
    (j m p : ℕ) (hp : 2 ≤ p) (hmp : 2 < m * p) :
    ∃ K, ∀ i A' b', IsConnection A' → IsConnection b' → sobolevNorm e' m p b' ≤ 1 →
      sobolevNorm e' m p (derivAlong
          (fun B => matForm T (P.grad i (matForm (e'.transition e) B))) j A' b') ≤
        K * P.weight i * (1 + sobolevNorm e' m p A') ^ m := by
  have := P.compactSpace
  obtain ⟨C, hC, hCb⟩ :=
    exists_sobolevNorm_matForm_le e' e (contMDiff_transition e' e) m
  have hC1 : (0 : ℝ) < C + 1 := by positivity
  obtain ⟨D, hD, hDb⟩ := exists_sobolevNorm_matForm_le e e'
    (T := fun x => (C + 1) ^ j • T x)
    (fun a b => contMDiff_const.mul (hT a b)) m
  obtain ⟨K, hK⟩ := P.bound_grad_sobolev j m p hp hmp
  refine ⟨D * |K| * (C + 1) ^ m, fun i A' b' hA hb hb1 => ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hA0 := isConnection_matForm e' e hA
  have hb0 := (isConnection_matForm e' e hb).smul (C + 1)⁻¹
  have hb2 : sobolevNorm e m p ((C + 1)⁻¹ • matForm (e'.transition e) b') ≤ 1 := by
    rw [sobolevNorm_const_smul m (zero_lt_one.trans_le hp1) _ (isConnection_matForm e' e hb),
      abs_inv, abs_of_pos hC1, inv_mul_le_iff₀ hC1, mul_one]
    exact ((hCb b' (fun k => (hb k).1) p hp1).trans (mul_le_of_le_one_right hC hb1)).trans
      (by linarith)
  rw [derivAlong_matForm_grad P e' T i j hA hb hC1.ne']
  have hsm : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (derivAlong (P.grad i) j
      (matForm (e'.transition e) A') ((C + 1)⁻¹ • matForm (e'.transition e) b') k) := fun k =>
    contMDiff_slice (contMDiff_iteratedDeriv_time (isSmoothFamily_grad_line P i hA0 hb0 k) j) 0
  refine (hDb _ hsm p hp1).trans ?_
  have hN := sobolevNorm_nonneg e' m p A'
  have hN0 := sobolevNorm_nonneg e m p (matForm (e'.transition e) A')
  have hpow : (1 + sobolevNorm e m p (matForm (e'.transition e) A')) ^ m ≤
      (C + 1) ^ m * (1 + sobolevNorm e' m p A') ^ m := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (add_nonneg zero_le_one hN0)
      ((add_le_add le_rfl (hCb A' (fun k => (hA k).1) p hp1)).trans ?_) m
    generalize sobolevNorm e' m p A' = a at hN ⊢
    linarith [mul_add (C + 1) 1 a, mul_one (C + 1), add_mul C 1 a, one_mul a]
  have hw0 := (P.weight_pos i).le
  calc D * sobolevNorm e m p _
      ≤ D * (|K| * P.weight i * ((C + 1) ^ m * (1 + sobolevNorm e' m p A') ^ m)) := by
        exact mul_le_mul_of_nonneg_left ((hK i _ _ hA0 hb0 hb2).trans (mul_le_mul
          (mul_le_mul_of_nonneg_right (le_abs_self K) hw0) hpow
          (pow_nonneg (add_nonneg zero_le_one hN0) m) (mul_nonneg (abs_nonneg K) hw0))) hD
    _ = D * |K| * (C + 1) ^ m * P.weight i * (1 + sobolevNorm e' m p A') ^ m := by ring

/-- The weights dominate the Lipschitz constants of the moved gradients. -/
theorem exists_lipschitz_grad_moved (P : PerturbationFamily e) (e' : OrientedFrame o)
    {T : M → Matrix (Fin 3) (Fin 3) ℝ} (hT : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => T x a b) :
    ∃ K, ∀ (i : ℕ) (p : ℝ) (A₁ A₂ : Form M), 1 ≤ p →
      IsConnection A₁ → IsConnection A₂ →
        sobolevNorm e' 0 p (matForm T (P.grad i (matForm (e'.transition e) A₁)) -
            matForm T (P.grad i (matForm (e'.transition e) A₂))) ≤
          K * P.weight i * sobolevNorm e' 0 p (A₁ - A₂) := by
  have := P.compactSpace
  obtain ⟨C, hC, hCb⟩ := exists_sobolevNorm_matForm_le e' e (contMDiff_transition e' e) 0
  obtain ⟨D, hD, hDb⟩ := exists_sobolevNorm_matForm_le e e' hT 0
  obtain ⟨K, hK⟩ := P.lipschitz_grad
  refine ⟨D * |K| * C, fun i p A₁ A₂ hp h₁ h₂ => ?_⟩
  have g₁ := isConnection_matForm e' e h₁
  have g₂ := isConnection_matForm e' e h₂
  rw [← matForm_sub]
  refine (hDb _ (fun k => ((P.isGradient i _ g₁).1 k).1.sub ((P.isGradient i _ g₂).1 k).1) p
    hp).trans ?_
  have h3 := hCb (A₁ - A₂) (fun k => (h₁ k).1.sub (h₂ k).1) p hp
  rw [matForm_sub] at h3
  have hw0 := (P.weight_pos i).le
  calc D * sobolevNorm e 0 p _
      ≤ D * (|K| * P.weight i * (C * sobolevNorm e' 0 p (A₁ - A₂))) := by
        refine mul_le_mul_of_nonneg_left ((hK i p _ _ hp g₁ g₂).trans (mul_le_mul
          (mul_le_mul_of_nonneg_right (le_abs_self K) hw0) h3
          (sobolevNorm_nonneg e 0 p _) ?_)) hD
        positivity
    _ = D * |K| * C * P.weight i * sobolevNorm e' 0 p (A₁ - A₂) := by ring

namespace IsRotation

variable (h : IsRotation e e')
include h

/-- **The family in the rotated frame**: the same data and weights, the gradients rotated. -/
def rotatedFamily (P : PerturbationFamily e) [T2Space M] : PerturbationFamily e' where
  data := P.data
  weight := P.weight
  grad i B := matForm (e.transition e') (P.grad i (matForm (e'.transition e) B))
  compactSpace := P.compactSpace
  weight_pos := P.weight_pos
  isGradient i A' hA := by
    have := P.compactSpace
    obtain ⟨hν, hd⟩ := P.isGradient i _ (isConnection_matForm e' e hA)
    refine ⟨isConnection_matForm e e' hν, fun b' hb _ => ?_⟩
    have hd' := hd _ (isConnection_matForm e' e hb) fun a =>
      HasCompactSupport.of_compactSpace _
    rw [← h.l2Inner_matForm, h.symm.matForm_symm] at hd'
    refine hd'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    show (P.data i).eval e' (A' + s • b') =
      (P.data i).eval e (matForm (e'.transition e) A' + s • matForm (e'.transition e) b')
    rw [← matForm_smul, ← matForm_add, eval_matForm e' e]
  smooth i n A' b' hA hb := by
    obtain ⟨h1, h2⟩ := P.smooth i n _ (fun k => matForm (e'.transition e) (b' k))
      (isConnection_matForm e' e hA) fun k => isConnection_matForm e' e (hb k)
    have hs : ∀ s : Fin n → ℝ, matForm (e'.transition e) (A' + ∑ k, s k • b' k) =
        matForm (e'.transition e) A' + ∑ k, s k • matForm (e'.transition e) (b' k) := fun s => by
      simp only [matForm_add, matForm_sum, matForm_smul]
    refine ⟨?_, fun a => ?_⟩
    · simpa only [← hs, eval_matForm e' e] using h1
    · simp only [matForm, hs]
      exact contMDiff_finsetSum fun k _ =>
        ((contMDiff_transition e e' a k).comp contMDiff_snd).smul (h2 k)
  bound_eval := exists_abs_eval_rotated_le P e'
  bound_grad_smooth := exists_hasCBound_grad_moved P e' (contMDiff_transition e e')
  bound_grad_sobolev := exists_sobolevNorm_grad_moved_le P e' (contMDiff_transition e e')
  lipschitz_grad := exists_lipschitz_grad_moved P e' (contMDiff_transition e e')

/-- **The space of perturbations in the rotated frame.** -/
def rotatedSpace (P : PerturbationSpace e) [T2Space M] : PerturbationSpace e' :=
  { h.rotatedFamily P.toPerturbationFamily with dense := P.dense }

variable [T2Space M] {P : PerturbationFamily e}

/-- The elements: the same sequences. -/
def rotatedElement (π : P.Element) : (h.rotatedFamily P).Element :=
  ⟨π.1, π.2⟩

/-- The norms agree. -/
theorem norm_rotatedElement (π : P.Element) :
    (h.rotatedFamily P).norm (h.rotatedElement π) = P.norm π :=
  rfl

/-- **The gradient in the rotated frame.** -/
theorem gradient_rotated (π : P.Element) {A : Form M} (hA : IsConnection A) :
    (h.rotatedFamily P).gradient (h.rotatedElement π) (matForm (e.transition e') A) =
      matForm (e.transition e') (P.gradient π A) := by
  funext a x
  simp only [PerturbationFamily.gradient, rotatedElement, rotatedFamily, h.matForm_symm, matForm,
    Finset.smul_sum, smul_comm _ (e.transition e' x a _)]
  rw [Summable.tsum_finsetSum fun k _ => (P.summable_gradient π hA k x).const_smul _]
  exact Finset.sum_congr rfl fun k _ => (P.summable_gradient π hA k x).tsum_const_smul _

/-- **The derivative of the gradient in the rotated frame.** -/
theorem gradientDeriv_rotated (π : P.Element) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) :
    (h.rotatedFamily P).gradientDeriv (h.rotatedElement π) (matForm (e.transition e') A)
        (matForm (e.transition e') b) =
      matForm (e.transition e') (P.gradientDeriv π A b) := by
  have := P.compactSpace
  funext a x
  refine HasDerivAt.deriv ?_
  have hs : ∀ s : ℝ, matForm (e.transition e') A + s • matForm (e.transition e') b =
      matForm (e.transition e') (A + s • b) := fun s => by rw [matForm_add, matForm_smul]
  simp only [hs, fun s : ℝ => h.gradient_rotated π (hA.add (hb.smul s)), matForm]
  exact HasDerivAt.fun_sum fun k _ =>
    (hasDerivAt_gradient_zero P π hA hb k x).const_smul (e.transition e' x a k)

end IsRotation

end FarTopology.InstantonClosed
