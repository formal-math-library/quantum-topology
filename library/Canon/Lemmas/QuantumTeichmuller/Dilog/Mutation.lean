import Canon.Lemmas.QuantumTeichmuller.Dilog.Chain
import Canon.Lemmas.QuantumTeichmuller.Dilog.Cycle
import Canon.Lemmas.QuantumTeichmuller.Dilog.Identities
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Mutation operators and the choice of sign

A mutation operator in direction `k` is `Φ^{ħ_k}(x_k)`, or `Φ^{ħ_k}(x_k) Φ^{ħ_k}(x̃_k)⁻¹` on the
double, followed by an intertwiner along the monomial map.  By the inversion formula it is also
given, up to a scalar, by the functions of `-x_k`, `-x̃_k` and an intertwiner along the monomial
map of the opposite sign: a Gaussian of a generator moves the system by a transvection.

## Main definitions

* `QuantumTeichmuller.xForm`, `QuantumTeichmuller.doubleForm`: the forms of a seed.
* `QuantumTeichmuller.monomialMap`, `QuantumTeichmuller.doubleMap`: the monomial maps.
* `QuantumTeichmuller.IsXMutationOperator`, `QuantumTeichmuller.IsDoubleMutationOperator`.

## Main results

* `QuantumTeichmuller.IsXMutationOperator.exists_signed`,
  `QuantumTeichmuller.IsDoubleMutationOperator.exists_signed`: either sign.
-/

open scoped BoundedContinuousFunction Real ComplexConjugate
open Cluster
open Complex (fockGoncharovPhiLine)

noncomputable section

namespace QuantumTeichmuller

/-- A function of a generator, for a choice of sign: `φ`, or `x ↦ conj (φ (-x))`. -/
def signedDilog (φ : ℝ →ᵇ ℂ) (t : ℤ) : ℝ →ᵇ ℂ :=
  if t = 1 then φ else star (φ.compContinuous ⟨fun x => -x, continuous_neg⟩)

/-- The sign `+` leaves the function as it is. -/
@[simp] theorem signedDilog_one (φ : ℝ →ᵇ ℂ) : signedDilog φ 1 = φ := if_pos rfl

/-- The values for the sign `-`. -/
theorem signedDilog_neg_one_apply (φ : ℝ →ᵇ ℂ) (x : ℝ) :
    signedDilog φ (-1) x = conj (φ (-x)) := rfl

/-- The Gaussian `x ↦ exp (iγx²)`. -/
def gaussian (γ : ℝ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Complex.exp ((γ * x ^ 2 : ℝ) * Complex.I)) (by fun_prop) 1
    fun x => (Complex.norm_exp_ofReal_mul_I _).le

/-- A function of modulus one with an inversion formula is a multiple of the flipped function
times a Gaussian. -/
theorem exists_eq_smul_signedDilog {φ : ℝ →ᵇ ℂ} {γ : ℝ} (h1 : ∀ x, ‖φ x‖ = 1)
    (h2 : ∃ c : ℂ, ∀ x : ℝ, φ x * φ (-x) = c * Complex.exp ((γ * x ^ 2 : ℝ) * Complex.I)) :
    ∃ c : ℂ, φ = c • (signedDilog φ (-1) * gaussian γ) := by
  obtain ⟨c, hc⟩ := h2
  refine ⟨c, ?_⟩
  ext x
  have hmul : φ (-x) * conj (φ (-x)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; norm_num
  calc φ x = φ x * φ (-x) * conj (φ (-x)) := by rw [mul_assoc, hmul, mul_one]
    _ = _ := by
      simp [hc, signedDilog_neg_one_apply, gaussian]
      ring

section Generic

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {ω : LinearMap.BilinForm ℝ E} {W : E → H →L[ℂ] H}

/-- A Gaussian of a generator intertwines the system with itself along a transvection. -/
theorem intertwines_gaussian (hW : WeylSystem ω W) (u : E) (γ : ℝ) :
    WeylSystem.Intertwines W W (LinearMap.transvection ((-(2 * γ)) • ω u) u)
      ((hW.group u).calculus (gaussian γ)) := fun v x => by
  have h := DFunLike.congr_fun (hW.gaussian_mul u v γ (g := gaussian γ) fun x => rfl) x
  simpa [LinearMap.transvection, sub_eq_add_neg] using h

end Generic

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The standard frame. -/
def xFrame (i : I) : I → ℝ := Pi.single i 1

/-- The form with `[x_p, x_q] = 2πiħ ε_pq / d_q`. -/
def xForm (ħ : ℝ) (ε : Matrix I I ℤ) (d : I → ℝ) : LinearMap.BilinForm ℝ (I → ℝ) :=
  Matrix.toBilin' (Matrix.of fun p q => 2 * π * ħ * ε p q / d q)

/-- The values of the form on the frame. -/
theorem xForm_apply (ħ : ℝ) (ε : Matrix I I ℤ) (d : I → ℝ) (p q : I) :
    xForm ħ ε d (xFrame p) (xFrame q) = 2 * π * ħ * ε p q / d q := by
  simp [xForm, xFrame]

/-- The monomial map of the mutation at `k`. -/
def monomialMap (ε : Matrix I I ℤ) (k : I) : (I → ℝ) →ₗ[ℝ] I → ℝ :=
  Fintype.linearCombination ℝ (frameMutation ε k xFrame)

/-- The monomial map moves the standard frame by the mutation rule. -/
@[simp] theorem monomialMap_xFrame (ε : Matrix I I ℤ) (k l : I) :
    monomialMap ε k (xFrame l) = frameMutation ε k xFrame l := by
  simp [monomialMap, xFrame]

omit [Fintype I] in
/-- Linear maps commute with the mutation of frames. -/
theorem map_frameMutation {E E' : Type*} [AddCommGroup E] [AddCommGroup E'] [Module ℝ E]
    [Module ℝ E'] (L : E →ₗ[ℝ] E') (ε : Matrix I I ℤ) (k : I) (v : I → E) (l : I) :
    L (frameMutation ε k v l) = frameMutation ε k (L ∘ v) l := by
  unfold frameMutation
  split_ifs <;> simp [map_zsmul]

variable {ħ : ℝ} {ε : Matrix I I ℤ} {d : I → ℝ} {k : I}

omit [Fintype I] [DecidableEq I] in
/-- The diagonal of a skew-symmetrisable matrix vanishes. -/
theorem diag_eq_zero (hd : ∀ i, 0 < d i) (hskew : ∀ i j, d i * ε i j = -(d j * ε j i)) (k : I) :
    ε k k = 0 := by
  have h := hskew k k
  have : d k * (ε k k : ℝ) = 0 := by linarith
  simpa [(hd k).ne'] using this

section X

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {W : (I → ℝ) → H →L[ℂ] H} {W' : (I → ℝ) → H' →L[ℂ] H'}

/-- A mutation operator of the X-torus: `Φ^{ħ_k}(x_k) K` with `K` intertwining along the monomial
map. -/
def IsXMutationOperator (ħ : ℝ) (d : I → ℝ) (ε : Matrix I I ℤ) (k : I)
    (hW : WeylSystem (xForm ħ ε d) W) (W' : (I → ℝ) → H' →L[ℂ] H') (T : H' →L[ℂ] H) : Prop :=
  ∃ (c : ℂ) (K : H' →L[ℂ] H), WeylSystem.Intertwines W' W (monomialMap ε k) K ∧
    T = c • ((hW.group (xFrame k)).calculus (fockGoncharovPhiLine (ħ / d k)) ∘L K)

/-- A mutation operator of the X-torus in the form of either sign. -/
theorem IsXMutationOperator.exists_signed (hħ : 0 < ħ) (hd : ∀ i, 0 < d i)
    (hskew : ∀ i j, d i * ε i j = -(d j * ε j i)) (hW : WeylSystem (xForm ħ ε d) W)
    {T : H' →L[ℂ] H} (hT : IsXMutationOperator ħ d ε k hW W' T) {t : ℤ} (ht : t = 1 ∨ t = -1) :
    ∃ (c : ℂ) (K : H' →L[ℂ] H), WeylSystem.Intertwines W' W (monomialMap (t • ε) k) K ∧
      T = c • (hW.generatorProd [(signedDilog (fockGoncharovPhiLine (ħ / d k)) t,
          xFrame k)] ∘L K) := by
  obtain ⟨c, K, hK, rfl⟩ := hT
  rcases ht with rfl | rfl
  · exact ⟨c, K, by rwa [one_smul], by simp [WeylSystem.generatorProd]⟩
  have hk : 0 < ħ / d k := div_pos hħ (hd k)
  obtain ⟨a, ha⟩ := exists_eq_smul_signedDilog (norm_fockGoncharovPhiLine hk)
      (fockGoncharovPhiLine_mul_neg hk)
  refine ⟨c * a,
    (hW.group (xFrame k)).calculus (gaussian (-(4 * π * (ħ / d k))⁻¹)) ∘L K, ?_, ?_⟩
  · convert (intertwines_gaussian hW (xFrame k) _).comp hK using 1
    refine (Pi.basisFun ℝ I).ext fun l => ?_
    rw [Pi.basisFun_apply, LinearMap.comp_apply, ← xFrame.eq_def, monomialMap_xFrame,
      monomialMap_xFrame]
    have hkk := diag_eq_zero hd hskew k
    rcases eq_or_ne l k with rfl | hl
    · simp [LinearMap.transvection, xForm_apply, hkk]
    · have h := hskew k l
      have := (hd k).ne'
      have := (hd l).ne'
      have hpi := Real.pi_ne_zero
      have hval : -(2 * -(4 * π * (ħ / d k))⁻¹) * (2 * π * ħ * ε k l / d l) = -(ε l k : ℝ) := by
        field_simp
        linear_combination 4 * h
      have hmax : ((max (-ε l k) 0 : ℤ) : ℝ) = ((max (ε l k) 0 : ℤ) : ℝ) - ε l k := by
        rw [← Int.cast_sub]; congr 1; omega
      simp only [frameMutation_of_ne _ hl, neg_smul, one_smul, Matrix.neg_apply,
        LinearMap.transvection.apply, LinearMap.smul_apply,
        ← Int.cast_smul_eq_zsmul ℝ, map_add, map_smul, xForm_apply, hkk, Int.cast_zero,
        mul_zero, zero_div, smul_eq_mul, hmax]
      match_scalars
      · ring
      · linear_combination -hval
  · ext x
    conv_lhs => rw [ha]
    simp [WeylSystem.generatorProd, map_mul, smul_smul]

end X

/-! ### The double -/

/-- The vector of the generator `x_p` of the double. -/
def doubleX (p : I) : (I → ℝ) × (I → ℝ) := (xFrame p, 0)

/-- The vector of the generator `b_p` of the double. -/
def doubleB (p : I) : (I → ℝ) × (I → ℝ) := (0, xFrame p)

/-- The vector of the generator `x̃_p = x_p + Σ_q ε_pq b_q` of the double. -/
def doubleXTilde (ε : Matrix I I ℤ) (p : I) : (I → ℝ) × (I → ℝ) := (xFrame p, fun q => ε p q)

/-- The pairing of the two halves, `2πħ / d_p` on the diagonal. -/
def doublePairing (ħ : ℝ) (d : I → ℝ) : LinearMap.BilinForm ℝ (I → ℝ) :=
  Matrix.toBilin' (Matrix.diagonal fun p => 2 * π * ħ / d p)

/-- The form of the double: `[x_p, x_q] = 2πiħ ε_pq / d_q`, `[x_p, b_q] = 2πiħ δ_pq / d_p`,
`[b_p, b_q] = 0`. -/
def doubleForm (ħ : ℝ) (ε : Matrix I I ℤ) (d : I → ℝ) :
    LinearMap.BilinForm ℝ ((I → ℝ) × (I → ℝ)) :=
  (xForm ħ ε d).compl₁₂ (LinearMap.fst ℝ _ _) (LinearMap.fst ℝ _ _) +
    (doublePairing ħ d).compl₁₂ (LinearMap.fst ℝ _ _) (LinearMap.snd ℝ _ _) -
    (doublePairing ħ d).compl₁₂ (LinearMap.snd ℝ _ _) (LinearMap.fst ℝ _ _)

/-- The frame dual to the mutated one. -/
def dualFrameMutation (ε : Matrix I I ℤ) (k l : I) : I → ℝ :=
  if l = k then (fun q => ((max (-ε k q) 0 : ℤ) : ℝ)) - xFrame k else xFrame l

/-- The monomial map of the double. -/
def doubleMap (ε : Matrix I I ℤ) (k : I) :
    (I → ℝ) × (I → ℝ) →ₗ[ℝ] (I → ℝ) × (I → ℝ) :=
  (monomialMap ε k).prodMap (Fintype.linearCombination ℝ (dualFrameMutation ε k))

/-- The pairing against a frame vector on the left. -/
theorem doublePairing_xFrame_left (ħ : ℝ) (d : I → ℝ) (p : I) (w : I → ℝ) :
    doublePairing ħ d (xFrame p) w = 2 * π * ħ / d p * w p := by
  simp [doublePairing, Matrix.toBilin'_apply, xFrame, Pi.single_apply, Matrix.diagonal_apply]

/-- The pairing against a frame vector on the right. -/
theorem doublePairing_xFrame_right (ħ : ℝ) (d : I → ℝ) (w : I → ℝ) (p : I) :
    doublePairing ħ d w (xFrame p) = 2 * π * ħ / d p * w p := by
  simp [doublePairing, Matrix.toBilin'_apply, xFrame, Pi.single_apply, Matrix.diagonal_apply]
  ring

/-- The form on two generators `x_p`, `x_q`. -/
theorem doubleForm_x_x (ħ : ℝ) (ε : Matrix I I ℤ) (d : I → ℝ) (p q : I) :
    doubleForm ħ ε d (doubleX p) (doubleX q) = 2 * π * ħ * ε p q / d q := by
  simp [doubleForm, doubleX, xForm_apply]

/-- The form on `x_p` and `b_q`. -/
theorem doubleForm_x_b (ħ : ℝ) (ε : Matrix I I ℤ) (d : I → ℝ) (p q : I) :
    doubleForm ħ ε d (doubleX p) (doubleB q) = if p = q then 2 * π * ħ / d p else 0 := by
  simp [doubleForm, doubleX, doubleB, doublePairing_xFrame_left]
  simp [xFrame, Pi.single_apply]

/-- The form on `x̃_p` and `b_q`. -/
theorem doubleForm_xTilde_b (ħ : ℝ) (ε : Matrix I I ℤ) (d : I → ℝ) (p q : I) :
    doubleForm ħ ε d (doubleXTilde ε p) (doubleB q) = if p = q then 2 * π * ħ / d p else 0 := by
  simp [doubleForm, doubleXTilde, doubleB, doublePairing_xFrame_left]
  simp [xFrame, Pi.single_apply]

/-- The generators `x̃` are orthogonal to the generators `x`. -/
theorem doubleForm_xTilde_x (ħ : ℝ) (ε : Matrix I I ℤ) (d : I → ℝ) (p q : I) :
    doubleForm ħ ε d (doubleXTilde ε p) (doubleX q) = 0 := by
  simp [doubleForm, doubleXTilde, doubleX, xForm_apply, doublePairing_xFrame_right]
  ring

/-- The generators `x` are orthogonal to the generators `x̃`. -/
theorem doubleForm_x_xTilde (hd : ∀ i, 0 < d i)
    (hskew : ∀ i j, d i * ε i j = -(d j * ε j i)) (p q : I) :
    doubleForm ħ ε d (doubleX p) (doubleXTilde ε q) = 0 := by
  simp [doubleForm, doubleX, doubleXTilde, xForm_apply, doublePairing_xFrame_left]
  have := (hd p).ne'
  have := (hd q).ne'
  field_simp
  linear_combination (2 * π * ħ) * hskew p q

/-- The form on two generators `x̃_p`, `x̃_q` is opposite to that on `x_p`, `x_q`. -/
theorem doubleForm_xTilde_xTilde (hd : ∀ i, 0 < d i)
    (hskew : ∀ i j, d i * ε i j = -(d j * ε j i)) (p q : I) :
    doubleForm ħ ε d (doubleXTilde ε p) (doubleXTilde ε q) = -(2 * π * ħ * ε p q / d q) := by
  simp [doubleForm, doubleXTilde, xForm_apply, doublePairing_xFrame_left,
    doublePairing_xFrame_right]
  have := (hd p).ne'
  have := (hd q).ne'
  field_simp
  linear_combination ħ * hskew p q

/-- The monomial map moves the frame `x` by the mutation rule. -/
@[simp] theorem doubleMap_doubleX (ε : Matrix I I ℤ) (k l : I) :
    doubleMap ε k (doubleX l) = frameMutation ε k doubleX l := by
  refine Eq.trans ?_
    (map_frameMutation (LinearMap.inl ℝ (I → ℝ) (I → ℝ)) ε k xFrame l)
  simp [doubleMap, doubleX]

/-- The monomial map moves the frame `b` by the dual rule. -/
theorem doubleMap_doubleB (ε : Matrix I I ℤ) (k l : I) :
    doubleMap ε k (doubleB l) = (0, dualFrameMutation ε k l) := by
  simp [doubleMap, doubleB, xFrame]

omit [Fintype I] in
/-- Mutation does not see the choice of sign. -/
theorem matrixMutation_apply_of_ne (ε : Matrix I I ℤ) {t : ℤ} (ht : t = 1 ∨ t = -1) {k p r : I}
    (hp : p ≠ k) (hr : r ≠ k) :
    matrixMutation id ε k p r =
      ε p r + max (t * ε p k) 0 * ε k r + ε p k * max (-(t * ε k r)) 0 := by
  simp only [matrixMutation, Matrix.of_apply, id, hp, hr, or_self, if_false]
  have key : ∀ a b : ℤ, |a| * b + a * |b| = 2 * (max (t * a) 0 * b + a * max (-(t * b)) 0) := by
    intro a b
    rcases ht with rfl | rfl <;> rcases le_total 0 a with ha | ha <;>
      rcases le_total 0 b with hb | hb <;>
      simp [abs_of_nonneg, abs_of_nonpos, ha, hb] <;> ring
  rw [key, Int.mul_ediv_cancel_left _ two_ne_zero]
  ring

/-- The coordinates of the image under the dual map. -/
theorem linearCombination_dualFrameMutation (ε : Matrix I I ℤ) (k : I) (w : I → ℝ) (r : I) :
    Fintype.linearCombination ℝ (dualFrameMutation ε k) w r =
      (if r = k then -w k else w r) + w k * ((max (-ε k r) 0 : ℤ) : ℝ) := by
  rw [Fintype.linearCombination_apply, Finset.sum_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  rcases eq_or_ne r k with rfl | hr
  · rw [Finset.sum_eq_zero fun q hq => by
      simp [dualFrameMutation, xFrame, Finset.ne_of_mem_erase hq]]
    simp [dualFrameMutation, xFrame]
    ring
  · rw [Finset.sum_eq_single_of_mem r (by simp [hr]) fun q hq hqr => by
      simp [dualFrameMutation, xFrame, Finset.ne_of_mem_erase hq, Ne.symm hqr]]
    simp [dualFrameMutation, xFrame, hr]
    ring

/-- The generators `x̃` move by the same rule as the generators `x`. -/
theorem doubleMap_doubleXTilde (ε : Matrix I I ℤ) {t : ℤ} (ht : t = 1 ∨ t = -1) {k : I}
    (hkk : ε k k = 0) (p : I) :
    doubleMap (t • ε) k (doubleXTilde (matrixMutation id ε k) p) =
      frameMutation (t • ε) k (doubleXTilde ε) p := by
  refine Prod.ext ?_ (funext fun r => ?_)
  · refine Eq.trans ?_
      (map_frameMutation (LinearMap.fst ℝ (I → ℝ) (I → ℝ)) (t • ε) k (doubleXTilde ε) p).symm
    exact monomialMap_xFrame _ _ _
  have hs : ∀ x y, (t • ε) x y = t * ε x y := fun _ _ => rfl
  rcases eq_or_ne p k with rfl | hp
  · simp [doubleMap, doubleXTilde, linearCombination_dualFrameMutation, matrixMutation_row, hkk,
      hs, -zsmul_eq_mul]
    rintro rfl
    exact hkk
  · rw [frameMutation_of_ne _ hp]
    rcases eq_or_ne r k with rfl | hr
    · simp [doubleMap, doubleXTilde, linearCombination_dualFrameMutation, matrixMutation_col, hkk,
        hs, -zsmul_eq_mul]
    · simp [doubleMap, doubleXTilde, linearCombination_dualFrameMutation, matrixMutation_col,
        matrixMutation_apply_of_ne ε ht hp hr, hr, hs, -zsmul_eq_mul]
      rw [zsmul_eq_mul]
      push_cast
      ring

/-- The monomial map preserves the pairing. -/
theorem doublePairing_monomialMap (hd : ∀ i, 0 < d i)
    (hskew : ∀ i j, d i * ε i j = -(d j * ε j i)) (k : I) (a w : I → ℝ) :
    doublePairing ħ d (monomialMap ε k a)
      (Fintype.linearCombination ℝ (dualFrameMutation ε k) w) = doublePairing ħ d a w := by
  suffices h : (doublePairing ħ d).compl₁₂ (monomialMap ε k)
      (Fintype.linearCombination ℝ (dualFrameMutation ε k)) = doublePairing ħ d from
    LinearMap.congr_fun₂ h a w
  refine (Pi.basisFun ℝ I).ext fun p => (Pi.basisFun ℝ I).ext fun q => ?_
  simp only [Pi.basisFun_apply, ← xFrame.eq_def, LinearMap.compl₁₂_apply, monomialMap_xFrame]
  have hkk := diag_eq_zero hd hskew k
  rw [doublePairing_xFrame_left ħ d p]
  rcases eq_or_ne p k with rfl | hp
  · rw [frameMutation_self, map_neg, LinearMap.neg_apply, doublePairing_xFrame_left,
      linearCombination_dualFrameMutation]
    simp [hkk]
  · rw [frameMutation_of_ne _ hp, map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
      doublePairing_xFrame_left, doublePairing_xFrame_left, linearCombination_dualFrameMutation,
      linearCombination_dualFrameMutation]
    simp [hp, hkk]
    have h := hskew k p
    have := (hd k).ne'
    have := (hd p).ne'
    have hmax : d k * max (-(ε k p : ℝ)) 0 = d p * max (ε p k : ℝ) 0 := by
      rw [mul_max_of_nonneg _ _ (hd k).le, mul_max_of_nonneg _ _ (hd p).le, mul_zero, mul_zero]
      congr 1
      linear_combination -h
    field_simp
    linear_combination ħ * xFrame q k * hmax

section Double

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {W : (I → ℝ) × (I → ℝ) → H →L[ℂ] H} {W' : (I → ℝ) × (I → ℝ) → H' →L[ℂ] H'}

/-- A mutation operator of the double: `Φ^{ħ_k}(x_k) Φ^{ħ_k}(x̃_k)⁻¹ K` with `K` intertwining
along the monomial map. -/
def IsDoubleMutationOperator (ħ : ℝ) (d : I → ℝ) (ε : Matrix I I ℤ) (k : I)
    (hW : WeylSystem (doubleForm ħ ε d) W) (W' : (I → ℝ) × (I → ℝ) → H' →L[ℂ] H')
    (T : H' →L[ℂ] H) : Prop :=
  ∃ (c : ℂ) (K : H' →L[ℂ] H), WeylSystem.Intertwines W' W (doubleMap ε k) K ∧
    T = c • (((hW.group (doubleX k)).calculus (fockGoncharovPhiLine (ħ / d k)) *
      (hW.group (doubleXTilde ε k)).calculus (star (fockGoncharovPhiLine (ħ / d k)))) ∘L K)

/-- A mutation operator of the double in the form of either sign. -/
theorem IsDoubleMutationOperator.exists_signed (hħ : 0 < ħ) (hd : ∀ i, 0 < d i)
    (hskew : ∀ i j, d i * ε i j = -(d j * ε j i)) (hW : WeylSystem (doubleForm ħ ε d) W)
    {T : H' →L[ℂ] H} (hT : IsDoubleMutationOperator ħ d ε k hW W' T) {t : ℤ}
    (ht : t = 1 ∨ t = -1) :
    ∃ (c : ℂ) (K : H' →L[ℂ] H), WeylSystem.Intertwines W' W (doubleMap (t • ε) k) K ∧
      T = c • (hW.generatorProd [(signedDilog (fockGoncharovPhiLine (ħ / d k)) t, doubleX k),
        (signedDilog (star (fockGoncharovPhiLine (ħ / d k))) t, doubleXTilde ε k)] ∘L K) := by
  obtain ⟨c, K, hK, rfl⟩ := hT
  rcases ht with rfl | rfl
  · exact ⟨c, K, by rwa [one_smul], by simp [WeylSystem.generatorProd]⟩
  have hk : 0 < ħ / d k := div_pos hħ (hd k)
  set γ := (4 * π * (ħ / d k))⁻¹ with hγ
  obtain ⟨a, ha⟩ := exists_eq_smul_signedDilog (norm_fockGoncharovPhiLine hk)
      (fockGoncharovPhiLine_mul_neg hk)
  obtain ⟨a', ha'⟩ := exists_eq_smul_signedDilog (φ := star (fockGoncharovPhiLine (ħ / d k)))
      (γ := γ)
    (fun x => by simp [norm_fockGoncharovPhiLine hk]) (by
      obtain ⟨e, he⟩ := fockGoncharovPhiLine_mul_neg hk
      refine ⟨conj e, fun x => ?_⟩
      simp only [BoundedContinuousFunction.star_apply, RCLike.star_def, ← map_mul, he]
      rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, hγ]
      congr 2
      push_cast
      ring)
  rw [← hγ] at ha
  refine ⟨c * (a * a'), (hW.group (doubleX k)).calculus (gaussian (-γ)) ∘L
    ((hW.group (doubleXTilde ε k)).calculus (gaussian γ) ∘L K), ?_, ?_⟩
  · convert (intertwines_gaussian hW (doubleX k) _).comp
      ((intertwines_gaussian hW (doubleXTilde ε k) _).comp hK) using 1
    have hkk := diag_eq_zero hd hskew k
    have := (hd k).ne'
    have hpi := Real.pi_ne_zero
    refine ((Pi.basisFun ℝ I).prod (Pi.basisFun ℝ I)).ext fun l => ?_
    rcases l with l | l
    · rw [show ((Pi.basisFun ℝ I).prod (Pi.basisFun ℝ I)) (Sum.inl l) = doubleX l by
        simp [doubleX, xFrame, Module.Basis.prod_apply]]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, doubleMap_doubleX, doubleMap_doubleX]
      rcases eq_or_ne l k with rfl | hl
      · simp [LinearMap.transvection, doubleForm_x_x, doubleForm_xTilde_x, hkk]
      · have h := hskew k l
        have := (hd l).ne'
        have hval : -(2 * -γ) * (2 * π * ħ * ε k l / d l) = -(ε l k : ℝ) := by
          rw [hγ]
          field_simp
          linear_combination 4 * h
        have hmax : ((max (-ε l k) 0 : ℤ) : ℝ) = ((max (ε l k) 0 : ℤ) : ℝ) - ε l k := by
          rw [← Int.cast_sub]; congr 1; omega
        simp only [frameMutation_of_ne _ hl, neg_smul, one_smul, Matrix.neg_apply,
          LinearMap.transvection.apply, LinearMap.smul_apply,
          ← Int.cast_smul_eq_zsmul ℝ, map_add, map_smul, doubleForm_x_x, doubleForm_xTilde_x,
          hkk, Int.cast_zero, mul_zero, zero_div, smul_eq_mul, hmax, zero_smul, add_zero]
        match_scalars
        · ring
        · linear_combination -hval
    · rw [show ((Pi.basisFun ℝ I).prod (Pi.basisFun ℝ I)) (Sum.inr l) = doubleB l by
        simp [doubleB, xFrame, Module.Basis.prod_apply]]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, doubleMap_doubleB, doubleMap_doubleB]
      rcases eq_or_ne l k with rfl | hl
      · have hb : ((0 : I → ℝ), dualFrameMutation ε l l) =
            (∑ q, ((max (-ε l q) 0 : ℤ) : ℝ) • doubleB q) - doubleB l := by
          ext q <;> simp [dualFrameMutation, doubleB, xFrame, Pi.single_apply, Prod.fst_sum,
            Prod.snd_sum]
        have h1 : doubleForm ħ ε d (doubleXTilde ε l) ((0 : I → ℝ), dualFrameMutation ε l l) =
            -(2 * π * ħ / d l) := by
          rw [hb]
          simp [map_sum, doubleForm_xTilde_b, hkk]
        have h2 : doubleForm ħ ε d (doubleX l) ((0 : I → ℝ), dualFrameMutation ε l l) =
            -(2 * π * ħ / d l) := by
          rw [hb]
          simp [map_sum, doubleForm_x_b, hkk]
        have h3 : γ * (2 * π * ħ / d l) = 1 / 2 := by rw [hγ]; field_simp; ring
        simp only [LinearMap.transvection.apply, LinearMap.smul_apply, map_add, map_smul, h1, h2,
          smul_eq_mul, doubleForm_x_xTilde hd hskew, mul_zero]
        rw [show -(2 * γ) * -(2 * π * ħ / d l) = 1 by linear_combination 2 * h3,
          show -(2 * -γ) * -(2 * π * ħ / d l) = -1 by linear_combination -2 * h3]
        ext q
        · simp [dualFrameMutation, doubleX, doubleXTilde]
        · have hmax : max (ε l q : ℝ) 0 = max (-(ε l q : ℝ)) 0 + ε l q := by
            rcases le_total (ε l q : ℝ) 0 with h | h <;> simp [h]
          simp [dualFrameMutation, doubleX, doubleXTilde, hmax]
          ring
      · have h0 : ((0 : I → ℝ), dualFrameMutation ε k l) = doubleB l := by
          simp [dualFrameMutation, hl, doubleB]
        have h0' : ((0 : I → ℝ), dualFrameMutation (-ε) k l) = doubleB l := by
          simp [dualFrameMutation, hl, doubleB]
        simp [h0, h0', LinearMap.transvection, doubleForm_x_b, doubleForm_xTilde_b, Ne.symm hl]
  · set U := (hW.group (doubleX k)).calculus
    set V := (hW.group (doubleXTilde ε k)).calculus
    set φ := fockGoncharovPhiLine (ħ / d k)
    have hcomm : Commute (V (signedDilog (star φ) (-1))) (U (gaussian (-γ))) :=
      hW.commute_calculus (doubleForm_xTilde_x ħ ε d k k) _ _
    have hprod : U φ * V (star φ) = (a * a') •
        (U (signedDilog φ (-1)) * V (signedDilog (star φ) (-1)) *
          (U (gaussian (-γ)) * V (gaussian γ))) := by
      rw [congrArg U ha, congrArg V ha', map_smul, map_smul, map_mul, map_mul, smul_mul_smul_comm]
      simp only [mul_assoc]
      rw [← mul_assoc (U (gaussian (-γ))), ← hcomm.eq, mul_assoc]
    ext x
    rw [hprod]
    simp [WeylSystem.generatorProd, smul_smul, U, V]

end Double

end QuantumTeichmuller
