/-
Signatures of periodic families of local matrices intertwined on small sets.
-/
import Canon.Lemmas.TopologicalTheories.CG.Locality.ComplexSignature
import Canon.Lemmas.TopologicalTheories.Rho.CubeLocality
import Mathlib.Analysis.Complex.Circle

/-!
# Families intertwined on small sets

Let `A j`, periodic in `j`, be hermitian complex matrices which like their inverses are local for a
small radius, and on each of the sets of a finite cover of the space let a diagonal unit matrix
carry every `A j` to the next one.  On the cube of the cover the `A (j + |ε|)`, with the sign of
`ε`, are anticommuted near each set by commuting involutions, so by the locality theorem the higher
difference of `j ↦ sig (A j)` vanishes and this sequence is constant.

## Main results

* `FarTopology.CG.eq_of_periodic_of_sum_eq_zero`: a periodic sequence with a vanishing higher
  difference is constant.
* `FarTopology.CG.sig_eq_of_intertwined`: the signature of such a family is constant.
-/

open Matrix TopologicalFour.LTwo
open FarTopology.Rho (cubeFlip cubeSign cubeFlip_cubeFlip cubeFlip_comm cubeSign_cubeFlip
  cubeSign_mul_self sig_blockDiagonal)

noncomputable section

namespace FarTopology.CG

/-- The number of the components where a vertex of the cube holds. -/
def cubeCount {k : ℕ} (ε : Fin k → Bool) : ℕ := ∑ i, if ε i then 1 else 0

/-- The alternating sum over the cube is a higher difference. -/
theorem sum_cube_succ {A : Type*} [AddCommGroup A] (k : ℕ) (f : ℕ → A) (j : ℕ) :
    ∑ ε : Fin (k + 1) → Bool, cubeSign ε • f (j + cubeCount ε) =
      ∑ ε : Fin k → Bool, cubeSign ε • f (j + cubeCount ε) -
        ∑ ε : Fin k → Bool, cubeSign ε • f (j + 1 + cubeCount ε) := by
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun ε _ => ?_)
    (Finset.sum_congr rfl fun ε _ => ?_)
  all_goals
    simp only [cubeSign, cubeCount, Fin.prod_univ_succ, Fin.sum_univ_succ]
    simp [Fin.consEquiv, add_assoc]

/-- **A periodic sequence of which some higher difference vanishes is constant.** -/
theorem eq_of_periodic_of_sum_eq_zero {N : ℕ} (hN : 0 < N) :
    ∀ (k : ℕ) (f : ℕ → ℝ), (∀ j, f (j + N) = f j) →
      (∀ j, ∑ ε : Fin k → Bool, cubeSign ε • f (j + cubeCount ε) = 0) → ∀ j, f j = f 0 := by
  intro k
  induction k with
  | zero =>
    intro f _ hf j
    have h : ∀ j, f j = 0 := fun j => by simpa [cubeSign, cubeCount] using hf j
    rw [h, h]
  | succ k ih =>
    intro f hp hf j
    let g : ℕ → ℝ := fun i => f (i + 1) - f i
    have hg : ∀ i, g i = g 0 := ih g
      (fun i => by simp only [g]; rw [Nat.add_right_comm, hp, hp]) fun i => by
      have h := hf i
      rw [sum_cube_succ, sub_eq_zero] at h
      simp only [g, smul_sub, Finset.sum_sub_distrib]
      rw [sub_eq_zero, h]
      exact Finset.sum_congr rfl fun ε _ => by rw [Nat.add_right_comm]
    have hlin : ∀ i : ℕ, f i = f 0 + i * g 0 := fun i => by
      induction i with
      | zero => simp
      | succ i hi => push_cast; linarith [hg i, show g i = f (i + 1) - f i from rfl]
    have h0 : g 0 = 0 := by
      have h := hlin N
      rw [show f N = f 0 by simpa using hp 0] at h
      exact (mul_eq_zero.1 (by linarith : (N : ℝ) * g 0 = 0)).resolve_left
        (Nat.cast_ne_zero.2 hN.ne')
    rw [hlin j, h0, mul_zero, add_zero]

/-- Changing a component changes the count by one. -/
theorem cubeCount_cubeFlip {k : ℕ} (i : Fin k) (ε : Fin k → Bool) :
    (cubeCount (cubeFlip i ε) + if ε i then 1 else 0) =
      cubeCount ε + if ε i then 0 else 1 := by
  rw [cubeCount, cubeCount, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h : ∀ l ∈ Finset.univ.erase i, cubeFlip i ε l = ε l := fun l hl => by
    simp [cubeFlip, Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [Finset.sum_congr rfl fun l hl => by rw [h l hl]]
  cases hi : ε i <;> simp [cubeFlip, hi, add_comm]

section Cube

variable {k : ℕ} {J : Type} (h : Fin k → J → Circle)

/-- The change of trivialisation in the component `i`. -/
def scalarGauge (i : Fin k) (ε : Fin k → Bool) (u : J) : Circle :=
  if ε i then h i u else (h i u)⁻¹

/-- The gauge does not depend on the other components. -/
theorem scalarGauge_cubeFlip {i l : Fin k} (hil : i ≠ l) (ε : Fin k → Bool) (u : J) :
    scalarGauge h i (cubeFlip l ε) u = scalarGauge h i ε u := by
  simp [scalarGauge, cubeFlip, Function.update_of_ne hil]

/-- The gauges of a component and of its change are inverse. -/
theorem scalarGauge_mul_cubeFlip (i : Fin k) (ε : Fin k → Bool) (u : J) :
    scalarGauge h i ε u * scalarGauge h i (cubeFlip i ε) u = 1 := by
  cases hi : ε i <;> simp [scalarGauge, cubeFlip, hi]

variable [DecidableEq J]

/-- The involution that changes the component `i`. -/
def scalarInvolution (i : Fin k) : Matrix (J × (Fin k → Bool)) (J × (Fin k → Bool)) ℂ :=
  Matrix.of fun a a' =>
    if (a.1, cubeFlip i a.2) = a' then (scalarGauge h i a.2 a.1 : ℂ) else 0

variable [Fintype J]

/-- A product with an involution from the left. -/
theorem scalarInvolution_mul_apply (i : Fin k)
    (M : Matrix (J × (Fin k → Bool)) (J × (Fin k → Bool)) ℂ) (a a' : J × (Fin k → Bool)) :
    (scalarInvolution h i * M) a a' =
      (scalarGauge h i a.2 a.1 : ℂ) * M (a.1, cubeFlip i a.2) a' := by
  simp [Matrix.mul_apply, scalarInvolution, ite_mul]

/-- A product with an involution from the right. -/
theorem mul_scalarInvolution_apply (i : Fin k)
    (M : Matrix (J × (Fin k → Bool)) (J × (Fin k → Bool)) ℂ) (a a' : J × (Fin k → Bool)) :
    (M * scalarInvolution h i) a a' =
      M a (a'.1, cubeFlip i a'.2) * (scalarGauge h i (cubeFlip i a'.2) a'.1 : ℂ) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a'.1, cubeFlip i a'.2)]
  · simp [scalarInvolution, cubeFlip_cubeFlip]
  · intro x _ hx
    rw [scalarInvolution, Matrix.of_apply, if_neg, mul_zero]
    rintro rfl
    exact hx (by simp [cubeFlip_cubeFlip])
  · simp

/-- The changes of components are involutions, diagonal in the positions. -/
theorem isInvolutionAt_scalarInvolution {X : Type*} (p : J → X) (i : Fin k) :
    IsInvolutionAt (p ∘ Prod.fst) (scalarInvolution h i) where
  star_T := by
    refine Matrix.ext fun a a' => ?_
    rw [star_eq_conjTranspose, conjTranspose_apply]
    simp only [scalarInvolution, Matrix.of_apply]
    by_cases ha : (a.1, cubeFlip i a.2) = a'
    · subst ha
      rw [if_pos (by simp [cubeFlip_cubeFlip]), if_pos rfl]
      show starRingEnd ℂ _ = _
      rw [← Circle.coe_inv_eq_conj,
        inv_eq_of_mul_eq_one_left (scalarGauge_mul_cubeFlip h i a.2 a.1)]
    · rw [if_neg ha, if_neg, star_zero]
      rintro rfl
      exact ha (by simp [cubeFlip_cubeFlip])
  sq_T := by
    refine Matrix.ext fun a a' => ?_
    rw [scalarInvolution_mul_apply, scalarInvolution, Matrix.of_apply]
    simp only [cubeFlip_cubeFlip]
    by_cases ha : a = a'
    · subst ha
      rw [if_pos rfl, ← Circle.coe_mul, scalarGauge_mul_cubeFlip, Circle.coe_one,
        Matrix.one_apply_eq]
    · simp [ha]
  diag_T a a' ha := by
    by_cases h' : (a.1, cubeFlip i a.2) = a'
    · subst h'; rfl
    · exact (ha (by simp [scalarInvolution, h'])).elim

/-- The changes of components commute. -/
theorem commute_scalarInvolution (i l : Fin k) :
    Commute (scalarInvolution h i) (scalarInvolution h l) := by
  rcases eq_or_ne i l with rfl | hil
  · rfl
  refine Matrix.ext fun a a' => ?_
  rw [scalarInvolution_mul_apply, scalarInvolution_mul_apply]
  simp only [scalarInvolution, Matrix.of_apply, cubeFlip_comm i l,
    scalarGauge_cubeFlip h hil, scalarGauge_cubeFlip h hil.symm]
  split_ifs <;> ring

end Cube

/-- **A periodic family intertwined on the sets of a cover has constant signature.** -/
theorem sig_eq_of_intertwined {X : Type*} [PseudoMetricSpace X] {J : Type} [Fintype J]
    [DecidableEq J] {p : J → X} {k : ℕ} {C : Fin k → Set X} (hcov : ∀ x, ∃ i, x ∈ C i)
    {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 8 ^ k * r ≤ ρ) {N : ℕ} (hN : 0 < N)
    {A B : ℕ → Matrix J J ℂ} (hper : ∀ j, A (j + N) = A j)
    (hpair : ∀ j, IsLocalPair p Set.univ r (A j) (B j)) (h : Fin k → J → Circle)
    (hh : ∀ i j u v, p u ∈ nbhd (C i) ρ →
      A (j + 1) u v = (h i u : ℂ) * A j u v * ((h i v)⁻¹ : Circle)) (j : ℕ) :
    complexFunctional.sig (A j) = complexFunctional.sig (A 0) := by
  classical
  set F := complexFunctional
  refine eq_of_periodic_of_sum_eq_zero hN k (fun j => F.sig (A j))
    (fun j => congrArg F.sig (hper j)) (fun j => ?_) j
  let cube : (ℕ → Matrix J J ℂ) → Matrix (J × (Fin k → Bool)) (J × (Fin k → Bool)) ℂ := fun M =>
    blockDiagonal fun ε => cubeSign ε • M (j + cubeCount ε)
  have hherm : ∀ (M : ℕ → Matrix J J ℂ) (_ : ∀ n, (M n).IsHermitian) (ε : Fin k → Bool),
      (cubeSign ε • M (j + cubeCount ε)).IsHermitian := fun M hM ε => by
    rw [Matrix.IsHermitian, conjTranspose_smul, (hM _).eq, star_trivial]
  have hmul : ∀ M M' : ℕ → Matrix J J ℂ, (∀ n, M n * M' n = 1) → cube M * cube M' = 1 :=
    fun M M' hMM => by
      simp only [cube]
      rw [← blockDiagonal_mul, ← blockDiagonal_one]
      congr 1
      funext ε
      rw [smul_mul_smul_comm, cubeSign_mul_self, one_smul, hMM, Pi.one_apply]
  have hloc : ∀ M : ℕ → Matrix J J ℂ, (∀ n, IsLocal p p r (M n)) →
      IsLocal (p ∘ Prod.fst) (p ∘ Prod.fst) r (cube M) := fun M hM a a' ha => by
    simp only [cube, blockDiagonal_apply] at ha
    split at ha
    · exact hM (j + cubeCount a.2) _ _ fun h0 => ha (by simp [h0])
    · exact (ha rfl).elim
  have hQ : (locus p Set.univ : Matrix J J ℂ) = 1 := locus_univ
  have hcube : IsLocalPair (p ∘ Prod.fst) Set.univ r (cube A) (cube B) :=
    { star_A := by
        rw [star_eq_conjTranspose, blockDiagonal_conjTranspose,
          funext fun ε => (hherm A (fun n => (hpair n).star_A) ε).eq]
      star_B := by
        rw [star_eq_conjTranspose, blockDiagonal_conjTranspose,
          funext fun ε => (hherm B (fun n => (hpair n).star_B) ε).eq]
      mul_AB := by rw [locus_univ, hmul A B fun n => (hpair n).mul_AB.trans hQ]
      mul_BA := by rw [locus_univ, hmul B A fun n => (hpair n).mul_BA.trans hQ]
      mul_AQ := by rw [locus_univ, mul_one]
      mul_BQ := by rw [locus_univ, mul_one]
      local_A := hloc A fun n => (hpair n).local_A
      local_B := hloc B fun n => (hpair n).local_B }
  have hsign : ∀ i, SignCommOn (p ∘ Prod.fst) (nbhd (C i) ρ) (-1) (scalarInvolution h i)
      (cube A) := fun i => by
    refine Matrix.ext fun a a' => ?_
    simp only [locus, Matrix.diagonal_mul, Matrix.smul_apply]
    by_cases hU : p a.1 ∈ nbhd (C i) ρ
    swap
    · simp [Function.comp_apply, hU]
    rw [if_pos (by exact hU), one_mul, one_mul, scalarInvolution_mul_apply,
      mul_scalarInvolution_apply]
    simp only [cube, blockDiagonal_apply]
    by_cases he : cubeFlip i a.2 = a'.2
    swap
    · rw [if_neg he, if_neg fun h => he (by rw [h, cubeFlip_cubeFlip]), mul_zero, zero_mul,
        smul_zero]
    rw [if_pos he, if_pos (by rw [← he, cubeFlip_cubeFlip]), ← he, cubeFlip_cubeFlip]
    simp only [Matrix.smul_apply, zsmul_eq_mul, cubeSign_cubeFlip]
    have hc := cubeCount_cubeFlip i a.2
    have hu : ((h i a.1 : ℂ)) ≠ 0 := Circle.coe_ne_zero _
    have hv : ((h i a'.1 : ℂ)) ≠ 0 := Circle.coe_ne_zero _
    push_cast
    cases hi : a.2 i <;> simp only [hi, Bool.false_eq_true, ↓reduceIte, add_zero] at hc <;>
      simp only [scalarGauge, hi, Bool.false_eq_true, ↓reduceIte, Circle.coe_inv]
    · rw [hc, ← add_assoc, hh i _ _ _ hU, Circle.coe_inv]
      field_simp
    · rw [← hc, ← add_assoc, hh i _ _ _ hU, Circle.coe_inv]
      field_simp
  have hzero : F.sig (cube A) = 0 :=
    F.sig_eq_zero_of_cover k _ Set.univ C _ _ _ r ρ hcube (isInvolutionAt_scalarInvolution h p)
      (commute_scalarInvolution h) hsign (fun x _ => hcov x) hr hρ
  rw [sig_blockDiagonal F _ (hherm A fun n => (hpair n).star_A)] at hzero
  rw [← hzero]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ (cubeSign_mul_self ε)) with hs | hs
  · rw [hs, one_smul, one_smul]
  · rw [hs, neg_one_smul, neg_one_smul, F.neg _ (hpair _).star_A]

end FarTopology.CG
