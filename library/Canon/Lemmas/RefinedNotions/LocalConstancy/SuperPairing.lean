/-
Invariant pairings of fields with an odd variable.
-/
import Canon.Lemmas.Manifold.AngularForm.ParametricIntegral
import Canon.Lemmas.RefinedNotions.LocalConstancy.Partial
import Canon.Lemmas.RefinedNotions.LocalConstancy.SuperArray
import Canon.Lemmas.FurtherNotions.ClassicalObservables.Invariance

/-!
# Pairings of fields with an odd variable

A pairing of fields, extended to fields with values in `Λ[θ]`, has a coefficient of `θ`.  It is a
pairing of the new fields: it is nondegenerate and graded antisymmetric if the first one is, and
invariant under `P + θ R` if the first one is under `P` and `R`.

## Main definitions

* `BVTheory.thetaPairing`: the pairing.

## Main results

* `BVTheory.isSymmetric_pairingFunctional_superOp`: the pairing is invariant.
* `BVTheory.isSymmetric_pairingFunctional_partialFamily`: derivatives leave a constant pairing
  invariant.
-/

open scoped Manifold ContDiff Topology
open Function Finset MeasureTheory FurtherNotions.PolyDifferential

noncomputable section

namespace BVTheory

open FurtherTheory.BVExamples (euclideanBundle)

attribute [-simp] Fin.natAdd_eq_addNat

variable {n N k : ℕ} {deg : Fin N → ℤ} {d e : ℤ} {om : Matrix (Fin N) (Fin N) ℝ}

/-- The coefficient of `θ` of a pairing extended to fields with values in `Λ[θ]`. -/
def thetaPairing (deg : Fin N → ℤ) (om : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin (N + N)) (Fin (N + N)) ℝ :=
  (Matrix.fromBlocks 0 (Matrix.diagonal (fun a => (-1 : ℝ) ^ deg a) * om) om 0).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

@[simp]
theorem thetaPairing_castAdd_castAdd (a b : Fin N) :
    thetaPairing deg om (Fin.castAdd N a) (Fin.castAdd N b) = 0 := by
  simp [thetaPairing]

@[simp]
theorem thetaPairing_castAdd_natAdd (a b : Fin N) :
    thetaPairing deg om (Fin.castAdd N a) (Fin.natAdd N b) = (-1 : ℝ) ^ deg a * om a b := by
  simp [thetaPairing]

@[simp]
theorem thetaPairing_natAdd_castAdd (a b : Fin N) :
    thetaPairing deg om (Fin.natAdd N a) (Fin.castAdd N b) = om a b := by
  simp [thetaPairing]

@[simp]
theorem thetaPairing_natAdd_natAdd (a b : Fin N) :
    thetaPairing deg om (Fin.natAdd N a) (Fin.natAdd N b) = 0 := by
  simp [thetaPairing]

/-- The degree of the pairing. -/
theorem thetaPairing_eq_zero {m : ℤ}
    (h : ∀ a b, deg a + deg b ≠ m → om a b = 0) (a b : Fin (N + N))
    (hab : superDegree deg d a + superDegree deg d b ≠ m + d) : thetaPairing deg om a b = 0 := by
  induction a using Fin.addCases <;> induction b using Fin.addCases <;>
    simp only [superDegree_castAdd, superDegree_natAdd, thetaPairing_castAdd_castAdd,
      thetaPairing_castAdd_natAdd, thetaPairing_natAdd_castAdd, thetaPairing_natAdd_natAdd] at hab ⊢
  · rw [h _ _ (by omega), mul_zero]
  · exact h _ _ (by omega)

/-- The pairing is graded antisymmetric if the first one is. -/
theorem thetaPairing_swap (hd : d = 1 ∨ d = -1)
    (h : ∀ a b, om b a = -((-1 : ℝ) ^ (deg a * deg b) * om a b)) (a b : Fin (N + N)) :
    thetaPairing deg om b a =
      -((-1 : ℝ) ^ (superDegree deg d a * superDegree deg d b) * thetaPairing deg om a b) := by
  have hodd : ∀ a b : ℤ, (-1 : ℝ) ^ (a * (b + d)) = (-1 : ℝ) ^ (a * b) * (-1 : ℝ) ^ a :=
    fun a b => by
      rw [neg_one_zpow_mul]
      refine neg_one_zpow_congr ?_
      have hd' : (d : ZMod 2) = 1 := by rcases hd with rfl | rfl <;> decide
      push_cast [hd']
      ring
  have hsq : ∀ a : ℤ, (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := neg_one_zpow_mul_self
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b => simp
    | right b =>
      simp only [superDegree_castAdd, superDegree_natAdd, thetaPairing_castAdd_natAdd,
        thetaPairing_natAdd_castAdd]
      rw [h a b, hodd, mul_assoc, ← mul_assoc ((-1 : ℝ) ^ deg a), hsq, one_mul]
  | right a =>
    induction b using Fin.addCases with
    | left b =>
      simp only [superDegree_castAdd, superDegree_natAdd, thetaPairing_castAdd_natAdd,
        thetaPairing_natAdd_castAdd]
      rw [h a b, mul_comm (deg a + d), hodd, mul_comm (deg b)]
      ring
    | right b => simp

/-- The pairing is nondegenerate if the first one is. -/
theorem isUnit_thetaPairing (h : IsUnit om) : IsUnit (thetaPairing deg om) := by
  obtain ⟨G, hG⟩ := h.exists_left_inv
  refine IsUnit.of_mul_eq_one ((Matrix.fromBlocks 0 G
    (G * Matrix.diagonal fun a => (-1 : ℝ) ^ deg a) 0).submatrix finSumFinEquiv.symm
      finSumFinEquiv.symm) (mul_eq_one_symm ?_)
  have hD : (Matrix.diagonal fun a => (-1 : ℝ) ^ deg a) *
      (Matrix.diagonal fun a => (-1 : ℝ) ^ deg a) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [neg_one_zpow_mul_self]
  rw [thetaPairing, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  have h2 : G * Matrix.diagonal (fun a => (-1 : ℝ) ^ deg a) *
      (Matrix.diagonal (fun a => (-1 : ℝ) ^ deg a) * om) = 1 := by
    rw [mul_assoc, ← mul_assoc (Matrix.diagonal _), hD, one_mul, hG]
  simp [h2, hG, Matrix.fromBlocks_one]

/-- The pairing of an array is that of its coefficient of `θ`. -/
theorem sum_thetaPairing (w : Kernel (euclideanBundle n (superDegree deg d)) (1 + 1))
    (x : Fin (1 + 1) → EuclideanSpace ℝ (Fin n)) :
    ∑ a, ∑ b, thetaPairing deg om a b * w x (Fin.append ![a] ![b]) =
      ∑ a, ∑ b, om a b * thetaCoeff w x (Fin.append ![a] ![b]) := by
  have h1 : ∀ a b : Fin N, thetaWord (Fin.append ![a] ![b]) (Fin.castAdd 1 (0 : Fin 1)) =
      Fin.append ![Fin.natAdd N a] ![Fin.castAdd N b] := fun a b => by
    rw [thetaWord_append_castAdd]
    congr 1 <;> funext i <;> simp [thetaWord, Subsingleton.elim i 0]
  have h2 : ∀ a b : Fin N, thetaWord (Fin.append ![a] ![b]) (Fin.natAdd 1 (0 : Fin 1)) =
      Fin.append ![Fin.castAdd N a] ![Fin.natAdd N b] := fun a b => by
    rw [thetaWord_append_natAdd]
    congr 1 <;> funext i <;> simp [thetaWord, Subsingleton.elim i 0]
  have h : ∀ a b : Fin N, thetaCoeff w x (Fin.append ![a] ![b]) =
      w x (Fin.append ![Fin.natAdd N a] ![Fin.castAdd N b]) +
        (-1 : ℝ) ^ deg a * w x (Fin.append ![Fin.castAdd N a] ![Fin.natAdd N b]) := fun a b => by
    rw [thetaCoeff, Fin.sum_univ_add, Fin.sum_univ_one, Fin.sum_univ_one, h1, h2,
      sum_lt_append_castAdd, sum_lt_append_natAdd]
    simp
  rw [Fin.sum_univ_add]
  simp only [Fin.sum_univ_add, thetaPairing_castAdd_castAdd, thetaPairing_castAdd_natAdd,
    thetaPairing_natAdd_castAdd, thetaPairing_natAdd_natAdd, zero_mul, sum_const_zero, zero_add,
    add_zero, h, mul_add, sum_add_distrib]
  rw [add_comm]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)
  ring

/-- The coefficient of `1` of a test array is a test array. -/
theorem IsTestKernel.constCoeff {s : Kernel (euclideanBundle n (superDegree deg d)) k}
    (hs : IsTestKernel s) : IsTestKernel (constCoeff s) :=
  ⟨hs.1.constCoeff, HasCompactSupport.intro hs.2 fun _ hx => funext fun _ =>
    congrFun (image_eq_zero_of_notMem_tsupport hx) _⟩

/-- The coefficient of `θ` of a test array is a test array. -/
theorem IsTestKernel.thetaCoeff {s : Kernel (euclideanBundle n (superDegree deg d)) k}
    (hs : IsTestKernel s) : IsTestKernel (thetaCoeff s) :=
  ⟨hs.1.thetaCoeff, HasCompactSupport.intro hs.2 fun x hx => funext fun α =>
    sum_eq_zero fun j _ => by
      rw [image_eq_zero_of_notMem_tsupport hx]
      exact mul_zero _⟩

/-- The values of a polydifferential operator on a test array, paired with one more field, are
integrable. -/
theorem IsPolyDifferentialOperator.integrable_pairing
    {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {B : MultiOp E k}
    (hB : IsPolyDifferentialOperator B) (om : Matrix (Fin E.size) (Fin E.size) ℝ)
    {s : Kernel E (k + 1)} (hs : IsTestKernel s) :
    Integrable fun x => ∑ a, ∑ b, om a b * applyFirst B s (fun _ => x) (Fin.append ![a] ![b]) := by
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin n) => fun _ : Fin (1 + 1) => x := by fun_prop
  refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
  refine (Continuous.integrable_of_hasCompactSupport ((continuous_pi_iff.1
    (hB.isSmoothKernel_applyFirst hs.1).continuous _).comp hc) ?_).const_mul _
  refine HasCompactSupport.intro (hs.2.image (continuous_apply (0 : Fin (k + 1)))) fun x hx => ?_
  have h0 : s =ᶠ[𝓝 (diagFirst k fun _ => x)] 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun h => hx ⟨_, h, by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) (0 : Fin (k + 1)) <;> simp [diagFirst]⟩
  have h := (hB.applyFirst_congr_nhds hs.1 isSmoothKernel_zero h0).eq_of_nhds
  have h1 := hB.applyFirst_smul (l := 1) 0 (isSmoothKernel_zero (E := E))
  rw [zero_smul, zero_smul] at h1
  rw [comp_apply, h, h1]
  rfl

/-- **With the variable an invariant pairing stays invariant.** -/
theorem isSymmetric_pairingFunctional_superOp {P R : MultiOp (euclideanBundle n deg) k}
    (hd : d = 1 ∨ d = -1) (hP : IsInsertion e P) (hP' : IsPolyDifferentialOperator P)
    (hR : IsPolyDifferentialOperator R)
    (hPs : IsSymmetric (pairingFunctional volume (fun _ => om) P))
    (hRs : IsSymmetric (pairingFunctional volume (fun _ => om) R)) :
    IsSymmetric (pairingFunctional volume (fun _ => thetaPairing deg om)
      (superOp (d := d) e P R)) := by
  have h : ∀ s : Kernel (euclideanBundle n (superDegree deg d)) (k + 1), IsTestKernel s →
      pairingFunctional volume (fun _ => thetaPairing deg om) (superOp e P R) s =
        (-1 : ℝ) ^ e * pairingFunctional volume (fun _ => om) P (thetaCoeff s) +
          pairingFunctional volume (fun _ => om) R (constCoeff s) := fun s hs => by
    rw [pairingFunctional, pairingFunctional, pairingFunctional, ← integral_const_mul,
      ← integral_add ((hP'.integrable_pairing om hs.thetaCoeff).const_mul _)
        (hR.integrable_pairing om hs.constCoeff)]
    refine integral_congr_ae (.of_forall fun x => (sum_thetaPairing _ _).trans ?_)
    simp only [thetaCoeff_applyFirst hP hs.1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      sum_add_distrib, mul_sum, mul_left_comm]
  intro π s hs
  rw [h _ (FurtherNotions.ClassicalObservables.isTestKernel_reindex π hs), h _ hs,
    thetaCoeff_reindex hd, constCoeff_reindex, hPs π _ hs.thetaCoeff, hRs π _ hs.constCoeff]

/-- The sum of the derivatives in the places is the derivative along the diagonal. -/
theorem sum_slotDeriv_diagonal {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {s : Kernel E k}
    (hs : IsSmoothKernel s) (v x : EuclideanSpace ℝ (Fin n)) (α : Fin k → Fin E.size) :
    ∑ j, slotDeriv j v s (fun _ => x) α = fderiv ℝ (fun x => s (fun _ => x) α) x v := by
  let P : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin k → EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ _
  have h : HasFDerivAt (fun x => s (P x) α) _ x :=
    ((contDiff_pi.1 (isSmoothKernel_iff_contDiff.1 hs) α).differentiable (by simp)
      (P x)).hasFDerivAt.comp x P.hasFDerivAt
  have hf : fderiv ℝ (fun x => s (fun _ => x) α) x v = fderiv ℝ (fun y => s y α) (P x) (P v) :=
    congrArg (· v) h.fderiv
  rw [hf, ← hs.fderiv_apply, ← univ_sum_single (P v), map_sum, Finset.sum_apply]
  rfl

/-- **A derivative is invariant** for a graded antisymmetric constant pairing. -/
theorem isSymmetric_pairingFunctional_partialFamily
    (hom : ∀ a b, om b a = -((-1 : ℝ) ^ (deg a * deg b) * om a b))
    (v : EuclideanSpace ℝ (Fin n)) : ∀ k, IsSymmetric (pairingFunctional volume (fun _ => om)
      (partialFamily v k : MultiOp (euclideanBundle n deg) k))
  | 1 => fun π s hs => by
    rcases (by revert π; decide : π = 1 ∨ π = Equiv.swap 0 1) with rfl | rfl
    · rw [reindex_one]
    have hs' := FurtherNotions.ClassicalObservables.isTestKernel_reindex (Equiv.swap 0 1) hs
    have hB := isPolyDifferentialOperator_partialFamily_one (E := euclideanBundle n deg) v
    rw [← sub_eq_zero, pairingFunctional, pairingFunctional,
      ← integral_sub (hB.integrable_pairing om hs') (hB.integrable_pairing om hs)]
    let D : Fin (1 + 1) → Kernel (euclideanBundle n deg) (1 + 1) := fun j => slotDeriv j v s
    have hswap : ∀ (a b : Fin N) x, applyFirst (partialFamily v 1) (reindex (Equiv.swap 0 1) s)
        (fun _ => x) (Fin.append ![a] ![b]) =
          (-1 : ℝ) ^ (deg a * deg b) * D (Fin.natAdd 1 0) (fun _ => x) (Fin.append ![b] ![a]) :=
      fun a b x => by
        have h1 : (Fin.append ![a] ![b] : Fin (1 + 1) → Fin N) ∘ Equiv.swap 0 1 =
            Fin.append ![b] ![a] := funext fun i => by fin_cases i <;> rfl
        have h2 : koszulSign (E := euclideanBundle n deg) (Equiv.swap (0 : Fin (1 + 1)) 1)
            (Fin.append ![a] ![b]) = (-1 : ℝ) ^ (deg a * deg b) := by
          rw [mul_comm]
          simp [koszulSign]
          rfl
        rw [applyFirst_partialFamily_one v hs'.1, slotDeriv_reindex v hs.1, reindex, h1, h2]
        rfl
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x =>
      ∑ a, ∑ b, om a b * s (fun _ => x) (Fin.append ![a] ![b])
    have hs0 : ∀ α, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin n) => s (fun _ => x) α := fun α =>
      (contDiff_pi.1 (isSmoothKernel_iff_contDiff.1 hs.1) α).comp
        (contDiff_pi.2 fun _ => contDiff_id)
    have hg : ContDiff ℝ ∞ g := ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
      contDiff_const.mul (hs0 _)
    have hgc : HasCompactSupport g := HasCompactSupport.intro
      (hs.2.image (continuous_apply (0 : Fin (1 + 1)))) fun x hx => sum_eq_zero fun a _ =>
        sum_eq_zero fun b _ => by
          rw [image_eq_zero_of_notMem_tsupport fun h => hx ⟨_, h, rfl⟩]
          exact mul_zero _
    refine (integral_congr_ae (.of_forall fun x => ?_)).trans
      ((integral_neg _).trans (neg_eq_zero.2
        (AngularForm.integral_fderiv_apply_eq_zero (hg.of_le (by simp)) hgc v)))
    have hd : fderiv ℝ g x v = ∑ a, ∑ b, om a b *
        ∑ j, D j (fun _ => x) (Fin.append ![a] ![b]) := by
      have h := HasFDerivAt.fun_sum fun a (_ : a ∈ (univ : Finset (Fin N))) =>
        HasFDerivAt.fun_sum fun b (_ : b ∈ (univ : Finset (Fin N))) =>
          (((hs0 (Fin.append ![a] ![b])).differentiable (by simp) x).hasFDerivAt).const_mul (om a b)
      have hD : ∀ α, ∑ j, D j (fun _ => x) α = fderiv ℝ (fun x => s (fun _ => x) α) x v :=
        sum_slotDeriv_diagonal hs.1 v x
      simp only [hD]
      refine (congrArg (· v) h.fderiv).trans ?_
      simp
    have hsum : ∑ a, ∑ b, om a b * ((-1 : ℝ) ^ (deg a * deg b) *
        D (Fin.natAdd 1 0) (fun _ => x) (Fin.append ![b] ![a])) =
          -∑ a, ∑ b, om a b * D (Fin.natAdd 1 0) (fun _ => x) (Fin.append ![a] ![b]) := by
      rw [sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun b _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun a _ => by rw [hom a b]; ring
    simp only [hswap, hsum, hd, applyFirst_partialFamily_one v hs.1, Fin.sum_univ_add,
      Fin.sum_univ_one, mul_add, sum_add_distrib]
    ring
  | 0 | k + 2 => fun π s _ => by
    simp [pairingFunctional, partialFamily, applyFirst]

end BVTheory
