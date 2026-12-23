/-
The translations of a classical theory extended to one more coordinate.
-/
import Canon.Lemmas.RefinedNotions.LocalConstancy.LineTheory

/-!
# Translations and one more coordinate

The theory on `ℝⁿ⁺¹` over a translation invariant theory on `ℝⁿ` is translation invariant.  When the
translations of the theory on `ℝⁿ` are homotopic to zero by operators, those on `ℝⁿ⁺¹` are: in the
directions of `ℝⁿ` by the same operators, and in the direction of the last coordinate by the
derivative `∂/∂θ`.

## Main definitions

* `BVTheory.LInfinityTheory.ContractsTranslations`: operators by which translations are homotopic to
  zero.

## Main results

* `BVTheory.LInfinityTheory.IsTranslationInvariant.isTranslationInvariant_lineTheory`
* `BVTheory.LInfinityTheory.ContractsTranslations.exists_lineTheory`
-/

open scoped Manifold ContDiff Topology
open Function Finset MeasureTheory
open FurtherTheory.BVExamples (euclideanBundle)
open FurtherNotions.PolyDifferential (slotDeriv)

noncomputable section

namespace BVTheory

theorem joinPoint_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    joinPoint (-x) (-t) = -joinPoint x t := by
  ext i
  induction i using Fin.lastCases <;> simp [joinPoint]

section Translate

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}

/-- Derivatives commute with translations. -/
theorem partialFamily_translateKernel (w v : EuclideanSpace ℝ (Fin n)) (k : ℕ) (s : Kernel E k)
    (y : EuclideanSpace ℝ (Fin n)) :
    partialFamily w k (translateKernel v s) y = partialFamily w k s (y + v) := by
  rcases eq_or_ne k 1 with rfl | hk
  · have h := fderiv_comp_add_right (𝕜 := ℝ) (f := s) (x := fun _ => y) fun _ => v
    exact funext fun a => congrFun (congrArg (fun f => f (Pi.single 0 w)) h) fun _ => a
  · rw [partialFamily_of_ne w hk]
    rfl

/-- Operators in every level commute with translations if they do so before. -/
theorem fibreOp_translateKernel {B : MultiOp E k} (hB : ∀ v s, IsSmoothKernel s →
    ∀ y, B (translateKernel v s) y = B s (y + v)) (v : EuclideanSpace ℝ (Fin (n + 1)))
    {s : Kernel (euclideanBundle (n + 1) E.degree) k} (hs : IsSmoothKernel s)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    fibreOp B (translateKernel v s) y = fibreOp B s (y + v) := by
  have h : (levelKernel (fun _ => y (Fin.last n)) (translateKernel v s) : Kernel E k) =
      translateKernel (initPoint v) (levelKernel (fun _ => (y + v) (Fin.last n)) s) :=
    funext fun x => congrArg s (funext fun i => by
      simpa using (joinPoint_add_smul (x i) (initPoint v) (y (Fin.last n)) (v (Fin.last n)) 1).symm)
  rw [fibreOp, h, hB _ _ (hs.levelKernel _)]
  rfl

/-- Operators with the variable commute with translations if they do so before. -/
theorem superOp_translateKernel {N : ℕ} {deg : Fin N → ℤ} {d e : ℤ}
    {B R : MultiOp (euclideanBundle n deg) k}
    (hB : ∀ v s, IsSmoothKernel s → ∀ y, B (translateKernel v s) y = B s (y + v))
    (hR : ∀ v s, IsSmoothKernel s → ∀ y, R (translateKernel v s) y = R s (y + v))
    (v : EuclideanSpace ℝ (Fin n)) {s : Kernel (euclideanBundle n (superDegree deg d)) k}
    (hs : IsSmoothKernel s) (y : EuclideanSpace ℝ (Fin n)) :
    superOp e B R (translateKernel v s) y = superOp e B R s (y + v) := by
  rw [superOp, superOp, ← hB v _ hs.constCoeff, ← hB v _ hs.thetaCoeff, ← hR v _ hs.constCoeff]
  rfl

end Translate

namespace LInfinityTheory

variable {n : ℕ} {T : LInfinityTheory n (EuclideanSpace ℝ (Fin n))}

/-- **The theory on `ℝⁿ⁺¹` is translation invariant.** -/
theorem IsTranslationInvariant.isTranslationInvariant_lineTheory (hT : T.IsTranslationInvariant) :
    hT.lineTheory.IsTranslationInvariant where
  proj_eq _ := rfl
  density_eq := rfl
  pairing_eq := rfl
  bracket_translateKernel v k _ hs := superOp_translateKernel
    (fun v _ hs => superOp_translateKernel
      (fun v _ hs => fibreOp_translateKernel (fun v => hT.bracket_translateKernel v k) v hs)
      (fun _ _ _ _ => rfl) v hs)
    (fun v s _ => partialFamily_translateKernel _ v k s) v hs
  isFirstOrderExact := hT.isFirstOrderExact.superOp_fibreOp (by norm_num)

/-- The operators `P i` of degree `-1` graded commute, and their commutators with the brackets are
the derivatives along the axes. -/
structure ContractsTranslations (T : LInfinityTheory n (EuclideanSpace ℝ (Fin n)))
    (P : Fin n → (k : ℕ) → MultiOp T.bundle k) : Prop where
  /-- The operators have degree `-1`. -/
  isInsertion : ∀ i k, IsInsertion (-1) (P i k)
  /-- The operators are polydifferential. -/
  isPolyDifferentialOperator : ∀ i k, IsPolyDifferentialOperator (P i k)
  /-- The operators anticommute. -/
  anticomm : ∀ i j q s, IsSmoothKernel s →
    compositeFamily (P i) (P j) q s + compositeFamily (P j) (P i) q s = 0
  /-- The commutators with the brackets are the derivatives. -/
  bracket : ∀ i q s, IsSmoothKernel s →
    compositeFamily T.bracket (P i) q s + compositeFamily (P i) T.bracket q s =
      -partialFamily (EuclideanSpace.single i 1) q s

/-- **The translations of `ℝⁿ⁺¹`** are homotopic to zero by operators if those of `ℝⁿ` are. -/
theorem ContractsTranslations.exists_lineTheory {P : Fin n → (k : ℕ) → MultiOp T.bundle k}
    (hP : T.ContractsTranslations P) (hT : T.IsTranslationInvariant) :
    ∃ P', hT.lineTheory.ContractsTranslations P' := by
  let E := euclideanBundle (n + 1) (superDegree (superDegree T.bundle.degree (-1)) 1)
  let P' : Fin (n + 1) → (k : ℕ) → MultiOp E k :=
    Fin.snoc (α := fun _ => (k : ℕ) → MultiOp E k) (fun i => lineOp (-1) 0 (P i)) oddDerivative
  have hlast : P' (Fin.last n) = oddDerivative := Fin.snoc_last _ _
  have hcast : ∀ i : Fin n, P' i.castSucc = lineOp (-1) 0 (P i) := fun i => Fin.snoc_castSucc _ _ _
  refine ⟨P', fun i => ?_, fun i => ?_, fun i j q s hs => ?_, fun i q s hs => ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      rw [hlast]
      exact isInsertion_oddDerivative
    | cast i =>
      rw [hcast]
      exact isInsertion_lineOp (.inr rfl) (hP.isInsertion i) (hP.isPolyDifferentialOperator i)
  · induction i using Fin.lastCases with
    | last =>
      rw [hlast]
      exact isPolyDifferentialOperator_oddDerivative
    | cast i =>
      rw [hcast]
      exact isPolyDifferentialOperator_lineOp (hP.isPolyDifferentialOperator i)
  · have h2 : ∀ i, compositeFamily (lineOp (-1) 0 (P i)) oddDerivative q s +
        compositeFamily oddDerivative (lineOp (-1) 0 (P i)) q s = 0 := fun i => by
      rw [compositeFamily_lineOp_oddDerivative (by decide) (hP.isInsertion i)
        (hP.isPolyDifferentialOperator i) q hs, joinPoint_zero_zero, partialFamily_zero]
      rfl
    induction i using Fin.lastCases with
    | last =>
      rw [hlast]
      induction j using Fin.lastCases with
      | last =>
        rw [hlast]
        exact (congrArg₂ (· + ·) (compositeFamily_oddDerivative_self q s)
          (compositeFamily_oddDerivative_self q s)).trans (add_zero 0)
      | cast j =>
        rw [hcast]
        exact (add_comm _ _).trans (h2 j)
    | cast i =>
      rw [hcast]
      induction j using Fin.lastCases with
      | last =>
        rw [hlast]
        exact h2 i
      | cast j =>
        rw [hcast]
        exact (compositeFamily_lineOp_add (by decide) (by decide) (hP.isInsertion i)
          (hP.isInsertion j) (hP.isPolyDifferentialOperator i) (hP.isPolyDifferentialOperator j) q
            hs).trans (superOp_eq_zero_of_forall (fun w hw => superOp_eq_zero_of_forall
              (fun v hv => funext fun y => congrFun (hP.anticomm i j q _ (hv.levelKernel _)) _) hw)
                hs)
  · induction i using Fin.lastCases with
    | last =>
      rw [hlast]
      refine (compositeFamily_lineOp_oddDerivative odd_one T.isInsertion_bracket
        T.isPolyDifferentialOperator q hs).trans ?_
      rw [← joinPoint_zero_one, ← partialFamily_neg, ← joinPoint_neg, neg_zero]
      rfl
    | cast i =>
      rw [hcast]
      refine (compositeFamily_lineOp_add odd_one (by decide) T.isInsertion_bracket
        (hP.isInsertion i) T.isPolyDifferentialOperator (hP.isPolyDifferentialOperator i) q
          hs).trans ?_
      have hfibre : ∀ v : Kernel (euclideanBundle (n + 1) T.bundle.degree) q, IsSmoothKernel v →
          fibreOp (fun v => compositeFamily T.bracket (P i) q v +
            compositeFamily (P i) T.bracket q v) v =
              partialFamily (joinPoint (-EuclideanSpace.single i 1) 0) q v := fun v hv => by
        rw [← fibreOp_partialFamily _ q hv]
        exact funext fun y => congrFun ((hP.bracket i q _ (hv.levelKernel _)).trans
          (partialFamily_neg _ q _).symm) _
      refine (superOp_congr (fun w hw => (superOp_congr hfibre hw).trans
        (superOp_partialFamily _ q hw)) hs).trans ((superOp_partialFamily _ q hs).trans ?_)
      rw [← joinPoint_single, ← partialFamily_neg, ← joinPoint_neg, neg_zero]
      rfl

end LInfinityTheory

end BVTheory
