/-
The observables of a theory on `ℝⁿ` as a retract of those of the theory on `ℝⁿ⁺¹`.
-/
import Canon.Lemmas.FieldTheory.BV.ObservableAlgebra
import Canon.Lemmas.RefinedNotions.LocalConstancy.LineTheory
import Canon.Lemmas.RefinedNotions.LocalConstancy.Retract

/-!
# Local constancy and one more coordinate

The coefficient of `1` of a field with values in `Λ[ε, θ]`, restricted to the slice `t = 0`, is a
field on `ℝⁿ`, and a field on `ℝⁿ` is a field on `ℝⁿ⁺¹` that does not depend on `t`.  Both maps are
compatible with the brackets, so that the observables on `ℝⁿ` are a retract of those on `ℝⁿ⁺¹`.

## Main results

* `BVTheory.LInfinityTheory.IsTranslationInvariant.not_isLocallyConstantOnBalls_lineTheory`: if the
  observables on `ℝⁿ` are not locally constant on balls, those on `ℝⁿ⁺¹` are not either.
-/

open scoped Manifold ContDiff
open Finset
open FurtherTheory.BVExamples (euclideanBundle)

noncomputable section

namespace BVTheory

variable {m n k : ℕ}

section Letters

variable {E : FieldBundle m (EuclideanSpace ℝ (Fin m))}
  {E' : FieldBundle n (EuclideanSpace ℝ (Fin n))} {ι : Fin E.size → Fin E'.size}

/-- The matrix that takes the components with given numbers. -/
def letterMatrix {N N' : ℕ} (ι : Fin N → Fin N') : Matrix (Fin N) (Fin N') ℝ :=
  Matrix.of fun a b => if b = ι a then 1 else 0

/-- The pull-back along a map of points and the components with given numbers. -/
theorem pullKernel_letterMatrix (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (s : Kernel E' k) :
    (pullKernel f (letterMatrix ι) s : Kernel E k) = fun x α => s (f ∘ x) (ι ∘ α) := by
  funext x α
  rw [pullKernel, sum_eq_single (ι ∘ α) (fun β _ hβ => ?_) fun h => absurd (mem_univ _) h]
  · simp [letterMatrix]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ
    rw [prod_eq_zero (mem_univ i) (if_neg hi), zero_mul]

variable (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (s : Kernel E k)
  (y : Fin k → EuclideanSpace ℝ (Fin n))

/-- The pull-back along a map of points, with zero as the further components. -/
theorem pullKernel_transpose_comp (hι : Function.Injective ι) (α : Fin k → Fin E.size) :
    (pullKernel g (letterMatrix ι).transpose s : Kernel E' k) y (ι ∘ α) = s (g ∘ y) α := by
  rw [pullKernel, sum_eq_single α (fun β _ hβ => ?_) fun h => absurd (mem_univ _) h]
  · simp [letterMatrix]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ
    rw [prod_eq_zero (mem_univ i) (if_neg fun h => hi (hι h).symm), zero_mul]

/-- The further components are zero. -/
theorem pullKernel_transpose_eq_zero {α : Fin k → Fin E'.size} {i : Fin k}
    (hi : α i ∉ Set.range ι) :
    (pullKernel g (letterMatrix ι).transpose s : Kernel E' k) y α = 0 :=
  sum_eq_zero fun β _ => by
    rw [prod_eq_zero (mem_univ i) (if_neg fun h => hi ⟨_, h.symm⟩), zero_mul]

end Letters

/-- The derivative in the last coordinate of a field that does not depend on it. -/
theorem partialFamily_comp_initPoint {N : ℕ} {deg : Fin N → ℤ} (r : ℝ)
    {s : Kernel (euclideanBundle n deg) k} (hs : IsSmoothKernel s) :
    partialFamily (E := euclideanBundle (n + 1) deg) (joinPoint 0 r) k
      (fun x => s (initPoint ∘ x)) = 0 := by
  have hs' : IsSmoothKernel (E := euclideanBundle (n + 1) deg) fun x => s (initPoint ∘ x) :=
    isSmoothKernel_iff_contDiff.2 ((isSmoothKernel_iff_contDiff.1 hs).comp
      (contDiff_pi.2 fun i => contDiff_initPoint.comp (contDiff_apply ℝ _ i)))
  match k with
  | 0 => rfl
  | 1 =>
    funext y a
    refine (slotDeriv_eq_deriv (joinPoint 0 r) hs' 0 _ _).trans
      (Eq.trans (congrArg (fun f => deriv f 0) (funext fun t => ?_))
        (deriv_const 0 (s (fun _ => initPoint y) fun _ => a)))
    refine congrArg (fun z => s z _) (funext fun i => ?_)
    obtain rfl := Subsingleton.elim i 0
    ext j
    simp [initPoint, joinPoint]
  | _ + 2 => rfl

namespace LInfinityTheory.IsTranslationInvariant

variable {T : LInfinityTheory n (EuclideanSpace ℝ (Fin n))} (hT : T.IsTranslationInvariant)

/-- The component without variables. -/
def letter (c : Fin T.bundle.size) : Fin hT.lineTheory.bundle.size :=
  Fin.castAdd (T.bundle.size + T.bundle.size) (Fin.castAdd T.bundle.size c)

/-- **The slice.** -/
theorem pulls_joinPoint :
    T.Pulls hT.lineTheory (fun x => joinPoint x 0) (letterMatrix hT.letter) where
  contMDiff := (contDiff_joinPoint.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  eq_zero a b h := if_neg fun hab => h (by
    subst hab
    exact ((superDegree_castAdd _).trans (superDegree_castAdd _)).symm)
  proj_mul x := by
    rw [hT.proj_eq, Matrix.one_mul]
    exact (Matrix.mul_one _).symm
  bracket_pullKernel k s _ x a := by
    rw [pullKernel_letterMatrix, sum_eq_single (hT.letter a)
      (fun b _ hb => mul_eq_zero_of_left (if_neg hb) _) fun h => absurd (mem_univ _) h]
    refine Eq.trans ?_ (congrArg₂ (· * ·) (if_pos rfl) ((superOp_castAdd _ _ _).trans
      (superOp_castAdd _ _ _))).symm
    rw [one_mul, fibreOp, initPoint_joinPoint, joinPoint_last]
    rfl

theorem letter_injective : Function.Injective hT.letter := fun _ _ h =>
  Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ h)

/-- Letters with a variable are no letters without. -/
theorem notMem_range_letter {c : Fin hT.lineTheory.bundle.size} (hc : T.bundle.size ≤ (c : ℕ)) :
    c ∉ Set.range hT.letter := by
  rintro ⟨a, rfl⟩
  exact absurd a.2 (not_lt.2 hc)

/-- **The projection.** -/
theorem pulls_initPoint :
    hT.lineTheory.Pulls T initPoint (letterMatrix hT.letter).transpose where
  contMDiff := contDiff_initPoint.contMDiff
  eq_zero a b h := if_neg fun hab => h (by
    subst hab
    exact (superDegree_castAdd _).trans (superDegree_castAdd _))
  proj_mul x := by
    rw [hT.proj_eq, Matrix.mul_one]
    exact Matrix.one_mul _
  bracket_pullKernel k s hs y := by
    let w : Kernel (euclideanBundle (n + 1) (superDegree (superDegree T.bundle.degree (-1)) 1)) k :=
      (pullKernel initPoint (letterMatrix hT.letter).transpose s : Kernel hT.lineTheory.bundle k)
    have h00 : constCoeff (constCoeff w) = fun y => s (initPoint ∘ y) := funext fun y =>
      funext fun α => pullKernel_transpose_comp initPoint s y hT.letter_injective α
    have hval : ∀ {N : ℕ} (α : Fin k → Fin N) j, N ≤ (thetaWord α j j : ℕ) := fun α j => by
      rw [thetaWord, Function.update_self]
      exact Nat.le_add_right _ _
    have hθ : thetaCoeff w = 0 := funext fun y => funext fun α => sum_eq_zero fun j _ =>
      mul_eq_zero_of_right _ (pullKernel_transpose_eq_zero initPoint s y (i := j)
        (hT.notMem_range_letter ((Nat.le_add_right _ _).trans (hval α j))))
    have hε : thetaCoeff (constCoeff w) = 0 := funext fun y => funext fun α =>
      sum_eq_zero fun j _ => mul_eq_zero_of_right _
        (pullKernel_transpose_eq_zero initPoint s y (i := j) (hT.notMem_range_letter (hval α j)))
    have hB : T.bracket k 0 = 0 := by
      simpa using (T.isInsertion_bracket k).map_smul 0 (s := 0) contMDiff_const
    have hs' : IsSmoothKernel
        (E := euclideanBundle n (superDegree (superDegree T.bundle.degree (-1)) 1))
          (pullKernel id (letterMatrix hT.letter).transpose s) := hs.pullKernel contMDiff_id
    have hp : partialFamily (joinPoint 0 (-1)) k (constCoeff w) = 0 :=
      partialFamily_comp_initPoint (-1) hs'.constCoeff
    have hzero : ∀ a : Fin hT.lineTheory.bundle.size, T.bundle.size ≤ (a : ℕ) →
        ∑ b, (letterMatrix hT.letter).transpose a b * T.bracket k s (initPoint y) b = 0 :=
      fun a ha => sum_eq_zero fun b _ => mul_eq_zero_of_left
        (if_neg fun h => hT.notMem_range_letter ha ⟨b, h.symm⟩) _
    refine Fin.addCases (fun a => Fin.addCases (fun a => ?const) (fun a => ?eps) a) fun a => ?theta
    case const =>
      refine ((superOp_castAdd w _ _).trans (superOp_castAdd _ _ _)).trans ?_
      have hl : (levelKernel (fun _ => y (Fin.last n)) fun y => s (initPoint ∘ y) :
          Kernel T.bundle k) = s :=
        funext fun x => congrArg s (funext fun i => initPoint_joinPoint _ _)
      rw [h00, fibreOp, hl, sum_eq_single a (fun b _ hb => mul_eq_zero_of_left
        (if_neg fun h => hb (hT.letter_injective h).symm) _) fun h => absurd (mem_univ _) h]
      exact (one_mul _).symm.trans (congrArg (· * _) (if_pos rfl).symm)
    case eps =>
      refine ((superOp_castAdd w _ _).trans (superOp_natAdd _ _ _)).trans
        (Eq.trans ?_ (hzero _ (Nat.le_add_right _ _)).symm)
      rw [hε]
      show (-1 : ℝ) ^ (1 : ℤ) * T.bracket k 0 (initPoint y) a + 0 = 0
      rw [hB]
      simp
    case theta =>
      refine (superOp_natAdd w _ _).trans
        (Eq.trans ?_ (hzero _ ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))).symm)
      have h0 := (isInsertion_superOp (d := -1) (.inr rfl) ((T.isInsertion_bracket k).fibreOp
        (T.isPolyDifferentialOperator k)) (isInsertion_zero _ k)
          (T.isPolyDifferentialOperator k).fibreOp isPolyDifferentialOperator_zero).map_smul 0
            (s := 0) contMDiff_const
      rw [zero_smul, zero_smul] at h0
      rw [hθ, h0, hp]
      simp

/-- **Without local constancy on balls on `ℝⁿ`** there is none on `ℝⁿ⁺¹`. -/
theorem not_isLocallyConstantOnBalls_lineTheory (hn : 0 < n)
    (h : ∀ (F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n)))
      (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle), T.IsObservablesAlgebra F e →
        ¬F.IsLocallyConstantOnBalls)
    {F' : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    {e' : ∀ U p, (F'.obj U).X p →ₗ[ℝ] Jet hT.lineTheory.bundle}
    (hF' : hT.lineTheory.IsObservablesAlgebra F' e') : ¬F'.IsLocallyConstantOnBalls := fun h' => by
  obtain ⟨F, e, hF, -⟩ := T.exists_isAlgebraOfElements_observables
  have hφψ : letterMatrix hT.letter * (letterMatrix hT.letter).transpose = 1 := by
    ext a b
    simp [letterMatrix, Matrix.mul_apply, Matrix.one_apply, hT.letter_injective.eq_iff, eq_comm]
  exact h F e hF (isLocallyConstantOnBalls_of_joinPoint hn hF hF' hT.pulls_joinPoint
    hT.pulls_initPoint hφψ h')

end LInfinityTheory.IsTranslationInvariant

end BVTheory
