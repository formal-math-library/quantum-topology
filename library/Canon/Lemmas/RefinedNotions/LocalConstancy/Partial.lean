/-
Infinitesimal translations of classical observables on Euclidean space.
-/
import Canon.Lemmas.FieldTheory.BV.CESquare
import Canon.Lemmas.FieldTheory.LocalConstancy.CELeading
import Canon.Lemmas.FurtherNotions.BV.PolyDifferential

/-!
# Infinitesimal translations of observables on Euclidean space

On a trivial bundle the derivative of a field in a direction is an operator of degree zero with one
argument.  Its coderivation acts on an observable by the derivative of the arrays in which all
points move.

## Main definitions

* `BVTheory.partialFamily v`: the derivative in the direction `v`, as a family of operators.

## Main results

* `BVTheory.isInsertion_partialFamily`: the derivative is an insertion.
* `BVTheory.coderivation_partialFamily`: its action on observables.
-/

open scoped Manifold ContDiff Topology
open Finset FurtherNotions.PolyDifferential

noncomputable section

namespace BVTheory

variable {n k : ℕ}

/-- Where the projector is the identity, all arrays are sections of the external power. -/
theorem projectKernel_of_proj_eq_one {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {E : FieldBundle n M} (hE : ∀ x, E.proj x = 1)
    (s : Kernel E k) : E.projectKernel s = s := by
  classical
  funext x α
  simp only [FieldBundle.projectKernel, hE, Matrix.one_apply]
  rw [Finset.sum_eq_single α (fun β _ hβ => ?_) fun h => absurd (Finset.mem_univ α) h]
  · simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi.symm), zero_mul]

/-- Where the projector is the identity, all maps are fields. -/
theorem projectField_of_proj_eq_one {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {E : FieldBundle n M} (hE : ∀ x, E.proj x = 1)
    (u : M → Fin E.size → ℝ) : E.projectField u = u :=
  funext fun x => by rw [FieldBundle.projectField, hE, Matrix.one_mulVec]

variable {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} (v : EuclideanSpace ℝ (Fin n))

/-- The components of the derivative of a smooth array are the derivatives of its components. -/
theorem IsSmoothKernel.fderiv_apply {s : Kernel E k} (hs : IsSmoothKernel s)
    (y w : Fin k → EuclideanSpace ℝ (Fin n)) (α : Fin k → Fin E.size) :
    fderiv ℝ s y w α = fderiv ℝ (fun z => s z α) y w := by
  rw [_root_.fderiv_apply ((isSmoothKernel_iff_contDiff.1 hs).differentiable (by simp) y) α]
  rfl

/-- The derivative of a field in the direction `v`, as a family of operators of which only the one
with one argument is not zero. -/
def partialFamily : (k : ℕ) → MultiOp E k
  | 1 => fun s x a => slotDeriv 0 v s (fun _ => x) fun _ => a
  | _ => 0

theorem isPolyDifferentialOperator_partialFamily_one :
    IsPolyDifferentialOperator (partialFamily v 1 : MultiOp E 1) :=
  isPolyDifferentialOperator_of_linear (isDiffOpOfOrder_slotDeriv 0 v)
    (LinearMap.funLeft ℝ ℝ fun a _ => a)

/-- **The derivative is an insertion of degree zero.** -/
theorem isInsertion_partialFamily (hE : ∀ x, E.proj x = 1) :
    ∀ k, IsInsertion 0 (partialFamily v k : MultiOp E k)
  | 0 => isInsertion_zero 0 0
  | 1 => (isPolyDifferentialOperator_partialFamily_one v).isInsertion
      (fun s _ => by rw [projectKernel_of_proj_eq_one hE])
      (fun s hs x a h => by
        show fderiv ℝ s (fun _ => x) (Pi.single 0 v) (fun _ => a) = 0
        rw [hs.fderiv_apply, show (fun z => s z fun _ => a) = fun _ => 0 from funext fun z =>
          h z _ (by simp [FieldBundle.wordDegree])]
        simp)
      (fun s _ => projectField_of_proj_eq_one hE _)
      fun π s _ => by
        obtain rfl : π = 1 := Subsingleton.elim _ _
        rw [reindex_one]
  | k + 2 => isInsertion_zero 0 (k + 2)

/-- The derivative in one place as a derivative along a line. -/
theorem slotDeriv_eq_deriv {s : Kernel E k} (hs : IsSmoothKernel s) (j : Fin k)
    (y : Fin k → EuclideanSpace ℝ (Fin n)) (α : Fin k → Fin E.size) :
    slotDeriv j v s y α =
      deriv (fun t : ℝ => s (y + t • (Pi.single j v : Fin k → EuclideanSpace ℝ (Fin n))) α) 0 := by
  rw [slotDeriv, hs.fderiv_apply]
  exact ((contDiff_pi.1 (isSmoothKernel_iff_contDiff.1 hs) α).differentiable (by simp)
    y).lineDeriv_eq_fderiv.symm

/-- The derivative in the first place. -/
theorem applyFirst_partialFamily_one {s : Kernel E (1 + k)} (hs : IsSmoothKernel s) :
    applyFirst (partialFamily v 1) s = slotDeriv (Fin.castAdd k 0) v s := by
  funext y γ
  rw [applyFirst_eq, slotDeriv_eq_deriv v hs]
  refine (slotDeriv_eq_deriv v (hs.firstSlice _ _) 0 _ _).trans ?_
  refine congrArg (fun f => deriv f 0) (funext fun t => congrArg₂ s ?_ ?_)
  · funext i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · obtain rfl := Subsingleton.elim a 0
      simp
    · simp [Fin.ext_iff]
  · funext i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · obtain rfl := Subsingleton.elim a 0
      simp
    · simp

/-- The derivative in one place of an array with its places permuted. -/
theorem slotDeriv_reindex {s : Kernel E k} (hs : IsSmoothKernel s) (π : Equiv.Perm (Fin k))
    (j : Fin k) : slotDeriv j v (reindex π s) = reindex π (slotDeriv (π.symm j) v s) := by
  funext y γ
  rw [slotDeriv_eq_deriv v (hs.reindex π), reindex, slotDeriv_eq_deriv v hs,
    ← deriv_const_mul_field]
  refine congrArg (fun f => deriv f 0) (funext fun t => ?_)
  refine congrArg (fun z => koszulSign π γ * s z (γ ∘ π)) (funext fun i => ?_)
  simp [Pi.single_apply, Equiv.eq_symm_apply]

/-- The derivative in one place keeps smoothness. -/
theorem IsSmoothKernel.slotDeriv {s : Kernel E k} (hs : IsSmoothKernel s) (j : Fin k) :
    IsSmoothKernel (slotDeriv j v s) :=
  (isDiffOpOfOrder_slotDeriv j v).contMDiff_apply s hs

/-- **Infinitesimal translations of observables**: the coderivation of the derivative in the
direction `v` evaluates an observable on the derivative of the array in which all points move in
this direction. -/
theorem coderivation_partialFamily {U : Set (EuclideanSpace ℝ (Fin n))} {d : ℤ} {O : Jet E}
    (hO : IsClassicalObservable U d O) {s : Kernel E k} (hs : IsSmoothKernel s) :
    coderivation 0 (partialFamily v) O k s = O k fun y => fderiv ℝ s y fun _ => v := by
  have hd := hO.isDistribution k
  have hc := (hO.hasCompactSupportIn k).isCompact_distSupport
  have hsum : (fun y => fderiv ℝ s y fun _ => v) = ∑ j, slotDeriv j v s := by
    funext y
    rw [Finset.sum_apply]
    simp only [FurtherNotions.PolyDifferential.slotDeriv]
    rw [← map_sum, Finset.univ_sum_single]
  rw [hsum, hd.map_sum hc _ fun j _ => hs.slotDeriv v j, coderivation_apply _ _ hs]
  have hzero : ∀ {a b : ℕ} (h : a + b = k), a ≠ 1 → ∀ π : Equiv.Perm (Fin (a + b)),
      O (1 + b) (coderivationArray 0 (partialFamily v a) h π s) = 0 := fun {a b} h ha π => by
    have e : coderivationArray 0 (partialFamily v a) h π s = 0 := by
      rw [coderivationArray, show (partialFamily v a : MultiOp E a) = 0 by
        rcases a with _ | _ | a
        exacts [rfl, absurd rfl ha, rfl]]
      rfl
    rw [e, (hO.isDistribution _).map_zero]
  obtain rfl | ⟨l, rfl⟩ : k = 0 ∨ ∃ l, k = 1 + l := by
    rcases k with _ | l
    exacts [Or.inl rfl, Or.inr ⟨l, Nat.add_comm l 1⟩]
  · refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ => hzero _ ?_ π
    have := Finset.mem_antidiagonal.mp p.2
    omega
  · rw [Finset.sum_eq_single ⟨(1, l), Finset.mem_antidiagonal.2 rfl⟩ (fun p _ hp => ?_)
      (fun hnot => absurd (Finset.mem_univ _) hnot)]
    · have hf : ∀ π : Equiv.Perm (Fin (1 + l)),
          O (1 + l) (coderivationArray 0 (partialFamily v 1) rfl π s) =
            O (1 + l) (slotDeriv (π.symm (Fin.castAdd l 0)) v s) := fun π => by
        rw [coderivationArray, castKernel_rfl, show degreeTwist 0 s = s from
          funext fun x => funext fun α => by simp [degreeTwist],
          applyFirst_partialFamily_one v (hs.reindex π), slotDeriv_reindex v hs]
        exact (hO.isSymmetric _).apply_reindex hd hc π (hs.slotDeriv v _)
      simp only [hf]
      exact sum_shuffles_symm_apply fun j => O (1 + l) (slotDeriv j v s)
    · obtain ⟨⟨a, b⟩, hab⟩ := p
      refine Finset.sum_eq_zero fun π _ =>
        hzero _ (fun ha : a = 1 => hp (Subtype.ext (Prod.ext ha ?_))) π
      have := Finset.mem_antidiagonal.mp hab
      show b = l
      omega

end BVTheory
