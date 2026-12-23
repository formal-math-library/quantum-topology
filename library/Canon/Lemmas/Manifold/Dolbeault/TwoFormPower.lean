/-
Laws of the powers of a form of type `(2, 0)`.
-/
import Canon.Manifold.TwoFormPower
import Canon.Lemmas.Manifold.Dolbeault.Ring

/-!
# Powers of a form of type `(2, 0)`

* `Manifold.twoFormPower_add`: the power of a sum of exponents is the product of the powers.
* `Manifold.twoFormPower_eq_zero_of_finrank_lt`: the powers of degree above the complex dimension
  vanish.
-/

open scoped Manifold ContDiff
open Complex (I)

set_option maxSynthPendingDepth 3

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] (σ : (x : X) → TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ)

/-- The conjugate of an iterated product of a complex bilinear form is of type `(0, 2 j)`. -/
theorem isAntilinearForm_conj_iterate (s : E [⋀^Fin 2]→L[ℂ] ℂ)
    (P : (j : ℕ) → E [⋀^Fin (2 * j)]→L[ℝ] ℂ)
    (hP : ∀ j, P (j + 1) = wedgeAt (P j) (s.restrictScalars ℝ)) (j : ℕ) :
    IsAntilinearForm ((Complex.conjCLE.toContinuousLinearMap).compContinuousAlternatingMap
      (P j)) := by
  induction j with
  | zero => exact fun v i => i.elim0
  | succ j ih =>
    have hs : IsAntilinearForm ((Complex.conjCLE.toContinuousLinearMap).compContinuousAlternatingMap
        (s.restrictScalars ℝ)) := fun v i => by
      show Complex.conjCLE (s (Function.update v i (I • v i))) = -(I • Complex.conjCLE (s v))
      rw [s.map_update_smul, Function.update_eq_self]
      simp
    have e : Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap
        (wedgeAt (P j) (s.restrictScalars ℝ)) =
          wedgeAt (Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap (P j))
            (Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap
              (s.restrictScalars ℝ)) := by
      ext v
      simp [wedgeAt_apply, map_sum, Complex.conj_ofNat]
    rw [hP, e]
    exact ih.wedgeAt hs

/-- The powers of degree above the complex dimension vanish. -/
theorem twoFormPower_eq_zero_of_finrank_lt [FiniteDimensional ℂ E] {j : ℕ}
    (hj : Module.finrank ℂ E < 2 * j) : twoFormPower σ j = 0 := by
  funext x
  refine ContinuousAlternatingMap.ext (M := E) fun v => ?_
  have h := (isAntilinearForm_conj_iterate (show E [⋀^Fin 2]→L[ℂ] ℂ from σ x)
    (fun j => twoFormPower σ j x) (fun _ => rfl) j).eq_zero_of_finrank_lt hj
  exact star_eq_zero.1 (DFunLike.congr_fun h v)

/-- The iterated products of a form add their exponents. -/
theorem wedgeAt_iterate_add (a : E [⋀^Fin 2]→L[ℝ] ℂ) (P : (j : ℕ) → E [⋀^Fin (2 * j)]→L[ℝ] ℂ)
    (h0 : P 0 = ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1)
    (hP : ∀ j, P (j + 1) = wedgeAt (P j) a) (j k : ℕ) (v : Fin (2 * (j + k)) → E) :
    wedgeAt (P j) (P k) (v ∘ ⇑(finCongr (Nat.mul_add 2 j k).symm)) = P (j + k) v := by
  induction k with
  | zero =>
    rw [wedgeAt_comm, h0]
    simp only [Nat.mul_zero, pow_zero, one_mul]
    exact wedgeAt_one_left _ v
  | succ k ih =>
    have key : ∀ {p p' r : ℕ} (h : p' = p) (A : E [⋀^Fin p]→L[ℝ] ℂ) (A' : E [⋀^Fin p']→L[ℝ] ℂ)
        (_ : ∀ u, A' (u ∘ ⇑(finCongr h)) = A u) (B : E [⋀^Fin r]→L[ℝ] ℂ) (w : Fin (p + r) → E),
        wedgeAt A B w = wedgeAt A' B (w ∘ ⇑(finCongr (congrArg (· + r) h))) := by
      intro p p' r h A A' hA B w
      subst h
      obtain rfl : A = A' := ContinuousAlternatingMap.ext fun u => (hA u).symm
      rfl
    show _ = P (j + k + 1) v
    rw [hP (j + k), hP k]
    refine Eq.trans ?_ (key (Nat.mul_add 2 j k).symm _ _ ih a v).symm
    rw [wedgeAt_assoc]
    rfl

/-- `σ ^ j ∧ σ ^ k = σ ^ (j + k)`. -/
theorem twoFormPower_add (j k : ℕ) :
    castDegree (Nat.mul_add 2 j k).symm (wedgeForms (twoFormPower σ j) (twoFormPower σ k)) =
      twoFormPower σ (j + k) := by
  rw [castDegree_eq_iff]
  exact fun x v => wedgeAt_iterate_add (E := E)
    ((show E [⋀^Fin 2]→L[ℂ] ℂ from σ x).restrictScalars ℝ)
    (fun j => twoFormPower σ j x) rfl (fun _ => rfl) j k v

end Manifold
