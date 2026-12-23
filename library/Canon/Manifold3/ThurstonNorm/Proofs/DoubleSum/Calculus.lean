/-
Differentials of functions on a 3-manifold: bookkeeping.
-/
import Canon.Other.Proofs.Lemmas.Manifold.KeepingFlow

/-!
# Differentials of real functions on a 3-manifold

## Main results

* `Manifold3.DoubleSum.mvfderiv_comp_real`: the chain rule with a function of a number.
* `Manifold3.DoubleSum.surjective_pair_of_vectors`: two vectors that show two differentials
  independent.
* `Manifold3.DoubleSum.exists_pair_vector`, `Manifold3.DoubleSum.exists_triple_vector`: vectors
  read off from independence.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Manifold3.DoubleSum

open Canon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {f g k : N → ℝ} {x : N}

/-- The chain rule with a function of a number. -/
theorem mvfderiv_comp_real {a : ℝ → ℝ} {a' : ℝ} (ha : HasDerivAt a a' (f x))
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y => a (f y)) x v = a' * mvfderiv (𝓡 3) f x v := by
  have h := (ha.hasFDerivAt.hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv
  refine (DFunLike.congr_fun h v :).trans ?_
  show mvfderiv (𝓡 3) f x v * a' = _
  ring

/-- Two functions are independent when a vector moves the first and not the second and some
vector moves the second. -/
theorem surjective_pair_of_vectors (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x) {v w : TangentSpace (𝓡 3) x}
    (hv : mvfderiv (𝓡 3) f x v ≠ 0) (hv0 : mvfderiv (𝓡 3) g x v = 0)
    (hw : mvfderiv (𝓡 3) g x w ≠ 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x) := by
  refine (surjective_mfderiv_pair_iff hf hg).2 fun a b => ?_
  refine ⟨((a - b / mvfderiv (𝓡 3) g x w * mvfderiv (𝓡 3) f x w) / mvfderiv (𝓡 3) f x v) • v +
    (b / mvfderiv (𝓡 3) g x w) • w, ?_, ?_⟩
  · simp only [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
    ring
  · simp only [map_add, map_smul, smul_eq_mul, hv0, div_mul_cancel₀ _ hw]
    ring

/-- A vector with prescribed values of two independent differentials. -/
theorem exists_pair_vector (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x)
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x)) (a b : ℝ) :
    ∃ v, mvfderiv (𝓡 3) f x v = a ∧ mvfderiv (𝓡 3) g x v = b :=
  (surjective_mfderiv_pair_iff hf hg).1 h a b

/-- A vector with prescribed values of three independent differentials. -/
theorem exists_triple_vector (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x) (hk : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k x)
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((f y, g y), k y)) x)) (a b c : ℝ) :
    ∃ v, mvfderiv (𝓡 3) f x v = a ∧ mvfderiv (𝓡 3) g x v = b ∧ mvfderiv (𝓡 3) k x v = c :=
  (surjective_mfderiv_triple_iff hf hg hk).1 h a b c

/-- A function with non-zero differential moves along some vector. -/
theorem exists_vector_ne_zero (h : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ v, mvfderiv (𝓡 3) f x v ≠ 0 := by
  by_contra! hall
  exact h (ContinuousLinearMap.ext hall)

/-- A function that moves along some vector has non-zero differential. -/
theorem mfderiv_ne_zero_of_vector {v : TangentSpace (𝓡 3) x} (hv : mvfderiv (𝓡 3) f x v ≠ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0 := fun h0 => hv (DFunLike.congr_fun h0 v :)

end Manifold3.DoubleSum

end
