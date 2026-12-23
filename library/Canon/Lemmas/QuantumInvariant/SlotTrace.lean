/-
Traces of projections on the tensor factors followed by a permutation of the factors.
-/
import Canon.Lemmas.QuantumInvariant.PermTensor
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Traces of slotwise projections followed by a permutation of the slots

Let `P` be a family of orthogonal idempotent matrices.  The operator on a tensor power that
applies `P (μ m)` in the slot `m` and moves the slot `m` to the slot `τ m`, for a permutation `τ`
with one orbit, has trace `0` unless `μ` is constant, and the trace of `P μ₀` when it is constant
with the value `μ₀` (`SiteMatrix.trace_permTensor_orthogonal`).  This is how the classical limit
of the trace of a torus braid on a weight space of a tensor power becomes a weight multiplicity.
-/

namespace SiteMatrix

section

variable {k : Type*} [CommRing k] {I : Type*} [Fintype I] [DecidableEq I]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq I] in
/-- A permutation of the slots after a slotwise product of idempotents has the trace of the
operator with the product of the idempotents of each slot and of its image. -/
theorem trace_permTensor_idempotent (τ : Equiv.Perm κ) (z : κ → Matrix I I k)
    (hz : ∀ m, z m * z m = z m) :
    (permTensor τ z).trace = (permTensor τ fun m => z (τ m) * z m).trace := by
  have h : permTensor τ z = permTensor τ z * permTensor 1 z := by
    rw [permTensor_mul, mul_one]
    exact congrArg _ (funext fun m => by rw [Equiv.Perm.one_apply, hz])
  conv_lhs => rw [h, Matrix.trace_mul_comm, permTensor_mul, one_mul]

omit [Fintype I] [DecidableEq I] [DecidableEq κ] in
/-- An operator with the zero matrix in some slot is zero. -/
theorem permTensor_eq_zero (τ : Equiv.Perm κ) (z : κ → Matrix I I k) {m : κ} (hm : z m = 0) :
    permTensor τ z = 0 := by
  ext f g
  rw [permTensor_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ m) (by rw [hm, Matrix.zero_apply])

omit [DecidableEq I] in
/-- A permutation with one orbit after the same product `A * B` in every slot, where
`B * A = 1`, has as trace the size of the middle index set. -/
theorem trace_permTensor_mul_of_mul_eq_one {J : Type*} [Fintype J] [DecidableEq J] [Nonempty κ]
    (τ : Equiv.Perm κ) (hτ : ∀ a b, τ.SameCycle a b)
    (A : Matrix I J k) (B : Matrix J I k) (hBA : B * A = 1) :
    (permTensor τ fun _ => A * B).trace = (Fintype.card J : k) := by
  classical
  have hswap : ∀ (g : κ → J) (f : κ → I),
      ∏ m, A (f (τ m)) (g m) * B (g m) (f m) = ∏ m, B (g (τ m)) (f (τ m)) * A (f (τ m)) (g m) := by
    intro g f
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Equiv.prod_comp τ fun m => B (g m) (f m),
      mul_comm]
  have hfix : ∀ g : κ → J, ∀ i₀ : κ, (∀ m, g (τ m) = g m) → g = fun _ => g i₀ := by
    intro g i₀ hg
    funext m
    obtain ⟨n, hn⟩ := (hτ i₀ m).exists_nat_pow_eq
    rw [← hn]
    clear hn
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hg, ih]
  have key : ∀ g : κ → J, ∑ f : κ → I, ∏ m, A (f (τ m)) (g m) * B (g m) (f m) =
      ∏ m, (1 : Matrix J J k) (g (τ m)) (g m) := by
    intro g
    rw [Finset.sum_congr rfl fun f _ => hswap g f, ← hBA]
    simp only [Matrix.mul_apply]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Fintype.sum_equiv (Equiv.arrowCongr τ.symm (Equiv.refl I)) _ _ fun f => rfl
  calc (permTensor τ fun _ => A * B).trace
      = ∑ f : κ → I, ∑ g : κ → J, ∏ m, A (f (τ m)) (g m) * B (g m) (f m) := by
        simp only [Matrix.trace, Matrix.diag_apply, permTensor_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = ∑ g : κ → J, if ∀ m, g (τ m) = g m then (1 : k) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [key g]
        simp only [Matrix.one_apply]
        rw [Fintype.prod_boole]
    _ = Fintype.card J := by
        rw [Finset.sum_boole]
        congr 1
        obtain ⟨i₀⟩ := ‹Nonempty κ›
        rw [← Fintype.card_subtype]
        exact Fintype.card_congr
          { toFun := fun g => g.1 i₀
            invFun := fun j => ⟨fun _ => j, fun _ => rfl⟩
            left_inv := fun g => Subtype.ext (hfix g.1 i₀ g.2).symm
            right_inv := fun j => rfl }

end

section

variable {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- An idempotent matrix factors through its rank as `A * B` with `B * A = 1`. -/
theorem exists_factor_of_idempotent (P : Matrix I I K) (hP : P * P = P) :
    ∃ (r : ℕ) (A : Matrix I (Fin r) K) (B : Matrix (Fin r) I K), P = A * B ∧ B * A = 1 := by
  let f : (I → K) →ₗ[K] (I → K) := Matrix.toLin' P
  let b := Module.finBasis K ↥(LinearMap.range f)
  let a : (Fin (Module.finrank K ↥(LinearMap.range f)) → K) →ₗ[K] (I → K) :=
    (LinearMap.range f).subtype ∘ₗ b.equivFun.symm.toLinearMap
  let c : (I → K) →ₗ[K] (Fin (Module.finrank K ↥(LinearMap.range f)) → K) :=
    b.equivFun.toLinearMap ∘ₗ f.rangeRestrict
  refine ⟨_, LinearMap.toMatrix' a, LinearMap.toMatrix' c, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    have h : a ∘ₗ c = f := LinearMap.ext fun x => by simp [a, c]
    rw [h, LinearMap.toMatrix'_toLin']
  · rw [← LinearMap.toMatrix'_comp]
    have h : c ∘ₗ a = LinearMap.id := by
      refine LinearMap.ext fun x => ?_
      change b.equivFun (f.rangeRestrict (b.equivFun.symm x : I → K)) = x
      rw [← LinearEquiv.eq_symm_apply]
      refine Subtype.ext ?_
      obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (b.equivFun.symm x).2
      change f (b.equivFun.symm x : I → K) = (b.equivFun.symm x : I → K)
      rw [← hy]
      simp only [f, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hP]
    rw [h, LinearMap.toMatrix'_id]

/-- The trace of orthogonal idempotents in the slots followed by a permutation of the slots with
one orbit: it vanishes unless all the slots carry one idempotent, and it is then the trace of
that idempotent. -/
theorem trace_permTensor_orthogonal {W : Type*} [DecidableEq W] (τ : Equiv.Perm κ)
    (hτ : ∀ a b, τ.SameCycle a b) (P : W → Matrix I I K) (hP : ∀ w, P w * P w = P w)
    (hPP : ∀ w w', w ≠ w' → P w * P w' = 0) (μ : κ → W) (i₀ : κ) :
    (permTensor τ fun m => P (μ m)).trace =
      if ∀ m, μ m = μ i₀ then (P (μ i₀)).trace else 0 := by
  classical
  have : Nonempty κ := ⟨i₀⟩
  split_ifs with h
  · have hc : (fun m => P (μ m)) = fun _ => P (μ i₀) := funext fun m => by rw [h m]
    obtain ⟨r, A, B, hAB, hBA⟩ := exists_factor_of_idempotent (P (μ i₀)) (hP _)
    rw [hc, hAB, trace_permTensor_mul_of_mul_eq_one τ hτ A B hBA, Matrix.trace_mul_comm A B, hBA,
      Matrix.trace_one]
  · obtain ⟨m, hm⟩ : ∃ m, μ (τ m) ≠ μ m := by
      by_contra hne
      push Not at hne
      refine h fun m => ?_
      obtain ⟨n, hn⟩ := (hτ i₀ m).exists_nat_pow_eq
      rw [← hn]
      clear hn
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hne, ih]
    rw [trace_permTensor_idempotent τ _ fun m => hP _,
      permTensor_eq_zero τ _ (hPP _ _ hm), Matrix.trace_zero]

end

end SiteMatrix
