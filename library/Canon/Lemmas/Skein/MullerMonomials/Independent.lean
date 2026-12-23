import Canon.Lemmas.RingTheory.WeightSeparation
import Canon.Lemmas.Skein.MullerMonomials.Grading
import Mathlib.Data.Matrix.Mul

/-!
# Monomials in commuting classes of arcs are linearly independent

Let `x e` be elements of the skein algebra of a marked surface, each of one degree for the numbers
of ends, that commute up to the powers of the parameter given by a matrix, and let an algebra map
to a ring without zero divisors send each of them to a nonzero element.  When the parameter is not
a root of unity and no nonzero integer vector is killed by both the matrix and the numbers of
ends, the ordered monomials in the `x e` are linearly independent.

## Main results

* `Skein.MullerSkein.linearIndependent_prod_pow`.
-/

open scoped Manifold ContDiff
open Set Matrix

noncomputable section

section Monomial

variable {R A E : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- An element that commutes with each `x e` up to powers of a unit commutes with an ordered
monomial in them up to the combined power. -/
theorem mul_prod_map_pow_of_smul_commute (v : Rˣ) (g : A) (x : E → A) (w : E → ℤ)
    (h : ∀ e, g * x e = ((v ^ w e : Rˣ) : R) • (x e * g)) (α : E → ℕ) :
    ∀ l : List E, g * (l.map fun e => x e ^ α e).prod =
      ((v ^ (l.map fun e => (α e : ℤ) * w e).sum : Rˣ) : R) •
        ((l.map fun e => x e ^ α e).prod * g)
  | [] => by simp
  | e :: l => by
    have hpow : ∀ n : ℕ, g * x e ^ n = ((v ^ ((n : ℤ) * w e) : Rˣ) : R) • (x e ^ n * g) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
          ← Units.val_mul, ← zpow_add, ← mul_assoc, ← pow_succ]
        congr 2
        push_cast
        ring_nf
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [← mul_assoc, hpow, smul_mul_assoc, mul_assoc,
      mul_prod_map_pow_of_smul_commute v g x w h α l, mul_smul_comm, smul_smul, ← Units.val_mul,
      ← zpow_add, ← mul_assoc]

end Monomial

namespace Skein.MullerSkein

variable {Eₘ : Type*} [NormedAddCommGroup Eₘ] [NormedSpace ℝ Eₘ] [FiniteDimensional ℝ Eₘ]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eₘ H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : Manifold.Orientation I S} {P : Set S} {R : Type*} [CommRing R] {q : Rˣ}
  {ι : Type*} {C : ι → Set S} {E : Type*}

/-- An ordered monomial in homogeneous elements is homogeneous of the combined degree. -/
theorem isHomogeneous_prod_map_pow {n : E → ι → ℕ} {x : E → MullerSkein o P R q}
    (hn : ∀ e, IsHomogeneous C (n e) (x e)) (α : E → ℕ) :
    ∀ l : List E, IsHomogeneous C ((l.map fun e => α e • n e).sum)
      (l.map fun e => x e ^ α e).prod
  | [] => isHomogeneous_one C
  | e :: l => ((hn e).pow C (α e)).mul C (isHomogeneous_prod_map_pow hn α l)

variable [Fintype E] [DecidableEq E]

/-- **Monomials in classes that commute up to powers of the parameter are linearly
independent**, when no nonzero vector is killed by the matrix of these powers and by the numbers
of ends, the parameter is not a root of unity, and an algebra map to a ring without zero divisors
sends the classes to nonzero elements. -/
theorem linearIndependent_prod_pow
    (hC : ∀ i, ∀ x ∈ P, x ∈ C i → connectedComponentIn P x ⊆ C i) {D : Type*} [Ring D]
    [NoZeroDivisors D] [Nontrivial D] [Algebra R D]
    (hR : Function.Injective (algebraMap R D)) (θ : MullerSkein o P R q →ₐ[R] D) (v : Rˣ)
    (hv : ∀ k : ℤ, v ^ k = 1 → k = 0) (x : E → MullerSkein o P R q) (Λ : Matrix E E ℤ)
    (hcomm : ∀ i j, x i * x j = ((v ^ Λ i j : Rˣ) : R) • (x j * x i))
    (hθ : ∀ e, θ (x e) ≠ 0) {n : E → ι → ℕ} (hn : ∀ e, IsHomogeneous C (n e) (x e))
    (l : List E) (hl : l.Nodup) (hl' : ∀ e, e ∈ l)
    (hsep : ∀ z : E → ℤ, Λ *ᵥ z = 0 → (∀ p, ∑ e, z e * (n e p : ℤ) = 0) → z = 0) :
    LinearIndependent R fun α : E → ℕ => (l.map fun e => x e ^ α e).prod := by
  classical
  have hlist : ∀ {M : Type} [AddCommMonoid M] (f : E → M), (l.map f).sum = ∑ e, f e := by
    intro M _ f
    rw [← List.sum_toFinset f hl]
    congr 1
    exact Finset.eq_univ_of_forall fun e => List.mem_toFinset.2 (hl' e)
  refine linearIndependent_of_smul_commute_of_degree hR θ.toLinearMap _ (fun i => θ (x i))
    (fun α i => ((v ^ (Λ *ᵥ fun e => (α e : ℤ)) i : Rˣ) : R))
    (fun α => (l.map fun e => α e • n e).sum) (endPart o P R q C hC)
    (fun d α => (isHomogeneous_prod_map_pow hn α l).endPart_eq C hC d) hθ (fun α => ?_)
    (fun α i => ?_) (fun α β hdeg hw => ?_)
  · rw [AlgHom.toLinearMap_apply, map_list_prod, List.map_map]
    refine List.prod_ne_zero ?_
    simp only [List.mem_map, Function.comp_apply, map_pow, not_exists, not_and]
    exact fun e _ he => hθ e (eq_zero_of_pow_eq_zero he)
  · simp only [AlgHom.toLinearMap_apply]
    rw [← map_mul, ← map_mul, ← map_smul]
    congr 1
    rw [mul_prod_map_pow_of_smul_commute v (x i) x (Λ i) (hcomm i) α l, hlist]
    simp only [Matrix.mulVec, dotProduct, mul_comm]
  · have hz := hsep (fun e => (α e : ℤ) - β e) ?_ ?_
    · funext e
      have := congrFun hz e
      simp only [Pi.zero_apply] at this
      omega
    · funext i
      have h1 : (Λ *ᵥ fun e => (α e : ℤ)) i = (Λ *ᵥ fun e => (β e : ℤ)) i := by
        have h2 : v ^ (Λ *ᵥ fun e => (α e : ℤ)) i = v ^ (Λ *ᵥ fun e => (β e : ℤ)) i :=
          Units.val_injective (congrFun hw i)
        have h3 := hv ((Λ *ᵥ fun e => (α e : ℤ)) i - (Λ *ᵥ fun e => (β e : ℤ)) i)
          (by rw [zpow_sub, h2, mul_inv_cancel])
        omega
      simp only [Matrix.mulVec, dotProduct] at h1
      simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply, h1,
        sub_self]
    · intro p
      have h1 : ∀ γ : E → ℕ, ((l.map fun e => γ e • n e).sum p : ℤ) =
          ∑ e, (γ e : ℤ) * (n e p : ℤ) := fun γ => by
        have h2 : ∀ l' : List E, ((l'.map fun e => γ e • n e).sum p : ℤ) =
            (l'.map fun e => (γ e : ℤ) * (n e p : ℤ)).sum := fun l' => by
          induction l' with
          | nil => simp
          | cons e l' ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
              Pi.add_apply, Nat.cast_add, ih, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
        rw [h2, hlist]
      simp only [sub_mul, Finset.sum_sub_distrib, ← h1]
      rw [show (l.map fun e => α e • n e).sum = (l.map fun e => β e • n e).sum from hdeg, sub_self]

end Skein.MullerSkein
