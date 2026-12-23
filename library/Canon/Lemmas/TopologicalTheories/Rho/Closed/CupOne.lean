/-
Steenrod's cup-one product for a bilinear pairing of the coefficients.
-/
import Canon.Lemmas.AlgebraicTopology.CupI.Coboundary
import Canon.Lemmas.AlgebraicTopology.CupI.Values
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The cup-one product for a pairing of coefficients

Steenrod's cup-one product makes sense for cochains with values in two abelian groups paired into
a third, and the signed coboundary formula holds for it: both sides are biadditive in the values,
so the identity follows from that for polynomials in one variable for each face, where the ring
is commutative.  On cocycles it says that the cup product commutes up to sign and coboundary,
with no hypothesis on the pairing.

## Main results

* `FarTopology.Rho.sum_pairedCupOne_δ`: the coboundary of the product of two cocycles.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Finset

noncomputable section

namespace FarTopology.Rho

variable {S : SSet} {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

/-- The cup-one product of cochains with values in paired groups. -/
def pairedCupOne (m : M →ₗ[ℤ] N →ₗ[ℤ] P) (p q n : ℕ) (u : S _⦋p⦌ → M) (v : S _⦋q⦌ → N)
    (σ : S _⦋n⦌) : P :=
  ∑ J ∈ (univ : Finset (Fin (n + 1))).powersetCard 2,
    (-1 : ℤ) ^ cupISignExponent univ J •
      m (cochainOnFace u (cupIFront univ J) σ) (cochainOnFace v (cupIBack univ J) σ)

/-- The bilinear part of a polynomial in the faces, evaluated by the pairing on the values. -/
def evalBilinear (m : M →ₗ[ℤ] N →ₗ[ℤ] P) {α β : Type*} (u : α → M) (v : β → N) :
    MvPolynomial (α ⊕ β) ℤ →ₗ[ℤ] P :=
  (MvPolynomial.basisMonomials (α ⊕ β) ℤ).constr ℤ fun d =>
    m (Finsupp.linearCombination ℤ (Sum.elim u 0) (d.mapRange (fun k : ℕ => (k : ℤ)) rfl))
      (Finsupp.linearCombination ℤ (Sum.elim 0 v) (d.mapRange (fun k : ℕ => (k : ℤ)) rfl))

/-- The product of a variable of each kind evaluates to the paired values. -/
theorem evalBilinear_X_mul_X (m : M →ₗ[ℤ] N →ₗ[ℤ] P) {α β : Type*} (u : α → M) (v : β → N)
    (x : α) (y : β) :
    evalBilinear m u v (MvPolynomial.X (Sum.inl x) * MvPolynomial.X (Sum.inr y)) =
      m (u x) (v y) := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  rw [evalBilinear, show MvPolynomial.monomial (Finsupp.single (Sum.inl x) 1 +
      Finsupp.single (Sum.inr y) 1) (1 : ℤ) = MvPolynomial.basisMonomials (α ⊕ β) ℤ
        (Finsupp.single (Sum.inl x) 1 + Finsupp.single (Sum.inr y) 1) by simp,
    Module.Basis.constr_basis, Finsupp.mapRange_add (fun a b => Nat.cast_add a b)]
  simp

variable {p q n : ℕ} {u : S _⦋p⦌ → M} {v : S _⦋q⦌ → N}

/-- The variable of a face evaluates to the value there. -/
theorem evalBilinear_cochainOnFace (m : M →ₗ[ℤ] N →ₗ[ℤ] P) (L R : Finset (Fin (n + 1)))
    (σ : S _⦋n⦌) :
    evalBilinear m u v (cochainOnFace (fun τ => MvPolynomial.X (Sum.inl τ)) L σ *
      cochainOnFace (fun τ => MvPolynomial.X (Sum.inr τ)) R σ) =
      m (cochainOnFace u L σ) (cochainOnFace v R σ) := by
  unfold cochainOnFace
  split_ifs <;> simp [evalBilinear_X_mul_X]

/-- **The cup-one product of two cocycles** has for coboundary the product in the given order and
the product in the other order. -/
theorem sum_pairedCupOne_δ (m : M →ₗ[ℤ] N →ₗ[ℤ] P)
    (hu : ∀ τ : S _⦋p + 1⦌, ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • u (S.δ i τ) = 0)
    (hv : ∀ τ : S _⦋q + 1⦌, ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) • v (S.δ i τ) = 0)
    (hn : n + 1 = p + q) (σ : S _⦋n + 1⦌) :
    ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • pairedCupOne m p q n u v (S.δ j σ) =
      (-1 : ℤ) ^ n • m (u (S.map (frontFace p (n + 1)).op σ))
          (v (S.map (backFace q (n + 1)).op σ)) +
        (-1 : ℤ) ^ (p * q + p + q) • m (u (S.map (backFace p (n + 1)).op σ))
          (v (S.map (frontFace q (n + 1)).op σ)) := by
  set E := evalBilinear m u v
  set U : S _⦋p⦌ → MvPolynomial (S _⦋p⦌ ⊕ S _⦋q⦌) ℤ := fun τ => MvPolynomial.X (Sum.inl τ)
  set V : S _⦋q⦌ → MvPolynomial (S _⦋p⦌ ⊕ S _⦋q⦌) ℤ := fun τ => MvPolynomial.X (Sum.inr τ)
  have hsign : ∀ (k : ℕ) (Q : MvPolynomial (S _⦋p⦌ ⊕ S _⦋q⦌) ℤ),
      (-1) ^ k * Q = (-1 : ℤ) ^ k • Q := fun k Q => by
    rw [zsmul_eq_mul]
    push_cast
    rfl
  have h0 : ∀ {r s : ℕ}, n + 1 = r + s → ∀ (f : S _⦋r⦌ → MvPolynomial (S _⦋p⦌ ⊕ S _⦋q⦌) ℤ)
      (g : S _⦋s⦌ → MvPolynomial (S _⦋p⦌ ⊕ S _⦋q⦌) ℤ),
      cochainCupI 0 r s (n + 1) f g σ =
        f (S.map (frontFace r (n + 1)).op σ) * g (S.map (backFace s (n + 1)).op σ) := by
    intro r s h f g
    have : ∀ (N' : ℕ) (σ' : S _⦋N'⦌), N' = r + s → cochainCupI 0 r s N' f g σ' =
        f (S.map (frontFace r N').op σ') * g (S.map (backFace s N').op σ') := by
      rintro N' σ' rfl
      rw [cochainCupI_zero_eq_cochainCup, cochainCup_apply]
      rfl
    exact this _ σ h
  have key := congrArg E (cochainCupI_succ_coboundary_signed 0 p q n U V σ)
  rw [h0 hn U V, h0 (hn.trans (add_comm p q)) V U] at key
  simp only [hsign, map_add, map_sum, map_zsmul,
    mul_comm (V _) (U _), E, evalBilinear_X_mul_X, U, V] at key
  have hl : ∀ (k : ℕ) (τ : S _⦋k⦌), E (cochainCupI 1 p q k U V τ) =
      pairedCupOne m p q k u v τ := fun k τ => by
    simp only [cochainCupI, LinearMap.mk₂_apply, hsign, map_sum, map_zsmul, pairedCupOne, E, U, V,
      evalBilinear_cochainOnFace]
  have hu' : ∀ τ w, ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • m (u (S.δ i τ)) w = 0 := fun τ w => by
    simpa using congrArg (fun x => m x w) (hu τ)
  have hv' : ∀ τ w, ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) • m w (v (S.δ i τ)) = 0 := fun τ w => by
    simpa using congrArg (m w) (hv τ)
  have hdu : E (cochainCupI 1 (p + 1) q (n + 1)
      (fun τ => ∑ j : Fin (p + 2), (-1) ^ (j : ℕ) * U (S.δ j τ)) V σ) = 0 := by
    simp only [cochainCupI, LinearMap.mk₂_apply, hsign, map_sum, map_zsmul]
    refine Finset.sum_eq_zero fun J _ => ?_
    unfold cochainOnFace
    split_ifs <;> simp only [mul_zero, zero_mul, map_zero, smul_zero, Finset.sum_mul, map_sum,
      smul_mul_assoc, map_zsmul, E, U, V, evalBilinear_X_mul_X, hu']
  have hdv : E (cochainCupI 1 p (q + 1) (n + 1) U
      (fun τ => ∑ j : Fin (q + 2), (-1) ^ (j : ℕ) * V (S.δ j τ)) σ) = 0 := by
    simp only [cochainCupI, LinearMap.mk₂_apply, hsign, map_sum, map_zsmul]
    refine Finset.sum_eq_zero fun J _ => ?_
    unfold cochainOnFace
    split_ifs <;> simp only [mul_zero, zero_mul, map_zero, smul_zero, Finset.mul_sum, map_sum,
      mul_smul_comm, map_zsmul, E, U, V, evalBilinear_X_mul_X, hv', Finset.sum_const_zero]
  simp only [E, U, V, hsign] at hl hdu hdv
  simpa only [hl, hdu, hdv, smul_zero, zero_add] using key

end FarTopology.Rho

end
