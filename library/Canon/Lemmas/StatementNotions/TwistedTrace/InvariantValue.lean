/-
The value of an invariant functional on two products of matrices.
-/
import Canon.Lemmas.StatementNotions.TwistedTrace.Reflection

/-!
# Invariant functionals and products of matrices

Let `L` and `N` be matrices over an algebra `B` that commute with one leg each of a quasitriangular
Hopf algebra.  When `L R N` is `R T` and `N R₂₁ L` is the conjugate of `R₂₁ R T` by the R-matrix,
a functional of `B` whose value at `T` absorbs the coproducts has values at `L N` and `N L` that the
Drinfeld element exchanges.

## Main results

* `StatementNotions.TwistedTrace.entryValue`: the value of a functional on the entries.
* `StatementNotions.TwistedTrace.map_drinfeldElement_mul_entryValue`: the two values.
-/

open TensorProduct

noncomputable section

namespace StatementNotions.TwistedTrace

/-- The product of two elements that commute with opposite legs of a universal R-matrix, through
the R-matrix between them. -/
theorem mul_eq_sum_mul_mul {k H A : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Ring A]
    [Algebra k A] {R : H ⊗[k] H} (hR : Hopf.IsUniversalRMatrix k R) (τ : H ⊗[k] H →ₐ[k] A) {x y : A}
    (hx : ∀ h, Commute x (τ (1 ⊗ₜ[k] h))) (hy : ∀ h, Commute y (τ (h ⊗ₜ[k] 1))) {ι : Type*}
    (s : Finset ι) (a b : ι → H) (hs : R = ∑ i ∈ s, a i ⊗ₜ[k] b i) :
    x * y = ∑ i ∈ s, τ (1 ⊗ₜ[k] HopfAlgebra.antipode k (b i)) * (x * τ R * y) *
      τ (a i ⊗ₜ[k] 1) := by
  have h1 (X : H ⊗[k] H) : Hopf.antipodeMulSnd k H (Hopf.leg13 k X * Hopf.leg12 k R) =
      ∑ i ∈ s, 1 ⊗ₜ[k] HopfAlgebra.antipode k (b i) * X * a i ⊗ₜ[k] 1 := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp only [map_add, add_mul, mul_add, Finset.sum_add_distrib, hX, hY]
    | tmul c d => simp [hs, Finset.mul_sum]
  have h2 := h1 R
  rw [hR.antipodeMulSnd_leg13_mul_leg12] at h2
  calc x * y = x * τ 1 * y := by rw [map_one, mul_one]
    _ = _ := by
      rw [h2, map_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, (hx _).eq, mul_assoc _ _ y, ← (hy _).eq]
      simp only [mul_assoc]

section Values

variable {k E B : Type*} [Field k] [Ring E] [Algebra k E] [Ring B] [Algebra k B]

/-- The value of a functional on the entries of a matrix. -/
def entryValue (E : Type*) [Ring E] [Algebra k E] (w : Module.Dual k B) : E ⊗[k] B →ₗ[k] E :=
  (TensorProduct.rid k E).toLinearMap ∘ₗ w.lTensor E

/-- A constant matrix on the left. -/
theorem entryValue_tmul_mul (w : Module.Dual k B) (a : E) (m : E ⊗[k] B) :
    entryValue E w ((a ⊗ₜ[k] 1) * m) = a * entryValue E w m := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul e c => simp [entryValue]

/-- A constant matrix on the right. -/
theorem entryValue_mul_tmul (w : Module.Dual k B) (m : E ⊗[k] B) (a : E) :
    entryValue E w (m * (a ⊗ₜ[k] 1)) = entryValue E w m * a := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | tmul e c => simp [entryValue]

end Values

section Abstract

variable {k H E B : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Ring E] [Algebra k E] [Ring B]
  [Algebra k B] {R : H ⊗[k] H} (hR : Hopf.IsUniversalRMatrix k R) (σ : H ⊗[k] H →ₐ[k] E)
  {L N T : E ⊗[k] B}
include hR

/-- **The value of an invariant functional** on the two products of matrices that satisfy the
reflection equation. -/
theorem map_drinfeldElement_mul_entryValue (hL : ∀ h, Commute L (σ (1 ⊗ₜ[k] h) ⊗ₜ[k] 1))
    (hN : ∀ h, Commute N (σ (h ⊗ₜ[k] 1) ⊗ₜ[k] 1))
    (hT : L * (σ R ⊗ₜ[k] 1) * N = (σ R ⊗ₜ[k] 1) * T)
    (hT' : N * (σ (TensorProduct.comm k H H R) ⊗ₜ[k] 1) * L * (σ R ⊗ₜ[k] 1) =
      (σ (TensorProduct.comm k H H R) ⊗ₜ[k] 1) * ((σ R ⊗ₜ[k] 1) * T)) (w : Module.Dual k B)
    (hz : ∀ h : H, σ (Coalgebra.comul h) * entryValue E w T =
      Coalgebra.counit (R := k) h • entryValue E w T)
    (hz' : ∀ h : H, entryValue E w T * σ (Coalgebra.comul h) =
      Coalgebra.counit (R := k) h • entryValue E w T) :
    σ (Hopf.drinfeldElement k R ⊗ₜ[k] 1) * entryValue E w (L * N) =
      entryValue E w (N * L) * σ (Hopf.drinfeldElement k R ⊗ₜ[k] 1) := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  let ι : E →ₐ[k] E ⊗[k] B := Algebra.TensorProduct.includeLeft
  have h1 := mul_eq_sum_mul_mul hR (ι.comp σ) hL hN s Prod.fst Prod.snd hs
  have h2 := mul_eq_sum_mul_mul hR (ι.comp (σ.comp (Algebra.TensorProduct.comm k H H).toAlgHom))
    hN hL s Prod.fst Prod.snd hs
  have hv (a b : E) (m : E ⊗[k] B) :
      entryValue E w ((a ⊗ₜ[k] 1) * m * (b ⊗ₜ[k] 1)) = a * entryValue E w m * b := by
    rw [entryValue_mul_tmul, entryValue_tmul_mul]
  have e1 : entryValue E w (L * N) = ∑ i ∈ s, σ (1 ⊗ₜ[k] HopfAlgebra.antipode k i.2) * σ R *
      entryValue E w T * σ (i.1 ⊗ₜ[k] 1) := by
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun i _ => (hv _ _ _).trans ?_
    refine (congrArg (fun m => _ * entryValue E w m * _) hT).trans ?_
    rw [entryValue_tmul_mul, ← mul_assoc]
    rfl
  have e2 : entryValue E w (N * L) = ∑ i ∈ s, σ (HopfAlgebra.antipode k i.2 ⊗ₜ[k] 1) *
      σ (TensorProduct.comm k H H R) * σ R * entryValue E w T *
        σ ((HopfAlgebra.antipode k).rTensor H R) * σ (1 ⊗ₜ[k] i.1) := by
    have h3 : N * (σ (TensorProduct.comm k H H R) ⊗ₜ[k] 1) * L =
        ((σ (TensorProduct.comm k H H R) * σ R) ⊗ₜ[k] 1) * T *
          (σ ((HopfAlgebra.antipode k).rTensor H R) ⊗ₜ[k] 1) := by
      have h4 := congrArg (· * (σ ((HopfAlgebra.antipode k).rTensor H R) ⊗ₜ[k] (1 : B))) hT'
      rwa [mul_assoc _ (σ R ⊗ₜ[k] 1), Algebra.TensorProduct.tmul_mul_tmul, ← map_mul,
        hR.mul_antipode_rTensor, map_one, mul_one, ← Algebra.TensorProduct.one_def, mul_one,
        ← mul_assoc (_ ⊗ₜ[k] 1) (_ ⊗ₜ[k] 1), Algebra.TensorProduct.tmul_mul_tmul, mul_one] at h4
    rw [h2, map_sum]
    refine Finset.sum_congr rfl fun i _ => (hv _ _ _).trans ?_
    refine (congrArg (fun m => _ * entryValue E w m * _) h3).trans ?_
    rw [hv]
    simp only [mul_assoc]
    rfl
  rw [e1, e2]
  exact map_drinfeldElement_mul_sum hR σ hz hz' s Prod.fst Prod.snd hs

end Abstract

end StatementNotions.TwistedTrace

end
