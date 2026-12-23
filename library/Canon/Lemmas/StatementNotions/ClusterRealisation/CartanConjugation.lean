import Canon.Lemmas.QuantumGroup.ClusterRealisation.CartanShift
import Canon.QuantumGroup.BorelDouble
import Canon.StatementNotions.ClusterRealisation.LogExtension

/-!
# Conjugation of the tensor square by the Cartan factor

In the extension of `D_q(𝔟) ⊗ D_q(𝔟)` by logarithms the function `q ^ (∑ c i j H i ⊗ H' j)`
multiplies the generators by the `K`s in the other factor.

## Main results

* `StatementNotions.ClusterRealisation.sum_inverseCartan`: the exponent is an integer.
* `StatementNotions.ClusterRealisation.ofFun_cartanFunction_mul_gen`: the conjugation.
-/

namespace StatementNotions.ClusterRealisation

open QuantumGroup QuantumGroup.ClusterRealisation Matrix TensorProduct

variable {k : Type*} [Field k] (q : kˣ) {n : ℕ}

/-- The exponent of the Cartan factor is an integer at all points `s`, `t` of the root lattice: it
is the value of the invariant form at them. -/
theorem sum_inverseCartan (s t : Fin n → ℤ) :
    ∑ i, ∑ j, inverseCartan n i j * ((CartanMatrix.A n *ᵥ s) i : ℚ) *
        ((CartanMatrix.A n *ᵥ t) j : ℚ) =
      ((CartanMatrix.A n *ᵥ s ⬝ᵥ t : ℤ) : ℚ) := by
  have h : ∀ i, ∑ j, inverseCartan n i j * ((CartanMatrix.A n *ᵥ s) i : ℚ) *
      ((CartanMatrix.A n *ᵥ t) j : ℚ) = ((CartanMatrix.A n *ᵥ s) i : ℚ) * t i := fun i => by
    rw [← sum_inverseCartan_mul t i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (inverseCartan n i j), mul_assoc]
    rfl
  simp only [h, dotProduct, Int.cast_sum, Int.cast_mul]

/-- The function `q ^ (∑ c i j H i H' j)` of the logarithms. -/
def cartanFunction (h : (Fin n → ℤ) × (Fin n → ℤ)) : k :=
  ((q ^ (CartanMatrix.A n *ᵥ h.1 ⬝ᵥ h.2) : kˣ) : k)

/-- The invariant form is symmetric. -/
theorem mulVec_dotProduct_comm (s t : Fin n → ℤ) :
    CartanMatrix.A n *ᵥ s ⬝ᵥ t = CartanMatrix.A n *ᵥ t ⬝ᵥ s := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, CartanMatrix.A_transpose]

variable {A : Type*} [Ring A] [Algebra k A] {K K' : Fin n → A}

/-- An element of weight `w` commutes with the Cartan factor up to an exponential of the logarithms.
-/
theorem ofFun_cartanFunction_mul_of {w : (Fin n → ℤ) × (Fin n → ℤ)} {x : A}
    (h : ∀ i, K i * x = ((q ^ (CartanMatrix.A n *ᵥ w.1) i : kˣ) : k) • (x * K i))
    (h' : ∀ i, K' i * x = ((q ^ (CartanMatrix.A n *ᵥ w.2) i : kˣ) : k) • (x * K' i)) :
    LogExtension.ofFun q K K' (cartanFunction q) * LogExtension.of q K K' x =
      LogExtension.of q K K' x * LogExtension.ofFun q K K' (fun h =>
          ((q ^ (CartanMatrix.A n *ᵥ h.2 ⬝ᵥ w.1 + CartanMatrix.A n *ᵥ h.1 ⬝ᵥ w.2 +
            CartanMatrix.A n *ᵥ w.1 ⬝ᵥ w.2) : kˣ) : k)) *
        LogExtension.ofFun q K K' (cartanFunction q) := by
  have h0 : LogExtension.ofFun q K K' (cartanFunction q) * LogExtension.of q K K' x =
      LogExtension.of q K K' x * LogExtension.ofFun q K K' fun h => cartanFunction q (h + w) :=
    (map_mul _ _ _).symm.trans
      ((RingQuot.mkAlgHom_rel k (.shift (cartanFunction q) x w h h')).trans (map_mul _ _ _))
  rw [h0, mul_assoc, ← map_mul]
  congr 2
  ext h
  rw [Pi.mul_apply, cartanFunction, cartanFunction, ← Units.val_mul, ← zpow_add, Prod.fst_add,
    Prod.snd_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    mulVec_dotProduct_comm w.1 h.2]
  congr 2
  ring

variable (k) in
/-- The Cartan factor multiplies the generators by the `K`s in the other factor:
`𝒦 (E j ⊗ 1) = (E j ⊗ K' j) 𝒦`, `𝒦 (K j ⊗ E j) = (1 ⊗ E j) 𝒦`, `𝒦 (F j ⊗ K' j) = (F j ⊗ 1) 𝒦` and
`𝒦 (1 ⊗ F j) = (K j ⊗ F j) 𝒦`. -/
theorem ofFun_cartanFunction_mul_gen (j : Fin n) :
    let c := LogExtension.ofFun q (fun i => BorelDouble.K k q n i ⊗ₜ[k] (1 : BorelDouble k q n))
      (fun i => 1 ⊗ₜ BorelDouble.K' k q n i) (cartanFunction q)
    let f := LogExtension.of q (fun i => BorelDouble.K k q n i ⊗ₜ[k] (1 : BorelDouble k q n))
      (fun i => 1 ⊗ₜ BorelDouble.K' k q n i)
    (c * f (BorelDouble.E k q n j ⊗ₜ 1) = f (BorelDouble.E k q n j ⊗ₜ BorelDouble.K' k q n j) * c ∧
      c * f (BorelDouble.K k q n j ⊗ₜ BorelDouble.E k q n j) =
        f (1 ⊗ₜ BorelDouble.E k q n j) * c) ∧
      c * f (BorelDouble.F k q n j ⊗ₜ BorelDouble.K' k q n j) =
        f (BorelDouble.F k q n j ⊗ₜ 1) * c ∧
      c * f (1 ⊗ₜ BorelDouble.F k q n j) =
        f (BorelDouble.K k q n j ⊗ₜ BorelDouble.F k q n j) * c := by
  intro c f
  have rel {a b} (h : BorelDouble.Rel k q n a b) :
      BorelDouble.mk k q n a = BorelDouble.mk k q n b := RingQuot.mkAlgHom_rel k h
  have KE : ∀ i, BorelDouble.K k q n i * BorelDouble.E k q n j =
      ((q ^ CartanMatrix.A n i j : kˣ) : k) • (BorelDouble.E k q n j * BorelDouble.K k q n i) :=
    fun i => by simpa [BorelDouble.E, BorelDouble.K] using rel (.K_E i j)
  have KF : ∀ i, BorelDouble.K k q n i * BorelDouble.F k q n j =
      ((q ^ (-CartanMatrix.A n i j) : kˣ) : k) • (BorelDouble.F k q n j * BorelDouble.K k q n i) :=
    fun i => by simpa [BorelDouble.F, BorelDouble.K] using rel (.K_F i j)
  have K'E : ∀ i, BorelDouble.K' k q n i * BorelDouble.E k q n j =
      ((q ^ (-CartanMatrix.A n i j) : kˣ) : k) •
        (BorelDouble.E k q n j * BorelDouble.K' k q n i) :=
    fun i => by simpa [BorelDouble.E, BorelDouble.K'] using rel (.K'_E i j)
  have K'F : ∀ i, BorelDouble.K' k q n i * BorelDouble.F k q n j =
      ((q ^ CartanMatrix.A n i j : kˣ) : k) • (BorelDouble.F k q n j * BorelDouble.K' k q n i) :=
    fun i => by simpa [BorelDouble.F, BorelDouble.K'] using rel (.K'_F i j)
  have weight {w x} := ofFun_cartanFunction_mul_of (w := w) (x := x) q
    (K := fun i => BorelDouble.K k q n i ⊗ₜ[k] (1 : BorelDouble k q n))
    (K' := fun i => 1 ⊗ₜ BorelDouble.K' k q n i)
  have hl : ∀ x y, f (x ⊗ₜ y) = f (x ⊗ₜ 1) * f (1 ⊗ₜ y) := fun x y => by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have hr : ∀ x y, f (x ⊗ₜ y) = f (1 ⊗ₜ y) * f (x ⊗ₜ 1) := fun x y => by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have k1 : f (BorelDouble.K k q n j ⊗ₜ 1) = LogExtension.ofFun q _ _
      fun h => ((q ^ (CartanMatrix.A n *ᵥ h.1) j : kˣ) : k) := RingQuot.mkAlgHom_rel k (.exp j)
  have k2 : f (1 ⊗ₜ BorelDouble.K' k q n j) = LogExtension.ofFun q _ _
      fun h => ((q ^ (CartanMatrix.A n *ᵥ h.2) j : kˣ) : k) := RingQuot.mkAlgHom_rel k (.exp' j)
  have h0 : ∀ g : (Fin n → ℤ) × (Fin n → ℤ) → ℤ,
      LogExtension.ofFun q _ _ (fun h => ((q ^ (-g h) : kˣ) : k)) *
          c * LogExtension.ofFun q _ _ (fun h => ((q ^ g h : kˣ) : k)) = c := fun g => by
    rw [← map_mul, ← map_mul]
    congr 1
    ext h
    rw [Pi.mul_apply, Pi.mul_apply, mul_right_comm, ← Units.val_mul, ← zpow_add, neg_add_cancel,
      zpow_zero, Units.val_one, one_mul]
  have hE := weight (w := (Pi.single j 1, 0)) (x := BorelDouble.E k q n j ⊗ₜ 1)
    (fun i => by simp [KE, TensorProduct.smul_tmul', col_apply]) fun i => by simp
  have hE' := weight (w := (0, -Pi.single j 1)) (x := 1 ⊗ₜ BorelDouble.E k q n j)
    (fun i => by simp) fun i => by simp [K'E, mulVec_neg, col_apply]
  have hF := weight (w := (-Pi.single j 1, 0)) (x := BorelDouble.F k q n j ⊗ₜ 1)
    (fun i => by simp [KF, TensorProduct.smul_tmul', mulVec_neg, col_apply]) fun i => by simp
  have hF' := weight (w := (0, Pi.single j 1)) (x := 1 ⊗ₜ BorelDouble.F k q n j)
    (fun i => by simp) fun i => by simp [K'F, col_apply]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hl _ (BorelDouble.K' k q n j), k2, hE]
    simp [c, f]
  · rw [hr (BorelDouble.K k q n j), k1, ← mul_assoc, hE', mul_assoc, mul_assoc, ← mul_assoc _ c]
    refine congrArg _ (Eq.trans ?_ (h0 fun h => (CartanMatrix.A n *ᵥ h.1) j))
    simp [c]
  · rw [hl _ (BorelDouble.K' k q n j), k2, ← mul_assoc, hF, mul_assoc, mul_assoc, ← mul_assoc _ c]
    refine congrArg _ (Eq.trans ?_ (h0 fun h => (CartanMatrix.A n *ᵥ h.2) j))
    simp [c]
  · rw [hr (BorelDouble.K k q n j), k1, hF']
    simp [c, f]

end StatementNotions.ClusterRealisation
