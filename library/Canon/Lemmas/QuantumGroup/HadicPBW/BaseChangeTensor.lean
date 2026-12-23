/-
Base change of the coproduct and of the universal R-matrix of the h-adic quantum group.
-/
import Canon.Lemmas.QuantumGroup.HadicPBW.BaseChange
import Canon.Lemmas.QuantumGroup.UhTensorRep
import Canon.QuantumGroup.UhHopf
import Canon.QuantumGroup.UhRMatrix

/-!
# Base change of the coproduct and of the universal R-matrix of `U_h(𝔤)`

Let `f : k₀ → k` be a homomorphism of commutative `ℚ`-algebras, `a` a unit of `k` and `σ` the
homomorphism of scalars `k₀⟦X⟧ → k⟦X⟧` of `QuantumGroup.UhB.scalarHom`.  Let `Θ` be a
`σ`-semilinear ring homomorphism from `U_h(𝔤)` over `k₀` at the parameter `t₀` to `U_h(𝔤)` over
`k` at the parameter `t = a σ(t₀)` that preserves the generators.  Its completed tensor square
`Θ ⊗̂ Θ` intertwines the coproducts and carries the universal R-matrix along any word to the
universal R-matrix along the same word.

## Main statements

* `QuantumGroup.UhB.map_comul_of_semilinear`: `(Θ ⊗̂ Θ) ∘ Δ = Δ ∘ Θ`.
* `QuantumGroup.UhB.map_rMatrix_of_semilinear`: `(Θ ⊗̂ Θ) R = R`.
* `QuantumGroup.UhB.exists_ringHom_tensorSquare_of_semilinear`: the existence of `Θ ⊗̂ Θ` with
  these properties.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

variable {I : Type*} {k₀ k : Type*} [CommRing k₀] [CommRing k] [Algebra ℚ k₀] [Algebra ℚ k]
  (f : k₀ →+* k) {a : k} (ha : IsUnit a) (C : CartanDatum I) (t₀ : k₀⟦X⟧) {t : k⟦X⟧}
  (ht : PowerSeries.C a * scalarHom f a t₀ = t) (Θ : UhB k₀ C t₀ →+* UhB k C t)
  (hΘ : ∀ (r : k₀⟦X⟧) (u : UhB k₀ C t₀), Θ (r • u) = scalarHom f a r • Θ u)
  (hE : ∀ i, Θ (E k₀ C t₀ i) = E k C t i) (hF : ∀ i, Θ (F k₀ C t₀ i) = F k C t i)
  (hH : ∀ i, Θ (H k₀ C t₀ i) = H k C t i)
  (Θ₂ : Hadic.completedTensor k₀ (UhB k₀ C t₀) (UhB k₀ C t₀) →+*
    Hadic.completedTensor k (UhB k C t) (UhB k C t))
  (h₂ : ∀ (r : k₀⟦X⟧) (x : Hadic.completedTensor k₀ (UhB k₀ C t₀) (UhB k₀ C t₀)),
    Θ₂ (r • x) = scalarHom f a r • Θ₂ x)
  (hT : ∀ u v : UhB k₀ C t₀, Θ₂ (Hadic.tmul k₀ u v) = Hadic.tmul k (Θ u) (Θ v))

include ha ht hΘ hE hF hH h₂ hT in
/-- The completed tensor square of a semilinear homomorphism `Θ` between the `h`-adic quantum
groups over `k₀` and over `k` that preserves the generators intertwines the coproducts. -/
theorem map_comul_of_semilinear (u : UhB k₀ C t₀) :
    Θ₂ (comul k₀ C t₀ u) = comul k C t (Θ u) := by
  have hK := map_K_of_semilinear f ha C t₀ ht Θ hΘ hH
  have hKinv := map_K_inv_of_semilinear f ha C t₀ ht Θ hΘ hH
  have s1 : ∀ (r : k₀⟦X⟧) (u : UhB k₀ C t₀), (Θ₂.comp (comul k₀ C t₀).toRingHom) (r • u) =
      scalarHom f a r • (Θ₂.comp (comul k₀ C t₀).toRingHom) u := by
    intro r u
    change Θ₂ (comul k₀ C t₀ (r • u)) = scalarHom f a r • Θ₂ (comul k₀ C t₀ u)
    rw [map_smul, h₂]
  have s2 : ∀ (r : k₀⟦X⟧) (u : UhB k₀ C t₀), ((comul k C t).toRingHom.comp Θ) (r • u) =
      scalarHom f a r • ((comul k C t).toRingHom.comp Θ) u := by
    intro r u
    change comul k C t (Θ (r • u)) = scalarHom f a r • comul k C t (Θ u)
    rw [hΘ, map_smul]
  have e1 : ∀ i, (Θ₂.comp (comul k₀ C t₀).toRingHom) (E k₀ C t₀ i) =
      ((comul k C t).toRingHom.comp Θ) (E k₀ C t₀ i) := by
    intro i
    change Θ₂ (comul k₀ C t₀ (E k₀ C t₀ i)) = comul k C t (Θ (E k₀ C t₀ i))
    rw [hE, comul, comul, lift_E, lift_E, comulE, comulE, map_add, hT, hT, hE, map_one, hK]
  have e2 : ∀ i, (Θ₂.comp (comul k₀ C t₀).toRingHom) (F k₀ C t₀ i) =
      ((comul k C t).toRingHom.comp Θ) (F k₀ C t₀ i) := by
    intro i
    change Θ₂ (comul k₀ C t₀ (F k₀ C t₀ i)) = comul k C t (Θ (F k₀ C t₀ i))
    rw [hF, comul, comul, lift_F, lift_F, comulF, comulF, map_add, hT, hT, hF, map_one, hKinv]
  have e3 : ∀ i, (Θ₂.comp (comul k₀ C t₀).toRingHom) (H k₀ C t₀ i) =
      ((comul k C t).toRingHom.comp Θ) (H k₀ C t₀ i) := by
    intro i
    change Θ₂ (comul k₀ C t₀ (H k₀ C t₀ i)) = comul k C t (Θ (H k₀ C t₀ i))
    rw [hH, comul, comul, lift_H, lift_H, comulH, comulH, map_add, hT, hT, hH, map_one]
  have key : Θ₂.comp (comul k₀ C t₀).toRingHom = (comul k C t).toRingHom.comp Θ :=
    ringHom_ext_of_semilinear f ha C t₀ s1 s2 e1 e2 e3
  exact DFunLike.congr_fun key u

variable [Fintype I] [DecidableEq I]

include hH h₂ hT in
/-- The completed tensor square of a semilinear homomorphism `Θ` that preserves the generators
carries the Cartan part `exp (s₀ h • ∑ d_i c_ij d_j • H_i ⊗̂ H_j)` of the universal R-matrix
to the Cartan part at `s = a σ(s₀)`. -/
theorem map_rMatrix_cartan_of_semilinear (s₀ : k₀⟦X⟧) :
    Θ₂ (rMatrix.cartan k₀ C t₀ s₀) =
      rMatrix.cartan k C t (PowerSeries.C a * scalarHom f a s₀) := by
  have hσ : scalarHom f a (X : k₀⟦X⟧) = PowerSeries.C a * X := scalarHom_X f a
  rw [rMatrix.cartan, rMatrix.cartan,
    Hadic.map_exp_of_semilinear (scalarHom f a) hσ Θ₂ h₂ ⟨s₀ • _, by rw [mul_smul]⟩]
  congr 1
  rw [h₂, map_mul, scalarHom_X, map_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h₂, scalarHom_C, hT, hH, hH, RingHom.map_rat_algebraMap]

omit [Fintype I] in
include ha ht hΘ hE hF hH h₂ hT in
/-- The completed tensor square of a semilinear homomorphism `Θ` that preserves the generators
carries the root part `R̃` of the universal R-matrix along a word to the root part along the
same word. -/
theorem map_rMatrix_quasi_of_semilinear (w : List I) :
    Θ₂ (rMatrix.quasi k₀ C t₀ w) = rMatrix.quasi k C t w := by
  have hK := map_K_of_semilinear f ha C t₀ ht Θ hΘ hH
  have hKinv := map_K_inv_of_semilinear f ha C t₀ ht Θ hΘ hH
  have hσ : scalarHom f a (X : k₀⟦X⟧) = PowerSeries.C a * X := scalarHom_X f a
  have hq : Units.map (scalarHom f a : k₀⟦X⟧ →* k⟦X⟧) (q k₀ (-t₀)) = q k (-t) := by
    rw [units_map_scalarHom_q, map_neg, mul_neg, ht]
  have hcoe : ∀ v : k₀⟦X⟧ˣ, scalarHom f a (v : k₀⟦X⟧) =
      ((Units.map (scalarHom f a : k₀⟦X⟧ →* k⟦X⟧) v : k⟦X⟧ˣ) : k⟦X⟧) := fun v => rfl
  rw [rMatrix.quasi, rMatrix.quasi, map_list_prod, List.map_ofFn]
  congr 2
  funext r
  unfold posRootVectorInv negRootVectorInv
  have hp : ∀ m : ℕ, IsUnit (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
      ((((q k₀ (-t₀) ^ C.d (w.get r)) ^ (-2 : ℤ) : k₀⟦X⟧ˣ) : k₀⟦X⟧)) ^ l) := by
    refine Hadic.isUnit_prod_sum_range_pow ?_
    rw [← zpow_natCast, ← zpow_mul]
    exact constantCoeff_q_zpow k₀ (-t₀) _
  obtain ⟨c, hc⟩ := exists_q_pow_sub_inv_eq k₀ (-t₀) (C.d (w.get r))
  rw [Function.comp_apply,
    Hadic.map_qExp_of_semilinear (scalarHom f a) hσ Θ₂ h₂ _ hp ⟨c • _, by rw [hc, mul_smul]⟩,
    h₂, hT, map_sub, hcoe, hcoe, hcoe, map_zpow, map_inv, map_pow, hq,
    map_rootVectorE_of_semilinear (scalarHom f a) Θ hΘ (q k₀ (-t₀)) C
      (fun i n => isUnit_qFactorial_q_pow k₀ (-t₀) (C.d i) n),
    map_rootVectorF_of_semilinear (scalarHom f a) Θ hΘ (q k₀ (-t₀)) C
      (fun i n => isUnit_qFactorial_q_pow k₀ (-t₀) (C.d i) n), hq]
  simp only [hE, hF, hK, hKinv]

include ha ht hΘ hE hF hH h₂ hT in
/-- The completed tensor square of a semilinear homomorphism `Θ` between the `h`-adic quantum
groups over `k₀` and over `k` that preserves the generators carries the universal R-matrix
along a word to the universal R-matrix along the same word. -/
theorem map_rMatrix_of_semilinear (w : List I) :
    Θ₂ (rMatrix.quasi k₀ C t₀ w * rMatrix.cartan k₀ C t₀ (-t₀)) =
      rMatrix.quasi k C t w * rMatrix.cartan k C t (-t) := by
  rw [map_mul,
    map_rMatrix_quasi_of_semilinear f ha C t₀ ht Θ hΘ hE hF hH Θ₂ h₂ hT,
    map_rMatrix_cartan_of_semilinear f C t₀ Θ hH Θ₂ h₂ hT, map_neg, mul_neg, ht]

include ha ht hΘ hE hF hH in
/-- **Base change of the coproduct and of the universal R-matrix.**  A semilinear homomorphism
`Θ` between the `h`-adic quantum groups over `k₀` at the parameter `t₀` and over `k` at the
parameter `t = a σ(t₀)` that preserves the generators has a completed tensor square: a
semilinear ring homomorphism `Θ ⊗̂ Θ` between the completed tensor squares that sends `u ⊗̂ v`
to `Θ u ⊗̂ Θ v`.  It intertwines the coproducts and carries the universal R-matrix along any
word to the universal R-matrix along the same word. -/
theorem exists_ringHom_tensorSquare_of_semilinear :
    ∃ Θ₂ : Hadic.completedTensor k₀ (UhB k₀ C t₀) (UhB k₀ C t₀) →+*
        Hadic.completedTensor k (UhB k C t) (UhB k C t),
      (∀ (r : k₀⟦X⟧) (x : Hadic.completedTensor k₀ (UhB k₀ C t₀) (UhB k₀ C t₀)),
        Θ₂ (r • x) = scalarHom f a r • Θ₂ x) ∧
      (∀ u v : UhB k₀ C t₀, Θ₂ (Hadic.tmul k₀ u v) = Hadic.tmul k (Θ u) (Θ v)) ∧
      (∀ u : UhB k₀ C t₀, Θ₂ (comul k₀ C t₀ u) = comul k C t (Θ u)) ∧
        ∀ w : List I, Θ₂ (rMatrix.quasi k₀ C t₀ w * rMatrix.cartan k₀ C t₀ (-t₀)) =
          rMatrix.quasi k C t w * rMatrix.cartan k C t (-t) := by
  obtain ⟨Θ₂, h₂, hT⟩ := Hadic.exists_ringHom_completedTensor_of_semilinear (scalarHom f a)
    (ha.map PowerSeries.C).unit (scalarHom_X f a) Θ hΘ Θ hΘ
  exact ⟨Θ₂, h₂, hT, map_comul_of_semilinear f ha C t₀ ht Θ hΘ hE hF hH Θ₂ h₂ hT,
    map_rMatrix_of_semilinear f ha C t₀ ht Θ hΘ hE hF hH Θ₂ h₂ hT⟩

end UhB

end QuantumGroup
