/-
Semilinear homomorphisms between the h-adic quantum groups with a parameter for each component.
-/
import Canon.Lemmas.QuantumGroup.HadicPBW.BaseChange
import Canon.Lemmas.QuantumGroup.UhComp.Lift

/-!
# Base change of the quantum groups `UhComp.ofSeries`

Let `f : k₀ → k` be a homomorphism of commutative `ℚ`-algebras and `a` a unit of `k`.  The ring
homomorphism `σ : k₀⟦X⟧ → k⟦X⟧` that applies `f` to the coefficients and substitutes `a X` for `X`
carries the parameters `e^{t₀ h}` to the parameters `e^{t h}`, for `t = a σ(t₀)`.  Elements that
satisfy the relations of the quantum group over `k` at the family `t` satisfy those of the quantum
group over `k₀` at the family `t₀` when the scalars act through `σ`.

## Main definitions

* `QuantumGroup.UhComp.ofSeries.liftSemilinear`: the semilinear homomorphism with given values on
  the generators.

## Main statements

* `QuantumGroup.UhComp.ofSeries.preEval_eq_zero_of_semilinear`: the relations.
* `QuantumGroup.UhComp.ofSeries.exists_ringHom_semilinear`: the homomorphism between the two quantum
  groups.
* `QuantumGroup.UhComp.ofSeries.ringHom_ext_of_semilinear`: semilinear homomorphisms that agree on
  the generators are equal.
-/

open PowerSeries

namespace QuantumGroup.UhComp.ofSeries

open UhB (scalarHom)

variable {I : Type*} {k₀ k : Type*} [CommRing k₀] [CommRing k] [Algebra ℚ k₀]
  (f : k₀ →+* k) {a : k} (ha : IsUnit a) {C : CartanDatum I} {t₀ : C.Component → k₀⟦X⟧}
  {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

/-- Elements that satisfy the relations of the quantum group over `k` at the family `t = a σ(t₀)`
satisfy those of the quantum group over `k₀` at the family `t₀` when `k₀⟦X⟧` acts through the
homomorphism of scalars `σ`. -/
theorem preEval_eq_zero_of_semilinear [Algebra ℚ k] {t : C.Component → k⟦X⟧}
    (ht : ∀ j, PowerSeries.C a * scalarHom f a (t₀ j) = t j) (e x h : I → B)
    (hrel : ∀ r ∈ relators k C t, UhB.preEval k e x h r = 0) :
    letI : Algebra k₀⟦X⟧ B := Algebra.compHom B (scalarHom f a)
    haveI : IsAdicComplete (Ideal.span {(X : k₀⟦X⟧)}) B := Hadic.isAdicComplete_compHom
      (scalarHom f a) X X (ha.map PowerSeries.C).unit (UhB.scalarHom_X f a)
    ∀ r ∈ relators k₀ C t₀, UhB.preEval k₀ e x h r = 0 := by
  obtain ⟨φ, hE, hF, hH⟩ : ∃ φ : ofSeries k C t →ₐ[k⟦X⟧] B, (∀ i, φ (E k C t i) = e i) ∧
      (∀ i, φ (F k C t i) = x i) ∧ ∀ i, φ (H k C t i) = h i :=
    ⟨lift k C t e x h hrel, lift_E _ _ _ _, lift_F _ _ _ _, lift_H _ _ _ _⟩
  obtain rfl : (fun i => φ (E k C t i)) = e := funext hE
  obtain rfl : (fun i => φ (F k C t i)) = x := funext hF
  obtain rfl : (fun i => φ (H k C t i)) = h := funext hH
  let : Algebra k₀⟦X⟧ B := Algebra.compHom B (scalarHom f a)
  have : IsAdicComplete (Ideal.span {(X : k₀⟦X⟧)}) B := Hadic.isAdicComplete_compHom
    (scalarHom f a) X X (ha.map PowerSeries.C).unit (UhB.scalarHom_X f a)
  have hid : ∀ (r : k₀⟦X⟧) (b : B), (RingHom.id B) (r • b) = scalarHom f a r • (RingHom.id B) b :=
    fun _ _ => rfl
  refine preEval_eq_zero_of_relations _ _ _ (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
    (fun i => ?_) (fun i j hij => ?_) (fun i j hij => ?_) fun i j hij => ?_
  · rw [← map_mul, ← map_mul, H_mul_H]
  · rw [← map_mul, ← map_mul, ← map_sub, H_mul_E_sub, map_zsmul]
  · rw [← map_mul, ← map_mul, ← map_sub, H_mul_F_sub, map_neg, map_zsmul]
  · have h1 := UhB.map_cartanEval_of_semilinear f ha (RingHom.id B) hid (φ (H k C t i))
      (UhB.cartanSeries k₀ (C.d i • t₀ (C.component i)))
    rw [RingHom.id_apply, RingHom.id_apply] at h1
    rw [h1, UhB.scalarHom_cartanSeries, UhB.C_mul_scalarHom_nsmul, ht, ← map_cartan, ← E_mul_F_sub,
      map_sub, map_mul, map_mul]
  · rw [← map_mul, ← map_mul, E_mul_F_of_ne k C t hij]
  · have h2 := map_qSerre_of_semilinear (scalarHom f a) (RingHom.id B) hid
      (UhB.q k₀ (t₀ (C.component i)) ^ C.d i) (C.serreExp i j) (φ (E k C t i)) (φ (E k C t j))
    rw [RingHom.id_apply, RingHom.id_apply, RingHom.id_apply] at h2
    rw [h2, map_pow, UhB.units_map_scalarHom_q, ht, ← map_qSerre φ, qSerre_E k C t hij, map_zero]
  · have h2 := map_qSerre_of_semilinear (scalarHom f a) (RingHom.id B) hid
      (UhB.q k₀ (t₀ (C.component i)) ^ C.d i) (C.serreExp i j) (φ (F k C t i)) (φ (F k C t j))
    rw [RingHom.id_apply, RingHom.id_apply, RingHom.id_apply] at h2
    rw [h2, map_pow, UhB.units_map_scalarHom_q, ht, ← map_qSerre φ, qSerre_F k C t hij, map_zero]

/-- Elements of a complete algebra that satisfy the relations of the quantum group over `k` at the
family `t = a σ(t₀)` determine a ring homomorphism from the quantum group over `k₀` at the family
`t₀` that is semilinear over the homomorphism of scalars `σ` and sends the generators to them. -/
noncomputable def liftSemilinear [Algebra ℚ k] {t : C.Component → k⟦X⟧}
    (ht : ∀ j, PowerSeries.C a * scalarHom f a (t₀ j) = t j) (e x h : I → B)
    (hrel : ∀ r ∈ relators k C t, UhB.preEval k e x h r = 0) : ofSeries k₀ C t₀ →+* B :=
  letI : Algebra k₀⟦X⟧ B := Algebra.compHom B (scalarHom f a)
  haveI : IsAdicComplete (Ideal.span {(X : k₀⟦X⟧)}) B := Hadic.isAdicComplete_compHom
    (scalarHom f a) X X (ha.map PowerSeries.C).unit (UhB.scalarHom_X f a)
  (lift k₀ C t₀ e x h (preEval_eq_zero_of_semilinear f ha ht e x h hrel)).toRingHom

section

variable [Algebra ℚ k] {t : C.Component → k⟦X⟧}
  (ht : ∀ j, PowerSeries.C a * scalarHom f a (t₀ j) = t j) (e x h : I → B)
  (hrel : ∀ r ∈ relators k C t, UhB.preEval k e x h r = 0)

theorem liftSemilinear_smul (r : k₀⟦X⟧) (u : ofSeries k₀ C t₀) :
    liftSemilinear f ha ht e x h hrel (r • u) =
      scalarHom f a r • liftSemilinear f ha ht e x h hrel u := by
  let : Algebra k₀⟦X⟧ B := Algebra.compHom B (scalarHom f a)
  have : IsAdicComplete (Ideal.span {(X : k₀⟦X⟧)}) B := Hadic.isAdicComplete_compHom
    (scalarHom f a) X X (ha.map PowerSeries.C).unit (UhB.scalarHom_X f a)
  exact map_smul (lift k₀ C t₀ e x h (preEval_eq_zero_of_semilinear f ha ht e x h hrel)) r u

@[simp]
theorem liftSemilinear_E (i : I) : liftSemilinear f ha ht e x h hrel (E k₀ C t₀ i) = e i := by
  let : Algebra k₀⟦X⟧ B := Algebra.compHom B (scalarHom f a)
  have : IsAdicComplete (Ideal.span {(X : k₀⟦X⟧)}) B := Hadic.isAdicComplete_compHom
    (scalarHom f a) X X (ha.map PowerSeries.C).unit (UhB.scalarHom_X f a)
  exact lift_E e x h (preEval_eq_zero_of_semilinear f ha ht e x h hrel) i

@[simp]
theorem liftSemilinear_F (i : I) : liftSemilinear f ha ht e x h hrel (F k₀ C t₀ i) = x i := by
  let : Algebra k₀⟦X⟧ B := Algebra.compHom B (scalarHom f a)
  have : IsAdicComplete (Ideal.span {(X : k₀⟦X⟧)}) B := Hadic.isAdicComplete_compHom
    (scalarHom f a) X X (ha.map PowerSeries.C).unit (UhB.scalarHom_X f a)
  exact lift_F e x h (preEval_eq_zero_of_semilinear f ha ht e x h hrel) i

@[simp]
theorem liftSemilinear_H (i : I) : liftSemilinear f ha ht e x h hrel (H k₀ C t₀ i) = h i := by
  let : Algebra k₀⟦X⟧ B := Algebra.compHom B (scalarHom f a)
  have : IsAdicComplete (Ideal.span {(X : k₀⟦X⟧)}) B := Hadic.isAdicComplete_compHom
    (scalarHom f a) X X (ha.map PowerSeries.C).unit (UhB.scalarHom_X f a)
  exact lift_H e x h (preEval_eq_zero_of_semilinear f ha ht e x h hrel) i

end

include ha in
/-- For `t = a σ(t₀)` there is a ring homomorphism from the quantum group over `k₀` at the family
`t₀` to the one over `k` at the family `t` that is semilinear over the homomorphism of scalars `σ`
and preserves the generators. -/
theorem exists_ringHom_semilinear [Algebra ℚ k] {t : C.Component → k⟦X⟧}
    (ht : ∀ j, PowerSeries.C a * scalarHom f a (t₀ j) = t j) :
    ∃ Θ : ofSeries k₀ C t₀ →+* ofSeries k C t,
      (∀ (r : k₀⟦X⟧) (u : ofSeries k₀ C t₀), Θ (r • u) = scalarHom f a r • Θ u) ∧
      (∀ i, Θ (E k₀ C t₀ i) = E k C t i) ∧ (∀ i, Θ (F k₀ C t₀ i) = F k C t i) ∧
        ∀ i, Θ (H k₀ C t₀ i) = H k C t i :=
  have hrel := preEval_algHom_eq_zero (AlgHom.id k⟦X⟧ (ofSeries k C t))
  ⟨liftSemilinear f ha ht _ _ _ hrel, liftSemilinear_smul f ha ht _ _ _ hrel,
    liftSemilinear_E f ha ht _ _ _ hrel, liftSemilinear_F f ha ht _ _ _ hrel,
    liftSemilinear_H f ha ht _ _ _ hrel⟩

include ha in
/-- Two ring homomorphisms from the quantum group over `k₀` to a complete `k⟦X⟧`-algebra that are
semilinear over the homomorphism of scalars and agree on the generators are equal. -/
theorem ringHom_ext_of_semilinear {Ψ₁ Ψ₂ : ofSeries k₀ C t₀ →+* B}
    (h₁ : ∀ (r : k₀⟦X⟧) (u : ofSeries k₀ C t₀), Ψ₁ (r • u) = scalarHom f a r • Ψ₁ u)
    (h₂ : ∀ (r : k₀⟦X⟧) (u : ofSeries k₀ C t₀), Ψ₂ (r • u) = scalarHom f a r • Ψ₂ u)
    (hE : ∀ i, Ψ₁ (E k₀ C t₀ i) = Ψ₂ (E k₀ C t₀ i))
    (hF : ∀ i, Ψ₁ (F k₀ C t₀ i) = Ψ₂ (F k₀ C t₀ i))
    (hH : ∀ i, Ψ₁ (H k₀ C t₀ i) = Ψ₂ (H k₀ C t₀ i)) : Ψ₁ = Ψ₂ := by
  let : Algebra k₀⟦X⟧ B := Algebra.compHom B (scalarHom f a)
  have : IsAdicComplete (Ideal.span {(X : k₀⟦X⟧)}) B := Hadic.isAdicComplete_compHom
    (scalarHom f a) X X (ha.map PowerSeries.C).unit (UhB.scalarHom_X f a)
  have hcomm : ∀ (Ψ : ofSeries k₀ C t₀ →+* B),
      (∀ (r : k₀⟦X⟧) (u : ofSeries k₀ C t₀), Ψ (r • u) = scalarHom f a r • Ψ u) →
        ∀ r : k₀⟦X⟧, Ψ (algebraMap k₀⟦X⟧ (ofSeries k₀ C t₀) r) = algebraMap k₀⟦X⟧ B r := by
    intro Ψ hΨ r
    have h := hΨ r 1
    rw [map_one] at h
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact h
  let Ψ₁' : ofSeries k₀ C t₀ →ₐ[k₀⟦X⟧] B := { Ψ₁ with commutes' := hcomm Ψ₁ h₁ }
  let Ψ₂' : ofSeries k₀ C t₀ →ₐ[k₀⟦X⟧] B := { Ψ₂ with commutes' := hcomm Ψ₂ h₂ }
  have key : Ψ₁' = Ψ₂' := hom_ext hE hF hH
  exact RingHom.ext fun u => DFunLike.congr_fun key u

end QuantumGroup.UhComp.ofSeries
