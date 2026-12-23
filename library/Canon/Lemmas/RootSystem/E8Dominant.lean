/-
The alcove of `E₈` at `ℓ = 30` and the dominant weights below the highest root of `E₈`.
-/
import Canon.Lemmas.RootSystem.E8Highest
import Canon.Lemmas.RootSystem.E8Top
import Canon.Lemmas.Tilting.Representation
import Canon.RootSystem.Alcove

/-!
# The alcove of `E₈` at `ℓ = 30`

Let `C` be a Cartan datum of type `E₈`, with its index set labelled by `e : I ≃ Fin 8` as in
Bourbaki.  The highest root is `θ = (2, 3, 4, 6, 5, 4, 3, 2)`, of height `29`, and its weight is
the last fundamental weight.

* `QuantumGroup.CartanDatum.corootPairing_highestRoot_add_rho_of_cartan_eq_E₈`: the pairing
  `⟨x + ρ, θ^∨⟩` is `29` more than the pairing of `x` with the coefficients of `θ`.
* `QuantumGroup.CartanDatum.alcove_eq_of_cartan_eq_E₈`: the alcove at `ℓ = 30` is the zero
  weight alone, as `30` is the Coxeter number.
* `QuantumGroup.CartanDatum.eq_zero_or_eq_toWeight_highestRoot_of_cartan_eq_E₈`: the dominant
  weights below `θ` are `θ` and `0`.  For an element `β` of the root lattice with weight `x`
  the first coefficient of `β` is the pairing of `x` with the first row
  `(4, 5, 7, 10, 8, 6, 4, 2)` of the inverse of the Cartan matrix; it is at most `2` when
  `β ≤ θ`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (e : I ≃ Fin 8)

/-- The pairing of a weight shifted by `ρ` with the coroot of the highest root of `E₈`: the
pairing of the weight with the coefficients `(2, 3, 4, 6, 5, 4, 3, 2)` of the highest root,
plus the height `29` of the highest root. -/
theorem corootPairing_highestRoot_add_rho_of_cartan_eq_E₈
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) (x : I → ℤ) :
    C.corootPairing C.highestRoot (x + C.rho) =
      2 * x (e.symm 0) + 3 * x (e.symm 1) + 4 * x (e.symm 2) + 6 * x (e.symm 3) +
        5 * x (e.symm 4) + 4 * x (e.symm 5) + 3 * x (e.symm 6) + 2 * x (e.symm 7) + 29 := by
  have hθ := C.highestRoot_eq_of_cartan_eq_E₈ e he
  have hroot : C.highestRoot ∈ C.roots := by
    rw [hθ]
    exact (isGreatest_roots_of_cartan_apply_eq_E₈ he).1
  rw [corootPairing_of_cartan_apply_eq_E₈ he hroot, sum_eq_of_equiv_fin_eight e, hθ]
  simp only [Equiv.apply_symm_apply, Pi.add_apply, rho, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- (E8-e) The alcove of `E₈` at `ℓ = 30` is the zero weight alone. -/
theorem alcove_eq_of_cartan_eq_E₈ (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) :
    C.alcove 30 = {0} := by
  have hl := C.lacingNumber_eq_of_cartan_eq_E₈ e he
  rw [alcove, if_pos (hl ▸ one_dvd 30), hl, Nat.div_one]
  ext x
  simp only [alcoveOf, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    C.corootPairing_highestRoot_add_rho_of_cartan_eq_E₈ e he]
  constructor
  · rintro ⟨-, -, hx, hlt⟩
    have h0 := hx (e.symm 0)
    have h1 := hx (e.symm 1)
    have h2 := hx (e.symm 2)
    have h3 := hx (e.symm 3)
    have h4 := hx (e.symm 4)
    have h5 := hx (e.symm 5)
    have h6 := hx (e.symm 6)
    have h7 := hx (e.symm 7)
    funext i
    obtain ⟨k, rfl⟩ := e.symm.surjective i
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply] <;> omega
  · rintro rfl
    exact ⟨isFiniteType_of_cartan_apply_eq_E₈ he, isIndecomposable_of_cartan_apply_eq_E₈ he,
      fun i => le_rfl, by norm_num⟩

/-- (E8-e) The dominant weights below the highest root of `E₈` are the highest root and
zero. -/
theorem eq_zero_or_eq_toWeight_highestRoot_of_cartan_eq_E₈
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) {x : I → ℤ}
    (hx : C.IsDominant x)
    (h : C.toWeight C.highestRoot - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) :
    x = 0 ∨ x = C.toWeight C.highestRoot := by
  obtain ⟨γ, hγ, hγx⟩ := C.mem_closure_range_simpleRoot_iff.1 h
  have hxβ : x = C.toWeight (C.highestRoot - γ) := by
    rw [C.toWeight_sub, ← hγx, sub_sub_cancel]
  have hβ : (C.highestRoot - γ) (e.symm 0) ≤ 2 := by
    have h0 := hγ (e.symm 0)
    simp only [C.highestRoot_eq_of_cartan_eq_E₈ e he, Pi.sub_apply, Pi.zero_apply,
      Equiv.apply_symm_apply, Fin.isValue, Matrix.cons_val_zero] at h0 ⊢
    linarith
  rw [toWeight_of_cartan_apply_eq_E₈ he] at hxβ
  rw [C.toWeight_highestRoot_of_cartan_eq_E₈ e he]
  generalize C.highestRoot - γ = β at hxβ hβ
  have h0 := hx (e.symm 0)
  have h1 := hx (e.symm 1)
  have h2 := hx (e.symm 2)
  have h3 := hx (e.symm 3)
  have h4 := hx (e.symm 4)
  have h5 := hx (e.symm 5)
  have h6 := hx (e.symm 6)
  have h7 := hx (e.symm 7)
  have e0 := congrFun hxβ (e.symm 0)
  have e1 := congrFun hxβ (e.symm 1)
  have e2 := congrFun hxβ (e.symm 2)
  have e3 := congrFun hxβ (e.symm 3)
  have e4 := congrFun hxβ (e.symm 4)
  have e5 := congrFun hxβ (e.symm 5)
  have e6 := congrFun hxβ (e.symm 6)
  have e7 := congrFun hxβ (e.symm 7)
  simp only [Equiv.apply_symm_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at e0 e1 e2 e3 e4 e5 e6 e7
  have hk : ∀ k : Fin 8, k ≠ 7 → x (e.symm k) = 0 := by
    intro k hk
    fin_cases k <;> first
      | exact absurd rfl hk
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; omega)
  have h78 : x (e.symm 7) = 0 ∨ x (e.symm 7) = 1 := by omega
  rcases h78 with h78 | h78
  · left
    funext i
    obtain ⟨k, rfl⟩ := e.symm.surjective i
    by_cases hk7 : k = 7
    · rw [hk7, h78, Pi.zero_apply]
    · rw [hk k hk7, Pi.zero_apply]
  · right
    funext i
    obtain ⟨k, rfl⟩ := e.symm.surjective i
    by_cases hk7 : k = 7
    · rw [hk7, h78, Pi.single_eq_same]
    · rw [hk k hk7, Pi.single_eq_of_ne (fun h => hk7 (e.symm.injective h))]

end CartanDatum

end QuantumGroup
