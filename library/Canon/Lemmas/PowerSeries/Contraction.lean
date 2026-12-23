/-
Linear contractions of products of series, and a contraction that commutes with given series.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Abel

/-!
# Contractions of series

A linear map `P` is applied to the coefficients of series (`PowerSeries.mapCoeffs`).  If `P`
multiplies three commuting places `l 0`,
`l 1`, `l 2` of an algebra in this order, a series `X` in the outer two places that commutes past
`a ⊗ a` and intertwines `e ⊗ 1 + a ⊗ e` with its flip has a contraction `P (κ₁ X)` that commutes
with `e`, when `a κ e = e κ a` (`PowerSeries.commute_contraction`).  A series that commutes with
series whose constant terms have a central commutant has central coefficients
(`PowerSeries.coeff_mem_center_of_commute`).
-/

namespace PowerSeries

variable {k : Type*} [CommRing k]

section MapCoeffs

variable {T : Type*} [Ring T] [Algebra k T]

/-- A linear map applied to the coefficients of a series. -/
noncomputable def mapCoeffs {M : Type*} [Ring M] [Algebra k M] (P : T →ₗ[k] M) :
    PowerSeries T →+ PowerSeries M where
  toFun x := mk fun d => P (coeff d x)
  map_zero' := by ext d; simp
  map_add' x y := by ext d; simp

end MapCoeffs

variable {A T : Type*} [Ring A] [Algebra k A] [Ring T] [Algebra k T]

/-- Series in commuting places commute. -/
theorem commute_map_map {l r : A →ₐ[k] T} (hlr : ∀ a b, Commute (l a) (r b))
    (a b : PowerSeries A) : Commute (map l.toRingHom a) (map r.toRingHom b) := by
  show _ = _
  ext d
  rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [coeff_map, Prod.fst_swap, Prod.snd_swap]
  exact (hlr _ _).eq

section Contraction

variable {l : Fin 3 → A →ₐ[k] T} {P : T →ₗ[k] A}
  (hl : ∀ i j, i ≠ j → ∀ a b, Commute (l i a) (l j b))
  (h0 : ∀ a x, P (l 0 a * x) = a * P x) (h2 : ∀ a x, P (x * l 2 a) = P x * a)
  (h01 : ∀ a x, P (x * l 0 a) = P (l 1 a * x)) (h12 : ∀ a x, P (l 2 a * x) = P (x * l 1 a))

include hl h0 h2 h01 h12

/-- **The contraction commutes.**  For a series `X` in the places `0`, `2` that commutes with
`a₀ a₂` and with `X (e₂ + a₂ e₀) = (e₀ + a₀ e₂) X`, the product `P (κ₁ X)` commutes with `e` when
`a κ e = e κ a`. -/
theorem commute_contraction {X : PowerSeries T} (hX : ∀ b, Commute (map (l 1).toRingHom b) X)
    (a : (PowerSeries A)ˣ) {e κ : PowerSeries A}
    (hD : Commute (map (l 0).toRingHom a.val * map (l 2).toRingHom a.val) X)
    (he : X * (map (l 2).toRingHom e + map (l 2).toRingHom a.val * map (l 0).toRingHom e) =
      (map (l 0).toRingHom e + map (l 0).toRingHom a.val * map (l 2).toRingHom e) * X)
    (hκ : a.val * κ * e = e * κ * a.val) :
    Commute (mapCoeffs P (map (l 1).toRingHom κ * X)) e := by
  set L₀ := map (l 0).toRingHom
  set L₁ := map (l 1).toRingHom
  set L₂ := map (l 2).toRingHom
  set M := mapCoeffs P (L₁ κ * X)
  -- the rules of the contraction on series
  have r0 : ∀ a y, mapCoeffs P (L₀ a * y) = a * mapCoeffs P y := fun a y => by
    ext d
    simp [mapCoeffs, L₀, coeff_mul, map_sum, h0]
  have r2 : ∀ a y, mapCoeffs P (y * L₂ a) = mapCoeffs P y * a := fun a y => by
    ext d
    simp [mapCoeffs, L₂, coeff_mul, map_sum, h2]
  have r01 : ∀ a y, mapCoeffs P (y * L₀ a) = mapCoeffs P (L₁ a * y) := fun a y => by
    ext d
    simp only [mapCoeffs, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_mk, coeff_mul, map_sum]
    rw [← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun p _ => h01 _ _
  have r12 : ∀ a y, mapCoeffs P (L₂ a * y) = mapCoeffs P (y * L₁ a) := fun a y => by
    ext d
    simp only [mapCoeffs, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_mk, coeff_mul, map_sum]
    rw [← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun p _ => h12 _ _
  have c10 := commute_map_map (hl 1 0 (by decide))
  have c12 := commute_map_map (hl 1 2 (by decide))
  have c20 := commute_map_map (hl 2 0 (by decide))
  -- moving a series from the place `2` to the place `1`
  have move : ∀ b c : PowerSeries A, mapCoeffs P (L₁ b * (L₂ c * X)) =
      mapCoeffs P (L₁ (b * c) * X) := fun b c => by
    rw [← mul_assoc, (c12 b c).eq, mul_assoc, r12, mul_assoc, ← (hX c).eq, ← mul_assoc,
      ← map_mul]
  have t1 : mapCoeffs P (L₁ κ * (X * L₂ e)) = M * e := by rw [← mul_assoc, r2]
  have t2 : mapCoeffs P (L₁ κ * (L₀ e * X)) = e * M := by
    rw [← mul_assoc, (c10 κ e).eq, mul_assoc, r0]
  have t3 : mapCoeffs P (L₁ κ * (L₀ a.val * L₂ e * X)) =
      a.val * mapCoeffs P (L₁ (κ * e) * X) := by
    rw [← mul_assoc, ← mul_assoc, (c10 κ a.val).eq, mul_assoc, mul_assoc, r0, move]
  have hconj : X = L₀ a.val * L₂ a.val * X * (L₀ ↑a⁻¹ * L₂ ↑a⁻¹) := by
    rw [hD.eq, mul_assoc, (c20 a.val a.val).symm.eq, mul_assoc (L₂ a.val),
      ← mul_assoc (L₀ a.val), ← map_mul L₀, Units.mul_inv, map_one, one_mul, ← map_mul,
      Units.mul_inv, map_one, mul_one]
  have t4 : mapCoeffs P (L₁ κ * (X * (L₂ a.val * L₀ e))) =
      a.val * mapCoeffs P (L₁ (κ * e) * X) := by
    calc mapCoeffs P (L₁ κ * (X * (L₂ a.val * L₀ e)))
        = mapCoeffs P (L₁ (e * κ) * X) * a.val := by
          rw [(c20 a.val e).eq, ← mul_assoc, ← mul_assoc, r2, r01, ← mul_assoc, ← map_mul]
      _ = mapCoeffs P (L₀ a.val * (L₁ (e * κ) * (L₂ a.val * X)) * L₀ ↑a⁻¹ * L₂ ↑a⁻¹) *
            a.val := by
          nth_rewrite 1 [hconj]
          simp only [← mul_assoc]
          rw [(c10 (e * κ) a.val).eq]
      _ = a.val * mapCoeffs P (L₁ (↑a⁻¹ * (e * κ) * a.val) * X) := by
          rw [r2, Units.inv_mul_cancel_right, mul_assoc, r0, r01, ← mul_assoc, ← map_mul, move]
      _ = _ := by rw [mul_assoc _ _ a.val, ← hκ, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
  have h := congrArg (fun z => mapCoeffs P (L₁ κ * z)) he
  simp only [add_mul, mul_add, map_add, t1, t2, t3, t4] at h
  exact add_right_cancel h

end Contraction

/-- A series that commutes with series whose constant terms have a central commutant has
central coefficients. -/
theorem coeff_mem_center_of_commute (S : Set (PowerSeries A))
    (hS : ∀ m : A, (∀ s ∈ S, Commute m (constantCoeff s)) → m ∈ Subalgebra.center k A)
    (M : PowerSeries A) (hM : ∀ s ∈ S, Commute M s) (d : ℕ) :
    coeff d M ∈ Subalgebra.center k A := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    refine hS _ fun s hs => ?_
    have h := congrArg (coeff d) (hM s hs).eq
    rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap (f := fun p =>
      coeff p.1 s * coeff p.2 M)] at h
    simp only [Prod.fst_swap, Prod.snd_swap] at h
    rw [← Finset.sum_erase_add _ _ (show (d, 0) ∈ Finset.antidiagonal d by simp),
      ← Finset.sum_erase_add _ _ (show (d, 0) ∈ Finset.antidiagonal d by simp)] at h
    have he : ∀ p ∈ (Finset.antidiagonal d).erase (d, 0),
        coeff p.1 M * coeff p.2 s = coeff p.2 s * coeff p.1 M := by
      intro p hp
      rw [Finset.mem_erase, Finset.mem_antidiagonal] at hp
      exact ((Subalgebra.mem_center_iff.mp (ih p.1 (by
        rcases p with ⟨p, q⟩
        simp only [ne_eq, Prod.mk.injEq] at hp ⊢
        omega))) _).symm
    rw [Finset.sum_congr rfl he] at h
    simpa [Commute, SemiconjBy, coeff_zero_eq_constantCoeff_apply] using add_left_cancel h

end PowerSeries
