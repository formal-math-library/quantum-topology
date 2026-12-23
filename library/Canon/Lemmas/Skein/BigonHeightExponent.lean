/-
The exponent of `q` in the reversal of the height order on the left edge of the bigon.
-/
import Canon.Lemmas.Skein.BigonHeightOrder

/-!
# The exponent of the reversal of the height order on the left edge of the bigon

In the bigon, the diagram of `n` parallel arcs whose heights on the left edge are in the order of
the levels (the canonical diagram) is `q ^ h` times the diagram with the same states whose
heights on the left edge are in the opposite order, when the states on the left edge decrease
with the level; here `q = r²` and `h` counts `-1` for each two arcs with equal left states and
`1` for each two arcs with different left states.  This is the inverse form of
`Skein.Bigon.mk_arcs_neg_one_eq_zpow_smul`.

## Main results

* `Skein.Bigon.mk_arcs_one_eq_zpow_smul`: the class of `arcs.tangle 1 η μ` is `q ^ h` times the
  class of `arcs.tangle (-1) η μ`, for `η` decreasing with the level.
* `Skein.Bigon.two_mul_sum_Ioi_ite`: twice the exponent `h` is `2 p m + p + m - p² - m²` for
  states with `p` entries `1` and `m` entries `-1`.
-/

open scoped Manifold TensorProduct
open Set QuantumGroup

noncomputable section

namespace Skein

namespace Bigon

variable (R : Type*) [CommRing R] (r : Rˣ)
  (φ : StatedSkein orientation R r ≃ₐ[R] OqSL2 R (r ^ 4))
  (hφ : φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![1])) = OqSL2.a ∧
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![-1])) = OqSL2.b ∧
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![-1] ![1])) = OqSL2.c ∧
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![-1] ![-1])) = OqSL2.d)
  (Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r)
  (hΔ : IsCoproduct R r Δ)

include hφ hΔ in
/-- **The exponent of the reversal of the height order.**  When the states on the left edge
decrease with the level, the class of the diagram of parallel arcs with the height order `1` on
the left edge is the class of the diagram with the same states and the height order `-1` times
the power of `q = r²` whose exponent counts `-1` for each two arcs with equal left states and
`1` for each two arcs with different left states. -/
theorem mk_arcs_one_eq_zpow_smul {n : ℕ} {η : Fin n → ℤˣ} (hη : Antitone η) (μ : Fin n → ℤˣ) :
    StatedSkein.mk orientation R r (arcs.tangle 1 η μ) =
      (((r ^ 2) ^ (∑ i, ∑ j ∈ Finset.Ioi i, if η i = η j then (-1 : ℤ) else 1) : Rˣ) : R) •
        StatedSkein.mk orientation R r (arcs.tangle (-1) η μ) := by
  have h : (∑ i, ∑ j ∈ Finset.Ioi i, if η i = η j then (-1 : ℤ) else 1) =
      -∑ i, ∑ j ∈ Finset.Ioi i, if η i = η j then (1 : ℤ) else -1 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [mk_arcs_neg_one_eq_zpow_smul R r φ hφ Δ hΔ hη μ, smul_smul, ← Units.val_mul, ← zpow_add, h,
    neg_add_cancel, zpow_zero, Units.val_one, one_smul]

/-- **The exponent of the reversal of the height order in closed form.**  For a sequence `η` of
states with `p` entries `1` and `m` entries `-1`, twice the number which counts `-1` for each
two entries that are equal and `1` for each two entries that differ is
`2 p m + p + m - p² - m²`. -/
theorem two_mul_sum_Ioi_ite {n : ℕ} (η : Fin n → ℤˣ) :
    2 * ∑ i, ∑ j ∈ Finset.Ioi i, (if η i = η j then (-1 : ℤ) else 1) =
      2 * ((Finset.univ.filter (η · = 1)).card : ℤ) * ((Finset.univ.filter (η · = -1)).card : ℤ) +
        ((Finset.univ.filter (η · = 1)).card : ℤ) + ((Finset.univ.filter (η · = -1)).card : ℤ) -
        ((Finset.univ.filter (η · = 1)).card : ℤ) ^ 2 -
        ((Finset.univ.filter (η · = -1)).card : ℤ) ^ 2 := by
  set s : Fin n → ℤ := fun i => ((η i : ℤˣ) : ℤ) with hs
  have hval : ∀ i, s i = (if η i = 1 then (1 : ℤ) else 0) - (if η i = -1 then (1 : ℤ) else 0) :=
    fun i => by rcases Int.units_eq_one_or (η i) with h | h <;> simp [hs, h]
  have hone : ∀ i, (1 : ℤ) = (if η i = 1 then (1 : ℤ) else 0) + (if η i = -1 then (1 : ℤ) else 0) :=
    fun i => by rcases Int.units_eq_one_or (η i) with h | h <;> simp [h]
  have hite : ∀ i j, (if η i = η j then (-1 : ℤ) else 1) = -(s i * s j) := fun i j => by
    rcases Int.units_eq_one_or (η i) with h | h <;>
      rcases Int.units_eq_one_or (η j) with h' | h' <;> simp [hs, h, h']
  have hsq : ∀ i, s i * s i = 1 := fun i => by
    rcases Int.units_eq_one_or (η i) with h | h <;> simp [hs, h]
  have hsum : ∑ i, s i = ((Finset.univ.filter (η · = 1)).card : ℤ) -
      ((Finset.univ.filter (η · = -1)).card : ℤ) := by
    rw [Finset.sum_congr rfl fun i _ => hval i, Finset.sum_sub_distrib, Finset.sum_boole,
      Finset.sum_boole]
  have hcard : (n : ℤ) = ((Finset.univ.filter (η · = 1)).card : ℤ) +
      ((Finset.univ.filter (η · = -1)).card : ℤ) := by
    have h1 : ∑ _i : Fin n, (1 : ℤ) = n := by simp
    rw [← h1, Finset.sum_congr rfl fun i _ => hone i, Finset.sum_add_distrib, Finset.sum_boole,
      Finset.sum_boole]
  have hoff := Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag fun i j : Fin n => s i * s j
  have hcompl : ∀ i, ∑ j ∈ ({i} : Finset (Fin n))ᶜ, s j * s i = (∑ j, s j) * s i - 1 := fun i => by
    rw [Finset.sum_mul, Fintype.sum_eq_add_sum_compl i fun j => s j * s i, hsq]
    ring
  have htwo : 2 * ∑ i, ∑ j ∈ Finset.Ioi i, (if η i = η j then (-1 : ℤ) else 1) =
      -∑ i, ∑ j ∈ Finset.Ioi i, (s j * s i + s i * s j) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hite]
    ring
  rw [htwo, hoff, Finset.sum_congr rfl fun i _ => hcompl i, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hsum]
  have h1 : ∑ _i : Fin n, (1 : ℤ) = n := by simp
  rw [h1, hcard]
  ring

end Bigon

end Skein
