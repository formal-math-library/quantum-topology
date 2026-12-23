/-
The normalisation of the projector traces of the Verlinde algebra.
-/
import Canon.Lemmas.RootSystem.LevelWeights
import Canon.Lemmas.RootSystem.Walls.AlcoveWeights
import Canon.Lemmas.RootSystem.WeylProductSquares
import Canon.Lemmas.Tilting.Modular.Alcove
import Canon.Lemmas.Verlinde.Numbers

/-!
# The projector traces are the squares of the normalised quantum dimensions

Let `C` be the Cartan datum of a simple Lie algebra, `k` a level, `m` its lacing number and
`ℓ = m (k + h^∨)`.  The weights of level `k` are the weights of the alcove at `ℓ`, and the
constant of `Verlinde.projectorTrace` is the index of the lattice of translations at `ℓ` in the
weight lattice.  Hence the projector traces sum to `1`, so that with the quantum dimensions
`d σ = C.sinWeylDim ℓ σ` and `w = ∑ d σ ^ 2` the trace at `σ` is `d σ ^ 2 / w` and the Verlinde
number of genus `g` is `∑ σ, (√w / d σ) ^ (2 g - 2)`, the dimension of the state space of genus
`g` of the category of the quantum group.

## Main statements

* `Verlinde.sum_projectorTrace`
* `Verlinde.projectorTrace_eq_sinWeylDim_sq_div`
* `Verlinde.number_eq_sum_zpow`
-/

open QuantumGroup

namespace Verlinde

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

omit [DecidableEq I] in
/-- The weights of level `k` are the weights of the alcove at `m (k + h^∨)`. -/
theorem coe_levelWeights_eq_alcove (hC : C.IsSimple) (k : ℕ) :
    (levelWeights C k : Set (I → ℤ)) =
      C.alcove (C.lacingNumber * (k + C.dualCoxeterNumber)) := by
  rw [LevelWeights.coe_eq, CartanDatum.alcove, if_pos (dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ hC.2.1.lacingNumber_pos, CartanDatum.levelWeights_eq_alcoveLong,
    CartanDatum.alcoveLong]

omit [DecidableEq I] in
/-- The weight `0` lies in the alcove at `m (k + h^∨)`. -/
theorem zero_mem_alcove (hC : C.IsSimple) (k : ℕ) :
    (0 : I → ℤ) ∈ C.alcove (C.lacingNumber * (k + C.dualCoxeterNumber)) := by
  rw [← coe_levelWeights_eq_alcove hC k, LevelWeights.coe_eq,
    CartanDatum.levelWeights_eq_alcoveLong]
  exact C.zero_mem_alcoveLong hC (Nat.le_add_left _ k)

/-- The projector trace is the square of the product of sines over the index of the lattice of
translations at `ℓ = m (k + h^∨)`. -/
theorem projectorTrace_eq_sinWeylProduct (hC : C.IsSimple) (k : ℕ) (σ : I → ℤ) :
    projectorTrace C k σ =
      ((2 : ℝ) ^ hC.1.finite_positiveRoots.toFinset.card *
          C.sinWeylProduct (C.lacingNumber * (k + C.dualCoxeterNumber)) (σ + C.rho)) ^ 2 /
        ((C.cartan.det : ℝ) *
          ∏ i, ((C.lacingNumber * (k + C.dualCoxeterNumber) / C.d i : ℕ) : ℝ)) := by
  have hm : (C.lacingNumber : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hC.2.1.lacingNumber_pos.ne'
  have hd : ∀ i, (((C.lacingNumber * (k + C.dualCoxeterNumber) / C.d i : ℕ)) : ℝ) =
      ((k : ℝ) + C.dualCoxeterNumber) * ((C.lacingNumber : ℝ) / (C.d i : ℝ)) := fun i => by
    rw [Nat.cast_div ((hC.d_dvd_lacingNumber i).mul_right _)
      (Nat.cast_ne_zero.2 (C.d_pos i).ne'), Nat.cast_mul, Nat.cast_add]
    ring
  have hN : (C.rootNorm C.highestRoot : ℝ) = 2 * (C.lacingNumber : ℝ) := by
    rw [hC.rootNorm_highestRoot, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  have hi : ∀ i, (C.rootNorm C.highestRoot : ℝ) / (2 * (C.d i : ℝ)) =
      (C.lacingNumber : ℝ) / (C.d i : ℝ) := fun i => by
    rw [hN, mul_div_mul_left _ _ two_ne_zero]
  simp only [projectorTrace, hd, hi]
  rw [finprod_mem_eq_finite_toFinset_prod _ hC.1.finite_positiveRoots,
    C.sinWeylProduct_eq_prod hC.1, ← Finset.prod_const, ← Finset.prod_mul_distrib,
    ← Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hN]
  refine congrArg₂ (· / ·) (Finset.prod_congr rfl fun β _ => ?_) (by ring)
  rw [mul_assoc (2 : ℝ), Nat.cast_mul, Nat.cast_add, mul_left_comm Real.pi 2,
    mul_div_mul_left _ _ two_ne_zero]

/-- **The projector traces sum to one**: the unitarity of the first row of the `S`-matrix of Kac
and Peterson. -/
theorem sum_projectorTrace (hC : C.IsSimple) (k : ℕ) :
    ∑ σ ∈ levelWeights C k, projectorTrace C k σ = 1 := by
  have hℓ : ∀ i, C.d i ∣ C.lacingNumber * (k + C.dualCoxeterNumber) := fun i =>
    (hC.d_dvd_lacingNumber i).mul_right _
  have h0 := zero_mem_alcove hC k
  simp only [projectorTrace_eq_sinWeylProduct hC, ← Finset.sum_div]
  rw [hC.sum_sq_sinWeylProduct hℓ h0 fun x => by
    rw [← Finset.mem_coe, coe_levelWeights_eq_alcove hC k]]
  refine div_self (mul_ne_zero (Int.cast_ne_zero.2 hC.1.det_cartan_pos.ne')
    (Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 ?_))
  exact (Nat.div_pos (Nat.le_of_dvd
    (Nat.mul_pos hC.2.1.lacingNumber_pos (Nat.add_pos_right k (Nat.succ_pos _))) (hℓ i))
    (C.d_pos i)).ne'

/-- **The projector trace is the square of the normalised quantum dimension.** -/
theorem projectorTrace_eq_sinWeylDim_sq_div (hC : C.IsSimple) (k : ℕ) (σ : I → ℤ) :
    projectorTrace C k σ =
      C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) σ ^ 2 /
        ∑ τ ∈ levelWeights C k,
          C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) τ ^ 2 := by
  set c := projectorTrace C k 0
  have h : ∀ τ, projectorTrace C k τ =
      c * C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) τ ^ 2 := fun τ => by
    have h0 := hC.sinWeylProduct_add_rho_pos (fun i => (hC.d_dvd_lacingNumber i).mul_right _)
      (zero_mem_alcove hC k)
    rw [zero_add] at h0
    simp only [c, projectorTrace_eq_sinWeylProduct hC, CartanDatum.sinWeylDim, zero_add]
    field_simp
  have h1 := sum_projectorTrace hC k
  simp only [h, ← Finset.mul_sum] at h1
  have hne : (∑ τ ∈ levelWeights C k,
      C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) τ ^ 2) ≠ 0 :=
    right_ne_zero_of_mul_eq_one h1
  rw [h, eq_div_iff hne]
  linear_combination C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) σ ^ 2 * h1

/-- **The Verlinde number by quantum dimensions**: `∑ σ, (√w / d σ) ^ (2 g - 2)`, with `w` the
sum of the squares of the quantum dimensions `d σ`. -/
theorem number_eq_sum_zpow (hC : C.IsSimple) (k g : ℕ) :
    number C k g = ∑ σ ∈ levelWeights C k,
      (((√(∑ τ ∈ levelWeights C k,
            C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) τ ^ 2) : ℝ) : ℂ) /
          (C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) σ : ℂ)) ^
        (2 * (g : ℤ) - 2) := by
  rw [LevelWeights.number_eq_sum, ← Finset.sum_coe_sort (levelWeights C k)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hσ := LevelWeights.projectorTrace_pos C k σ.2
  rw [projectorTrace_eq_sinWeylDim_sq_div hC] at hσ ⊢
  set d := C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) σ.1
  set w := ∑ τ ∈ levelWeights C k,
    C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) τ ^ 2
  have hw : 0 < w := (div_pos_iff.1 hσ).elim (·.2) fun h => absurd h.1 (sq_nonneg d).not_gt
  have hsq : ((√w : ℝ) : ℂ) ^ 2 = (w : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hw.le]
  have hd : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun h => by simp [h] at hσ
  rw [show (2 : ℤ) * g - 2 = 2 * ((g : ℤ) - 1) by ring, zpow_mul, zpow_ofNat, div_pow, hsq,
    zpow_sub_one₀ (div_ne_zero (Complex.ofReal_ne_zero.2 hw.ne') (pow_ne_zero 2 hd)),
    zpow_natCast, Complex.ofReal_div, Complex.ofReal_pow, inv_div, inv_div, mul_comm]

end Verlinde
