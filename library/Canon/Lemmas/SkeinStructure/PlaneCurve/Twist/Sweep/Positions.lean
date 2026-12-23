/-
The positions of the cells on the two sides of a jump.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Chains

/-!
# Positions of cells at a jump

At the even index `J` a cell of content `c` has the positions `v` with `D ∣ v + J c`; at the
neighbouring index `J - σ` it has the positions `v + σ c`.  As twice every difference of contents
divides `D`, moving to the neighbour keeps the strict order of the positions.

## Main definitions

* `SkeinStructure.PlaneCurve.KeepsOrder`: moving by the signed content keeps the strict order.

## Main results

* `SkeinStructure.PlaneCurve.keepsOrder_of_dvd`: the order is kept.
-/

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- The content of a cell is less in absolute value than the number of cells. -/
theorem abs_content_lt_card {μ : YoungDiagram} {p : ℕ × ℕ} (hp : p ∈ μ.cells) :
    |content p| < μ.cells.card := by
  have hcol : (Finset.range (p.1 + 1)).image (fun i => (i, p.2)) ⊆ μ.cells := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
    exact μ.up_left_mem (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) le_rfl hp
  have hrow : (Finset.range (p.2 + 1)).image (fun j => (p.1, j)) ⊆ μ.cells := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq
    exact μ.up_left_mem le_rfl (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hp
  have h1 := Finset.card_le_card hcol
  have h2 := Finset.card_le_card hrow
  rw [Finset.card_image_of_injective _ fun a b h => congrArg Prod.fst h, Finset.card_range] at h1
  rw [Finset.card_image_of_injective _ fun a b h => congrArg Prod.snd h, Finset.card_range] at h2
  simp only [content, abs_lt]
  omega

/-- The residue of a cell is below the period. -/
theorem cellResidue_lt {D j : ℕ} (hD : 0 < D) (p : ℕ × ℕ) : cellResidue D j p < D := by
  have := Int.emod_lt_of_pos (-((j : ℤ) * content p)) (by exact_mod_cast hD : (0 : ℤ) < D)
  have := Int.emod_nonneg (-((j : ℤ) * content p)) (by exact_mod_cast hD.ne' : (D : ℤ) ≠ 0)
  rw [cellResidue]
  omega

/-- The residue of a cell is one of its positions. -/
theorem dvd_cellResidue_add {D j : ℕ} (hD : 0 < D) (p : ℕ × ℕ) :
    (D : ℤ) ∣ cellResidue D j p + j * content p := by
  rw [cellResidue, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hD.ne'))]
  exact ⟨-(-((j : ℤ) * content p) / D), by
    have := Int.emod_add_mul_ediv (-((j : ℤ) * content p)) D
    linarith⟩

/-- A position below the period is the residue. -/
theorem cellResidue_eq {D j : ℕ} {p : ℕ × ℕ} {v : ℕ} (hv : v < D)
    (h : (D : ℤ) ∣ v + j * content p) : cellResidue D j p = v := by
  obtain ⟨a, ha⟩ := h
  have : -((j : ℤ) * content p) % D = v := by
    rw [show -((j : ℤ) * content p) = v + D * -a by linarith, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by omega)]
  rw [cellResidue, this, Int.toNat_natCast]

variable {n D J : ℕ} {σ v v' c c' : ℤ}

/-- The gap of two positions of contents at distance `q` is a multiple of `2 q`. -/
theorem two_mul_dvd_sub (hdiv : ∀ q, 0 < q → q ≤ 2 * n → 2 * q ∣ D) (hJ : 2 ∣ J)
    (hc : |c - c'| ≤ 2 * n) (hne : c ≠ c') (hv : (D : ℤ) ∣ v + J * c)
    (hv' : (D : ℤ) ∣ v' + J * c') : 2 * (c - c') ∣ v' - v := by
  have hq : 2 * (c - c').natAbs ∣ D :=
    hdiv _ (Int.natAbs_pos.2 (sub_ne_zero.2 hne)) (by rw [abs_le] at hc; omega)
  have hqD : 2 * (c - c') ∣ (D : ℤ) := by
    rw [← Int.natAbs_dvd, Int.natAbs_mul]
    exact_mod_cast hq
  obtain ⟨a, rfl⟩ := hJ
  have h1 : 2 * (c - c') ∣ ((2 * a : ℕ) : ℤ) * (c - c') := ⟨a, by push_cast; ring⟩
  have h2 := (hqD.trans (dvd_sub hv' hv)).add h1
  have h3 : v' + ((2 * a : ℕ) : ℤ) * c' - (v + ((2 * a : ℕ) : ℤ) * c) +
      ((2 * a : ℕ) : ℤ) * (c - c') = v' - v := by ring
  rwa [h3] at h2

/-- Moving every position by the signed content keeps the strict order of the positions of
contents at distance at most `2 n`. -/
def KeepsOrder (n D J : ℕ) (σ : ℤ) : Prop :=
  ∀ ⦃v v' c c' : ℤ⦄, |c - c'| ≤ 2 * n → (D : ℤ) ∣ v + J * c → (D : ℤ) ∣ v' + J * c' → v < v' →
    v + σ * c < v' + σ * c'

/-- **The order is kept.** It is when twice every difference of contents divides the period and
the index is even. -/
theorem keepsOrder_of_dvd (hdiv : ∀ q, 0 < q → q ≤ 2 * n → 2 * q ∣ D) (hJ : 2 ∣ J)
    (hσ : σ = 1 ∨ σ = -1) : KeepsOrder n D J σ := by
  intro v v' c c' hc hv hv' h
  rcases eq_or_ne c c' with rfl | hne
  · omega
  have h1 := Int.le_of_dvd (by omega : 0 < v' - v)
    ((abs_dvd _ _).2 (two_mul_dvd_sub hdiv hJ hc hne hv hv'))
  have h2 : |c - c'| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 hne)
  rw [abs_mul, abs_two] at h1
  rcases hσ with rfl | rfl <;> rcases abs_cases (c - c') with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

end SkeinStructure.PlaneCurve

end
