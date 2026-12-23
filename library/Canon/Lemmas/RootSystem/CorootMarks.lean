/-
The marks of the coroot of a root, and the Coxeter numbers as one more than their sums.
-/
import Canon.Lemmas.RootSystem.WallCaseSplit

/-!
# Marks of a coroot

Let `C` be a Cartan datum on a finite index type and `β` a root.  The *marks* of the coroot
`β^∨` are the integers `m_i = ⟨ϖ_i, β^∨⟩ = C.corootPairing β (Pi.single i 1)`, the coefficients
of the simple coroots in `β^∨`: the pairing with `β^∨` is additive in the weight
(`corootPairing_add_of_mem_roots`), so `⟨x, β^∨⟩ = ∑ i, x i * m_i`
(`corootPairing_eq_sum_of_mem_roots`).

The marks satisfy the linear equations of the Cartan matrix,
`∑ i, m_i * a i l = ⟨α_l, β^∨⟩` (`sum_corootPairing_single_mul_cartan`), where
`⟨α_l, β^∨⟩ (β, β) = (α_l, α_l) ⟨β, α_l^∨⟩` (`corootPairing_simpleRoot_mul_rootNorm`), and
`∑ l, m_l * ⟨β, α_l^∨⟩ = 2` (`sum_corootPairing_single_mul_toWeight`).

For an indecomposable datum of finite type the Coxeter number is one more than the sum of the
marks of the coroot of the highest short root, and the dual Coxeter number is one more than the
sum of the comarks; so the wall `⟨x + ρ, β^∨⟩ = ℓ` of the alcove is the set of weights with
`∑ i, x i * m_i = ℓ - h + 1`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

omit [DecidableEq I] in
/-- The pairing with the coroot of a root is additive in the weight. -/
theorem corootPairing_add_of_mem_roots {β : I → ℤ} (hβ : β ∈ C.roots) (x y : I → ℤ) :
    C.corootPairing β (x + y) = C.corootPairing β x + C.corootPairing β y := by
  apply Int.eq_of_mul_eq_mul_right (C.rootNorm_pos_of_mem_roots hβ).ne'
  rw [add_mul, corootPairing_mul_rootNorm C hβ, corootPairing_mul_rootNorm C hβ,
    corootPairing_mul_rootNorm C hβ, form_add_right]
  ring

/-- The pairing with the coroot of a root is the combination of its marks:
`⟨x, β^∨⟩ = ∑ i, x i ⟨ϖ_i, β^∨⟩`. -/
theorem corootPairing_eq_sum_of_mem_roots {β : I → ℤ} (hβ : β ∈ C.roots) (x : I → ℤ) :
    C.corootPairing β x = ∑ i, x i * C.corootPairing β (Pi.single i 1) := by
  apply Int.eq_of_mul_eq_mul_right (C.rootNorm_pos_of_mem_roots hβ).ne'
  rw [corootPairing_mul_rootNorm C hβ, Finset.sum_mul]
  simp_rw [mul_assoc, corootPairing_mul_rootNorm C hβ]
  simp only [form, Pi.single_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ i) h)]
  simp
  ring

/-- The marks of the coroot of a root satisfy the equations of the Cartan matrix:
`∑ i, ⟨ϖ_i, β^∨⟩ a i l = ⟨α_l, β^∨⟩`. -/
theorem sum_corootPairing_single_mul_cartan {β : I → ℤ} (hβ : β ∈ C.roots) (l : I) :
    ∑ i, C.corootPairing β (Pi.single i 1) * C.cartan i l =
      C.corootPairing β (C.simpleRoot l) := by
  rw [corootPairing_eq_sum_of_mem_roots C hβ (C.simpleRoot l)]
  exact Finset.sum_congr rfl fun i _ => by rw [simpleRoot, mul_comm]

/-- The pairing of a simple root with the coroot of a root `β`, in terms of the pairing of `β`
with the simple coroot: `⟨α_l, β^∨⟩ (β, β) = (α_l, α_l) ⟨β, α_l^∨⟩`, with
`(α_l, α_l) = 2 d l`. -/
theorem corootPairing_simpleRoot_mul_rootNorm {β : I → ℤ} (hβ : β ∈ C.roots) (l : I) :
    C.corootPairing β (C.simpleRoot l) * C.rootNorm β = 2 * C.d l * C.toWeight β l := by
  rw [corootPairing_mul_rootNorm C hβ, ← toWeight_single, form_toWeight_comm, form_single_left]
  ring

/-- The marks of the coroot of a root `β`, weighted by the pairings of `β` with the simple
coroots, add up to `2`: `∑ l, ⟨ϖ_l, β^∨⟩ ⟨β, α_l^∨⟩ = ⟨β, β^∨⟩ = 2`. -/
theorem sum_corootPairing_single_mul_toWeight {β : I → ℤ} (hβ : β ∈ C.roots) :
    ∑ l, C.corootPairing β (Pi.single l 1) * C.toWeight β l = 2 := by
  rw [← corootPairing_toWeight_self hβ, corootPairing_eq_sum_of_mem_roots C hβ (C.toWeight β)]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The Coxeter number of an indecomposable datum of finite type is one more than the sum of the
marks of the coroot of the highest short root. -/
theorem IsFiniteType.coxeterNumber_eq_sum (hC : C.IsFiniteType) (hI : C.IsIndecomposable) :
    (C.coxeterNumber : ℤ) = 1 + ∑ i, C.corootPairing C.highestShortRoot (Pi.single i 1) := by
  have hφ := (hC.isGreatest_highestShortRoot hI).1.1
  have hsum : C.corootPairing C.highestShortRoot C.rho =
      ∑ i, C.corootPairing C.highestShortRoot (Pi.single i 1) := by
    rw [corootPairing_eq_sum_of_mem_roots C hφ C.rho]
    exact Finset.sum_congr rfl fun i _ => by rw [rho, one_mul]
  have hnonneg : 0 ≤ C.corootPairing C.highestShortRoot C.rho := by
    rw [hsum]
    exact Finset.sum_nonneg fun i _ =>
      le_trans zero_le_one (hC.one_le_corootPairing_highestShortRoot_single C hI i)
  rw [coxeterNumber, Nat.cast_add, Int.toNat_of_nonneg hnonneg, hsum]
  push_cast
  ring

/-- The wall of the alcove of the highest short root in terms of the marks `m_i` of its coroot:
`⟨x + ρ, φ^∨⟩ = ∑ i, x i m_i + h - 1`, with `h` the Coxeter number. -/
theorem IsFiniteType.corootPairing_highestShortRoot_add_rho (hC : C.IsFiniteType)
    (hI : C.IsIndecomposable) (x : I → ℤ) :
    C.corootPairing C.highestShortRoot (x + C.rho) =
      ∑ i, x i * C.corootPairing C.highestShortRoot (Pi.single i 1) + C.coxeterNumber - 1 := by
  have hφ := (hC.isGreatest_highestShortRoot hI).1.1
  rw [hC.coxeterNumber_eq_sum C hI, corootPairing_add_of_mem_roots C hφ,
    corootPairing_eq_sum_of_mem_roots C hφ x, corootPairing_eq_sum_of_mem_roots C hφ C.rho]
  have : ∑ i, C.rho i * C.corootPairing C.highestShortRoot (Pi.single i 1) =
      ∑ i, C.corootPairing C.highestShortRoot (Pi.single i 1) :=
    Finset.sum_congr rfl fun i _ => by rw [rho, one_mul]
  rw [this]
  ring

/-- The dual Coxeter number is one more than the sum of the comarks. -/
theorem dualCoxeterNumber_eq_sum_comark : C.dualCoxeterNumber = 1 + ∑ i, C.comark i := by
  rw [← dualCoxeterNumberOfComarks_eq_dualCoxeterNumber, dualCoxeterNumberOfComarks]

/-- The wall of the alcove of the highest root in terms of the comarks:
`⟨x + ρ, θ^∨⟩ = ∑ i, x i a_i^∨ + h^∨ - 1`, with `h^∨` the dual Coxeter number. -/
theorem corootPairing_highestRoot_add_rho (x : I → ℤ) :
    C.corootPairing C.highestRoot (x + C.rho) =
      ∑ i, x i * (C.comark i : ℤ) + C.dualCoxeterNumber - 1 := by
  rw [corootPairing_highestRoot_add, corootPairing_highestRoot_eq_sum_comark, ← sum_comark,
    dualCoxeterNumber_eq_sum_comark]
  push_cast
  have : ∑ i, (C.comark i : ℤ) * x i = ∑ i, x i * (C.comark i : ℤ) :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [this]
  ring

end CartanDatum

end QuantumGroup
