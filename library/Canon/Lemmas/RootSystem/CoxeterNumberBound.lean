/-
The coroot of the highest short root pairs positively with the Weyl vector.
-/
import Canon.Lemmas.RootSystem.WallCaseSplit

/-!
# The coroot of the highest short root and the Weyl vector

Let `C` be an indecomposable Cartan datum of finite type and `φ` its highest short root.  All
coefficients of `φ` on the simple roots are positive (`IsFiniteType.highestShortRoot_pos`), and
`(φ, φ) = 2 * d j` for some `j`, so
`(φ, ρ) = ∑ i, φ i * d i ≥ d j` and `⟨ρ, φ^∨⟩ = 2 (φ, ρ) / (φ, φ) ≥ 1`
(`IsFiniteType.one_le_corootPairing_highestShortRoot_rho`).  Hence the Coxeter number
`h = ⟨ρ, φ^∨⟩ + 1` is at least `2`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- In an indecomposable datum of finite type the coroot of the highest short root pairs
positively with the Weyl vector: `1 ≤ ⟨ρ, φ^∨⟩`. -/
theorem IsFiniteType.one_le_corootPairing_highestShortRoot_rho {C : CartanDatum I}
    (hC : C.IsFiniteType) (hind : C.IsIndecomposable) :
    1 ≤ C.corootPairing C.highestShortRoot C.rho := by
  have hpos := hC.highestShortRoot_pos C hind
  obtain ⟨j, hj⟩ := C.exists_rootNorm_eq_of_mem_roots (hC.isGreatest_highestShortRoot hind).1.1
  have hd : ∀ i, (0 : ℤ) < C.d i := fun i => by exact_mod_cast C.d_pos i
  have hform : (C.d j : ℤ) ≤ C.form C.highestShortRoot C.rho := by
    have h1 : C.highestShortRoot j * (C.d j * C.rho j) ≤ C.form C.highestShortRoot C.rho :=
      Finset.single_le_sum (f := fun i => C.highestShortRoot i * (C.d i * C.rho i))
        (fun i _ => mul_nonneg (hpos i).le (mul_nonneg (hd i).le (by simp [rho])))
        (Finset.mem_univ j)
    have h2 : (C.d j : ℤ) ≤ C.highestShortRoot j * (C.d j * C.rho j) := by
      simp only [rho, mul_one]
      exact le_mul_of_one_le_left (hd j).le (hpos j)
    exact h2.trans h1
  rw [corootPairing, hj, Int.le_ediv_iff_mul_le (by have := hd j; omega)]
  omega

end CartanDatum

end QuantumGroup
