/-
The case split for the upper wall of the alcove: a dominant weight on the wall, or `E₈` at
level `30`.
-/
import Canon.Lemmas.RootSystem.HighestExists
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# Weights on the upper wall of the alcove: the case split

Let `C` be a simple Cartan datum, `β` its highest short root `φ` or its highest root `θ`, and
`m_i = ⟨ϖ_i, β^∨⟩` the marks of the coroot of `β`.  The upper wall of the alcove at level `ℓ` is
the set of weights `x` with `⟨x + ρ, β^∨⟩ = ℓ`, and `⟨ρ, β^∨⟩ + 1` is the Coxeter number (for
`φ`) or the dual Coxeter number (for `θ`).

The marks are positive (`one_le_corootPairing_highestShortRoot_single`, and `comark_pos` for
`θ`).  So either some mark is `1` or the level exceeds the Coxeter number, or else all marks are
at least `2` and the level is the Coxeter number.  The first case has a dominant weight on the
wall; the second case is `E₈`, where the Coxeter number is `30`.  The two theorems of this file
draw this conclusion from the three inputs, which are hypotheses here: the weights on the wall,
the identification of the data with all marks at least `2`, and the Coxeter numbers of `E₈`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The short roots are stable under the reflections of the root lattice. -/
theorem rootReflection_mem_shortRoots (i : I) {β : I → ℤ} (hβ : β ∈ C.shortRoots) :
    C.rootReflection i β ∈ C.shortRoots :=
  ⟨C.rootReflection_mem_roots i hβ.1, fun γ hγ => by
    rw [rootNorm_rootReflection]
    exact hβ.2 γ hγ⟩

/-- All coefficients of the highest short root of an indecomposable datum of finite type are
positive. -/
theorem IsFiniteType.highestShortRoot_pos (hC : C.IsFiniteType) (hI : C.IsIndecomposable)
    (i : I) : 0 < C.highestShortRoot i := by
  have hφ := hC.isGreatest_highestShortRoot hI
  exact hC.pos_of_maximal hI (fun _ h => h.1) (fun i _ hβ => C.rootReflection_mem_shortRoots i hβ)
    ⟨hφ.1, fun _ hγ _ => hφ.2 hγ⟩ i

/-- The marks of the coroot of the highest short root of an indecomposable datum of finite type
are positive: `1 ≤ ⟨ϖ_i, φ^∨⟩`. -/
theorem IsFiniteType.one_le_corootPairing_highestShortRoot_single (hC : C.IsFiniteType)
    (hI : C.IsIndecomposable) (i : I) :
    1 ≤ C.corootPairing C.highestShortRoot (Pi.single i 1) := by
  have hφ := hC.isGreatest_highestShortRoot hI
  have hpos := hC.highestShortRoot_pos C hI i
  have hnorm := C.rootNorm_pos_of_mem_roots hφ.1.1
  have hle : C.rootNorm C.highestShortRoot ≤ 2 * C.d i := by
    have := hφ.1.2 _ (C.single_mem_roots i)
    rwa [rootNorm_single] at this
  have hkey := C.corootPairing_mul_rootNorm hφ.1.1 (Pi.single i 1)
  have hform : C.form C.highestShortRoot (Pi.single i 1) = C.highestShortRoot i * C.d i := by
    simp [form, Pi.single_apply]
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  by_contra hlt
  have h0 : C.corootPairing C.highestShortRoot (Pi.single i 1) ≤ 0 := by omega
  have h1 : C.corootPairing C.highestShortRoot (Pi.single i 1) * C.rootNorm C.highestShortRoot
      ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 hnorm.le
  have h2 : 0 < C.highestShortRoot i * C.d i := mul_pos hpos hd
  rw [hkey, hform] at h1
  omega

/-- The case split for the wall of the highest short root, from its three inputs.  For a simple
datum and `ℓ` at least the Coxeter number and prime to the lacing number: either the upper wall
`⟨x + ρ, φ^∨⟩ = ℓ` has a dominant weight, or the datum is of type `E₈` and `ℓ = 30`.  The inputs
are: a dominant weight on the wall when a mark of `φ^∨` is `1` or `ℓ` exceeds the Coxeter number
(`hwall`), the type `E₈` of a datum with all marks at least `2` and Coxeter number prime to the
lacing number (`htype`), and the Coxeter number `30` of `E₈` (`hcox`). -/
theorem exists_isDominant_corootPairing_highestShortRoot_add_rho_eq_or_E₈_of (hC : C.IsSimple)
    (hwall : ∀ ℓ : ℕ, C.coxeterNumber ≤ ℓ →
      ((∃ i, C.corootPairing C.highestShortRoot (Pi.single i 1) = 1) ∨ C.coxeterNumber < ℓ) →
      ∃ x : I → ℤ, C.IsDominant x ∧ C.corootPairing C.highestShortRoot (x + C.rho) = ℓ)
    (htype : (∀ i, 2 ≤ C.corootPairing C.highestShortRoot (Pi.single i 1)) →
      C.coxeterNumber.Coprime C.lacingNumber →
      ∃ e : I ≃ Fin 8, ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j))
    (hcox : ∀ e : I ≃ Fin 8, (∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) →
      C.coxeterNumber = 30)
    {ℓ : ℕ} (hℓ : C.coxeterNumber ≤ ℓ) (hd : ℓ.Coprime C.lacingNumber) :
    (∃ x : I → ℤ, C.IsDominant x ∧
        C.corootPairing C.highestShortRoot (x + C.rho) = ℓ) ∨
      ((∃ e : I ≃ Fin 8, ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) ∧ ℓ = 30) := by
  by_cases h : (∃ i, C.corootPairing C.highestShortRoot (Pi.single i 1) = 1) ∨
      C.coxeterNumber < ℓ
  · exact Or.inl (hwall ℓ hℓ h)
  · rw [not_or, not_exists, not_lt] at h
    have hℓeq : ℓ = C.coxeterNumber := le_antisymm h.2 hℓ
    have hmarks : ∀ i, 2 ≤ C.corootPairing C.highestShortRoot (Pi.single i 1) := fun i => by
      have h1 := hC.1.one_le_corootPairing_highestShortRoot_single C hC.2.1 i
      have h2 := h.1 i
      omega
    obtain ⟨e, he⟩ := htype hmarks (hℓeq ▸ hd)
    exact Or.inr ⟨⟨e, he⟩, hℓeq.trans (hcox e he)⟩

/-- The case split for the wall of the highest root, from its three inputs.  For a simple datum
and `m` at least the dual Coxeter number: either the upper wall `⟨x + ρ, θ^∨⟩ = m` has a
dominant weight, or the datum is of type `E₈` and `m = 30`.  The inputs are: a dominant weight
on the wall when a comark is `1` or `m` exceeds the dual Coxeter number (`hwall`), the type `E₈`
of a datum with all comarks at least `2` (`htype`), and the dual Coxeter number `30` of `E₈`
(`hcox`). -/
theorem exists_isDominant_corootPairing_highestRoot_add_rho_eq_or_E₈_of (hC : C.IsSimple)
    (hwall : ∀ m : ℕ, C.dualCoxeterNumber ≤ m →
      ((∃ i, C.comark i = 1) ∨ C.dualCoxeterNumber < m) →
      ∃ x : I → ℤ, C.IsDominant x ∧ C.corootPairing C.highestRoot (x + C.rho) = m)
    (htype : (∀ i, 2 ≤ C.comark i) →
      ∃ e : I ≃ Fin 8, ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j))
    (hcox : ∀ e : I ≃ Fin 8, (∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) →
      C.dualCoxeterNumber = 30)
    {m : ℕ} (hm : C.dualCoxeterNumber ≤ m) :
    (∃ x : I → ℤ, C.IsDominant x ∧ C.corootPairing C.highestRoot (x + C.rho) = m) ∨
      ((∃ e : I ≃ Fin 8, ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) ∧ m = 30) := by
  by_cases h : (∃ i, C.comark i = 1) ∨ C.dualCoxeterNumber < m
  · exact Or.inl (hwall m hm h)
  · rw [not_or, not_exists, not_lt] at h
    have hmeq : m = C.dualCoxeterNumber := le_antisymm h.2 hm
    have hmarks : ∀ i, 2 ≤ C.comark i := fun i => by
      have h1 := C.comark_pos (hC.1.exists_isGreatest_roots hC.2.1) i
      have h2 := h.1 i
      omega
    obtain ⟨e, he⟩ := htype hmarks
    exact Or.inr ⟨⟨e, he⟩, hmeq.trans (hcox e he)⟩

end CartanDatum

end QuantumGroup
