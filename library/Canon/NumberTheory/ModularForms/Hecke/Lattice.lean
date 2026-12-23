import Canon.NumberTheory.ModularForms.ModularFunction
import Canon.NumberTheory.ModularForms.Lattice

open scoped Pointwise

noncomputable section

namespace Complex

/-- A full lattice in `ℂ`: a subgroup `Λ = ℤ ω₁ + ℤ ω₂ ⊂ ℂ` spanned by two `ℝ`-linearly
independent complex numbers (a Mathlib `PeriodPair`). Only the submodule is recorded; the basis is
not part of the data. Milne's set `L`, whose free abelian group is `D`.

Original citation: Milne, Modular Functions and Modular Forms, p. 70.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 24, §24.2, equations (1), (2).
Catalogue: nt-con-free-abelian-group-on-the-full-lattices-in-c. -/
@[ext]
structure FullLattice : Type where
  /-- The underlying subgroup of `ℂ`. -/
  toSubmodule : Submodule ℤ ℂ
  /-- It is spanned by an `ℝ`-basis `(ω₁, ω₂)` of `ℂ`. -/
  exists_periodPair : ∃ L : PeriodPair, L.lattice = toSubmodule

namespace FullLattice

/-- The homothety `Λ ↦ c Λ` of full lattices by `c ∈ ℂˣ`: `c Λ = ℤ (c ω₁) + ℤ (c ω₂)` is again a
full lattice. For `c = n` a positive integer this is Milne's `nΛ`.

Original citation: Milne, Modular Functions and Modular Forms, p. 70.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 24, §24.2, equations (1), (2).
Catalogue: nt-con-homothety-operator-r-n-on-lattices. -/
instance instSMulUnits : SMul ℂˣ FullLattice where
  smul c Λ := ⟨c • Λ.toSubmodule, by
    obtain ⟨L, hL⟩ := Λ.exists_periodPair
    refine ⟨⟨c * L.ω₁, c * L.ω₂, LinearIndependent.pair_iff.2 fun s t hst =>
      LinearIndependent.pair_iff.1 L.indep s t ?_⟩, ?_⟩
    · simp only [Complex.real_smul] at hst ⊢
      have h : (c : ℂ) * (s * L.ω₁ + t * L.ω₂) = 0 := by linear_combination hst
      exact (mul_eq_zero.1 h).resolve_left c.ne_zero
    · rw [← hL]
      change Submodule.span ℤ {(c : ℂ) * L.ω₁, (c : ℂ) * L.ω₂} =
        c • Submodule.span ℤ {L.ω₁, L.ω₂}
      rw [Units.smul_def, Submodule.smul_span, Set.smul_set_insert, Set.smul_set_singleton,
        smul_eq_mul, smul_eq_mul]⟩

/-- The abstract Hecke operator `T(n) : D → D`, the `ℤ`-linear map with
`T(n)[Λ] = Σ [Λ']`, the sum over the full lattices `Λ' ⊆ Λ` of index `[Λ : Λ'] = n`. The sum is
finite for `n ≥ 1` (every such `Λ'` contains `nΛ`); for `n = 0` there is no such `Λ'` (a full
sublattice has finite index), so `T(0) = 0`.

Original citation: Milne, Modular Functions and Modular Forms, p. 70.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 24, §24.2, equations (1), (2).
Catalogue: nt-con-hecke-operator-8. -/
def heckeOperator (n : ℕ) : FreeAbelianGroup FullLattice →+ FreeAbelianGroup FullLattice :=
  FreeAbelianGroup.lift fun Λ =>
    ∑ᶠ Λ' ∈ {Λ' : FullLattice | Λ'.toSubmodule ≤ Λ.toSubmodule ∧
      Λ'.toSubmodule.toAddSubgroup.relIndex Λ.toSubmodule.toAddSubgroup = n},
      FreeAbelianGroup.of Λ'

/-- The homothety operator `R(n) : D → D`, the `ℤ`-linear map with `R(n)[Λ] = [nΛ]` for
`n ≥ 1`. For `n = 0` the subgroup `0 Λ = 0` is not a lattice, and `R(0)` is taken to be `0`.

Original citation: Milne, Modular Functions and Modular Forms, p. 70.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 24, §24.2, equations (1), (2).
Catalogue: nt-con-homothety-operator-r-n-on-lattices. -/
def homothetyOperator (n : ℕ) : FreeAbelianGroup FullLattice →+ FreeAbelianGroup FullLattice :=
  if h : (n : ℂ) = 0 then 0 else FreeAbelianGroup.map (Units.mk0 (n : ℂ) h • ·)

/-- The transpose action `T⋆F` of a `ℤ`-linear operator `T : D → D` on a function
`F : L → ℂ`: extend `F` linearly to `D` by `F(Σ nᵢ[Λᵢ]) = Σ nᵢ F(Λᵢ)` and set
`(T⋆F)(Λ) = F(T[Λ])`. For `T = T(n)` this is `Σ F(Λ₀)` over the sublattices `Λ₀ ⊆ Λ` of index
`n`.

Original citation: Milne, Modular Functions and Modular Forms, p. 71.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 24, §24.2, after Corollary 24.12.
Catalogue: nt-def-transpose-action-of-a-lattice-operator-on-functions. -/
def transposeAction (T : FreeAbelianGroup FullLattice →+ FreeAbelianGroup FullLattice)
    (F : FullLattice → ℂ) : FullLattice → ℂ :=
  fun Λ => FreeAbelianGroup.lift F (T (FreeAbelianGroup.of Λ))

end FullLattice

end Complex

namespace PeriodPair

/-- The sublattice `Λα = ℤ (a ω₁ + b ω₂) + ℤ (c ω₁ + d ω₂)` of `Λ = ℤ ω₁ + ℤ ω₂` attached to the
basis `L = (ω₁, ω₂)` and to `α = (a b; c d) ∈ M(n)`, an integer matrix of determinant `n`
(Mathlib's `FixedDetMatrix (Fin 2) ℤ n`). The rows of `α` give the new basis. For `n ≥ 1` it is a
full sublattice of index `n` in `Λ`; for `n = 0` it is not a full lattice.

Original citation: Milne, Modular Functions and Modular Forms, Remark 5.14.
See more: Scholl, Modular forms, Part III lecture notes (2016), §3, before Proposition 3.5.
Catalogue: nt-con-sublattice-associated-to-a-matrix-m-n. -/
def sublattice (L : PeriodPair) {n : ℤ} (α : FixedDetMatrix (Fin 2) ℤ n) : Submodule ℤ ℂ :=
  Submodule.span ℤ {(α.1 0 0 : ℂ) * L.ω₁ + α.1 0 1 * L.ω₂, (α.1 1 0 : ℂ) * L.ω₁ + α.1 1 1 * L.ω₂}

/-- For `α = (a b; c d) ∈ M(n)` with `n ≠ 0`, the basis `(a ω₁ + b ω₂, c ω₁ + d ω₂)` of the
sublattice `Λα` as a `PeriodPair`: it is `ℝ`-linearly independent because `det α = n ≠ 0`, and its
lattice is `L.sublattice α`.

Original citation: Milne, Modular Functions and Modular Forms, Remark 5.14.
See more: Scholl, Modular forms, Part III lecture notes (2016), §3, before Proposition 3.5.
Catalogue: nt-con-sublattice-associated-to-a-matrix-m-n. -/
def sublatticePair (L : PeriodPair) {n : ℤ} (α : FixedDetMatrix (Fin 2) ℤ n) (hn : n ≠ 0) :
    PeriodPair where
  ω₁ := (α.1 0 0 : ℂ) * L.ω₁ + α.1 0 1 * L.ω₂
  ω₂ := (α.1 1 0 : ℂ) * L.ω₁ + α.1 1 1 * L.ω₂
  indep := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have h := LinearIndependent.pair_iff.1 L.indep (s * α.1 0 0 + t * α.1 1 0)
      (s * α.1 0 1 + t * α.1 1 1) (by
        simp only [Complex.real_smul] at hst ⊢
        push_cast
        linear_combination hst)
    have hdet : (α.1 0 0 * α.1 1 1 - α.1 0 1 * α.1 1 0 : ℤ) = n := by
      rw [← Matrix.det_fin_two]; exact α.2
    have hdetR : ((α.1 0 0 : ℝ) * α.1 1 1 - α.1 0 1 * α.1 1 0) = n := by exact_mod_cast hdet
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    constructor
    · have e : s * (n : ℝ) = 0 := by
        linear_combination (α.1 1 1 : ℝ) * h.1 - (α.1 1 0 : ℝ) * h.2 - s * hdetR
      exact (mul_eq_zero.1 e).resolve_right hnR
    · have e : t * (n : ℝ) = 0 := by
        linear_combination (α.1 0 0 : ℝ) * h.2 - (α.1 0 1 : ℝ) * h.1 - t * hdetR
      exact (mul_eq_zero.1 e).resolve_right hnR

end PeriodPair
