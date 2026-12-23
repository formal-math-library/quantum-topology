import Canon.NumberTheory.ModularForms.LevelOne.Discriminant

open scoped MatrixGroups ModularForm

open UpperHalfPlane CongruenceSubgroup

noncomputable section

namespace ModularForm

/-- The upper triangular matrix `(a b; 0 d)` with `a, d ∈ ℕ`, `b ∈ ℤ`, as an element of
`GL(2, ℝ)`; for `a d ≥ 1` it lies in the set `M_{ad}` of integral matrices of determinant `ad`, and
the matrices with `ad = n`, `0 ≤ b < d` are the Hermite normal forms representing `Γ₁ \ Mₙ`, i.e.
the index-`n` sublattices of `ℤ²`. When `a d = 0` the matrix is not invertible and the value is the
identity; that case never occurs in `ModularForm.heckeOperator`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
§4.1, unnumbered (eq. 40), p. 37.
Original citation: Milne, Modular Functions and Modular Forms, p. 68.
See more: Wiese, Computational Arithmetic of Modular Forms, arXiv:1809.04645, Proposition 7.9(a);
Shmonin, Integer Points in Polyhedra: Hermite normal form, computation and applications (2009),
Theorem 1.
Original citation: Milne, Modular Functions and Modular Forms, p. 73.
See more: Wiese, Computational Arithmetic of Modular Forms, arXiv:1809.04645, Proposition 7.17(a).
See more: Stein, *Modular Forms: A Computational Approach*, Definition 2.26, p. 22.
Catalogue: nt-def-hecke-operator-t-n-on-level-1-modular-forms. -/
def heckeMatrix (a d : ℕ) (b : ℤ) : GL (Fin 2) ℝ :=
  if h : a * d = 0 then 1 else
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![(a : ℝ), b; 0, d] (by
      rw [Matrix.det_fin_two_of, mul_zero, sub_zero]
      exact_mod_cast h)

/-- The `n`-th Hecke operator of weight `k`, `Tₙ f = Σ_{γ ∈ Γ₁ \ Mₙ} f ∣[k] γ`, summed over the
Hermite normal forms `γ = (a b; 0 d)`, `ad = n`, `0 ≤ b < d` (one for each index-`n` sublattice of
`ℤ²`); with Mathlib's slash action this is Zagier's (40),
`Tₙ f(z) = n^{k-1} Σ_{ad = n} Σ_{0 ≤ b < d} d^{-k} f((az + b)/d)`. It is defined on all functions
`ℍ → ℂ`; on `M_k(SL(2, ℤ))` it is the sum over any system of coset representatives, and on
`q`-expansions `T_p (Σ aₙ qⁿ) = Σ a_{pn} qⁿ + p^{k-1} Σ aₙ q^{pn}`. There are no index-`0`
sublattices of finite index, so `T₀ = 0` (the empty sum).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
§4.1, unnumbered (eq. 40), p. 37.
Original citation: Milne, Modular Functions and Modular Forms, p. 68.
See more: Wiese, Computational Arithmetic of Modular Forms, arXiv:1809.04645, Proposition 7.9(a);
Shmonin, Integer Points in Polyhedra: Hermite normal form, computation and applications (2009),
Theorem 1.
Original citation: Milne, Modular Functions and Modular Forms, p. 73.
See more: Wiese, Computational Arithmetic of Modular Forms, arXiv:1809.04645, Proposition 7.17(a).
See more: Stein, *Modular Forms: A Computational Approach*, Definition 2.26, p. 22.
Catalogue: nt-def-hecke-operator-t-n-on-level-1-modular-forms. -/
def heckeOperator (k : ℤ) (n : ℕ) (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ p ∈ n.divisorsAntidiagonal, ∑ b ∈ Finset.range p.2, f ∣[k] heckeMatrix p.1 p.2 b

/-- A normalised Hecke eigenform (Hecke form) of weight `k` and level one: a modular form
`f = Σ aₙ qⁿ ∈ M_k(SL(2, ℤ))` that is a simultaneous eigenfunction of all Hecke operators `Tₘ`
(`Tₘ f = λₘ f`; the condition for `m = 0` is vacuous as `T₀ = 0`) and whose first Fourier
coefficient is `a₁ = 1`. In particular `f ≠ 0`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
§4.1, unnumbered, p. 38.
Original citation: Milne, Modular Functions and Modular Forms, p. 69.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 24, 24.4; Wiese, Computational
Arithmetic of Modular Forms, arXiv:1809.04645, §1.1, before Lemma 1.3; Darmon, Diamond and Taylor,
Fermat's Last Theorem, Definition 1.16.
Catalogue: nt-def-normalized-hecke-eigenform. -/
def IsNormalizedHeckeEigenform {k : ℤ} (f : ModularForm 𝒮ℒ k) : Prop :=
  (∀ m : ℕ, ∃ c : ℂ, heckeOperator k m f = c • ⇑f) ∧ (qExpansion 1 f).coeff 1 = 1

/-- The space of oldforms in `M_k(Γ₀(N))`: the modular forms lying in the span of the functions
`z ↦ f(dz)` with `f ∈ M_k(Γ₀(N'))`, `N'` a proper divisor of `N` and `d ∣ N/N'`. (Those functions
are themselves in `M_k(Γ₀(N))`, so this is their span.) At level `N = 1` it is `0`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
§4.1, unnumbered, p. 39.
Catalogue: nt-def-oldforms-and-newforms. -/
def oldformSpace (N : ℕ+) (k : ℤ) : Submodule ℂ (ModularForm (Gamma0 N) k) where
  carrier := {f | ⇑f ∈ Submodule.span ℂ {g : ℍ → ℂ | ∃ (M d : ℕ) (f' : ModularForm (Gamma0 M) k),
    M ∣ N ∧ M ≠ N ∧ d ∣ N / M ∧ g = fun z ↦ f' (heckeMatrix d 1 0 • z)}}
  zero_mem' := by simp only [Set.mem_ofPred_eq, FunLike.coe_zero, Submodule.zero_mem]
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, FunLike.coe_add] at hf hg ⊢
    exact Submodule.add_mem _ hf hg
  smul_mem' c f hf := by
    simp only [Set.mem_ofPred_eq, FunLike.coe_smul] at hf ⊢
    exact Submodule.smul_mem _ c hf

/-- Membership in the oldforms: `f ∈ M_k(Γ₀(N))` is old iff its underlying function lies in the span
of the `z ↦ f'(dz)`, `f' ∈ M_k(Γ₀(N'))`, `N' ∣ N`, `N' ≠ N`, `d ∣ N/N'`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
§4.1, unnumbered, p. 39.
Catalogue: nt-def-oldforms-and-newforms. -/
@[simp]
theorem mem_oldformSpace {N : ℕ+} {k : ℤ} {f : ModularForm (Gamma0 N) k} :
    f ∈ oldformSpace N k ↔ ⇑f ∈ Submodule.span ℂ {g : ℍ → ℂ | ∃ (M d : ℕ)
      (f' : ModularForm (Gamma0 M) k), M ∣ N ∧ M ≠ N ∧ d ∣ N / M ∧
        g = fun z ↦ f' (heckeMatrix d 1 0 • z)} :=
  Iff.rfl

/-- The space of newforms in `M_k(Γ₀(N))`: the span of the nonzero simultaneous eigenfunctions `f`
of the Hecke operators `Tₘ`, `(m, N) = 1` (for such `m` the level-`N` operator is
`ModularForm.heckeOperator k m`), whose system of eigenvalues `(λₘ)` occurs on no nonzero oldform
(`ModularForm.oldformSpace`). By multiplicity one this is the complement of the oldforms that the
source describes, spanned by normalised eigenforms; on cusp forms it is the Petersson orthogonal
complement of the oldforms. At level `N = 1` every eigenform is new.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
§4.1, unnumbered, p. 39.
Catalogue: nt-def-oldforms-and-newforms. -/
def newformSpace (N : ℕ+) (k : ℤ) : Submodule ℂ (ModularForm (Gamma0 N) k) :=
  Submodule.span ℂ {f | f ≠ 0 ∧ ∃ c : ℕ → ℂ,
    (∀ m : ℕ, m.Coprime N → heckeOperator k m f = c m • ⇑f) ∧
    ∀ g ∈ oldformSpace N k, (∀ m : ℕ, m.Coprime N → heckeOperator k m g = c m • ⇑g) → g = 0}

end ModularForm
