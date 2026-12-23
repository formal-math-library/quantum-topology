/-
The recursion of the quasi-K-matrix.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.CoidealBar
import Canon.Lemmas.QuantumGroup.PBW.Positive

/-!
# The components of a quasi-K-matrix

`B_i Υ = Υ B̄_i` for `Υ = ∑ Υ_μ`, `Υ_μ` in `U⁺_μ`, says that the skew derivations of `Υ_μ` are
given by the components of lower degree.  With `β_i = α_i - Θ α_i` and `κ_i = q_i - q_i⁻¹`:

* `derR i Υ_μ = -κ_i (a_i Υ_(μ-β_i) Y_i + t_i Υ_(μ-α_i))`;
* `derL i Υ_μ = -κ_i (q ^ (-(α_i, Θ α_i)) c_i X_i Υ_(μ-β_i) + t_i Υ_(μ-α_i))`,

and both are `0` for `i` in `X`.

## Main definitions

* `Uq.quasiKRight`, `Uq.quasiKLeft`: the right hand sides.
* `Uq.IsQuasiKFamily`: a family of components satisfying the recursion.
-/

namespace QuantumGroup.Uq

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)
  (X : Set I) (τ : Equiv.Perm I) (w : List I) (c t : {i // i ∉ X} → k)

open Classical in
/-- The value of `derR i` on the component of degree `μ`, by those of lower degree. -/
noncomputable def quasiKRight (Υ : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C)) (μ : I →₀ ℤ)
    (i : I) : Uq k q (RootDatum.rootLattice C) :=
  if h : i ∈ X then 0 else
    -(Words.cst q C i)⁻¹ • (coidealBarCoeff k q C X τ w c i •
        (Υ (μ - (Finsupp.single i 1 - C.thetaWord τ w (Finsupp.single i 1))) *
          coidealBarRoot k q C τ w i) +
      t ⟨i, h⟩ • Υ (μ - Finsupp.single i 1))

open Classical in
/-- The value of `derL i` on the component of degree `μ`, by those of lower degree. -/
noncomputable def quasiKLeft (Υ : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C)) (μ : I →₀ ℤ)
    (i : I) : Uq k q (RootDatum.rootLattice C) :=
  if h : i ∈ X then 0 else
    -(Words.cst q C i)⁻¹ • ((((q ^ (-(RootDatum.rootLattice C).pairing i
          (C.thetaWord τ w (Finsupp.single i 1))) : kˣ) : k) * c ⟨i, h⟩) •
        (braidImageE k q C w (τ i) *
          Υ (μ - (Finsupp.single i 1 - C.thetaWord τ w (Finsupp.single i 1)))) +
      t ⟨i, h⟩ • Υ (μ - Finsupp.single i 1))

/-- A family `Υ_μ` in `U⁺_μ` with `Υ_0 = 1` whose skew derivations are given by the recursion of
the quasi-K-matrix. -/
structure IsQuasiKFamily (Υ : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C)) : Prop where
  /-- The component of degree zero is `1`. -/
  apply_zero : Υ 0 = 1
  /-- The components lie in `U⁺`. -/
  mem_posSub : ∀ μ, Υ μ ∈ posSub q (RootDatum.rootLattice C)
  /-- The component of index `μ` has degree `μ`. -/
  mem_gradedPart : ∀ μ, Υ μ ∈ gradedPart k q (RootDatum.rootLattice C) μ
  /-- There are only components of nonnegative degree. -/
  apply_of_not_nonneg : ∀ μ, ¬ 0 ≤ μ → Υ μ = 0
  /-- The recursion for `derR`. -/
  derRU_apply : ∀ μ i, derRU q (RootDatum.rootLattice C) i (Υ μ) =
    quasiKRight k q C X τ w c t Υ μ i
  /-- The recursion for `derL`. -/
  derLU_apply : ∀ μ i, derLU q (RootDatum.rootLattice C) i (Υ μ) =
    quasiKLeft k q C X τ w c t Υ μ i

end QuantumGroup.Uq
