import Canon.NumberTheory.Automorphic.AdelicQuotient
import Canon.NumberTheory.Automorphic.LocallySymmetric
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Topology.Algebra.Constructions

open IsDedekindDomain

noncomputable section

namespace Matrix

namespace GeneralLinearGroup

variable {d : ℕ}

/-- Given a set `E` of rational polynomials in variables `X_{ij}` indexed by matrix positions, the
set of those `g ∈ GL_d(R)` whose entries satisfy `f((g_{ij})) = 0` for all `f ∈ E`.
See more: Milne, *Introduction to Shimura varieties*, p. 42, prose.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), §4,
unnumbered, p. 295.
Catalogue: nt-def-principal-congruence-subgroup. -/
def zeroLocus (E : Set (MvPolynomial (Fin d × Fin d) ℚ))
    (R : Type) [CommRing R] [Algebra ℚ R] : Set (GL (Fin d) R) :=
  {g | ∀ f ∈ E, MvPolynomial.aeval
    (fun ij : Fin d × Fin d => (g : Matrix (Fin d) (Fin d) R) ij.1 ij.2) f = 0}

variable (d) in
/-- A `ℚ`-algebraic group `𝒢` embedded in `GL_d`, presented by equations: a set of rational
polynomials in the matrix entries such that, for each `ℚ`-algebra `R`, the solutions in `GL_d(R)`
form a subgroup `𝒢(R)`.
See more: Milne, *Introduction to Shimura varieties*, p. 42, prose.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), §4,
unnumbered, p. 295.
Catalogue: nt-def-principal-congruence-subgroup. -/
structure AlgebraicSubgroup where
  /-- The polynomials that cut out `𝒢` inside `GL_d`. -/
  equations : Set <| MvPolynomial (Fin d × Fin d) ℚ
  /-- The identity matrix solves the equations over every `R`. -/
  one_mem (R : Type) [CommRing R] [Algebra ℚ R] :
    1 ∈ zeroLocus equations R
  /-- The product of two solutions over `R` is a solution. -/
  mul_mem (R : Type) [CommRing R] [Algebra ℚ R] {g h : GL (Fin d) R} :
    g ∈ zeroLocus equations R → h ∈ zeroLocus equations R → g * h ∈ zeroLocus equations R
  /-- The inverse of a solution over `R` is a solution. -/
  inv_mem (R : Type) [CommRing R] [Algebra ℚ R] {g : GL (Fin d) R} :
    g ∈ zeroLocus equations R → g⁻¹ ∈ zeroLocus equations R

namespace AlgebraicSubgroup

variable (𝒢 : AlgebraicSubgroup d)

/-- The `R`-valued points of `𝒢`, as a subgroup `𝒢(R)` of `GL_d(R)`.
See more: Milne, *Introduction to Shimura varieties*, p. 42, prose.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), §4,
unnumbered, p. 295.
Catalogue: nt-def-principal-congruence-subgroup. -/
def points (R : Type) [CommRing R] [Algebra ℚ R] :
    Subgroup (GL (Fin d) R) where
  carrier := zeroLocus 𝒢.equations R
  one_mem' := 𝒢.one_mem R
  mul_mem' := 𝒢.mul_mem R
  inv_mem' := 𝒢.inv_mem R

/-- The level-`M` principal congruence subgroup `Γ(M)` of `𝒢`: the elements of `𝒢(ℚ)` that lie in
`GL_d(ℤ)` and are congruent to `I_d` modulo `M`.
See more: Milne, *Introduction to Shimura varieties*, p. 42, prose.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), §4,
unnumbered, p. 295.
Catalogue: nt-def-principal-congruence-subgroup. -/
def principalCongruenceSubgroup (M : ℕ) :
    Subgroup (GL (Fin d) ℚ) :=
  𝒢.points ℚ ⊓
    Matrix.GeneralLinearGroup.principalCongruenceSubgroup d M

/-- The group `𝒢` has compact type when its real points `𝒢(ℝ)` form a compact subset of `GL_d(ℝ)`.
See more: Milne, *Introduction to Shimura varieties*, Definition 3.18.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties),
Definition 3.18, p. 294.
Catalogue: nt-def-semisimple-group-of-compact-type-of-noncompact-type. -/
def IsCompactType : Prop := IsCompact (𝒢.points ℝ : Set (GL (Fin d) ℝ))

/-- The group `𝒢` has noncompact type when every normal algebraic subgroup `𝒩 ⊆ 𝒢` over `ℚ` of
positive dimension, that is with `𝒩(ℂ)` infinite, fails to be of compact type.
See more: Milne, *Introduction to Shimura varieties*, Definition 3.18.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties),
Definition 3.18, p. 294.
Catalogue: nt-def-semisimple-group-of-compact-type-of-noncompact-type. -/
def IsNoncompactType : Prop := ∀ 𝒩 : AlgebraicSubgroup d,
  (∀ (A : Type) [CommRing A] [Algebra ℚ A], 𝒩.points A ≤ 𝒢.points A) →
  (∀ (A : Type) [CommRing A] [Algebra ℚ A], ∀ g ∈ 𝒢.points A, ∀ h ∈ 𝒩.points A,
    g * h * g⁻¹ ∈ 𝒩.points A) →
  (𝒩.points ℂ : Set (GL (Fin d) ℂ)).Infinite → ¬ 𝒩.IsCompactType

/-- The subgroup `K_M` of `𝒢(𝔸_f)`, compact and open, whose elements `k` preserve the lattice `Ẑᵈ`
(`k Ẑᵈ = Ẑᵈ`) and reduce to the identity modulo `M`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.7.
See more: Getz–Hahn, *An introduction to automorphic representations*, Definition 15.1.
Original citation: Milne, Abelian Varieties, Remark 15.6(b).
See more: Schulze-Pillot, Lecture Notes on Quadratic Forms and their Arithmetic, arXiv:2008.12847;
Colliot-Thélène–Skorobogatov, The Brauer–Grothendieck group.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), §3,
Arithmetic subgroups, unnumbered, p. 287.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), §4,
unnumbered, p. 295.
See more: Milne, *Introduction to Shimura varieties*, p. 33, prose.
See more: Milne, *Introduction to Shimura varieties*, p. 42, prose (arithmetic subgroups via `Γ(1)`).
See more: Milne, *Introduction to Shimura varieties*, p. 42, prose (congruence subgroups).
See more: Stein, *Modular forms: a computational approach*, §A.2.4.
Catalogue: nt-def-arithmetic-subgroup-2. -/
def adelicPrincipalCongruenceSubgroup (M : ℕ) :
    Subgroup (GL (Fin d) (FiniteAdeleRing ℤ ℚ)) :=
  𝒢.points (FiniteAdeleRing ℤ ℚ) ⊓
    (Matrix.GeneralLinearGroup.map <| Ideal.Quotient.mk <|
      Ideal.span {(M : ∀ v : HeightOneSpectrum ℤ, v.adicCompletionIntegers ℚ)}).ker.map
        (Matrix.GeneralLinearGroup.map <|
          FiniteAdeleRing.structureRingHom ℤ ℚ)

/-- A subgroup `Δ` of `𝒢(ℚ)` is a congruence subgroup, i.e. is cut out by congruence conditions,
when it contains `Γ(M)` as a subgroup of finite index for some `M ≥ 1`. The definition specialises
`Matrix.GeneralLinearGroup.IsCongruenceSubgroup` from
`Canon.NumberTheory.Automorphic.LocallySymmetric` to the group `𝒢(ℚ)`. It is equivalent to Deligne's
formulation, which asks that `Δ` be arithmetic and contain some `Γ(M)`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.7.
See more: Getz–Hahn, *An introduction to automorphic representations*, Definition 15.1.
Original citation: Milne, Abelian Varieties, Remark 15.6(b).
See more: Schulze-Pillot, Lecture Notes on Quadratic Forms and their Arithmetic, arXiv:2008.12847;
Colliot-Thélène–Skorobogatov, The Brauer–Grothendieck group.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), §3,
Arithmetic subgroups, unnumbered, p. 287.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), §4,
unnumbered, p. 295.
See more: Milne, *Introduction to Shimura varieties*, p. 33, prose.
See more: Milne, *Introduction to Shimura varieties*, p. 42, prose (arithmetic subgroups via `Γ(1)`).
See more: Milne, *Introduction to Shimura varieties*, p. 42, prose (congruence subgroups).
See more: Stein, *Modular forms: a computational approach*, §A.2.4.
Catalogue: nt-def-arithmetic-subgroup-2. -/
def IsCongruenceSubgroup (Δ : Subgroup (GL (Fin d) ℚ)) : Prop :=
  Matrix.GeneralLinearGroup.IsCongruenceSubgroup (𝒢.points ℚ) Δ

/-- The affirmative answer to the congruence subgroup problem for `𝒢`: all arithmetic subgroups of
`𝒢(ℚ)` are congruence subgroups.
See more: Milne, *Introduction to Shimura varieties*, p. 42, prose.
Catalogue: nt-def-congruence-subgroup-problem. -/
def HasCongruenceSubgroupProperty : Prop := ∀ Γ : Subgroup (GL (Fin d) ℚ),
  IsArithmeticSubgroup (𝒢.points ℚ) Γ → 𝒢.IsCongruenceSubgroup Γ

end AlgebraicSubgroup

end GeneralLinearGroup

end Matrix
