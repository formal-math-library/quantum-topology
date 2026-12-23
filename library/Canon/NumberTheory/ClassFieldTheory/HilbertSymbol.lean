import Canon.NumberTheory.ClassFieldTheory.RayClassField

noncomputable section

open WithZero

universe u

namespace SymbolAlgebra

variable (K : Type u) [Field K]

open scoped Classical in
/-- The Brauer class `[A(a,b;ζ)] ∈ Br(K)` of the symbol algebra `A(a,b;ζ)` (`i^n = a`, `j^n = b`,
`i j = ζ j i`): the class of a central simple `K`-algebra isomorphic to `A(a,b;ζ)`, chosen by
`Classical.choice` (all choices are Brauer equivalent). When `ζ` is a primitive `n`-th root of
unity (under the usual further hypotheses), `A(a,b;ζ)` is central simple of degree `n`;
otherwise, if no central simple algebra is isomorphic to it, the value is the trivial class `[K]`.
Original citation: Milne (2020), Class Field Theory, p. 246.
See more: Weibel, The K-book, Chapter III, Proposition 6.9.2; Reichstein and Scavia, Specialization
and rigidity, arXiv:2506.22314.
Catalogue: nt-def-hilbert-symbol-2. -/
def brauerClass (n : ℕ) (a b ζ : K) : BrauerGroup.{u, u} K :=
  if h : ∃ B : CSA.{u, u} K, Nonempty (B ≃ₐ[K] SymbolAlgebra K n a b ζ) then
    Quotient.mk _ h.choose
  else Quotient.mk _ ⟨AlgCat.of K K⟩

end SymbolAlgebra

namespace rootsOfUnity

variable {K : Type u} [Field K] {n : ℕ}

/-- The root of unity `ζ^{n·x}` for `ζ ∈ μ_n(K)` and `x ∈ ℚ/ℤ`, the map `(1/n)ℤ/ℤ → μ_n`,
`r/n ↦ ζ^r`, through which a local invariant becomes a norm-residue symbol. The exponent is
`⌊n · {x}⌋` with `{x} ∈ [0,1)` the fractional part of any lift of `x`; on `(1/n)ℤ/ℤ` it is
`n · x mod n`, so `1/n ↦ ζ` and `0 ↦ 1`.
Original citation: Milne (2020), Class Field Theory, p. 246.
See more: Weibel, The K-book, Chapter III, Proposition 6.9.2; Reichstein and Scavia, Specialization
and rigidity, arXiv:2506.22314.
Catalogue: nt-def-hilbert-symbol-2. -/
def invariantPow (ζ : rootsOfUnity n K) (x : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :
    rootsOfUnity n K :=
  Quotient.liftOn' x (fun q : ℚ => ζ ^ ⌊(n : ℚ) * Int.fract q⌋) fun q r h => by
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.leftRel_apply.1 h)
    have hr : r = q + m := by
      rw [zsmul_one] at hm
      linarith
    simp only [hr, Int.fract_add_intCast]

/-- `ζ^{n·x}` computed on a rational lift `q` of `x`: `ζ^{⌊n · {q}⌋}`.
Original citation: Milne (2020), Class Field Theory, p. 246.
See more: Weibel, The K-book, Chapter III, Proposition 6.9.2; Reichstein and Scavia, Specialization
and rigidity, arXiv:2506.22314.
Catalogue: nt-def-hilbert-symbol-2. -/
@[simp]
lemma invariantPow_mk (ζ : rootsOfUnity n K) (q : ℚ) :
    invariantPow ζ (q : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = ζ ^ ⌊(n : ℚ) * Int.fract q⌋ :=
  rfl

end rootsOfUnity

variable {K : Type u} [Field K] {n : ℕ}

/-- The *Hilbert symbol* (norm-residue symbol) `(a,b)_v ∈ μ_n` at a nonarchimedean place, for
`K` with normalised discrete valuation `v` (Milne: a nonarchimedean local field) containing the
`n`-th root of unity `ζ` (primitive in the standard definition) and `a, b ∈ K^×`:
`(a,b)_v = ζ^{n · inv_v [A(a,b;ζ)]}`, with `A(a,b;ζ)` the symbol algebra (`i^n = a`, `j^n = b`,
`i j = ζ j i`) and `inv_v` the local invariant `Br(K) → ℚ/ℤ`. For `n = 2`, `ζ = -1`,
`(a,b)_v = 1` exactly when the quaternion algebra `ℍ[K,a,b]` splits.
Original citation: Milne (2020), Class Field Theory, p. 246.
See more: Weibel, The K-book, Chapter III, Proposition 6.9.2; Reichstein and Scavia, Specialization
and rigidity, arXiv:2506.22314.
Catalogue: nt-def-hilbert-symbol-2. -/
def hilbertSymbol (v : Valuation K ℤᵐ⁰) (ζ : rootsOfUnity n K) (a b : Kˣ) : rootsOfUnity n K :=
  rootsOfUnity.invariantPow ζ
    (BrauerGroup.localInvariant v (SymbolAlgebra.brauerClass K n a b ((ζ : Kˣ) : K)))

/-- The *Hilbert symbol* `(a,b)_v ∈ μ_n` at an archimedean place (`K = ℝ` or `ℂ`, containing the
`n`-th root of unity `ζ`): `(a,b)_v = ζ^{n · inv_v [A(a,b;ζ)]}`, with `inv_v` sending the
trivial class to `0` and the class of `ℍ` to `1/2`. For `K = ℝ`, `n = 2`, `ζ = -1`: `(a,b)_v = -1`
exactly when `a < 0` and `b < 0`.
Original citation: Milne (2020), Class Field Theory, p. 246.
See more: Weibel, The K-book, Chapter III, Proposition 6.9.2; Reichstein and Scavia, Specialization
and rigidity, arXiv:2506.22314.
Catalogue: nt-def-hilbert-symbol-2. -/
def hilbertSymbolArchimedean (ζ : rootsOfUnity n K) (a b : Kˣ) : rootsOfUnity n K :=
  rootsOfUnity.invariantPow ζ
    (BrauerGroup.archimedeanInvariant (SymbolAlgebra.brauerClass K n a b ((ζ : Kˣ) : K)))
