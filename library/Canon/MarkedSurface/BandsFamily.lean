/-
The bands basis of a marked surface: the bands of the integer laminations, as a family indexed
by the laminations up to isotopy.
-/
import Canon.MarkedSurface.Lamination
import Canon.MarkedSurface.LaminationIsotopy
import Canon.Lemmas.MarkedSurface.Basis.LaminationIsotopy

/-!
# The bands basis of a marked surface

Every integer lamination `μ` of a marked surface `Σ = (S, M)` has a band `Band(μ)` in the skein
algebra `Sk(Σ)` at `q = 1`: the product over the curves of `μ` in which an arc enters with the
power of its class given by its weight, as in the bangle of `μ`, and a loop with its band of
that weight.  Laminations that differ by an isotopy of the marked surface have the same band.
The bands basis `B₁(Σ)` is the family of the bands, indexed by the integer laminations up to
isotopy.

## Main definitions

* `MarkedSurface.LaminationClass M`: the integer laminations of the surface with the set `M` of
  marked points, up to isotopy, and `MarkedSurface.LaminationClass.mk M μ`: the class of `μ`.
* `MarkedSurface.bandsFamily M`: the family of the bands of the integer laminations, indexed by
  the laminations up to isotopy.
-/

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The *integer laminations* of the marked surface `(S, M)` *up to isotopy*: the quotient of
the set of the integer laminations of `(S, M)` by the relation of isotopy, in which a single
isotopy of the marked surface carries all the curves of one lamination onto the curves of the
other and keeps the weights.  Two laminations have the same class exactly when they are
isotopic, isotopy being an equivalence relation. -/
def LaminationClass (M : Set S) : Type _ :=
  Quot fun μ ν : {μ : Set S →₀ ℕ // IsIntegerLamination M μ} =>
    LaminationIsotopic M (μ : Set S →₀ ℕ) ν

/-- The class of an integer lamination of `(S, M)` up to isotopy. -/
def LaminationClass.mk (M : Set S) (μ : {μ : Set S →₀ ℕ // IsIntegerLamination M μ}) :
    LaminationClass M :=
  Quot.mk _ μ

/-- The *bands basis* `B₁(Σ)` of the marked surface `Σ = (S, M)`: the family of elements of the
skein algebra `Sk(Σ)` at `q = 1` whose index runs over the integer laminations
`μ = {(a₁, C₁), …, (aₖ, Cₖ)}` of `Σ`, taken up to isotopy, and whose member at the class of `μ`
is the band of `μ`, `Band(μ) = Band_(a₁)(C₁) ⋯ Band_(aₖ)(Cₖ)`, a product in `Sk(Σ)`.  Here, for
an arc `C`, a curve through marked points, `Band_a(C) = ⟨C⟩ ^ a` is the class of `a` parallel
copies of `C`; for a simple loop `C`, `Band_a(C)` is the `a`-th band of `C`, the average of the
`a!` diagrams got from `a` parallel copies of `C` by cutting them across and joining the ends
again in all ways, which is `U_a(⟨C⟩)` for the Chebyshev polynomial `U_a` with `U_0 = 1`,
`U_1 = z`, `U_(n+1) = z U_n - U_(n-1)`.  So `Band(μ)` is the bangle of `μ` with the powers of
the loops replaced by their bands.  The member at the class of the empty lamination is `1`.

Isotopic laminations have the same band, so the member does not depend on the lamination that
represents the class.  That the family is a basis of `Sk(Σ)` over `ℤ`, for a compact oriented
surface, is Proposition 4.10 of the source; the definition does not use it.

See more: thurston-positive-basis-skein p.5
See more: thurston-positive-basis-skein p.4
See more: thurston-positive-basis-skein p.5
Convention: the index is an integer lamination up to isotopy of the whole lamination (`MarkedSurface.LaminationIsotopic`), as the source takes diagrams up to isotopy; the member at the class of `μ` is `MarkedSurface.band M μ`; `(S, M)` is any space with a set of points, as for `band`. -/
noncomputable def bandsFamily (M : Set S) : LaminationClass M → SkeinAlgebra M :=
  Quot.lift (fun μ => band M μ) fun _ _ h => h.band_eq

end MarkedSurface
