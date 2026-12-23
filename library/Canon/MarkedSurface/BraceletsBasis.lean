/-
The bracelets basis of the skein algebra of a marked surface: the set of the bracelets of its
integer laminations.
-/
import Canon.MarkedSurface.Lamination

/-!
# The bracelets basis of a marked surface

Every integer lamination `μ` of a marked surface `Σ = (S, M)` has a bracelet `Brac(μ)` in the
skein algebra `Sk(Σ)` at `q = 1`: the product over the curves of `μ` in which an arc enters with
the power of its class given by its weight and a loop with its bracelet of that weight.  The
bracelets of all the integer laminations make up the bracelets basis `B₂(Σ)`.

## Main definitions

* `MarkedSurface.braceletsBasis.member M`: the member of the bracelets basis at an integer
  lamination, its bracelet.
* `MarkedSurface.braceletsBasis M`: the set of the bracelets of the integer laminations of the
  surface with the set `M` of marked points.
-/

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The member `Brac(μ)` of the bracelets basis at the integer lamination `μ` of the marked
surface `(S, M)`: the bracelet of `μ`, as a function of the integer lamination. -/
noncomputable def braceletsBasis.member (M : Set S) :
    {μ : Set S →₀ ℕ // IsIntegerLamination M μ} → SkeinAlgebra M :=
  fun μ => bracelet M μ

/-- The *bracelets basis* `B₂(Σ)` of the skein algebra `Sk(Σ)` at `q = 1` of the marked surface
`Σ = (S, M)`: the set of the elements `Brac(μ)`, where `μ = {(a₁, C₁), …, (aₖ, Cₖ)}` runs over
the integer laminations of `Σ` and `Brac(μ) = Brac_(a₁)(C₁) ⋯ Brac_(aₖ)(Cₖ)` is a product in
`Sk(Σ)`.  Here, for an arc `C`, a curve through marked points, `Brac_a(C) = ⟨C⟩ ^ a` is the
class of `a` parallel copies of `C`; for a simple loop `C`, `Brac_a(C)` is the `a`-th bracelet
of `C`, the class of a loop that runs `a` times around `C`, which is `T_a(⟨C⟩)` for the
Chebyshev polynomial `T_a` with `T_0 = 2`, `T_1 = z`, `T_(n+1) = z T_n - T_(n-1)`.  So `Brac(μ)`
is the class of the diagram of `μ` with the `a` parallel copies of every loop replaced by its
`a`-th bracelet.  The skein algebra is commutative, so the order of the factors plays no role;
the empty lamination gives the member `1`.

See more: thurston-positive-basis-skein p.5
See more: thurston-positive-basis-skein p.5
Convention: the set is the range of `μ ↦ MarkedSurface.bracelet M μ` on the subtype of the weight functions with `IsIntegerLamination M μ`; the bracelet of a loop is taken by its value `T_a(⟨C⟩)`. That the set is a basis is a theorem, no part of the notion. -/
def braceletsBasis (M : Set S) : Set (SkeinAlgebra M) :=
  Set.range (braceletsBasis.member M)

end MarkedSurface
