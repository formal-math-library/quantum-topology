import Canon.NumberTheory.Automorphic.LGroup.Dual
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Topology.Sheaves.SheafCondition.Sites

universe u

open CategoryTheory TopologicalSpace Filter

namespace TopCat.Sheaf

variable {X : TopCat.{u}}

/-- A *local system of `ℤ`-modules* on `S`: a sheaf `F` of abelian groups such that every point has
an open neighbourhood `U` and an `n ∈ ℕ` with `F|_U` isomorphic to the constant sheaf `ℤⁿ`
(written as the restriction to `U` of the constant sheaf `ℤⁿ` on `S`).
See more: clay-harmonic-analysis-trace-formula, §14, unnumbered, 'Review of local systems and
families of abelian varieties', p. 351.
See more: milne-intro-shimura-varieties, p. 121, unnumbered
Catalogue: nt-def-local-system. -/
def IsIntegralLocalSystem (F : X.Sheaf AddCommGrpCat.{u}) : Prop :=
  ∀ x : X, ∃ (n : ℕ) (U : Opens X), x ∈ U ∧ Nonempty (U.sheafRestrict.obj F ≅
    U.sheafRestrict.obj ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} (Fin n → ℤ)))))

end TopCat.Sheaf

namespace Subgroup

variable {k : Type*} [Field k] {n : ℕ}

/-- A subgroup `L ⊆ GL_n(k)` is *Zariski closed* if it is the set of common zeros in `GL_n(k)` of
an ideal `I` of polynomials in the `n²` matrix entries (the closed subsets of `GL_n` are the traces
of the closed subsets of the affine space of `n × n` matrices). The hypothesis on the L-group in
`MonoidHom.IsEllipticLParameter`: the L-group is given by its points in a faithful algebraic
representation.
See more: fargues-scholze-geometrization, Definition X.2.1, p. 346.
Catalogue: nt-def-elliptic-langlands-parameter. -/
def IsZariskiClosed (L : Subgroup (GL (Fin n) k)) : Prop :=
  ∃ I : Ideal (MvPolynomial (Fin n × Fin n) k), ∀ g : GL (Fin n) k,
    g ∈ L ↔ (fun ij => (g : Matrix (Fin n) (Fin n) k) ij.1 ij.2) ∈ MvPolynomial.zeroLocus k I

end Subgroup

namespace MonoidHom

section Monodromy

variable {W Λ : Type*} [Group W] [CommRing Λ] [Algebra ℚ Λ] {ℓ : ℕ} [Fact ℓ.Prime]
  [Algebra ℚ_[ℓ] Λ] {d : ℕ}

/-- `N` is the *monodromy operator* of `φ : W → GL_d(Λ)` along `ι : ℤ_ℓ → W` (`Λ` a
`ℚ_ℓ`-algebra): `N` is nilpotent and `φ(ι(x)) = exp(xN)` for all `x ∈ ℓⁿℤ_ℓ`, for some `n`.
See more: fargues-scholze-geometrization, section VIII.2.1, unnumbered, p. 281.
Catalogue: nt-con-monodromy-operator-n-of-an-l-adic-weil-deligne-representatio. -/
def IsMonodromyOperator (ι : Multiplicative ℤ_[ℓ] →* W) (φ : W →* GL (Fin d) Λ)
    (N : Matrix (Fin d) (Fin d) Λ) : Prop :=
  IsNilpotent N ∧ ∃ n : ℕ, ∀ x : ℤ_[ℓ], (ℓ : ℤ_[ℓ]) ^ n ∣ x →
    (φ (ι (Multiplicative.ofAdd x)) : Matrix (Fin d) (Fin d) Λ) =
      IsNilpotent.exp (algebraMap ℚ_[ℓ] Λ (x : ℚ_[ℓ]) • N)

end Monodromy

section Elliptic

variable {W Γ k : Type*} [Group W] [Group Γ] [TopologicalSpace W] [Field k] [TopologicalSpace k]
  {n : ℕ} {L : Subgroup (GL (Fin n) k)}

/-- An L-parameter `φ : W → L` into an L-group `L ⊆ GL_n(k)`, Zariski closed
(`Subgroup.IsZariskiClosed`: the common zeros in `GL_n(k)` of an ideal `I` of polynomials in the
matrix entries), with `p ∘ φ = π` and `Ĝ = ker p`, is *elliptic* if it is semisimple (`kⁿ` is a
semisimple representation of `W` through `φ`) and `S_φ / Z(Ĝ)^Γ` is finite,
where `S_φ = Z_Ĝ(φ(W))` and `Z(Ĝ)^Γ = Z(L) ∩ Ĝ`.
See more: fargues-scholze-geometrization, Definition X.2.1, p. 346.
Catalogue: nt-def-elliptic-langlands-parameter. -/
def IsEllipticLParameter (_hL : L.IsZariskiClosed) (p : L →* Γ) (π : W →* Γ) (φ : W →* L) :
    Prop :=
  p.IsLParameter π φ ∧
    Representation.IsSemisimpleRepresentation
      ((MonoidHomClass.toMonoidHom (Matrix.toLinAlgEquiv' (R := k) (n := Fin n))).comp
        ((Units.coeHom (Matrix (Fin n) (Fin n) k)).comp (L.subtype.comp φ))) ∧
    ((Subgroup.center L ⊓ p.ker).subgroupOf
      (Subgroup.centralizer (Set.range φ) ⊓ p.ker)).FiniteIndex

end Elliptic

end MonoidHom

namespace LanglandsDual

/-- *Langlands' correspondence between automorphic representations and motives*, as a relation
`corr` between automorphic representations `π ∈ P` and motives `M ∈ Mot`. Every `π ∈ P` and every
`M ∈ Mot` has a partner, and partners `π ∈ P`, `M ∈ Mot` have the same classes at almost all
places `v`: the Satake class `c_v(π)` equals the Frobenius class `c_v(M)` of the realisation of
`M` in `L`. Pairs outside `P × Mot` are not constrained.
See more: clay-harmonic-analysis-trace-formula, p. 14, prose.
Catalogue: nt-def-langlands-s-conjectural-correspondence-between-automorphic-r. -/
def IsAutomorphicMotivicCorrespondence {ι R M L : Type*} [Group L] (P : Set R)
    (c : R → Germ (cofinite : Filter ι) (ConjClasses L)) (Mot : Set M)
    (cM : M → Germ (cofinite : Filter ι) (ConjClasses L)) (corr : R → M → Prop) : Prop :=
  (∀ π ∈ P, ∃ m ∈ Mot, corr π m) ∧ (∀ m ∈ Mot, ∃ π ∈ P, corr π m) ∧
    ∀ π ∈ P, ∀ m ∈ Mot, corr π m → c π = cM m

end LanglandsDual
