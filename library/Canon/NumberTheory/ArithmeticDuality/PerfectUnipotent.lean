import Canon.AlgebraicGeometry.Perfect.Basic
import Canon.AlgebraicGeometry.EtaleCohomology.Hypercohomology
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.NumberTheory.Padics.PadicIntegers

universe w u

open CategoryTheory Limits MonObj

namespace CategoryTheory.GrpObj

variable {C : Type*} [Category C] [CartesianMonoidalCategory C]

/-- A group object `G` (a group scheme, when `C = Over S`) is *`p`-primary* if it is killed by
some power of the prime `p`: `[p^n] = (𝟙 G)^(p^n) = 1` in the group `Hom(G, G)` for some `n`.
See more: Milne, Arithmetic duality theorems, p. 227, prose.
Catalogue: nt-def-p-primary-group-scheme. -/
def IsPPrimary (p : ℕ) [Fact p.Prime] (G : C) [GrpObj G] : Prop :=
  ∃ n : ℕ, 𝟙 G ^ (p ^ n) = 1

end CategoryTheory.GrpObj

namespace AlgebraicGeometry

variable (p : ℕ) [Fact p.Prime]

namespace GroupScheme

variable (S : Scheme.{u})

/-- `G(p^n)`: the category of perfect affine algebraic commutative group schemes `G` on `S`
killed by `p^n` (`(𝟙 G)^(p^n) = 1`). `G` is affine over `S`, and some `S`-morphism `G ⟶ Y` to an
`S`-scheme `Y` of finite type exhibits `G` as the perfection `Y^pf`.
See more: Milne, Arithmetic duality theorems, p. 227, prose.
Catalogue: nt-def-categories-g-p-n-and-g-p-of-perfect-affine-algebraic-group-s. -/
abbrev PerfectTorsion (n : ℕ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun G : CommGrp (Over S) =>
    IsAffineHom G.X.hom ∧ (∃ (Y : Over S) (ε : G.X ⟶ Y), LocallyOfFiniteType Y.hom ∧
      QuasiCompact Y.hom ∧ Scheme.IsPerfection p ε.left) ∧ 𝟙 G.X ^ (p ^ n) = 1

/-- `G(p^∞) = ⋃ₙ G(p^n)`: the category of perfect affine algebraic commutative group schemes on
`S` that are `p`-primary (killed by some power of `p`).
See more: Milne, Arithmetic duality theorems, p. 227, prose.
Catalogue: nt-def-categories-g-p-n-and-g-p-of-perfect-affine-algebraic-group-s. -/
abbrev PerfectPPrimary : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun G : CommGrp (Over S) =>
    IsAffineHom G.X.hom ∧ (∃ (Y : Over S) (ε : G.X ⟶ Y), LocallyOfFiniteType Y.hom ∧
      QuasiCompact Y.hom ∧ Scheme.IsPerfection p ε.left) ∧ GrpObj.IsPPrimary p G.X

end GroupScheme

namespace PerfectSite

variable (k : Type u) [Field k] [HasSheafify (PerfectSite.topology p k) AddCommGrpCat.{u}]
  [HasDerivedCategory.{w} (Sheaf (PerfectSite.topology p k) AddCommGrpCat.{u})]

/-- `D^b(G(p^∞))`: the full subcategory of the derived category of abelian sheaves on the
perfect site `(Spec k)_pf` of the complexes `K` with `H^i(K) = 0` outside some `[a, b]` and each
`H^i(K)` in `G(p^∞)`: as a presheaf of groups, `H^i(K) ≅ Hom_k(-, G_i)` with `G_i` in `G(p^∞)`.
See more: Milne, Arithmetic duality theorems, p. 229, prose.
Catalogue: nt-con-d-b-g-p-and-the-duality-functor-g-g-t. -/
abbrev BoundedPPrimaryDerived : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun K : DerivedCategory (Sheaf (topology p k) AddCommGrpCat.{u}) =>
    (∃ a b : ℤ, ∀ i : ℤ, (i < a ∨ b < i) → IsZero ((DerivedCategory.homologyFunctor _ i).obj K)) ∧
    ∀ i : ℤ, ∃ G : GroupScheme.PerfectPPrimary p (Spec (.of k)),
      Nonempty (((DerivedCategory.homologyFunctor _ i).obj K).obj ⋙ AddCommGrpCat.toCommGrp ⋙
          forget₂ CommGrpCat GrpCat ≅
        (ObjectProperty.ι (Scheme.IsPerfectAlgebraic p k)).op ⋙ yonedaGrpObj G.obj.X)

end PerfectSite

end AlgebraicGeometry
