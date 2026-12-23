import Canon.ClassicalLanglands.BunStack
import Canon.LanglandsStatement.DiscToCurve

/-!
# Bundles with sections over discs around constant points

## Main definitions

* `MainEquivalence.HasConstantSections`: a family of bundles has sections over the discs around
  points that do not move.
* `MainEquivalence.HasTrivialLine`: a bundle is joined to the trivial bundle by such families.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  Polynomial
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace MainEquivalence

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- A family of bundles on a curve has a section over every disc around points that do not move:
each of these points of the curve takes a single value, as a map of topological spaces.  So every
point over a field counts, also one that does not come from a point over `k`. -/
def HasConstantSections [IsProper X.hom] (P : BunPoint X G) : Prop :=
  ∀ {D : PuncturedDiscData X}, (∀ q ∈ D.points, ∃ x, ∀ t, q.left t = x) →
    ∀ {φ : P.algebra ⟶ D.algebra}
      {u : testScheme (functionsFunctor.obj D) ⟶ X ⊗ testScheme P.algebra},
      IsDiscToCurve D φ u → ∃ s : testScheme (functionsFunctor.obj D) ⟶ P.torsor.tot,
        s ≫ P.torsor.proj = u

/-- A bundle is joined to the trivial bundle: a family over the affine line, with sections over the
discs around points that do not move, has this bundle at `1` and a section at `0`. -/
def HasTrivialLine [IsProper X.hom] (P : BunPoint X G) : Prop :=
  ∃ Q : SchemeTorsor G (X ⊗ testScheme (.of k P.algebra[X])),
    HasConstantSections (⟨.of k P.algebra[X], Q⟩ : BunPoint X G) ∧
    Nonempty (SchemeTorsor.MapOver (X ◁ testHom (CommAlgCat.ofHom
      ((aeval (1 : P.algebra)).restrictScalars k))) P.torsor Q) ∧
    ∃ s, s ≫ Q.proj = X ◁ testHom (CommAlgCat.ofHom ((aeval (0 : P.algebra)).restrictScalars k))

end MainEquivalence

end
