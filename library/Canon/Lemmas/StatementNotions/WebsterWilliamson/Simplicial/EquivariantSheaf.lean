import Canon.Lemmas.StatementNotions.WebsterWilliamson.Simplicial.Small
import Canon.Lemmas.WebsterWilliamson.AdicComplexes
import Canon.StatementNotions.WebsterWilliamson.Coefficients
import Canon.StatementNotions.WebsterWilliamson.SimplicialSheaf

/-!
# The equivariant derived category

Let an algebraic group `G` act on a variety `X`. A sheaf on the simplicial scheme `(G ^ n × X)_n`
consists of sheaves on the schemes `G ^ n × X` and of maps from their inverse images. The sheaf is
equivariant, if these maps are isomorphisms. The equivariant derived category of `X` consists of the
bounded complexes of sheaves on the simplicial scheme whose cohomology sheaves are constructible and
equivariant.

## Main definitions

* `WebsterWilliamson.Adic.equivariantComplex S E`: the objects of the bounded equivariant derived
  category.
* `WebsterWilliamson.Adic.torsionFreeEquivariantSheaf S E`: the constructible equivariant `ℓ`-adic
  sheaves without torsion.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson.Adic

open SimplicialEtale

variable {k : Type} [Field k] (S : QuotientStack k) {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

/-- The modules over the projective system of the rings `O / ℓ ^ m` on the simplicial scheme of a
quotient stack, for the ring `O` of integers of `E`. -/
abbrev EquivariantModule : Type 1 :=
  PowerSystem (Sheaf (topology S.simplicialScheme) (ModuleCat.{0} (IntegerRing E))) ℓ

/-- The constructible equivariant sheaves: those on the simplicial scheme that are compatible with
all inverse images, and locally constant with finite stalks on strata. -/
abbrev equivariantSheaf (R : Type) [CommRing R] :
    ObjectProperty (Sheaf (topology S.simplicialScheme) (ModuleCat.{0} R)) :=
  SchemeSite.IsConstructibleSheaf (spectrum _) fun _ _ f ↦ IsEtale f

/-- The objects of the bounded equivariant derived category of a variety `X` with an action of an
algebraic group `G`, with coefficients in the ring `O` of integers of `E`. They are the bounded
complexes of modules over the projective system of the rings `O / ℓ ^ m` on the simplicial scheme
`(G ^ n × X)_n` with the following two properties. The members of the cohomology are constructible
equivariant sheaves. The `m`-th member of the complex is the derived tensor product of the next one
with `O / ℓ ^ m`. -/
def equivariantComplex : ObjectProperty (DerivedCategory.Plus (EquivariantModule S E)) :=
  adicComplex ℓ (equivariantSheaf S (IntegerRing E))

/-- The constructible equivariant `ℓ`-adic sheaves without torsion. -/
def torsionFreeEquivariantSheaf : ObjectProperty (EquivariantModule S E) := fun K ↦
  SimplicialEtale.IsConstructible _ ℓ K.obj ∧ ∀ (m : ℕ) (q : (SimplicialEtale S.simplicialScheme)ᵒᵖ)
    (s : (K.obj.obj (op (m + 1))).obj.obj q), ℓ • s = 0 →
      (K.obj.map (homOfLE m.le_succ).op).hom.app q s = 0

end WebsterWilliamson.Adic
