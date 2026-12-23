import Canon.StatementNotions.WebsterWilliamson.Charts.Site

/-!
# Constructible sheaves on the charts of a quotient stack

The conditions on a sheaf on the charts that make its projective system a constructible `ℓ`-adic
sheaf.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- A section of a sheaf on a chart vanishes near a point of the chart, if it vanishes on an étale
neighbourhood of the point. -/
def VanishesAt (E : WeilSheaf S F R) {p : Chart S F} (s : E.obj.obj (.op p))
    (P : PrimeSpectrum p.ring) : Prop :=
  ∃ (q : Chart S F) (f : q ⟶ p), Chart.IsEtale f ∧
    P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧ E.obj.map f.op s = 0

/-- On a subset `Z` of a chart, a sheaf is locally constant with finite stalks: every point of `Z`
has an étale neighbourhood with a finite module `V` of sections, such that near every point over `Z`
every section is equal to exactly one section in `V`. -/
def IsLocallyConstantOn (E : WeilSheaf S F R) {p : Chart S F} (Z : Set (PrimeSpectrum p.ring)) :
    Prop :=
  ∀ P ∈ Z, ∃ (q : Chart S F) (f : q ⟶ p), Chart.IsEtale f ∧
    P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
    ∃ V : Submodule R (E.obj.obj (.op q)), Finite V ∧ ∀ (r : Chart S F) (g : r ⟶ q),
      Chart.IsEtale g → ∀ (t : E.obj.obj (.op r)) (T : PrimeSpectrum r.ring),
        T.comap (g ≫ f).algHom.toRingHom ∈ Z → ∃! v : V, VanishesAt E (t - E.obj.map g.op v) T

/-- For a map `f` from a chart `p` of level `m` to a chart `q`, the sheaf on `p` is the quotient by
`ℓ ^ m` of the inverse image of the sheaf on `q`: near every point, a section on `p` is the inverse
image of a section on an étale neighbourhood in `q`, and the inverse image of a section on `q`
vanishes where the section is a multiple of `ℓ ^ m`. -/
def IsReduction (ℓ : ℕ) (E : WeilSheaf S F R) {p q : Chart S F} (f : p ⟶ q) : Prop :=
  ∀ T : PrimeSpectrum p.ring,
    (∀ t : E.obj.obj (.op p), ∃ (p' q' : Chart S F) (a : p' ⟶ p) (b : q' ⟶ q) (g : p' ⟶ q')
      (s : E.obj.obj (.op q')), Chart.IsEtale a ∧ Chart.IsEtale b ∧
        T ∈ Set.range (PrimeSpectrum.comap a.algHom.toRingHom) ∧ a ≫ f = g ≫ b ∧
          E.obj.map a.op t = E.obj.map g.op s) ∧
    ∀ s : E.obj.obj (.op q), VanishesAt E (E.obj.map f.op s) T ↔
      ∃ (q' : Chart S F) (b : q' ⟶ q) (u : E.obj.obj (.op q')), Chart.IsEtale b ∧
        T.comap f.algHom.toRingHom ∈ Set.range (PrimeSpectrum.comap b.algHom.toRingHom) ∧
          E.obj.map b.op s = (ℓ : R) ^ p.level • u

/-- Every irreducible closed subset of a chart has a nonempty open subset on which the sheaf is
locally constant with finite stalks, and for every map of charts the sheaf on the first chart is the
inverse image of the sheaf on the second, modulo the power of `ℓ` that belongs to the level. -/
def IsChartConstructible (ℓ : ℕ) (E : WeilSheaf S F R) : Prop :=
  (∀ (p : Chart S F) (Z : Set (PrimeSpectrum p.ring)), IsClosed Z → IsIrreducible Z →
    ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧ IsLocallyConstantOn E (Z ∩ U)) ∧
  ∀ {p q : Chart S F} (f : p ⟶ q), IsReduction ℓ E f

end WebsterWilliamson
