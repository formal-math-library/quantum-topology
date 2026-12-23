import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BaseChange
import Canon.StatementNotions.WebsterWilliamson.Charts.LocallyConstant
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Functions on closed subschemes of charts

The semi-invariant functions in a set `Z` generate an ideal of the functions on every chart. The
quotients by these ideals are functions on the closed substack where the functions in `Z` vanish.

## Main definitions

* `WebsterWilliamson.QuotientStack.Chart.locusRing`: the quotient.
* `WebsterWilliamson.QuotientStack.Chart.locusAlgHom`: its functoriality.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack.Chart

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  (Z : Set (SemiInvariant S)) (p : Chart S F)

/-- The ideal that the functions in `Z` generate. -/
def locusIdeal : Ideal p.ring := Ideal.span ((fun c ↦ SemiInvariant.value c p.point) '' Z)

variable {Z} in
theorem value_mem_locusIdeal {c : SemiInvariant S} (hc : c ∈ Z) :
    c.value p.point ∈ p.locusIdeal Z :=
  Ideal.subset_span ⟨c, hc, rfl⟩

theorem mem_locus_iff {P : PrimeSpectrum p.ring} : P ∈ p.locus Z ↔ p.locusIdeal Z ≤ P.asIdeal :=
  Set.forall_mem_image.symm.trans Ideal.span_le.symm

variable {p} {q r : Chart S F} [Fintype k] [Algebra.IsAlgebraic k F]

/-- A map from the functions on a chart that kills the image of an ideal of this form kills the
ideal. -/
theorem map_eq_zero_of_mem_locusIdeal (f : p ⟶ q) {B : Type} [CommRing B] (φ : p.ring →+* B)
    (h : ∀ a ∈ q.locusIdeal Z, φ (f.algHom a) = 0) {a : p.ring} (ha : a ∈ p.locusIdeal Z) :
    φ a = 0 := by
  suffices p.locusIdeal Z ≤ RingHom.ker φ from this ha
  refine Ideal.span_le.2 ?_
  rintro _ ⟨c, hc, rfl⟩
  exact ((RingHom.ker φ).mem_iff_of_associated (associated_value c f)).1
    (h _ (value_mem_locusIdeal q hc))

theorem algHom_mem_locusIdeal (f : p ⟶ q) {a : q.ring} (ha : a ∈ q.locusIdeal Z) :
    f.algHom a ∈ p.locusIdeal Z := by
  suffices q.locusIdeal Z ≤ (p.locusIdeal Z).comap f.algHom from this ha
  refine Ideal.span_le.2 ?_
  rintro _ ⟨c, hc, rfl⟩
  exact ((p.locusIdeal Z).mem_iff_of_associated (associated_value c f)).2
    (value_mem_locusIdeal p hc)

/-- The functions on the closed subscheme of a chart where the functions in `Z` vanish. -/
abbrev locusRing (p : Chart S F) : Type := p.ring ⧸ p.locusIdeal Z

/-- The map of functions on closed subschemes that a morphism of charts induces. -/
def locusAlgHom (f : p ⟶ q) : q.locusRing Z →ₐ[k] p.locusRing Z :=
  Ideal.quotientMapₐ _ f.algHom fun _ ↦ algHom_mem_locusIdeal Z f

theorem locusAlgHom_id : locusAlgHom Z (𝟙 p) = AlgHom.id k _ := Ideal.Quotient.algHom_ext _ rfl

theorem locusAlgHom_comp (f : p ⟶ q) (g : q ⟶ r) :
    locusAlgHom Z (f ≫ g) = (locusAlgHom Z f).comp (locusAlgHom Z g) :=
  Ideal.Quotient.algHom_ext _ rfl

end WebsterWilliamson.QuotientStack.Chart
