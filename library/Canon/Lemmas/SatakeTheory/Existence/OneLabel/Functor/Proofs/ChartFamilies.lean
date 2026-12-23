import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.ChartIsometries
import Canon.Lemmas.SatakeTheory.Existence.Spinor.ChartAtlas

/-!
# Half-twisted crystals and families of charts of half forms

The half-twisted crystal of a crystal on loops does not depend on the charts of a square root of the
canonical bundle that cover the curve: two families of charts are in one family, whose isometries
compare the canonical roots.

## Main results

* `SatakeTheory.nonempty_rootedCrystals_ofCharts_iso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
open SatakeTheory.OneLabel (wholeDiscHom)

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {θ : CanonicalSquareRoot X.hom} {ι ι' : Type} (E : ι → HalfFormChart θ)
  (hE : ∀ x, ∃ i, x ∈ (E i).domain) (E' : ι' → HalfFormChart θ)
  (hE' : ∀ x, ∃ i, x ∈ (E' i).domain)

/-- The atlas of two families of charts. -/
@[reducible] def sumAtlas : HalfFormAtlas X :=
  .ofCharts (Sum.elim E E') fun x => (hE x).imp' Sum.inl fun _ h => h

variable {E hE E' hE'} {F : AdjointForm k H} {A : ChainPoint.{u, u + 1} X (hopfGroup k H)}

theorem IsSpinorChart.inl {i : ι} (h : IsSpinorChart (.ofCharts E hE) F A i) :
    IsSpinorChart (sumAtlas E hE E') F A (.inl i) :=
  ⟨h.subsingleton, h.isHecke, h.mem, h.exists_frame, h.exists_spinor⟩

theorem IsSpinorChart.inr {i : ι'} (h : IsSpinorChart (.ofCharts E' hE') F A i) :
    IsSpinorChart (sumAtlas E hE E') F A (.inr i) :=
  ⟨h.subsingleton, h.isHecke, h.mem, h.exists_frame, h.exists_spinor⟩

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

variable (E hE E' hE' F) in
/-- The isometries from the charts of one family to those of another one. -/
def familyIsometries : ChartIsometries hH (.ofCharts E hE) (.ofCharts E' hE') F F where
  toSpinorMap _ _ _ _ _ _ h h' f := h.inl.toSpinorMap hH h'.inr f
  map_map_left _ _ _ _ _ _ _ _ _ h h' h'' f g x :=
    chartPush_chartPush f _ g _ _ ((sumAtlas E hE E').mem_of_hom (wholeDiscHom f) h.inl.mem)
      h'.inl.mem h''.inr.mem x
  map_map_right _ _ _ _ _ _ _ _ _ h h' h'' f g x :=
    chartPush_chartPush f _ g _ _ ((sumAtlas E hE E').mem_of_hom (wholeDiscHom f) h.inl.mem)
      h'.inr.mem h''.inr.mem x

/-- **Half-twisted crystals do not depend on the charts** of a square root of the canonical
bundle. -/
theorem nonempty_rootedCrystals_ofCharts_iso {ρ : FactorisationOperation.{u + 1}}
    (hρ : HasOneLabel ρ) (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    {I : Type} [Nonempty I] (c : I → ChainNode ρ) :
    Nonempty (rootedCrystals hH (.ofCharts E hE) F hρ hL c ≅
      rootedCrystals hH (.ofCharts E' hE') F hρ hL c) :=
  (familyIsometries E hE E' hE' F hH).nonempty_rootedCrystals_iso hρ hL c

end SatakeTheory

end
