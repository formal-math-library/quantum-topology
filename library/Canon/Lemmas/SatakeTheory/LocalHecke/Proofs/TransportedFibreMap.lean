import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TransportChains
import Canon.Lemmas.SatakeTheory.GivenTransport.TransportedMap
import Canon.Lemmas.SatakeTheory.LocalHecke.FibreHomotopy

/-!
# Maps from the dg points of parts that agree after transport

Morphisms from the fibres over two parts of an operator to a prestack that commute with transport
along a map of the parts, up to a transformation, give maps of dg points that agree after transport.

## Main results

* `SatakeTheory.LocalHecke.isTransportedMap_fibreMap`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory.Hecke

namespace SatakeTheory.LocalHecke

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a)) {n : ℕ} {σ : ComposableArrows O n}
  {x y : SubOperation π σ} (f : x ⟶ y) {Z : ClassicalPrestack k}
  {Ψ : (operationFibre p hlift hfac ((SubOperation.toOperation σ).obj x)).toBasedCategory ⥤ᵇ
    Z.toBasedCategory}
  {Φ : (operationFibre p hlift hfac ((SubOperation.toOperation σ).obj y)).toBasedCategory ⥤ᵇ
    Z.toBasedCategory}

/-- **A transformation along transport makes the maps of dg points agree after transport.** -/
theorem isTransportedMap_fibreMap
    (α : Ψ ⟶ (operationTransport p hlift hfac ((SubOperation.toOperation σ).map f)).comp Φ) :
    IsTransportedMap (pullback.snd a (toAnimated k)) f (Prestack.dgPoints.algebra Z.deRham)
      (fibreMap hc hW Ψ) (fibreMap hc hW Φ) := by
  obtain ⟨t, ht, -⟩ := LanglandsTheory.exists_partTransport_transport_chains hlift @hfac hc hW f
  obtain ⟨h, hb, h₀, h₁⟩ := exists_homotopy_fibreMap hc hW _ α ht
  exact ⟨t, h, hb, h₀, h₁⟩

end SatakeTheory.LocalHecke

end
