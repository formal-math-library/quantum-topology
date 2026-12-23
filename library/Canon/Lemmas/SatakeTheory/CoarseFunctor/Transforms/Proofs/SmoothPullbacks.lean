import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SmoothHits

/-!
# Characteristic covectors of inverse images

The characteristic covectors of the inverse image of a crystal along a formally smooth map are
pullbacks of characteristic covectors.

## Main results

* `SatakeTheory.Transforms.exists_pullback_of_isCharacteristic`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Covectors of an inverse image** along a formally smooth map are pullbacks. -/
theorem exists_pullback_of_isCharacteristic {X Y : ClassicalPrestack k}
    {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} (hf : IsFormallySmooth f)
    (hX : X.HasFibreProducts) (hY : Y.HasFibreProducts) {A : Type u} [CommRing A] [Algebra k A]
    [IsNoetherianRing A] {M : Crystals Y} {α : A →ₐ[k] End M} {x : X.obj}
    (hx : IsField (X.p.obj x)) (hc : Crystals.HasChartAt x) [IsDomain (X.p.obj x)]
    [IsDomain (Y.p.obj (f.obj x))] {χ : A →ₐ[k] X.p.obj x} {ξ : Covector x}
    (h : Crystals.IsCharacteristic (mapAction (Crystals.pull f) α) χ ξ) :
    ∃ η : Covector (f.obj x), η.pullback f = ξ ∧
      Crystals.IsCharacteristic α ((algebraIso f x).symm.toAlgHom.comp χ) η := by
  obtain ⟨w, hw, _, ⟨g⟩⟩ := hc
  obtain ⟨v, m, g', n, c, -, hm, hv⟩ := exists_coordinates_near hx g
  have := smooth_of_smooth_map hm
  have e : X.p.obj v = Y.p.obj (f.obj v) := (f.w_obj v).symm
  have : Algebra.Smooth k (Y.p.obj (f.obj v)) := e ▸ ‹_›
  exact (Crystals.isCharacteristic_pull_iff f (𝟙 (f.obj v)) (.of_bijective
    (CommAlgCat.algEquivOfIso (Y.p.mapIso (Iso.refl _) ≪≫ eqToIso e.symm)).bijective) (e ▸ c) c
      (g := g') hX hY hx (hv hw) (hf.hasInfinitesimalLifting (hv hw))).1 h

end SatakeTheory.Transforms

end
