import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.CovectorExtensions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SmoothImages

/-!
# Characteristic covectors along formally smooth maps

At points with a smooth chart the characteristic covectors of the inverse image of a crystal along a
formally smooth map are the pullbacks of those of the crystal.

## Main results

* `SatakeTheory.Transforms.isCharacteristic_pullback_iff`: the statement.
* `SatakeTheory.Transforms.isHit_pull_iff`: pullbacks of covectors of a third prestack.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
  SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X Y : ClassicalPrestack k} {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  (hf : IsFormallySmooth f) (hX : X.HasFibreProducts) (hY : Y.HasFibreProducts)
  {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {M : Crystals Y}
  {α : A →ₐ[k] End M} {x : X.obj} (hx : IsField (X.p.obj x)) (hc : Crystals.HasChartAt x)

include hf hX hY hx hc

/-- **Covectors of inverse images** along formally smooth maps. -/
theorem isCharacteristic_pullback_iff [IsDomain (X.p.obj x)] [IsDomain (Y.p.obj (f.obj x))]
    {χ : A →ₐ[k] X.p.obj x} {ξ : Covector (f.obj x)} :
    Crystals.IsCharacteristic (mapAction (Crystals.pull f) α) χ (ξ.pullback f) ↔
      Crystals.IsCharacteristic α ((algebraIso f x).symm.toAlgHom.comp χ) ξ := by
  obtain ⟨w, hw, _, ⟨g⟩⟩ := hc
  obtain ⟨v, m, g', n, c, -, hm, hv⟩ := exists_coordinates_near hx g
  have := smooth_of_smooth_map hm
  have e : X.p.obj v = Y.p.obj (f.obj v) := (f.w_obj v).symm
  have : Algebra.Smooth k (Y.p.obj (f.obj v)) := e ▸ ‹_›
  refine (Crystals.isCharacteristic_pull_iff f (𝟙 (f.obj v)) (.of_bijective
    (CommAlgCat.algEquivOfIso (Y.p.mapIso (Iso.refl _) ≪≫ eqToIso e.symm)).bijective) (e ▸ c) c
      (g := g') hX hY hx (hv hw) (hf.hasInfinitesimalLifting (hv hw))).trans
        ⟨fun ⟨η, hη, h⟩ => ?_, fun h => ⟨ξ, rfl, h⟩⟩
  exact Covector.eq_of_pullback_eq f g (hf.hasInfinitesimalLifting hw) hY hη ▸ h

/-- **Hits of inverse images** along formally smooth maps. -/
theorem isHit_pull_iff {Z : ClassicalPrestack k} {s : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {z : Z.obj} {χ : A →ₐ[k] Z.p.obj z} {ξ : Covector z} :
    IsHit (f.comp s) (mapAction (Crystals.pull f) α) χ ξ x ↔ IsHit s α χ ξ (f.obj x) := by
  have hx' := (algebraIso f x).toMulEquiv.isField hx
  have := hx.isDomain
  have := hx'.isDomain
  have hχ (m : z ⟶ s.obj (f.obj x)) : (algebraIso f x).symm.toAlgHom.comp
      (pointCharacter (f.comp s) χ m) = pointCharacter s χ m :=
    AlgHom.ext fun a => (algebraIso f x).symm_apply_eq.2 (Covector.algebraIso_comp f s _)
  have h (m : z ⟶ s.obj (f.obj x)) (ζ : Covector (s.obj (f.obj x))) :=
    isCharacteristic_pullback_iff hf hX hY hx hc (α := α) (χ := pointCharacter (f.comp s) χ m)
      (ξ := ζ.pullback s)
  constructor
  · rintro ⟨m, _, _, ζ, hζ, h'⟩
    refine ⟨m, hx', ‹_›, ζ, hζ, hχ m ▸ (h m ζ).1 ?_⟩
    exact Covector.pullback_comp f s ζ ▸ h'
  · rintro ⟨m, _, _, ζ, hζ, h'⟩
    refine ⟨m, hx, ‹_›, ζ, hζ, ?_⟩
    rw [Covector.pullback_comp f s ζ]
    exact (h m ζ).2 ((hχ m).symm ▸ h')

end SatakeTheory.Transforms

end
