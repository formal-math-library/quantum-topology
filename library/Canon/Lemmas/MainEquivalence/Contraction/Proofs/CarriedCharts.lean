import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.SmoothBaseChange
import Canon.Lemmas.MainEquivalence.Contraction.Proofs.MissedChart
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ZeroOver
import Canon.Lemmas.MainEquivalence.PrincipalSteps.Proofs.BundleBound

/-!
# Carried crystals on inverse images of contracting charts

A crystal that is carried by a map which does not meet the zero section of a contracting chart has
direct image zero along the projection of the chart, and also along the inverse images of this
projection. A half-twisted crystal is carried by a chart as soon as it has no arrows to half-twisted
crystals that vanish there.

## Main results

* `SatakeTheory.MainEquivalence.isZero_directImage_of_isPushout`
* `SatakeTheory.MainEquivalence.isCarriedBy_of_halfTwisted`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Limits LanglandsStatement
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor

attribute [local instance] ContractingChart.commRing ContractingChart.algebra

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Inverse images of contracting charts that miss the support**: the direct image of the crystal
to the zero section is zero. -/
theorem isZero_directImage_of_isPushout {X W : ClassicalPrestack k} (c : X.ContractingChart)
    [Algebra.Smooth k (X.p.obj c.point)] {m : ℕ} (d : CoordinateSystem k c.base (Fin m))
    (hc : ∀ x : X.obj, ∃ (d : X.obj) (m : x ⟶ d) (n : c.point ⟶ d),
      (X.p.map m).hom.toRingHom.Smooth ∧ ∀ {y : X.obj} (f : x ⟶ y) (g : c.point ⟶ y),
        ∃! t : d ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    (F : W.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (hF : ∀ (x : W.obj) (y : X.obj) (_ : F.obj x ⟶ y) (n : c.point ⟶ y),
      c.zeroIdeal.map (X.p.map n).hom = ⊤)
    {N : StableHomotopy (isStableCategory_qcoh X.deRham)} (hN : IsCarriedBy F N)
    {r : X.obj} [Algebra.Smooth k (X.p.obj r)] (i : c.point ⟶ r) {S : CommAlgCat.{u} k}
    [Algebra.Smooth k S] {κ : CommAlgCat.of k c.base ⟶ S} {f : S ⟶ X.p.obj r}
    (h : IsPushout (CommAlgCat.ofHom c.projection) κ (X.p.map i) f) :
    IsZero ((Joint.directImage f.hom).obj ((Joint.chartComplex r).obj N)) := by
  have := c.smooth
  obtain ⟨e⟩ := Joint.nonempty_chartComplex_iso i
  obtain ⟨e'⟩ := Joint.nonempty_directImage_comp_derivedPullback (f := c.projection) (g := κ.hom)
    (g' := (X.p.map i).hom) (f' := f.hom) (RingHom.Smooth.comp
      (f := algebraMap c.base (MvPolynomial (Fin c.n) c.base)) (RingHom.smooth_algebraMap.2
        ⟨inferInstance, inferInstance⟩) (.of_bijective c.coordinates.symm.bijective)) h
  exact (((Joint.derivedPullback κ.hom).map_isZero
    (isZero_directImage_of_isCarriedBy c d hc F hF hN)).of_iso (e'.app _).symm).of_iso
      ((Joint.directImage f.hom).mapIso (e.app N)).symm

/-- **Half-twisted crystals carried by a chart**: arrows to half-twisted crystals suffice. -/
theorem isCarriedBy_of_halfTwisted {X : ClassicalPrestack k} {L : StackLine X}
    {w : (squareRootGerbe L).obj} [Algebra.Smooth k ((squareRootGerbe L).p.obj w)]
    {N : StableHomotopy (isStableCategory_halfTwisted L)}
    (h : ∀ Z : StableHomotopy (isStableCategory_halfTwisted L),
      IsZero ((Joint.chartComplex w).obj ((ofHalfTwisted L).obj Z)) → ∀ f : N ⟶ Z, f = 0) :
    IsCarriedBy (elementsProj (squareRootGerbe L) (coyoneda.obj (.op w)))
      ((ofHalfTwisted L).obj N) := by
  refine fun Z hZ => eq_zero_of_halfTwisted L (O := {y | Nonempty (w ⟶ y)}) (fun Z' hZ' => h Z'
    ((Joint.toComplex w).map_isZero (isZero_iff_zeroOver_univ.2
      ((zeroOver_pullback_iff (O := Set.univ)).2 ?_)))) fun y ⟨f⟩ =>
        (zeroOver_pullback_iff (O := Set.univ)).1 (isZero_iff_zeroOver_univ.1 hZ) y
          ⟨trivial, ⟨_, f⟩, rfl⟩
  rintro y ⟨-, z, hz⟩
  exact hZ' y (hz ▸ ⟨((sliceSection _ (𝟙 (pointSpec w))).obj z).2.down⟩)

end SatakeTheory.MainEquivalence

end
