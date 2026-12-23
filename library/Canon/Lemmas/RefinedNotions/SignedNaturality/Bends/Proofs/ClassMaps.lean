/-
The theories of circles for two maps to the circle of one class.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.TwistedNecks
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.ChangedMaps
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CarriedChanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CarriedCurves
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.SignedCircles

/-!
# The theories of circles for maps of one class

The signs of the signed groups are twisted by a map from the surface to the circle.  For two maps of
one class the theories of circles are isomorphic, by the isomorphisms of the twisted complexes.

## Main definitions

* `RefinedNotions.SignedNaturality.circleNaturalIso`: the isomorphism.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {E : PointedDiagram} {W W' : C(E.Surface, Circle)}

/-- Maps of one class agree. -/
theorem agreeOn_refl (h : cls W = cls W') (L : Submodule ℤ (H1 E.Surface →ₗ[ℤ] ℤ)) :
    AgreeOn (.refl _ _ _) L (cls W) (cls W') := fun l _ =>
  congrArg (l · % 2) (h.trans (pullback_id _).symm)

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  (m : Fin E.k)

section Squares

variable {S S' : TupleSystem E} {a b a' b' : CircleFamily E} {ha : IsDiagramFamily E a}
  {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b} {ha' : IsDiagramFamily E a'}
  {hb' : IsDiagramFamily E b'} {hx' : CurveFamily.Crosses a' b'} {Y Z : MarkedSurface E.Surface}
  {r : CirclePath S ha hb hx Y} {q : CirclePath S' ha' hb' hx' Z}

/-- Morphisms that commute with the identity of the surface commute with the isomorphisms of two
maps of one class. -/
theorem comp_circleTwist (h : cls W = cls W') (hr : IsCarried (.refl _ _ _) r r)
    (hq : IsCarried (.refl _ _ _) q q)
    {f : (circleComplex W m r).group ⟶ (circleComplex W m q).group}
    {g : (circleComplex W' m r).group ⟶ (circleComplex W' m q).group}
    (e : f ≫ circleCarry m m hq (agreeOn_refl h _) = circleCarry m m hr (agreeOn_refl h _) ≫ g) :
    f ≫ (circleTwist m h q).hom = (circleTwist m h r).hom ≫ g := by
  rwa [circleTwist_hom_eq hr, circleTwist_hom_eq hq]

end Squares

/-- **The theories of circles** for two maps of one class are isomorphic. -/
def circleNaturalIso (h : cls W = cls W') :
    (circleTheory W m).NaturalIso (circleTheory W' m) where
  iso := circleTwist m h
  transport {S a b ha hb hx hk hS hord Y Z} r q :=
    have hr : IsCarried (.refl _ _ _) r r := isCarried_refl_of_isCopy hk hS (.refl _)
    have hq : IsCarried (.refl _ _ _) q q := isCarried_refl_of_isCopy hk hS (.refl _)
    comp_circleTwist m h hr hq (circleTransport_comp_circleCarry hr hq)
  upperHom H r q :=
    have hH := H.choose_spec
    have hr : IsCarried (.refl _ _ _) r r := isCarried_refl_of_isCopy hH.one
      (hH.isDiscSetting (i := 0) (j := 1) rfl (.inl rfl) (by decide)).closed (.refl _)
    have hq : IsCarried (.refl _ _ _) q q := isCarried_refl_of_isCopy hH.one
      (hH.isDiscSetting (i := 0) (j := 2) rfl (.inr rfl) (by decide)).closed (.refl _)
    comp_circleTwist m h hr hq (f := circleUpperHom W m H r q)
      (g := circleUpperHom W' m H r q) (circleUpperHom_comp_circleCarry hr hq H H)
  lowerHom H r q :=
    have hH := H.choose_spec
    have hr : IsCarried (.refl _ _ _) r r := isCarried_refl_of_isCopy hH.one
      (hH.isDiscSetting (i := 1) (j := 2) (.inr rfl) rfl (by decide)).closed (.refl _)
    have hq : IsCarried (.refl _ _ _) q q := isCarried_refl_of_isCopy hH.one
      (hH.isDiscSetting (i := 0) (j := 2) (.inl rfl) rfl (by decide)).closed (.refl _)
    comp_circleTwist m h hr hq (f := circleLowerHom W m H r q)
      (g := circleLowerHom W' m H r q) (circleLowerHom_comp_circleCarry hr hq H H)
  exchanged h := h
  turnHom H r q :=
    have C := ((H W).isUpperCorner (i := 0) (j := 1) (l := 2) rfl rfl rfl).product
    have hr : IsCarried (.refl _ _ _) r r := isCarried_refl_of_isCopy C.one C.fst.closed (.refl _)
    have hq : IsCarried (.refl _ _ _) q q := isCarried_refl_of_isCopy C.one C.top.closed (.refl _)
    comp_circleTwist m h hr hq (f := circleTurnHom W m (H W) r q)
      (g := circleTurnHom W' m (H W') r q) (circleTurnHom_comp_circleCarry (hd := rfl) hr hq
        (fun x hx => generatorEquiv_eq_self (fun _ _ => rfl) hq.diagram x ▸ hx) (agreeOn_refl h _)
        (H W) (H W'))

end RefinedNotions.SignedNaturality
