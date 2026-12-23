/-
The signed complexes of a path for two maps to the circle of one class.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.FixedCircles

/-!
# Maps of one class

The signs of discs are twisted by a map from the surface to the circle.  For maps of one class the
signs differ by signs of the generators, and so the groups of a path are isomorphic.  When the set
of generators of the path is closed, it is the morphism of the identity of the surface.

## Main definitions

* `RefinedNotions.SignedNaturality.circleTwist`: the isomorphism.

## Main results

* `RefinedNotions.SignedNaturality.circleTwist_hom_eq`: it is the morphism of the identity.
* `RefinedNotions.SignedNaturality.circleCarry_comp_circleTwist`: morphisms of diffeomorphisms.
-/

open CategoryTheory Set HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality Bruschlinsky FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Maps of one class need signs of the generators only. -/
theorem exists_isCarrySign_refl (D : PointedDiagram) (Z : MarkedSurface D.Surface)
    {W W' : C(D.Surface, Circle)} (h : cls W = cls W') :
    ∃ ε, IsCarrySign D D (.refl _ _ _) Z Z W W' ε := by
  have : NeZero D.d := ⟨D.d_pos.ne'⟩
  have hs : IsSmoothFamily (markedDiagram D Z).lower ∧ IsSmoothFamily (markedDiagram D Z).upper ∧
      Crosses (markedDiagram D Z).lower (markedDiagram D Z).upper :=
    ⟨⟨(markedDiagram D Z).isCurveFamily_lower, (markedDiagram D Z).contMDiff_lower⟩,
      ⟨(markedDiagram D Z).isCurveFamily_upper, (markedDiagram D Z).contMDiff_upper⟩,
        (markedDiagram D Z).crosses⟩
  obtain ⟨ε, H⟩ := exists_hasCarriedSigns (κ := .refl Z.Carrier) rfl
    ⟨mdifferentiable_id, mdifferentiable_id⟩ hs hs (π := .refl _) (ρ := .refl _)
    (fun k => (image_id _).symm) (fun k => (image_id _).symm)
    (W := W.comp (Z.map.symm.toHomeomorph : C(Z.Carrier, D.Surface)))
    (W' := W'.comp (Z.map.symm.toHomeomorph : C(Z.Carrier, D.Surface)))
    (A := {(markedDiagram D Z).lower}) (A' := {(markedDiagram D Z).lower}) Iff.rfl Iff.rfl
    (fun h => (upper_ne_lower _ h).elim) fun _ _ l _ => congrArg (l · % 2)
      ((pullback_cls _ _).symm.trans ((congrArg (pullback _) h.symm).trans (pullback_cls _ _)))
  refine ⟨ε ∘ markedGenerator D Z, id, fun _ => rfl, ?_⟩
  rw [Function.comp_assoc, Equiv.self_comp_symm]
  exact H

variable {E : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] {S S' : TupleSystem E}
  {a b a' b' : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {hx : Crosses a b} {ha' : IsDiagramFamily E a'} {hb' : IsDiagramFamily E b'}
  {hx' : Crosses a' b'} {Z : MarkedSurface E.Surface} {W W' : C(E.Surface, Circle)} (m : Fin E.k)
  {ε : (withCircles ha hb hx).Generator → ℤˣ}

/-- **The signed complexes** of one path for the same circles, with other parameters and another
map. -/
theorem IsCarrySign.isCarriedBy_of_eq
    (hε : IsCarrySign (withCircles ha hb hx) (withCircles ha' hb' hx') (.refl _ _ _) Z Z W W' ε)
    {r : CirclePath S ha hb hx Z} {r' : CirclePath S' ha' hb' hx' Z} (h : r.2.1 = r'.2.1)
    {ι : (circleComplex W m r).basis → (circleComplex W' m r').basis}
    (hι : ∀ x, (ι x).1.1 = x.1.1) (hs : Function.Surjective ι) :
    (circleComplex W m r).IsCarriedBy (circleComplex W' m r') ι fun x => ε x.1 := by
  obtain ⟨κ, hκ, H⟩ := hε
  obtain rfl : κ = id := funext_map (D := E) hκ fun _ => rfl
  have hc (x : (circleComplex W m r).basis) :
      Carries id (markedGenerator (withCircles ha hb hx) Z x.1).1
        (markedGenerator (withCircles ha' hb' hx') Z (ι x).1).1 :=
    (carries_id_iff _ _).2 (congrArg (SymFamily.symmetricMap Z.map) (hι x))
  refine ⟨fun x y e => Subtype.ext (Subtype.ext ((hι x).symm.trans ((congrArg (·.1.1) e).trans
    (hι y)))), fun {x y} => H.joinedPoints_iff (hc x) (hc y), fun {x v} _ => hs v, fun x y => ?_⟩
  have := finite_basis_circleComplex W m r
  have := finite_basis_circleComplex W' m r'
  refine (matrixMap_single_apply _ _ _ _).trans (Eq.trans ?_
    (congrArg (_ * ·) (matrixMap_single_apply _ _ _ _)).symm)
  rw [one_mul, one_mul]
  have := H.discCount_eq (isTamedPath_circlePath r) (isTamedPath_circlePath r')
    (h ▸ intertwinesPaths_id _) (hc x) (hc y) (w := (markedDiagram (withCircles ha hb hx) Z).w m)
      rfl
  rwa [Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply] at this

/-- **The signed complexes** for maps of one class differ by signs of the generators. -/
theorem IsCarrySign.isCarriedBy_refl
    (hε : IsCarrySign (withCircles ha hb hx) (withCircles ha hb hx) (.refl _ _ _) Z Z W W' ε)
    (r : CirclePath S ha hb hx Z) :
    (circleComplex W m r).IsCarriedBy (circleComplex W' m r) id fun x => ε x.1 :=
  hε.isCarriedBy_of_eq m rfl (fun _ => rfl) Function.surjective_id

variable (h : cls W = cls W')

/-- **The isomorphism** of the groups of a path for two maps of one class. -/
def circleTwist (r : CirclePath S ha hb hx Z) :
    (circleComplex W m r).group ≅ (circleComplex W' m r).group :=
  have hε := (exists_isCarrySign_refl (withCircles ha hb hx) Z h).choose_spec.isCarriedBy_refl m r
  @asIso _ _ _ _ (ClassComplex.hom _ hε.isMap) (hε.isIso_hom Function.surjective_id)

variable {m h}

/-- **The morphism of the identity** of the surface is this isomorphism. -/
theorem circleTwist_hom_eq {r : CirclePath S ha hb hx Z} (hr : IsCarried (.refl _ _ _) r r)
    {hW : AgreeOn (.refl _ _ _) (circleSpan a ⊓ circleSpan b) (cls W) (cls W')} :
    (circleTwist m h r).hom = circleCarry m m hr hW := by
  have hε := (exists_isCarrySign_refl (withCircles ha hb hx) Z h).choose_spec
  exact ((circleCarry_eq hε).trans (ClassComplex.hom_congr (hg := (hε.isCarriedBy_refl m r).isMap)
    (congrArg (signedChains · _) (funext fun x => Subtype.ext (generatorEquiv_eq_self
      (D := withCircles ha hb hx) (fun _ _ => rfl) hr.diagram _))))).symm

/-- The morphism of a diffeomorphism for another map of the same class. -/
theorem circleCarry_comp_circleTwist {P : PointedDiagram} {V : C(P.Surface, Circle)} {n : Fin P.k}
    {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface} {S₀ : TupleSystem P} {a₀ b₀ : CircleFamily P}
    {ha₀ : IsDiagramFamily P a₀} {hb₀ : IsDiagramFamily P b₀} {hx₀ : Crosses a₀ b₀}
    {Y : MarkedSurface P.Surface} {q : CirclePath S₀ ha₀ hb₀ hx₀ Y} {r : CirclePath S ha hb hx Z}
    {hq : IsCarried Φ q r} {hV : AgreeOn Φ (circleSpan a₀ ⊓ circleSpan b₀) (cls V) (cls W)}
    {hV' : AgreeOn Φ (circleSpan a₀ ⊓ circleSpan b₀) (cls V) (cls W')} :
    circleCarry n m hq hV ≫ (circleTwist m h r).hom = circleCarry n m hq hV' := by
  have hε := (exists_isCarrySign_refl (withCircles ha hb hx) Z h).choose_spec
  obtain ⟨η, hη⟩ := hq.exists_isCarrySign hV
  have e := (hη.isCarriedBy hq n m).hom_comp_hom (hε.isCarriedBy_refl m r)
  exact (congrArg (· ≫ (circleTwist m h r).hom) (circleCarry_eq hη)).trans
    (e.trans (circleCarry_eq (hη.trans hε hq.diagram)).symm)

end RefinedNotions.SignedNaturality
