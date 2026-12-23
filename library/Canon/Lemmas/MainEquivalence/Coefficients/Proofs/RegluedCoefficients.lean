import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.AtlasIndependence
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TwistCalculus
import Canon.Lemmas.MainEquivalence.VacuumCharacter.FreeCoproducts
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.KilledAt

/-!
# Coefficients at square roots over affine spaces

Let a bundle be changed by a loop, in a family over a base. The coefficient of half-twisted crystals
at the changed bundle, twisted by a function of the base and integrated over the base, is the
coefficient over the ground field at every square root over the changed bundle, if the family is an
affine space.

## Main results

* `SatakeTheory.MainEquivalence.RegluedRoot.nonempty_coefficient_iso_directImage`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  HopfAlgebra SatakeTheory.CoarseFunctor BunUnipotent

namespace SatakeTheory.CoarseFunctor.Joint

/-- The coefficient along a composite, twisted by a function of the middle, is the coefficient along
the last map, twisted by the function and integrated along the first. -/
theorem nonempty_coefficient_twist_iso {k : Type u} [Field k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {X : ClassicalPrestack k} {w : X.obj} [Algebra.Smooth k (X.p.obj w)] {S B : Type u}
    [CommRing S] [Algebra k S] [Algebra.Smooth k S] [CommRing B] [Algebra k B] [Algebra.Smooth k B]
    (f : S →ₐ[k] B) (g : B →ₐ[k] X.p.obj w) (χ : X.p.obj w) (ψ : B) :
    Nonempty (coefficient w (g.comp f) (χ + g ψ) ≅
      coefficient w g χ ⋙ exponentialTwist ψ ⋙ directImage f) := by
  obtain ⟨e⟩ := nonempty_exponentialTwist_directImage g ψ
  exact ⟨Functor.isoWhiskerLeft (chartComplex w)
    (Functor.isoWhiskerRight (exponentialTwistAdd χ (g ψ)).symm _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (exponentialTwist χ)
        (Functor.isoWhiskerLeft (exponentialTwist (g ψ)) (directImageComp f g) ≪≫
          (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e (directImage f) ≪≫
            Functor.associator _ _ _))⟩

end SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {L : StackLine (bunStack X (hopfGroup k H))} {C : DiscCover X} {E : OffPoint (hopfGroup k H) C}
  [Algebra.Smooth k E.algebra] {S : CommAlgCat.{u} k} {f : E.algebra ⟶ S}
  {g : C.meet.obj (.op S) ⟶ hopfGroup k H}

/-- **Coefficients at a changed bundle**, twisted by a function of the base and integrated over it,
are coefficients over the ground field at any square root `z` over the bundle, on affine spaces. -/
theorem RegluedRoot.nonempty_coefficient_iso_directImage (c : RegluedRoot L E f g)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)] (z : (squareRootGerbe L).obj)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj z)] {n : ℕ}
    (σ : (squareRootGerbe L).p.obj z ≅ CommAlgCat.of k (MvPolynomial (Fin n) k))
    (v : c.glueing.toBun ⟶ (squareRootGerbeProj L).obj z) (hv : IsIso v.map) (χ : S)
    (ψ : E.algebra) :
    Nonempty (ofHalfTwisted L ⋙ Joint.coefficient z (Algebra.ofId k _) (v.map (χ + f ψ)) ≅
      c.coefficient χ ⋙ Joint.exponentialTwist ψ ⋙
        Joint.directImage (Algebra.ofId k E.algebra)) := by
  let W : S ≅ (squareRootGerbe L).p.obj c.point := @asIso _ _ _ _ c.hom.map c.isIso
  let U : (squareRootGerbe L).p.obj z ≅ (squareRootGerbe L).p.obj c.point :=
    (@asIso _ _ _ _ v.map hv).symm ≪≫ W
  have hU : v.map ≫ U.hom = W.hom := IsIso.hom_inv_id_assoc v.map W.hom
  obtain ⟨m, ⟨hm, -⟩, -⟩ := ClassicalPrestack.existsUnique_comp_eq
    (X := bunStack X (hopfGroup k H)) v c.hom U.hom hU.symm
  have h : IsFreeExtension ((bunStack X (hopfGroup k H)).p.map m)
      (Fin.elim0 : Fin 0 → (squareRootGerbe L).p.obj c.point) := fun B i y ↦ by
    rw [hm]
    exact ⟨U.inv ≫ i, ⟨U.hom_inv_id_assoc i, fun t ↦ t.elim0⟩, fun r hr ↦ U.eq_inv_comp.2 hr.1⟩
  obtain ⟨i⟩ := h.nonempty_coefficient_iso_of_point (L := L) (Q := z) (Q' := c.point) σ m
    (v.map (χ + f ψ))
  obtain ⟨j⟩ := Joint.nonempty_coefficient_twist_iso (w := c.point) (Algebra.ofId k E.algebra)
    (f ≫ W.hom).hom (W.hom χ) ψ
  have e : (bunStack X (hopfGroup k H)).p.map m (v.map (χ + f ψ)) =
      W.hom χ + (f ≫ W.hom).hom ψ := by
    rw [hm]
    exact (congrArg (fun φ : S ⟶ _ ↦ φ (χ + f ψ)) hU).trans (map_add W.hom.hom χ (f ψ))
  exact ⟨Functor.isoWhiskerLeft (ofHalfTwisted L) (i ≪≫ eqToIso (congrArg₂
    (Joint.coefficient (X := squareRootGerbe L) c.point) (Subsingleton.elim _ _) e) ≪≫ j)⟩

end SatakeTheory.MainEquivalence
