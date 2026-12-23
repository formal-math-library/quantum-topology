import Canon.Lemmas.MainEquivalence.Crystals.Proofs.CarriedCrystals
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CharacterCoefficients
import Canon.Lemmas.MainEquivalence.Reducible.TypeDegree
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.OpenVanishing

/-!
# Coefficients of absent degrees

A half-twisted crystal that vanishes at all bundles with a reduction to the Borel subgroup of one
degree has no coefficient at torus bundles of this degree.

## Main result

* `SatakeTheory.MainEquivalence.IsCharacterCoefficient.isZero_obj`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra LanglandsTheory.BunPicard
  LanglandsStatement MainEquivalence SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open SatakeTheory.OneLabel (ZeroOver)
open scoped TensorProduct

/-- **Coefficients of crystals that vanish at a point** are zero. -/
theorem SatakeTheory.CoarseFunctor.Joint.isZero_coefficient {k : Type u} [Field k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] {X : ClassicalPrestack k}
    {w : X.obj} [Algebra.Smooth k (X.p.obj w)]
    {F : StableHomotopy (DerivedGeometry.Prestack.isStableCategory_qcoh X.deRham)}
    (h : Limits.IsZero ((Joint.chartRestriction w).obj F)) (f : S →ₐ[k] X.p.obj w)
    (ψ : X.p.obj w) : Limits.IsZero ((Joint.coefficient w f ψ).obj F) :=
  (Joint.directImage f).map_isZero ((Joint.exponentialTwist ψ).map_isZero
    ((Joint.toComplex w).map_isZero h))

/-- **Coefficients of half-twisted crystals that vanish at a bundle** are zero. -/
theorem MainEquivalence.CoefficientDatum.isZero_coefficient {k : Type u} [Field k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {X P M G : Over (Spec (.of k))} [GrpObj P] [GrpObj M] [GrpObj G] {π : P ⟶ M} [IsMonHom π]
    [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] {j : P ⟶ G} [IsMonHom j]
    [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    {L : StackLine (bunStack X G)} (D : CoefficientDatum π j L) [Algebra.Smooth k D.type.algebra]
    {b : BundlesOfType X π D.type} [Algebra.Smooth k ((squareRootGerbe L).p.obj (D.point.obj b))]
    {U : ObjectProperty (bunStack X G).obj}
    (hU : ∀ {a b : (bunStack X G).obj}, (a ⟶ b) → U a → U b)
    {T : StableHomotopy (isStableCategory_halfTwisted L)}
    (hT : ZeroOver {y | U (SquareRootPoint.point y)} ((ofHalfTwisted L).obj T))
    (hb : U (SquareRootPoint.point (D.point.obj b))) : Limits.IsZero ((D.coefficient b).obj T) := by
  have h : Limits.IsZero ((Joint.chartRestriction (X := squareRootGerbe L) (D.point.obj b)).obj
      ((ofHalfTwisted L).obj T)) :=
    SatakeTheory.MainEquivalence.isZero_chartRestriction (X := squareRootGerbe L)
      (U := fun y => U (SquareRootPoint.point y)) (fun f => hU f.point) hT hb
  exact Joint.isZero_coefficient h _ _

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

/-- **The coefficient at a torus bundle** of a crystal that vanishes at all bundles with a reduction
of its degree is zero. -/
theorem IsCharacterCoefficient.isZero_obj {k H : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {L : StackLine (bunStack X P.toBorelTorus.ambientGroup)}
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    {hinj : Function.Injective P.toBorelTorus.productHom}
    {hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1}
    {rt : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj}
    {i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.toBorelTorus.borelInclusion}
    {F : SchemeTorsor P.toBorelTorus.torusGroup X}
    {K : StableHomotopy (isStableCategory_halfTwisted L) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k k))}
    (h : IsCharacterCoefficient hinj hr i F K) (hH : IsReductive k H) {d : Module.Dual ℤ Λ}
    (hd : ∀ χ, HasFibreDegree ((constantType F).torsor.associatedBundle (FDComod.character k χ))
      (d χ)) {T : StableHomotopy (isStableCategory_halfTwisted L)}
    (hT : ZeroOver {y | ofBorelDegree P.toBorelTorus {d} (SquareRootPoint.point y)}
      ((ofHalfTwisted L).obj T)) : Limits.IsZero (K.obj T) := by
  obtain ⟨⟨χ, hχ⟩, h⟩ := h
  have key := exists_isFreeAtlas_smooth hH i hr F
  obtain ⟨b, hb, hb'⟩ := key
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj
    ((characterDatum hinj hr i χ).point.obj b)) := hb
  have : Algebra.Smooth k (constantType F).algebra := inferInstanceAs (Algebra.Smooth k k)
  have key := h χ hχ b hb'
  obtain ⟨e⟩ := key
  have h₀ := hasBorelDegree_of_type hH hr (d := d.toAddMonoidHom) hd b
  have h₁ : ofBorelDegree P.toBorelTorus {d}
      (SquareRootPoint.point ((characterDatum hinj hr i χ).point.obj b)) := by
    have : Algebra.Smooth k ((inducedFunctor X P.toBorelTorus.borelInclusion).obj
        b.right).algebra :=
      hb.of_equiv (CommAlgCat.algEquivOfIso ((bunStack X _).p.mapIso (i.app b.right)))
    exact ⟨_, _, rfl, inferInstance, h₀, ⟨(i.app b.right).inv⟩⟩
  refine Limits.IsZero.of_iso ?_ (e.symm.app T)
  exact (characterDatum hinj hr i χ).isZero_coefficient
    (fun i ⟨E₀, d, hd, h₁, h₂, ⟨j⟩⟩ => ⟨E₀, d, hd, h₁, h₂, ⟨j ≫ i⟩⟩) hT h₁

end SatakeTheory.MainEquivalence

end
