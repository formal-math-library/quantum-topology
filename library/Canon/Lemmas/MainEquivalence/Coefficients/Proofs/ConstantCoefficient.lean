import Canon.LanglandsStatement.RootSection
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FibreProductBundles
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FreeAtlas
import Canon.Lemmas.MainEquivalence.VacuumFibre.RootedMaps
import Canon.Lemmas.SatakeTheory.HeckeKernel.FirstRoots
import Canon.MainEquivalence.ConstantType

/-!
# Coefficients for a constant type

Over a polynomial algebra all square roots of a line are isomorphic, so a coefficient taken there
does not depend on the root. This compares the coefficients for bundles of constant type with those
at a square root of the line on the stack of bundles with fixed torus bundle.

## Main results

* `MainEquivalence.exists_rootIso`: square roots over a polynomial algebra.
* `MainEquivalence.nonempty_coefficient_iso_of_iso`: coefficients at two such roots.
* `MainEquivalence.nonempty_coefficient_iso_constantType`: bundles of constant type.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement HopfAlgebra
open LanglandsTheory.BunPicard TensorProduct SatakeTheory SatakeTheory.CoarseFunctor
open SatakeTheory.MainEquivalence DerivedGeometry

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k]

section Roots

variable {Y : ClassicalPrestack k} {L : StackLine Y} {P Q : SquareRootPoint L} {n : ℕ}

/-- Square roots of a line over a polynomial algebra are isomorphic. -/
theorem exists_rootIso (σ : Y.p.obj P.point ≅ CommAlgCat.of k (MvPolynomial (Fin n) k))
    (θ : P.point ≅ Q.point) : ∃ m : P ⟶ Q, m.point = θ.hom := by
  have := L.invertible P.point
  obtain ⟨e, he⟩ := CoarseFunctor.exists_span_singleton_of_iso σ (L.module P.point)
  obtain ⟨μ, hμ⟩ := exists_hom_ofGenerator_of_iso P σ he (𝟙 _)
  obtain ⟨ν, hν⟩ := exists_hom_ofGenerator_of_iso Q ((Y.p.mapIso θ).symm ≪≫ σ) he θ.hom
  have : IsIso μ.point := hμ ▸ IsIso.id _
  have := HeckeKernel.isIso_of_isIso_point μ
  refine ⟨inv μ ≫ ν, Eq.trans ?_
    ((congrArg SquareRootPoint.Hom.point (IsIso.hom_inv_id_assoc μ ν)).trans hν)⟩
  exact ((congrArg (· ≫ _) hμ).trans (Category.id_comp _)).symm

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- Coefficients at two square roots of a line over a polynomial algebra are isomorphic. -/
theorem nonempty_coefficient_iso_of_iso
    (σ : Y.p.obj P.point ≅ CommAlgCat.of k (MvPolynomial (Fin n) k)) (θ : P.point ≅ Q.point)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj P)]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj Q)] {S : Type u} [CommRing S]
    [Algebra k S] [Algebra.Smooth k S] (f : S →ₐ[k] (squareRootGerbe L).p.obj P)
    (ψ : (squareRootGerbe L).p.obj P) :
    Nonempty (Joint.coefficient (X := squareRootGerbe L) P f ψ ≅
      Joint.coefficient (X := squareRootGerbe L) Q ((Y.p.map θ.hom).hom.comp f)
        (Y.p.map θ.hom ψ)) := by
  obtain ⟨m, hm⟩ := exists_rootIso σ θ
  have : IsIso m.point := hm ▸ θ.isIso_hom
  have := Y.p.map_isIso m.point
  rw [← hm]
  exact (BunUnipotent.isFreeExtension_of_isIso (Y.p.map m.point)).nonempty_coefficient_iso
    (Y := squareRootGerbe L) (w := P) (c := Q) m f ψ

end Roots

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The coefficient at a bundle over a polynomial algebra is that at any square root of the line
over the same point. -/
theorem CoefficientDatum.nonempty_coefficient_iso_joint {X P M G : Over (Spec (.of k))} [GrpObj P]
    [GrpObj M] [GrpObj G] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
    [LocallyOfFinitePresentation M.hom] {j : P ⟶ G} [IsMonHom j] [IsAffineHom G.hom] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] {L : StackLine (bunStack X G)} (D : CoefficientDatum π j L)
    [Algebra.Smooth k D.type.algebra] (b : BundlesOfType X π D.type) {n : ℕ}
    (σ : b.right.algebra ≅ CommAlgCat.of k (MvPolynomial (Fin n) k)) {Q : SquareRootPoint L}
    (θ : (D.point.obj b).point ≅ Q.point)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (D.point.obj b))]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj Q)]
    {f : D.type.algebra →ₐ[k] (squareRootGerbe L).p.obj Q}
    (hf : (b.hom.map ≫ D.toPoint b ≫ θ.hom.map).hom = f)
    {ψ : (squareRootGerbe L).p.obj Q} (hψ : θ.hom.map (D.toPoint b (D.function b)) = ψ) :
    Nonempty (D.coefficient b ≅
      ofHalfTwisted L ⋙ Joint.coefficient (X := squareRootGerbe L) Q f ψ) := by
  subst hf hψ
  obtain ⟨i⟩ := nonempty_coefficient_iso_of_iso (P := D.point.obj b)
    ((bunStack X G).p.mapIso (D.iso.app b) ≪≫ σ) θ (b.hom.map ≫ D.toPoint b).hom
    (D.toPoint b (D.function b))
  exact ⟨Functor.isoWhiskerLeft (ofHalfTwisted L) i⟩

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {X : Over (Spec (CommRingCat.of k))}
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hinj : Function.Injective P.productHom)
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) (F : SchemeTorsor P.torusGroup X)

/-- **Coefficients for a constant type**: every square root of the line on the stack of bundles with
fixed torus bundle gives the same coefficient. -/
theorem nonempty_coefficient_iso_constantType {L : StackLine (bunStack X P.ambientGroup)}
    {N : StackLine (bunUnipotentStack P X F)}
    (i : StackLine.Iso (N.tensor N) (L.pullback (bunUnipotentToBunGroup P X F)))
    {M : StackLine (bunStack X P.borelGroup)}
    (i' : StackLine.Iso (M.tensor M) (L.pullback (bunStackMap X P.borelInclusion)))
    {ψ : ∀ E : BundlesOfType X (groupMap r) (constantType F), E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X (groupMap r) (constantType F)} (m : E ⟶ E'),
      m.right.map (ψ E) = ψ E') {b : BundlesOfType X (groupMap r) (constantType F)} {n : ℕ}
    {x : Fin n → b.right.algebra} (hx : BunUnipotent.IsFreeExtension b.hom.map x)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj ((rootSection (bunUnipotentToBunGroup P X F) i).obj
      (constantTypePoint hinj hr F b)))]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj ((CoefficientDatum.ofRoots (π := groupMap r)
      (r := (rootSection (bunStackMap X P.borelInclusion) i').toFunctor)
        (Iso.refl _) (constantType F) ψ hψ).point.obj b))] :
    Nonempty ((CoefficientDatum.ofRoots (π := groupMap r)
      (r := (rootSection (bunStackMap X P.borelInclusion) i').toFunctor)
        (Iso.refl _) (constantType F) ψ hψ).coefficient b ≅
      ofHalfTwisted L ⋙ Joint.coefficient ((rootSection (bunUnipotentToBunGroup P X F) i).obj
        (constantTypePoint hinj hr F b)) (Algebra.ofId k _) (ψ b)) := by
  have hσ : Nonempty (b.right.algebra ≅ CommAlgCat.of k (MvPolynomial (Fin n) k)) := by
    obtain ⟨σ, -⟩ := BunUnipotent.IsFreeExtension.exists_iso_mvPolynomial
      (A := (constantType F).algebra) hx
    exact ⟨σ.symm⟩
  obtain ⟨σ⟩ := hσ
  have : Algebra.Smooth k (constantType F).algebra := inferInstanceAs (Algebra.Smooth k k)
  exact (CoefficientDatum.ofRoots (π := groupMap r)
      (r := (rootSection (bunStackMap X P.borelInclusion) i').toFunctor) (Iso.refl _)
      (constantType F) ψ hψ).nonempty_coefficient_iso_joint b σ
    (Q := (rootSection (bunUnipotentToBunGroup P X F) i).obj (constantTypePoint hinj hr F b))
    (Iso.refl ((inducedFunctor X P.borelInclusion).obj b.right))
    (AlgHom.ext fun t => AlgHom.commutes _ t) rfl

end MainEquivalence

end
