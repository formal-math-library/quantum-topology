import Canon.Lemmas.LanglandsSpectral.HK.DiscBandFunctions
import Canon.Lemmas.SatakeTheory.Existence.Spinor.NodeSections
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Sections off the points

Adjoint sections of a torsor on a disc embed in those on a smaller disc when the functions do, since
torsors are flat.  So the sections of a bundle of a chain around all points embed in those off the
points.

## Main results

* `SatakeTheory.injective_discPullback`
* `SatakeTheory.injective_nodeRestrict`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsStatement.FactorisationOperation (colour Label)
open LanglandsTheory.Hecke (topNode)

namespace SatakeTheory

section Disc

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {D D' : PuncturedDiscData X}
  {P : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj D))}
  {P' : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj D'))}

/-- A map of affine schemes that is injective on functions has no kernel. -/
theorem isSchemeTheoreticallyDominant_specMap {R S : CommRingCat.{u}} {φ : R ⟶ S}
    (hφ : Function.Injective φ.hom) : IsSchemeTheoreticallyDominant (Spec.map φ) := by
  refine ⟨Scheme.IdealSheafData.ext_of_isAffine ?_⟩
  rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply,
    ← RingHom.injective_iff_ker_eq_bot]
  refine fun a b hab => (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).1 (hφ ?_)
  have h := congrArg (fun g => g.hom) (Scheme.ΓSpecIso_naturality φ)
  exact (DFunLike.congr_fun h a).symm.trans ((congrArg _ hab).trans (DFunLike.congr_fun h b))

/-- Functions on torsors embed when those on the discs do. -/
theorem injective_totalMap {f : D ⟶ D'} (hf : Function.Injective (functionsFunctor.map f).hom)
    (e : SchemeTorsor.MapOver (testHom (functionsFunctor.map f)) P' P) :
    Function.Injective (DiscSections.totalMap e) := by
  have h : IsPullback e.hom.left P'.proj.left P.proj.left (testHom (functionsFunctor.map f)).left :=
    e.isPullback.map (Over.forget _)
  have : IsSchemeTheoreticallyDominant (testHom (functionsFunctor.map f)).left :=
    isSchemeTheoreticallyDominant_specMap hf
  have := P.flat
  have : IsSchemeTheoreticallyDominant e.hom.left := .of_isPullback h.flip
  have : QuasiCompact e.hom.left := MorphismProperty.of_isPullback h.flip inferInstance
  refine fun a b hab => e.hom.left.app_injective ⊤ ?_
  rw [Scheme.Hom.app_eq_appLE]
  exact hab

/-- **Adjoint sections embed in those on a smaller disc** when functions do. -/
theorem injective_discPullback [Algebra.FiniteType k H] {f : D ⟶ D'}
    (hf : Function.Injective (functionsFunctor.map f).hom)
    (e : SchemeTorsor.MapOver (testHom (functionsFunctor.map f)) P' P) :
    Function.Injective (DiscSections.pullback f e) := fun _ _ h =>
  DiscSections.ext (Module.Flat.rTensor_preserves_injective_linearMap _ (injective_totalMap hf e)
    (congrArg DiscSections.val h))

end Disc

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Restriction off the points is injective.** -/
theorem injective_nodeRestrict {A : ChainPoint.{u, w} X (hopfGroup k H)}
    {hA : (colour A.operation).isHecke = true} {n : ChainNode A.operation} (hn : n.punctured = ∅)
    (h : n ≤ topNode hA) : Function.Injective (nodeRestrict h) := by
  obtain ⟨L, J, I, hH, hJ, hI, hI'⟩ := n
  obtain rfl : L = Set.univ := Set.univ_subset_iff.1 h.1
  obtain rfl : J = ∅ := hn
  let D : PuncturedDiscData X := A.discOn Set.univ
  let f : D ⟶ punctureAll D := ChainNode.discHom A.disjoint h
  let := (functionsFunctor.map f).hom.toRingHom.toAlgebra
  exact injective_discPullback (isBandIdeal_graphs (discOn_punctured A) f rfl).injective
    (A.restrict h)

end SatakeTheory
