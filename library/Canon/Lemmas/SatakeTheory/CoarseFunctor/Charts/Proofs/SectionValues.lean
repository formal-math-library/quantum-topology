import Canon.Lemmas.CategoryTheory.Functor.ZeroValues
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.JetsInverseImage
import Canon.Lemmas.Algebra.Homology.DerivedCategory.KProjectiveDerived
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.DerivedInverseImage

/-!
# Derived inverse images of maps of modules

A map of modules is zero on the inverse images if it is zero on the derived ones and the source has
no higher derived inverse images. Inverse images of projective modules have none.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct DerivedGeometry DerivedGeometry.SmoothCrystals PointModels
open CochainComplex

namespace SatakeTheory.CoarseFunctor.Joint

variable {k S T : Type u} [CommRing k] [CommRing S] [CommRing T] [Algebra k S] [Algebra k T]
  [Algebra S T] [IsScalarTower k S T]
  [∀ n, Module.Finite S (PrincipalParts k S n)] [∀ n, Module.Projective S (PrincipalParts k S n)]

/-- A map of modules is zero on the inverse images if it is on the derived ones. -/
theorem inverseImage_map_eq_zero
    [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k S))]
    [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k T))]
    {A B : ModuleCat.{u} (differentialOperators k S)} (a : A ⟶ B)
    (hA : QuasiIso ((inverseImageComplexes k S T).map
      ((SemifreeResolution.augmentation (differentialOperators k S)).app
        ((CochainComplex.singleFunctor _ 0).obj A))))
    {G : DerivedCategory (ModuleCat.{u} (differentialOperators k S)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k T))}
    (hG : IsDerivedInverseImage k S T G)
    (h : G.map ((DerivedCategory.singleFunctor _ 0).map a) = 0) :
    (inverseImage k S T).map a = 0 := by
  obtain ⟨e⟩ := hG
  let F := SemifreeResolution.functor (differentialOperators k S)
  let Ψ := inverseImageComplexes k S T
  let π := SemifreeResolution.augmentation (differentialOperators k S)
  let u := (CochainComplex.singleFunctor _ 0).map a
  have h₁ : DerivedCategory.Q.map (Ψ.map (F.map u)) = 0 :=
    Functor.map_eq_zero_of_iso (F := F ⋙ Ψ ⋙ DerivedCategory.Q) e.symm (f := u) h
  have h₂ : DerivedCategory.Q.map (Ψ.map u) = 0 := by
    have : IsIso (DerivedCategory.Q.map
        (Ψ.map (π.app ((CochainComplex.singleFunctor _ 0).obj A)))) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hA
    have h := congrArg (fun f => DerivedCategory.Q.map (Ψ.map f)) (π.naturality u)
    simp only [Functor.map_comp] at h
    rw [show DerivedCategory.Q.map (Ψ.map ((SemifreeResolution.functor
      (differentialOperators k S)).map u)) = 0 from h₁, Limits.zero_comp] at h
    exact (cancel_epi (DerivedCategory.Q.map (Ψ.map (π.app
      ((CochainComplex.singleFunctor _ 0).obj A))))).1 (h.symm.trans Limits.comp_zero.symm)
  have h₃ : (DerivedCategory.singleFunctor _ 0).map ((inverseImage k S T).map a) = 0 :=
    Functor.map_eq_zero_of_iso (Functor.isoWhiskerRight
      (HomologicalComplex.singleMapHomologicalComplex (inverseImage k S T)
        (ComplexShape.up ℤ) 0) DerivedCategory.Q).symm (f := a) h₂
  exact (DerivedCategory.singleFunctor _ 0).map_injective (h₃.trans (Functor.map_zero _ _ _).symm)

variable [∀ n, Module.Finite T (PrincipalParts k T n)]
  [∀ n, Module.Projective T (PrincipalParts k T n)] [Algebra.FiniteType k S]
  [Algebra.FiniteType k T]

/-- Inverse images of projective modules have no higher derived inverse images. -/
theorem quasiIso_map_augmentation_single {R : Type u} [CommRing R] [Algebra k R] [Algebra R S]
    [IsScalarTower k R S] [∀ n, Module.Finite R (PrincipalParts k R n)]
    [∀ n, Module.Projective R (PrincipalParts k R n)] [Algebra.FiniteType k R]
    (P : ModuleCat.{u} (differentialOperators k R)) [Projective P] :
    QuasiIso ((inverseImageComplexes k S T).map
      ((SemifreeResolution.augmentation (differentialOperators k S)).app
        ((CochainComplex.singleFunctor _ 0).obj ((inverseImage k R S).obj P)))) := by
  have := DerivedCategory.isKProjective_single P
  have h := quasiIso_map_augmentation_inverseImage (S := S) (T := T)
    ((CochainComplex.singleFunctor _ 0).obj P)
  let i := (HomologicalComplex.singleMapHomologicalComplex (inverseImage k R S)
      (ComplexShape.up ℤ) 0).app P
  let Φ := SemifreeResolution.functor (differentialOperators k S) ⋙ inverseImageComplexes k S T
  let π : Φ ⟶ inverseImageComplexes k S T := Functor.whiskerRight
    (SemifreeResolution.augmentation (differentialOperators k S)) (inverseImageComplexes k S T)
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (Φ.mapIso i)
    ((inverseImageComplexes k S T).mapIso i) (π.naturality i.hom))).1 h

end SatakeTheory.CoarseFunctor.Joint
