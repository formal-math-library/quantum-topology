import Canon.Lemmas.MainEquivalence.Comparison.Proofs.CompactObjects
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CurveIntegrals
import Canon.Lemmas.MainEquivalence.TensorLinear.Proofs.LeftAdjointTensor

/-!
# Langlands functors after their left adjoints, in the monoidal homotopy category

## Main result

* `SatakeTheory.MainEquivalence.exists_leftAdjoint_comp_iso_tensorRight`: a Langlands functor after
  its left adjoint is a tensor product.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsTheory LanglandsSpectral ClassicalLanglands HopfAlgebra MonoidalCategory
  SatakeTheory.CoarseFunctor SatakeTheory.Tori

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H Hd : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}

/-- **A Langlands functor after its left adjoint** is a tensor product. -/
theorem exists_leftAdjoint_comp_iso_tensorRight (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) {θ : X.left.Modules}
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hcoeff : IsVacuumCoefficient P θ coeff)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : HasLanglandsLaws η S coeff c)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)}
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c) :
    ∃ A : sheafColours (localSystems X BG),
      Nonempty ((ofSheafColours _ ⋙ e) ⋙ StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (localSystems X BG)) c ⋙ toSheafColours _ ≅ tensorRight A) := by
  let C := StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c
  let A := (C.obj (e.obj (SSet.hoObj (structureSheaf (localSystems X BG))))).as.as
  obtain ⟨i⟩ := nonempty_leftAdjoint_comp_langlands_iso hG hGd hη hS
    (isCompactlyCorepresented_of_isVacuumCoefficient hG hcoeff) hc hc adj (A := A) ⟨Iso.refl _⟩
  let K := toSheafColours (localSystems X BG)
  have : K.IsEquivalence := InfinityCat.Operators.isEquivalence_underlyingToColours _
  obtain ⟨t⟩ := nonempty_toSheafColours_comp_tensorRight_iso (K.obj (SSet.hoObj A))
  let r : ofSheafColours (localSystems X BG) ⋙ K ≅ 𝟭 _ := K.asEquivalence.counitIso
  exact ⟨K.obj (SSet.hoObj A), ⟨Functor.isoWhiskerLeft (ofSheafColours _)
    (Functor.isoWhiskerRight i K ≪≫ t.symm) ≪≫ (Functor.associator _ K _).symm ≪≫
      Functor.isoWhiskerRight r _ ≪≫ Functor.leftUnitor _⟩⟩

end SatakeTheory.MainEquivalence

end
