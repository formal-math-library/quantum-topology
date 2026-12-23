import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.StandardLine
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.GroupTensor
import Canon.Lemmas.SatakeTheory.Tori.Proofs.TorusEquivalence

/-!
# The kernel of rank one for the torsor of the diagonal

The transform of rank one is an equivalence for a Poincaré bundle whose tensor product map is the
product of bundles of the multiplicative group and whose Abel–Jacobi map takes a point to the torsor
of the diagonal there; its line bundle is that of the character of weight one.

## Main results

* `SatakeTheory.Tori.exists_heckeLineKernel`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet InfinityCat AlgebraicGeometry
  AlgebraicGeometry.TrivialisedTorsor DerivedGeometry DerivedGeometry.Prestack ClassicalLanglands
  LanglandsTheory LanglandsTheory.BunPicard LanglandsStatement
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom]

/-- **The kernel of rank one for the torsor of the diagonal.** -/
theorem exists_heckeLineKernel :
    ∃ (Z : Prestack k) (ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj)
      (L : (QCoh Z : SSet.{u + 1}) _⦋0⦌) (D : OffDiagonal X (multiplicativeGroup k))
      (m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
      (P : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌),
      IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ ∧ IsGeneratingLineBundle Z L ∧
        Scheme.LineClass.mk _ D.torsor.isInvertible_characterLine =
          (Autoduality.graphIdealClass (𝟙 X))⁻¹ ∧
        ClassicalLanglands.HasTensorValues m ∧ IsGroupTensorMap m ∧
        HasPoincareLaws L (D.pointFunctor.comp (bunLineMap X)) m P ∧
        IsPerfectArtinStack (localSystems X Z) ∧ IsTransformKernel hq P ∧
        ∀ N : ComoduleComplex k (AddMonoidAlgebra k ℤ), N.IsWeightLine (1 : ℤ) →
          IsRepresentationClass ζ N (sheafClass L) := by
  have := CurveBridge.isIntegral X.hom
  obtain ⟨⟨Z, ζ, hζ, -, -⟩, -⟩ :=
    LanglandsSpectral.RK1.fourierTransform_rankOne_of_parts X
      fun Z ζ hζ p e hv _ hV _ hx hxB o =>
        LanglandsSpectral.RK1.exists_derivedPointModels Z ζ hζ p e hv hV hx hxB o
  obtain ⟨L, hL, hL₁⟩ := exists_standardLine hζ
  obtain ⟨D, hD⟩ := exists_diagonalTorsor X
  obtain ⟨m, hm, hm'⟩ := exists_isGroupTensorMap X
  obtain ⟨hW, P, hP, h⟩ := exists_isTransformKernel hq hζ hL (hasPointValues_pointFunctor X hD) hm
  exact ⟨Z, ζ, L, D, m, P, hζ, hL, hD, hm, hm', hP, hW, h, hL₁⟩

end SatakeTheory.Tori

end
