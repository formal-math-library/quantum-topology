import Canon.Lemmas.MainEquivalence.Hecke.Proofs.CrystalWords
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.DualActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.RationalPoints

/-!
# Words of representations act

Representations of the dual group act on half-twisted crystals by their duals, and so do words of
them.

## Main results

* `SatakeTheory.MainEquivalence.exists_isDualAction_pointWords`: representations and words act.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement ClassicalLanglands LanglandsTheory LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor SSet _root_.MainEquivalence
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra Tori.locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {P : HopfAlgebra.BorelTorus k H Λ}
  {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : IsSatakeMap P Pd η S} {x : point k ⟶ schemeDeRham X}
  {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] {K : 𝒱 ⥤ FDComod.{u, u} k Hd} [K.Monoidal]
  {U : 𝒱} {W : HoHalfTwisted L ⥤ HoHalfTwisted L} {G : _} {hR : IsRealisation η G}
  {V : 𝒱ᵒᵖ ⥤ sheafColours BG} [V.Monoidal]

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The dual of a representation, at one point. -/
theorem nonempty_iso_pointValue (hη : IsClassifyingStack k Hd η)
    (p : DualPairing (K ⋙ hR.sheaves) V)
    {U' : FDComod.{u, u} k Hd} (q : ExactPairing (K.obj U) U') {v : SheafClasses BG}
    (hv : IsRepresentationClass η (degreeZero U') v) {O : _} (hO : sheafClass O =
      pullbackClass (Tori.entryValue X BG (⟨0⟩ : Labels.{u} 0)) v) :
    Nonempty ((toSheafColours _).obj (hoObj O) ≅ LabelWord.pointValue V U) := by
  let _ : ExactPairing U' (K.obj U) := BraidedCategory.exactPairing_swap _ _
  have d := leftDualIso (Functor.Monoidal.mapExactPairing hR.sheaves U' (K.obj U)) (p.exact U)
  refine CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ?_
  refine Eq.trans (b := sheafClass O) rfl (hO.trans ?_)
  rw [hv.unique hη (hR.isRepresentationClass_sheaves U'), ← Tori.toSkeleton_colourPullback]
  exact CategoryTheory.toSkeleton_eq_toSkeleton_iff.2
    ⟨(LanglandsSpectral.colourPullback _).mapIso d⟩

variable {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}

/-- **Representations act by their duals**, and so do words of them. -/
theorem exists_isDualAction_pointWords (hH : HopfAlgebra.IsReductive k H)
    (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P Pd η S) (x : point k ⟶ schemeDeRham X)
    (p : DualPairing (K ⋙ hR.sheaves) V) (U : 𝒱) :
    ∃ W : HoHalfTwisted L ⥤ HoHalfTwisted L, IsDualAction hS x (K.obj U) W ∧
      Nonempty (PointWords hS.1 hG x V U W) := by
  obtain ⟨hL, -⟩ := leftFibrations_chains (X := X) hH
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨b, hb⟩ := exists_isColourValue hS.1 hG hL hA 0
  let : Unique (Labels.{u} 0) := inferInstanceAs (Unique (ULift.{u} (Fin 1)))
  obtain ⟨z, y, hx, hz⟩ := exists_withConstant_entryPoint (ι := Labels.{u} 0) x
  obtain ⟨q⟩ := FDComod.nonempty_hasRightDual (K.obj U)
  obtain ⟨O, hO⟩ := exists_sheafClass_eq (pullbackClass (Tori.entryValue X BG (⟨0⟩ : Labels.{u} 0))
    (toSkeleton (hR.sheaves.obj (K.obj U)ᘁ)))
  have hv := hR.isRepresentationClass_sheaves (K.obj U)ᘁ
  obtain ⟨i⟩ := nonempty_iso_pointValue hη p q.exact hv hO
  exact ⟨hoActionAtPoint b y O,
    .of_hoActionAtPoint χ hχ hG b hb z y O _ _ hx hz ⟨q.exact⟩ hv hO rfl,
    nonempty_pointWords (hS := hS) hH V hb hx (hz _) i⟩

end SatakeTheory.MainEquivalence
