import Canon.Lemmas.MainEquivalence.DeepBundles.ConstantAtlas
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.CompactValues
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.CharacterCoefficients

/-!
# Coefficients of torus bundles

All root characters of a torus bundle give the same coefficient of half-twisted crystals.
Hecke functors of central weights take the coefficient of one torus bundle to that of another one.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsCharacterCoefficient`: the coefficient of a torus bundle.
* `SatakeTheory.MainEquivalence.satakeAtPoints`: the Hecke functors of one representation at several
  points.
* `SatakeTheory.MainEquivalence.IsCharacterCoefficient.of_lines`: isomorphic torus bundles.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra LanglandsTheory.BunPicard
  LanglandsStatement MainEquivalence MonoidalCategory SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (QCoh)
open LanglandsTheory.RanTuples (Labels)
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X P.toBorelTorus.ambientGroup)}

section Values

variable {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
  (hinj : Function.Injective P.toBorelTorus.productHom)
  (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1)
  {rt : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj}
  (i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.toBorelTorus.borelInclusion)

/-- The coefficient datum of a character of the bundles with a fixed torus bundle. -/
abbrev characterDatum {F : SchemeTorsor P.toBorelTorus.torusGroup X}
    (χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory) :
    CoefficientDatum (groupMap r) P.toBorelTorus.borelInclusion L :=
  .ofRoots i (constantType F) (fun E => lineValue χ ((constantTypeFunctor hinj hr F).obj E))
    fun m => map_lineValue χ ((constantTypeFunctor hinj hr F).map m)

/-- The functor `K` is the coefficient of all root characters of the torus bundle `F`, and
there are some. -/
def IsCharacterCoefficient (F : SchemeTorsor P.toBorelTorus.torusGroup X)
    (K : StableHomotopy (isStableCategory_halfTwisted L) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k k))) : Prop :=
  (∃ χ, IsRootCharacter P F χ) ∧ ∀ χ, IsRootCharacter P F χ →
    ∀ (b : BundlesOfType X (groupMap r) (constantType F))
      [Algebra.Smooth k ((squareRootGerbe L).p.obj ((characterDatum hinj hr i χ).point.obj b))],
      IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) (constantType F)) b →
        Nonempty ((characterDatum hinj hr i χ).coefficient b ≅ K)

variable {hinj hr i} {F F' : SchemeTorsor P.toBorelTorus.torusGroup X}
  {K : StableHomotopy (isStableCategory_halfTwisted L) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k k))}

/-- The coefficient of one root character is that of the torus bundle. -/
theorem isCharacterCoefficient_coefficient (hH : IsReductive k H)
    {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory} (hχ : IsRootCharacter P F χ)
    {b : BundlesOfType X (groupMap r) (constantType F)}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj ((characterDatum hinj hr i χ).point.obj b))]
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) (constantType F)) b) :
    IsCharacterCoefficient hinj hr i F ((characterDatum hinj hr i χ).coefficient b) :=
  ⟨⟨χ, hχ⟩, fun χ' hχ' _ _ hb' => nonempty_coefficient_iso_of_isRootCharacter hH hinj hr i
    (fun _ => ⟨Iso.refl _⟩) hχ' hχ
      (fun m => map_lineValue χ' ((constantTypeFunctor hinj hr F).map m))
      (fun m => map_lineValue χ ((constantTypeFunctor hinj hr F).map m)) hb' hb⟩

omit [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
/-- A torus bundle has a free atlas with smooth points in the gerbe of square roots. -/
theorem exists_isFreeAtlas_smooth (hH : IsReductive k H)
    (i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.toBorelTorus.borelInclusion)
    (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1)
    (F : SchemeTorsor P.toBorelTorus.torusGroup X) :
    ∃ b : BundlesOfType X (groupMap r) (constantType F),
      Algebra.Smooth k ((squareRootGerbe L).p.obj (rt.obj b.right)) ∧
        IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) (constantType F)) b := by
  have key := exists_isFreeAtlas_borel_constant hH P.toBorelTorus hr (V := constantType F)
    Function.bijective_id
  obtain ⟨b, n, x, hx, hb⟩ := key
  have : Algebra.Smooth k (constantType F).algebra := inferInstanceAs (Algebra.Smooth k k)
  have hs : Algebra.Smooth k b.right.algebra := hx.smooth_of_smooth
  exact ⟨b, hs.of_equiv (CommAlgCat.algEquivOfIso
    ((bunStack X P.toBorelTorus.ambientGroup).p.mapIso (i.app b.right)).symm), hb⟩

/-- Torus bundles with isomorphic lines have the same coefficient. -/
theorem IsCharacterCoefficient.of_lines (h : IsCharacterCoefficient hinj hr i F K)
    (hH : IsReductive k H) (hF : ∀ χ : Λ, Nonempty (F'.associatedBundle (FDComod.character k χ) ≅
      F.associatedBundle (FDComod.character k χ))) (hF' : ∃ χ, IsRootCharacter P F' χ) :
    IsCharacterCoefficient hinj hr i F' K := by
  obtain ⟨⟨χ, hχ⟩, h⟩ := h
  refine ⟨hF', fun χ' hχ' b' _ hb' => ?_⟩
  obtain ⟨b, hs, hb⟩ := exists_isFreeAtlas_smooth hH i hr F
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj
    ((characterDatum hinj hr i χ).point.obj b)) := hs
  obtain ⟨e⟩ := h χ hχ b hb
  obtain ⟨e'⟩ := nonempty_coefficient_iso_of_isRootCharacter hH hinj hr i hF hχ' hχ
    (fun m => map_lineValue χ' ((constantTypeFunctor hinj hr F').map m))
    (fun m => map_lineValue χ ((constantTypeFunctor hinj hr F).map m)) hb' hb
  exact ⟨e' ≪≫ e⟩

end Values

/-- The Hecke functors of one representation at several points, one after the other. -/
def satakeAtPoints {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
    (η : classifyingPoints k Hd ⟶ BG.obj)
    (a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X (Labels.{u} 0)))
    (O : RepresentationSheaf X η) : List (testScheme (CommAlgCat.of k k) ⟶ X) →
      (StableHomotopy (isStableCategory_halfTwisted L) ⥤
        StableHomotopy (isStableCategory_halfTwisted L))
  | [] => 𝟭 _
  | y :: ys => satakeAt η a (fun _ => y) O ⋙ satakeAtPoints η a O ys

end SatakeTheory.MainEquivalence

end
