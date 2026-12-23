import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.KeptColourPoints
import Canon.Lemmas.MainEquivalence.Families.KeptPoints

/-!
# Local points of chains on the curve

Points of the spaces of chains on the curve over the operations between some operators of Hecke
actions give points of the local spaces over the operations of their colours.  The colours of a
tuple of sheaves on the spaces of chains are read there.

## Main results

* `SatakeTheory.MainEquivalence.existsUnique_colourPoints`: the local points.
* `SatakeTheory.MainEquivalence.keepColours_reading`: the colours of readings.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  LanglandsStatement.HeckeActionOperad SatakeTheory.CoarseFunctor LanglandsTheory

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- The points over the operations of colours are the local points. -/
instance : IsIso (toKeptPoints (κ := algebraEmbedding.{u + 1})
    (keptColourDgPoints_operations χ hχ)) := by
  have := LanglandsSpectral.mono_keptColourDgPoints χ hχ
  refine isIso_toKeptPoints _ (exists_keptColourDgPoints_eq χ hχ) fun h => ?_
  have : (KeptOperation.toWhole algebraEmbedding.{u + 1}).Faithful := ⟨fun e => e⟩
  exact nerveMap_app_injective (KeptOperation.toWhole algebraEmbedding.{u + 1})
    (fun _ _ e => colourOperation_whole_injective e) (Opposite.op ⦋_⦌) h

variable {D : Type (u + 1)} [Category.{0} D] {Ψ : D ⥤ HeckeActionOperad.{u + 1}}
  {Z : SSet.{u + 1}} {b : Z ⟶ DGAlgebra k}
  {a : nerve (Operation (Ψ ⋙ toFinPtd)) ⊗ Z ⟶
    dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)}
  (hω : a ≫ globalOperations χ hχ = fst _ _ ≫ nerveMap (Operation.along Ψ toFinPtd))
  (hβ : a ≫ pullback.snd _ _ = snd _ _ ≫ b)

include hω in
/-- **The local points** of points of the spaces of chains on the curve. -/
theorem existsUnique_colourPoints :
    ∃! a' : nerve (Operation ((Ψ ⋙ algebraPart) ⋙ FactorisationOperad.toFinPtd)) ⊗ Z ⟶
        dgPointsOver (automorphicPoints.toAlgebras k H X),
      ∃ h : a' ≫ pullback.fst _ _ ≫ automorphicPoints.toOperation k H X =
          fst _ _ ≫ nerveMap (Operation.along (Ψ ⋙ algebraPart) FactorisationOperad.toFinPtd),
        IsKeptPoints (κ := algebraEmbedding.{u + 1}) (α := keptColourDgPoints χ hχ) (a := a) h :=
  existsUnique_keptPoints (keptColourDgPoints_operations χ hχ) hω

variable {a' : nerve (Operation ((Ψ ⋙ algebraPart) ⋙ FactorisationOperad.toFinPtd)) ⊗ Z ⟶
    dgPointsOver (automorphicPoints.toAlgebras k H X)}
  {hω' : a' ≫ pullback.fst _ _ ≫ automorphicPoints.toOperation k H X =
    fst _ _ ≫ nerveMap (Operation.along (Ψ ⋙ algebraPart) FactorisationOperad.toFinPtd)}

/-- **The colours of a reading** are read at the local points. -/
theorem keepColours_reading
    (h : IsKeptPoints (κ := algebraEmbedding.{u + 1}) (α := keptColourDgPoints χ hχ) (a := a) hω') :
    pullback.lift (pullback.fst (nerveMap Ψ) (correspondenceFamily.proj _ _ (moduleFamilyProj k)) ≫
          nerveMap (PartTuple.ofEmbedding (algebraEmbedding.comap Ψ))) (pullback.snd _ _)
        ((Category.assoc _ _ _).trans pullback.condition) ≫
          componentReading (moduleFamilyProj k) a hω hβ =
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ globalHeckeSheaves.keepColours χ hχ)
        ((pullback.condition_assoc (nerveMap algebraPart)).trans ((congrArg (pullback.snd _ _ ≫ ·)
          (correspondenceFamily.keep_proj _ _ _ _ _).symm).trans (Category.assoc _ _ _).symm)) ≫
        familyReading (moduleFamilyProj k) a' hω' (h.base (pullback.lift_snd _ _ _) hβ) :=
  ofEmbedding_componentReading (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) hω hβ
    hω' _ h

end SatakeTheory.MainEquivalence

end
