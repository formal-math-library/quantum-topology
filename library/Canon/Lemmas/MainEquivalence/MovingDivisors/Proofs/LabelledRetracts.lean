import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledArrow
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ExtendedPairs
import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.ActionGerbe
import Canon.MainEquivalence.ZerosOfSection

/-!
# Sheaves on pairs of bundles and labelled chains

Take pairs of bundles that agree off the zeros of a section of a line bundle. Where the zeros have
labels, the pairs are chains over the action of a Hecke colour. Let the labels be equal or not meet.
There a sheaf on the pairs can be a retract of the sheaf of the colour on the chains.

## Main definitions

* `SatakeTheory.MainEquivalence.IsLabelledRetract`: the sheaves that are retracts of this kind.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement DerivedGeometry LanglandsSpectral LanglandsTheory
open InfinityCat MainEquivalence SSet SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (deRhamMap)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n t : ℕ} (e : Fin (n + 1) → Fin t)
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)
  {S : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
  (s : SectionOfLine ℓ)

/-- **Retracts of the sheaf of a colour on labelled chains**: over every smooth domain on which the
zeros of the section have labels that are equal or do not meet. -/
def IsLabelledRetract (K : sheafColours (rootedPairsOff L s.partToBase s.partToCurve).deRham) :
    Prop :=
  ∀ {R : CommAlgCat.{u} k} (f : S ⟶ R)
    (z : Fin (mapOperation (colourAction.{u + 1} n e)).tgt.size → (testScheme R ⟶ X)),
    Algebra.Smooth k R → IsDomain R →
    (s.pullback (X ◁ testHom f)).HasZeros (fun i => z (actionLabels.{u} e i)) →
    (∀ i j, z i = z j ∨ LiesOffGraphs (fun _ : PUnit.{1} => (z i).left) (𝟙 _) (z j).left) →
    ∃ (U : Over (Spec (CommRingCat.of k))) (p : U ⟶ testScheme R) (q : U ⟶ s.part)
      (hq : IsPullback q p s.partToBase (testHom f))
      (d : graphsComplement (fun i => z (actionLabels.{u} e i)) ≅ U)
      (hd : d.hom ≫ lift (q ≫ s.partToCurve) p = graphsComplementι _)
      (c : (rootedPairsOff L p (q ≫ s.partToCurve)).toBasedCategory ⥤ᵇ
        (labelsActionFibre L e).toBasedCategory)
      (_ : labelledPairs L d.hom hd ⟶ c.comp (chainRoots L (isStep_colourAction e))),
        Nonempty (Retract ((colourPullback (deRhamMap (extendPairs L hq s.partToCurve))).obj K)
          ((colourPullback (deRhamMap c)).obj
            ((toSheafColours _).obj (hoObj (labelsChainSheaf hG e hv₀)))))

end SatakeTheory.MainEquivalence

end
