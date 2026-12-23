import Canon.Lemmas.MainEquivalence.Action.Proofs.LabelledFunctor
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.FirstOperators
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeCommutators

/-!
# Operators of maps of Hecke colours

Let `κ` be a map of the Hecke colours of two sheaves for one label, and let `c` be a functor from
half-twisted crystals to sheaves on local systems.  Let an operator with coefficients over one point
of the curve act on the value `c F`.  It is the operator of `κ` if it gives the values of `c` where
`κ` acts after other colours: the commutator of `κ` with these colours and the operator act together
by the Leibniz rule.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main definitions

* `SatakeTheory.MainEquivalence.IsActedOperator`
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Simplicial SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory
  FactorisationOperad SatakeTheory.CoarseFunctor SatakeTheory.Tori ClassicalLanglands
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra additiveColours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H)
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (automorphicFamily.proj k H X)) (mapHo S))
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  [∀ n, Preadditive ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} n))]
  {U C : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0)))}
  {C' : sheafColours (spreadPrestack X BG (Labels.{u} 0))}
  (i : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj U ≅ 𝟙_ _)
  (j : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj C ≅ C')
  (κ : (hoSatake hG hS 0).obj U ⟶ (hoSatake hG hS 0).obj C)

/-- The operator `β` on the value of `c` at `F` is that of the map `κ` of Hecke colours: where `κ`
acts after another colour, the value of `c` is given by the Leibniz rule. -/
def IsActedOperator (F : HoHalfTwisted L)
    (β : (colourPullback (forgetTuple X BG PUnit)).obj ((toColours _).obj
        ((StableHomotopy.map _ (isStableCategory_qcoh _) c).obj F)) ⟶
      (colourPullback (forgetTuple X BG PUnit)).obj ((toColours _).obj
        ((StableHomotopy.map _ (isStableCategory_qcoh _) c).obj F)) ⊗
          (atOnePoint X BG).obj C') : Prop :=
  ∀ {m : ℕ} {V : sheafColours (spreadPrestack X BG (Labels.{u} m))}
    {d : (afterLabel X BG m).obj V ⟶
      (afterLabel X BG m).obj V ⊗ (atLabel (⟨0⟩ : Labels.{u} (m + 1))).obj C'},
    IsCommutator hΦ V (areJointlySurjective_succ m) (hoSatakeHom hG hS hΦ i j κ)
      (atUnit (fun _ => 0) d) →
    ∃ (c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} (m + 1))) : SSet.{u + 1}) ⟶
        QCoh (localSystemsWithTuples X BG (Labels.{u} (m + 1))))
      (_ : IsLabelledFunctor hS hC c c₁)
      (a : heckeColours k H X (m + 1) ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X (Labels.{u} (m + 1)))) (_ : IsHeckeValue hC a)
      (v : (heckeColours k H X m) _⦋0⦌) (D : heckeColours k H X 0 ⟶ heckeColours k H X (m + 1))
      (_ : IsColourProduct Fin.succ (fun _ => 0) (SSet.const v) (𝟙 _) D)
      (p : (colourPullback (restrictToTuple X BG (Labels.{u} (m + 1)))).obj
          ((afterLabel X BG m).obj V) ⊗ (colourPullback (forgetTuple X BG _)).obj _ ≅
        (toColours _).obj ((StableHomotopy.map (isStableCategory_halfTwistedProd L _)
          (isStableCategory_qcoh _) c₁).obj (((hoHeckeValue hG a).obj ((StableHomotopy.map _
            (isStableCategory_fibre_automorphicFamily hG _) D).obj _)).obj F)))
      (q : (toColours _).obj ((StableHomotopy.map (isStableCategory_halfTwistedProd L _)
          (isStableCategory_qcoh _) c₁).obj (((hoHeckeValue hG a).obj ((StableHomotopy.map _
            (isStableCategory_fibre_automorphicFamily hG _) D).obj _)).obj F)) ≅ _),
      leibniz (𝟙 _) ((colourPullback (restrictToTuple X BG (Labels.{u} (m + 1)))).map d ≫ δ _ _ _)
          (𝟙 _) (firstOperator m β) =
        p.hom ≫ (toColours _).map ((StableHomotopy.map (isStableCategory_halfTwistedProd L _)
          (isStableCategory_qcoh _) c₁).map (((hoHeckeValue hG a).map ((StableHomotopy.map _
            (isStableCategory_fibre_automorphicFamily hG _) D).map κ)).app F)) ≫ q.hom

end SatakeTheory.MainEquivalence

end
