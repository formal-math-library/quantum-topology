import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.PushedSupport
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.SimpleValues
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.OpenVanishing

/-!
# Parts of the stack of bundles where the values of a representation vanish

A representation of the dual group acts on half-twisted crystals on the stack of bundles at a moving
point of the curve.  The value at a crystal vanishes over a part if the values of the irreducible
subrepresentations do.

## Main results

* `SatakeTheory.MainEquivalence.zeroOver_valuesAlong_of_subrepresentations`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory LanglandsSpectral
  MonoidalCategory SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}

/-- **The values of a representation vanish** over a part if those of its irreducible
subrepresentations do. -/
theorem zeroOver_valuesAlong_of_subrepresentations (hH : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    (hb : IsColourValue hS hG' b)
    {W : ObjectProperty ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj}
    (hW : ∀ {a b : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj}, (a ⟶ b) →
      W a → W b) {F : StableHomotopy (isStableCategory_halfTwisted L)} {V : FDComod.{u, u} k Hd}
    (h : ∀ {U : FDComod.{u, u} k Hd}, Simple U → ∀ i : U ⟶ V, Mono i → ∀ {c : SheafClasses BG},
      IsRepresentationClass η (degreeZero U) c →
        ∀ {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌},
          sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) c →
            ZeroOver {a | W a} ((valuesAlong b O).obj F))
    {c : SheafClasses BG} (hV : IsRepresentationClass η (degreeZero V) c)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) c) :
    ZeroOver {a | W a} ((valuesAlong b O).obj F) := by
  have h₁ (M : StableHomotopy (isStableCategory_qcoh
      ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham)) :
      IsZero ((restrictCrystals W hW).obj M) ↔ ZeroOver {a | W a} M :=
    (isZero_pullback_iff (restrictPointsι _ W hW) M).trans
      ⟨fun h y hy => h y ⟨⟨_, hy⟩, rfl⟩, fun h y ⟨z, hz⟩ => h y (hz ▸ z.2)⟩
  obtain ⟨_, _⟩ : ∃ _ : (restrictCrystals W hW).CommShift ℤ,
      (restrictCrystals W hW).IsTriangulated :=
    StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh _)
      (hD := isStableCategory_qcoh _) (preservesSmallColimits_underlyingPullback_field _)
  have : (restrictCrystals W hW).kernel.IsTriangulated := Triangulated.isTriangulated_kernel _
  refine (h₁ _).1 (valuesAlong_of_subrepresentations hH hGd hη hb
    (K := (restrictCrystals W hW).kernel) (fun hU i hi c hc O' hO' => ?_) hV hO)
  exact (h₁ _).2 (h hU i hi hc hO')

end SatakeTheory.MainEquivalence

end
