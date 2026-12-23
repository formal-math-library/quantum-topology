import Canon.Lemmas.CategoryTheory.NaturalUniversalArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.LabelledAdjoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ThickColours

/-!
# Thick classes and dual colours

The integrals of the values of a colour have a right adjoint.  If the colour is a product of a
compact crystal on the tuples of points with dualisable sheaves, then a thick class contains its
integral on a half-twisted crystal as soon as this holds for those colours for which the right
adjoint is given by a colour of the same kind.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.IsColourValue.isLeftAdjoint_integral`: the right adjoint.
* `SatakeTheory.CoarseFunctor.IsColourValue.prop_integral_of_dual`: the reduction.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne
  ClassicalLanglands LanglandsTheory SatakeTheory.ModuleFibre SatakeTheory.CoarseFunctor.Vanishing
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
  {T : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L}
  {η : StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwistedProd L _) b ⟶
    StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwisted L) T ⋙ (Functor.whiskeringRight _ _ _).obj
        (hoHalfTwistedFst L _)}
  (hb : IsColourValue hS hG b) (hH : HopfAlgebra.IsReductive k H)
  (hη : ∀ A F, (hoHalfTwistedFst L _).IsUniversalArrowTo ((η.app A).app F))

include hb hH hη

/-- **Integrals of a colour have a right adjoint.** -/
theorem IsColourValue.isLeftAdjoint_integral
    (O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌) :
    ((StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwisted L) T).obj (hoObj O)).IsLeftAdjoint := by
  have := quasicategory_dgAlgebra k
  obtain ⟨P, -, ⟨adj⟩⟩ := exists_halfTwistedIntegral X (Labels.{u} m) L
  obtain ⟨_, hL⟩ := exists_isPresentable_halfTwisted L
    (isPresentablySymmetricMonoidal_qcoh_gerbeBun hH X L).1
  let B := (StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
    (isStableCategory_halfTwistedProd L _) b).obj (hoObj O)
  let I := StableHomotopy.map (isStableCategory_halfTwistedProd L _)
    (isStableCategory_halfTwisted L) P
  have h : B.IsLeftAdjoint := by
    dsimp only [B]
    rw [StableHomotopy.map₂_obj]
    exact isLeftAdjoint_map_halfTwistedProd hH _ hL ((hb.preservesColimitsInEachVariable hH).2 O)
  have h' : I.IsLeftAdjoint := adj.isLeftAdjoint
  let ζ : B ⟶ (B ⋙ I) ⋙ hoHalfTwistedFst L _ := Functor.whiskerLeft B adj.unit
  obtain ⟨i, -⟩ := Functor.IsUniversalArrowTo.exists_natIso (Iso.refl B) (hη (hoObj O)) (η' := ζ)
    fun F => adj.isUniversalArrowTo_unit (B.obj F)
  exact Functor.isLeftAdjoint_of_iso i.symm

/-- **Thick classes contain the integrals of colours** on a half-twisted crystal if they do for the
colours that have a dual one. -/
theorem IsColourValue.prop_integral_of_dual (hI : IsIdentityOnTuples S)
    (hone : ∀ {s : ℕ} (e : Fin (0 + 1) → Fin s)
      {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}, sheafClass O = 1 →
        ∀ N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
          (nerveEquiv.symm (HeckeActionOperad.moduleObject s)) : SSet.{u + 1}), IsAction χ hχ e
            (SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _) N N)
    (hT : PreservesColimitsInEachVariable.{u} T)
    (P : ObjectProperty (HoHalfTwisted L)) [P.IsTriangulated] [P.IsStableUnderRetracts]
    {F : HoHalfTwisted L}
    (hP : ∀ (O O' : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌)
      (R : HoHalfTwisted L ⥤ HoHalfTwisted L),
      sheafClass O' ∈ crystalClasses X BG (Labels.{u} m) →
      ((StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
        (isStableCategory_halfTwisted L) T).obj (hoObj O) ⊣ R) →
      (∀ G, Nonempty (R.obj G ≅ ((StableHomotopy.map₂ (isStableCategory_qcoh _)
        (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L) T).obj
          (hoObj O')).obj G)) →
      P (((StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
        (isStableCategory_halfTwisted L) T).obj (hoObj O)).obj F))
    {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O ∈ crystalClasses X BG (Labels.{u} m)) :
    P (((StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwisted L) T).obj (hoObj O)).obj F) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨Y, q, hq, Q, E, ⟨_⟩, hQ⟩ := exists_dualityCover_tuplesDeRham X hm (Labels.{u} m)
  obtain ⟨K, N', hN', hdet, hgen⟩ := hQ.exists_generators (E := E) hq
  obtain ⟨N, v, hN, hv, hO⟩ := hO
  choose V A hVA hV using hv
  obtain rfl : (fun j => toSkeleton (V j)) = v := funext hV
  obtain ⟨F, rfl⟩ : ∃ G, hoObj G = F := ⟨F.as.as, rfl⟩
  refine prop_of_spreadProj X hT P hN' hdet _ (fun l O₁ hO₁ => ?_) hN hO
  obtain ⟨P₀, P₀', θ, ⟨_⟩, hθ⟩ := hgen l
  let _ := BraidedCategory.exactPairing_swap P₀' P₀
  let _ := BraidedCategory.exactPairing_swap Q E
  let _ : ExactPairing (E ⊗ P₀) (P₀' ⊗ Q) := ExactPairing.tensor
  let _ : ExactPairing ((E ⊗ P₀) ⊗ Q) (E ⊗ P₀' ⊗ Q) := ExactPairing.tensor
  obtain ⟨N₂, θ₂, hθ₂⟩ := exists_inducedSheaf hq ((E ⊗ P₀) ⊗ Q)
  obtain ⟨O₂, hO₂⟩ := exists_sheafClass_eq (pullbackClass (spreadProj X BG (Labels.{u} m))
    (sheafClass N₂) * spreadClass X fun j => toSkeleton (A j))
  have := hb.isLeftAdjoint_integral hH hη O₁
  let adj := Adjunction.ofIsLeftAdjoint ((StableHomotopy.map₂ (isStableCategory_qcoh _)
    (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L) T).obj (hoObj O₁))
  exact hP O₁ O₂ _ ⟨N₂, _, isCardinalCompact_inducedSheaf hq _ (E ⊗ P₀' ⊗ Q) hθ₂, fun j => by
    obtain ⟨_⟩ := hVA j
    exact ⟨A j, V j, ⟨BraidedCategory.exactPairing_swap _ _⟩, rfl⟩, hO₂⟩ adj fun G =>
      hb.nonempty_rightAdjoint_iso_of_adjunction hH hI hone hη hq hQ hθ hθ₂
        (nonempty_dualAdjunction_spreadClass hH hone hVA) hO₁ hO₂ adj G

end SatakeTheory.CoarseFunctor

end
