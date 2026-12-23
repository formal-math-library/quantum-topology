import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CompactValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CrystalDuality

/-!
# Right adjoints of integrals of colours

Let a colour be the tensor product of a crystal on the tuples of points of a curve that is induced
from a dualisable sheaf with a dualisable sheaf at one of the points.  A right adjoint of the
integrals of its values on half-twisted crystals is given by the integrals of a dual colour.  So
both keep compact crystals.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.IsColourValue.nonempty_rightAdjoint_iso`: the right adjoint.
* `SatakeTheory.CoarseFunctor.IsColourValue.factorsFiniteSums_obj`: integrals of compact crystals.
* `SatakeTheory.CoarseFunctor.IsColourValue.factorsFiniteSums_rightAdjoint`: their right adjoints.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory DerivedGeometry InfinityCat
  LanglandsStatement SSet ClassicalLanglands LanglandsTheory LanglandsSpectral
  DerivedGeometry.Prestack SatakeTheory.ModuleFibre LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor.Vanishing
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S} (hI : IsIdentityOnTuples S)
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
  (hb : IsColourValue hS hG b)
  (hone : ∀ {s : ℕ} (e : Fin (0 + 1) → Fin s)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}, sheafClass O = 1 →
      ∀ N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
        (nerveEquiv.symm (HeckeActionOperad.moduleObject s)) : SSet.{u + 1}), IsAction χ hχ e
          (SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _) N N)
  {T : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L}
  {η : StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwistedProd L _) b ⟶
    StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwisted L) T ⋙ (Functor.whiskeringRight _ _ _).obj
        (hoHalfTwistedFst L _)}
  (hη : ∀ A F, (hoHalfTwistedFst L _).IsUniversalArrowTo ((η.app A).app F))
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k}
  {q : Y ⟶ tuplesDeRham X (Labels.{u} m)} (hq : IsPerfectCover q) {Q : ColoursQCoh hm Y}
  (hQ : IsInverseDualising Q) {P P' : ColoursQCoh hm Y} [ExactPairing P' P]
  {N N' : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
  {θ : P ⟶ (pullbackColourMap hm q).obj ((hoToColours hm _).obj (hoObj N))}
  (hθ : (pullbackColourMap hm q).IsUniversalArrowTo θ)
  {θ' : P' ⊗ Q ⟶ (pullbackColourMap hm q).obj ((hoToColours hm _).obj (hoObj N'))}
  (hθ' : (pullbackColourMap hm q).IsUniversalArrowTo θ')
  {O O' : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}

include hH hI hb hone hη hq hQ hθ hθ' in
/-- A right adjoint of the integrals of the product of a colour with a crystal is given by the
integrals of the product of another colour with the dual crystal, if the colours act by adjoint
functors. -/
theorem IsColourValue.nonempty_rightAdjoint_iso_of_adjunction
    {c d : SheafClasses (spreadPrestack X BG (Labels.{u} m))}
    (hcd : ∀ {OV OA : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌} {v a},
      sheafClass OV = c → sheafClass OA = d → IsSheafAction hS hG OV v → IsSheafAction hS hG OA a →
        Nonempty (StableHomotopy.map (isStableCategory_halfTwistedProd L _)
          (isStableCategory_halfTwistedProd L _) v ⊣ StableHomotopy.map _ _ a))
    (hO : sheafClass O = pullbackClass (spreadProj X BG _) (sheafClass N) * c)
    (hO' : sheafClass O' = pullbackClass (spreadProj X BG _) (sheafClass N') * d)
    {R : HoHalfTwisted L ⥤ HoHalfTwisted L}
    (adj : (StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwisted L) T).obj (hoObj O) ⊣ R) (F : HoHalfTwisted L) :
    Nonempty (R.obj F ≅ ((StableHomotopy.map₂ (isStableCategory_qcoh _)
      (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L) T).obj
        (hoObj O')).obj F) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨G, rfl⟩ : ∃ G, hoObj G = F := ⟨F.as.as, rfl⟩
  obtain ⟨T₀, hT₀⟩ := Operators.exists_tensorProduct (qcohMonoidal hm
    ((squareRootGerbe L).prod (pointsStack X (Labels.{u} m))).deRham)
  obtain ⟨e, he⟩ := exists_tensorCrystal L hT₀ N
  obtain ⟨e', he'⟩ := exists_tensorCrystal L hT₀ N'
  obtain ⟨OV, hV⟩ := exists_sheafClass_eq c
  obtain ⟨OA, hOA⟩ := exists_sheafClass_eq d
  obtain ⟨v, hv⟩ := exists_isSheafAction hS hG hL hA OV
  obtain ⟨a, ha⟩ := exists_isSheafAction hS hG hL hA OA
  obtain ⟨i⟩ := hb.nonempty_iso_tensor_action hH hI hT₀ he (hO.trans (by rw [hV])) hv hone
  obtain ⟨i'⟩ := hb.nonempty_iso_action_tensor hH hI hT₀ he' (hO'.trans (by rw [hOA])) ha
  obtain ⟨adj'⟩ := hcd hV hOA hv ha
  obtain ⟨K, ζ, hζ, ⟨r⟩⟩ := exists_crystalDuality hq hQ hθ hθ' hT₀ he he'
    (a.app _ ((halfTwistedFst L _).app _ G))
  have r₁ := representableByOfUniversal (hη (hoObj O)) ((representableByCompLeftAdjoint adj'
    (G := (hoHalfTwistedFst L _).obj (hoObj G)) r).ofIso
      (Functor.isoWhiskerRight (NatIso.op i) (yoneda.obj _)))
  obtain ⟨l⟩ := nonempty_iso_of_isUniversalArrowTo (i'.app (hoObj G)).symm hζ
    (hη (hoObj O') (hoObj G))
  exact ⟨(adj.representableBy (hoObj G)).uniqueUpToIso r₁ ≪≫ l⟩

variable (j : Labels.{u} m) (V A : sheafColours BG) [ExactPairing V A]
  (hO : sheafClass O = pullbackClass (spreadProj X BG _) (sheafClass N) *
    pullbackClass (Tori.entryValue X BG j) (toSkeleton V))
  (hO' : sheafClass O' = pullbackClass (spreadProj X BG _) (sheafClass N') *
    pullbackClass (Tori.entryValue X BG j) (toSkeleton A))

include hH hI hb hone hη hq hQ hθ hθ' hO hO' in
/-- **The right adjoint of the integrals of a colour is given by the integrals of a dual colour.**
-/
theorem IsColourValue.nonempty_rightAdjoint_iso {R : HoHalfTwisted L ⥤ HoHalfTwisted L}
    (adj : (StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwisted L) T).obj (hoObj O) ⊣ R) (F : HoHalfTwisted L) :
    Nonempty (R.obj F ≅ ((StableHomotopy.map₂ (isStableCategory_qcoh _)
      (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L) T).obj
        (hoObj O')).obj F) :=
  hb.nonempty_rightAdjoint_iso_of_adjunction hH hI hone hη hq hQ hθ hθ'
    (nonempty_dualAdjunction hH hone j V A) hO hO' adj F

variable {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] (hHd : HopfAlgebra.IsReductive k Hd)
  {κ : classifyingPoints k Hd ⟶ BG.obj} (hκ : IsClassifyingStack k Hd κ)

include hH hI hb hone hη hq hθ hO hHd hκ

include P' A in
/-- **Integrals of colours keep compact crystals.** -/
theorem IsColourValue.factorsFiniteSums_obj {F : HoHalfTwisted L}
    (hF : factorsFiniteSums.{u} (HoHalfTwisted L) F) :
    factorsFiniteSums.{u} (HoHalfTwisted L) (((StableHomotopy.map₂ (isStableCategory_qcoh _)
      (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L) T).obj
        (hoObj O)).obj F) := by
  obtain ⟨G, rfl⟩ : ∃ G, hoObj G = F := ⟨F.as.as, rfl⟩
  obtain ⟨Z, hZ⟩ := exists_sheafClass_eq (pullbackClass (spreadProj X BG (Labels.{u} m))
    (sheafClass N))
  have hG' := (StableHomotopy.isCardinalCompact_iff (isCocomplete_halfTwisted L) G).2 hF
  let _ : ExactPairing P P' := BraidedCategory.exactPairing_swap _ _
  have h₁ := hb.isCardinalCompact_crystal hH hHd hκ hone hI hq (P' := P') hθ hG' hZ
  have h₂ := hb.isCardinalCompact_of_dualisable hH hHd hκ hone j ⟨A, ⟨inferInstance⟩⟩
    (hO.trans (congrArg (· * _) hZ.symm)) h₁
  exact (StableHomotopy.isCardinalCompact_iff (isCocomplete_halfTwisted L) _).1
    (isCardinalCompact_of_isUniversalArrowTo (hη (hoObj O) (hoObj G)) h₂)

include hQ P' A in
/-- **The right adjoint of the integrals of a colour keeps compact crystals.** -/
theorem IsColourValue.factorsFiniteSums_rightAdjoint {Q' : ColoursQCoh hm Y} [ExactPairing Q Q']
    {R : HoHalfTwisted L ⥤ HoHalfTwisted L} (adj : (StableHomotopy.map₂ (isStableCategory_qcoh _)
      (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L) T).obj (hoObj O) ⊣ R)
    {F : HoHalfTwisted L} (hF : factorsFiniteSums.{u} (HoHalfTwisted L) F) :
    factorsFiniteSums.{u} (HoHalfTwisted L) (R.obj F) := by
  obtain ⟨N', θ', hθ'⟩ := exists_inducedSheaf hq (P' ⊗ Q)
  obtain ⟨O', hO'⟩ := exists_sheafClass_eq (pullbackClass (spreadProj X BG (Labels.{u} m))
    (sheafClass N') * pullbackClass (Tori.entryValue X BG j) (toSkeleton A))
  obtain ⟨i⟩ := hb.nonempty_rightAdjoint_iso hH hI hone hη hq hQ hθ hθ' j V A hO hO' adj F
  let _ : ExactPairing Q' Q := BraidedCategory.exactPairing_swap _ _
  let _ : ExactPairing P P' := BraidedCategory.exactPairing_swap _ _
  let _ : ExactPairing A V := BraidedCategory.exactPairing_swap _ _
  let _ : ExactPairing (Q' ⊗ P) (P' ⊗ Q) := ExactPairing.tensor
  exact (factorsFiniteSums.{u} _).prop_of_iso i.symm (hb.factorsFiniteSums_obj hH hI hone hη hq
    (P' := Q' ⊗ P) hθ' j A V hO' hHd hκ hF)

end SatakeTheory.CoarseFunctor

end
