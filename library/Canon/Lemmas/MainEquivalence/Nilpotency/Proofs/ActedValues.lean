import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.ActedOperators
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.ActedReadings
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.LabelledReadings
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.ColouredMaps

/-!
# Maps of Hecke colours act on the values of Langlands functors

Let `κ` be a map of the Hecke colours of two sheaves for one label, the first of which is the unit.
Then `κ` gives an operator over one point of the curve on each value of a Langlands functor.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.exists_isActedOperator`
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Simplicial SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory
  FactorisationOperad SatakeTheory.CoarseFunctor SatakeTheory.Tori ClassicalLanglands
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsTheory.ModuleLabels (isEquivalence_fromTupleSheaves)
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra additiveColours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj}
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

/-- **Maps of Hecke colours act on the values of Langlands functors.** -/
theorem exists_isActedOperator (hSat : IsSatakeMap P Pd η S)
    (hLS : (localSystems X BG).IsPerfectArtinStack)
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hc : HasLanglandsLaws η S coeff c)
    (F : HoHalfTwisted L) : ∃ β, IsActedOperator (c := c) (hC := hC) hG hS hΦ i j κ F β := by
  obtain ⟨j₁, -, hj⟩ := exists_moduleSheaves (isEquivalence_fromTupleSheaves X BG)
  rw [← fromSheaves_eq] at hj
  obtain ⟨-, χ', hχ', i₁, hi, Φ, hΦ', hcc, hcolim, hcol, hF⟩ :=
    exists_plainMap_of_hasLanglandsLaws hG hSat hLS hc hj
  obtain ⟨hL, hC'⟩ := leftFibrations_chains (X := X) hG
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hA' := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ' hχ'
  obtain ⟨x₀⟩ := nonempty_curvePoint (X := X)
  have R := exists_readValues hG hS hj hi hΦ' hcc hcolim hcol hF hL hC (hC' L χ' hχ') hA hA' x₀ F
  obtain ⟨hS'⟩ := nonempty_colouredFunctor (isCoCartesianFibration_satakeFamily hχ' hS
    (hC' L χ' hχ') hL hA') hΦ' hcc hcol
  obtain ⟨e, he⟩ := exists_moduleSheaf hj hΦ' hF x₀ F
  have hc₀ := isColouring_satakeFamily hχ' hS (hC' L χ' hχ') hL hA'
  have hc₁ := isColouring_globalAutomorphicFamily hχ' (hC' L χ' hχ') hL hA'
  have hH := keepsActions_plainSource hχ' hS (hC' L χ' hχ') hL hA'
  have hI := identifiesModules_plainSource hχ' hS (hC' L χ' hχ') hL hA'
  choose c₁ h₁ a ha V K hK using R
  obtain ⟨β, hβ⟩ := exists_leibniz_hoHeckeValue hG hS hΦ i j κ hS' hH hc₀ hc₁ hI he (K 0)
  have h (n) : ((hoHeckeValue hG (a n)).flip.obj F ⋙ StableHomotopy.map
      (isStableCategory_halfTwistedProd L _) (isStableCategory_qcoh _) (c₁ n) ⋙
        toColours _).Additive := by
    have := additive_hoHeckeValue hG (ha n) F
    obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
      (hC := isStableCategory_halfTwistedProd L _)
      (hD := isStableCategory_qcoh (localSystemsWithTuples X BG (Labels.{u} n)))
      (h₁ n).preservesSmallColimits
    have : (toColours (localSystemsWithTuples X BG (Labels.{u} n))).IsEquivalence :=
      Operators.isEquivalence_underlyingToColours _
    have : (toColours (localSystemsWithTuples X BG (Labels.{u} n))).Additive :=
      additive_of_isEquivalence _
    infer_instance
  exact ⟨β, fun {m V d} hd =>
    ⟨c₁ (m + 1), h₁ (m + 1), a (m + 1), ha (m + 1), hβ hd (K (m + 1)) (hK (m + 1)) (h (m + 1))⟩⟩

end SatakeTheory.MainEquivalence
