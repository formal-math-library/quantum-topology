import Canon.Lemmas.MainEquivalence.Commutators.Proofs.KilledOperators
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.LeibnizCommutators
import Canon.Lemmas.MainEquivalence.Deformations.ContinuedOperators
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.OperatorsOnProducts
import Canon.Lemmas.MainEquivalence.Deformations.ValuedIntegrals
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.KilledIntegrals
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.ActedOperators
import Canon.Lemmas.MainEquivalence.TensorLinear.Proofs.LabelledArrows

/-!
# Operators of maps of Hecke colours that act as zero

Let `c` be a functor from half-twisted crystals to sheaves on local systems, and let `e` be its left
adjoint.  A map of Hecke colours is given that acts as zero on `e` of the structure sheaf.  So it
kills the sections of the values of `c`, after other Hecke colours and an integral over the points.
Hence the operators of this map on the values of `c` cancel those on integrals of products of
crystals and representations.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.IsActedOperator.exists_continuesOperators`
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Simplicial SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory
  FactorisationOperad SatakeTheory.CoarseFunctor SatakeTheory.Tori ClassicalLanglands
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)
open Functor.LaxMonoidal Functor.OplaxMonoidal
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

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
  {hG : HopfAlgebra.IsReductive k H}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (automorphicFamily.proj k H X)) (mapHo S)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  [∀ n, Preadditive ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} n))]
  {C : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0)))}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {η : classifyingPoints k Hd ⟶ BG.obj}

/-- **Operators of maps that act as zero**: if a map of Hecke colours acts as zero on the object
that corepresents the sections of the values of a functor, then its operators continue those on
integrals of products. -/
theorem IsActedOperator.exists_continuesOperators
    (hU : IsUnitalAt (satakeFamily.proj hχ S)
      (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
    (hI : IsIdentityOnTuples S) (hLS : IsPerfectArtinStack (localSystems X BG))
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ HoHalfTwisted L}
    (adj : e ⊣ StableHomotopy.map _ (isStableCategory_qcoh _) c)
    (hy : factorsFiniteSums.{u} (HoHalfTwisted L) (e.obj (hoObj (structureSheaf _))))
    {a₀ : heckeColours k H X 0 ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} 0))} (ha₀ : IsHeckeValue hC a₀)
    {E : sheafColours (spreadPrestack X BG (Labels.{u} 0))} {ℓ H' : sheafColours (point k)}
    {i : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj (hoObj (structureSheaf _)) ≅
      𝟙_ _}
    {j : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj C ≅ E ⊗ (constantColour _).obj ℓ}
    {κ : (hoSatake hG hS 0).obj (hoObj (structureSheaf _)) ⟶ (hoSatake hG hS 0).obj C}
    (hκ : ((hoHeckeValue hG a₀).map κ).app (e.obj (hoObj (structureSheaf _))) = 0)
    {T' : sheafColours (tuplesDeRham X (Labels.{u} 1))} {τ : 𝟙_ _ ⟶ T'}
    {σ : T' ⟶ (constantColour _).obj ℓ}
    {h : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj H'} {s : ℓ ⟶ H'}
    (hs : IsDiagonalClass τ σ h s)
    (hℓ : Nonempty (ℓ ≅ (toColours _).obj ((hoObj (structureSheaf (point k)) :
      StableHomotopy (isStableCategory_qcoh (point k)))⟦(2 : ℤ)⟧)))
    {𝒜 : Type*} [Category* 𝒜] {V : 𝒜 ⥤ sheafColours BG} {T : sheafColours (localSystems X BG)}
    (t : (atOnePoint X BG).obj E ⟶ (colourPullback (forgetTuple X BG PUnit)).obj T)
    {ω : ∀ U : 𝒜, (labelValues X V).obj U ⟶ (labelValues X V).obj U ⊗ E}
    {θ : ∀ U : 𝒜, (atLabel (⟨1⟩ : Labels.{u} 1)).obj ((labelValues X V).obj U) ⟶
      (atLabel (⟨1⟩ : Labels.{u} 1)).obj ((labelValues X V).obj U) ⊗
        (atLabel (⟨0⟩ : Labels.{u} 1)).obj (E ⊗ (constantColour _).obj ℓ)}
    (hθ : ∀ U, IsGysinOperator τ σ (ω U) (θ U))
    {hφ : AreJointlySurjective (fun _ : Fin 1 => (0 : Fin 2)) fun _ : Fin 1 => 1}
    (h₁ : IsCommutator hΦ (𝟙_ _) hφ (hoSatakeHom hG hS hΦ i j κ) 0)
    (hθ' : ∀ U, IsCommutator hΦ ((labelValues X V).obj U) hφ (hoSatakeHom hG hS hΦ i j κ)
      (atUnit (fun _ => 0) (θ U)))
    {F : HoHalfTwisted L} {β} (hβ : IsActedOperator (c := c) (hC := hC) hG hS hΦ i j κ F β) :
    ∃ b : (toColours _).obj ((StableHomotopy.map _ (isStableCategory_qcoh _) c).obj F) ⟶ _ ⊗ T,
      ContinuesOperators (Set.range fun i : ℤ => (toColours _).obj
        ((hoObj (structureSheaf (localSystems X BG)))⟦i⟧))
          (fun _ g => IsOperatorOn (fun U => pointOperator (ω U) t) g) b := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have hA := isCoCartesianFibration_automorphicFamily X hG
  have := hA.1
  have (n : ℕ) : HasFiniteCoproducts
      ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} n)) :=
    have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
    hasFiniteCoproducts_fiber (isStableCategory_fibre_automorphicFamily (X := X) hG
      (nerveEquiv.symm (wholeObj.{u} n)))
  have (n : ℕ) : (colourImage (spreadReading X BG) hΦ n).Additive := additive_colourImage hG hS hΦ
  have hL (Y : Prestack k) : (toColours Y).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours (LanglandsSpectral.sheafTensor _)
  have := monoidalPreadditive_colours (localSystems X BG)
  obtain ⟨r⟩ := nonempty_shift_comp_toColours_iso hℓ (localSystems X BG)
  have : (tensorRight ((constantColour (localSystems X BG)).obj ℓ)).IsEquivalence := by
    have : (toColours (localSystems X BG) ⋙ tensorRight ((constantColour _).obj ℓ)).IsEquivalence :=
      Functor.isEquivalence_of_iso r
    exact Functor.isEquivalence_of_comp_left (toColours (localSystems X BG)) _
  obtain ⟨b, hb⟩ := exists_integratesTo (R := colourPullback (forgetTuple X BG PUnit))
    (c := (constantColour _).map s) (u := oneCoefficients ℓ t)
    (isUniversalArrowTo_oneHomology hs.isUniversalArrowTo) β
  refine ⟨b, fun hg _ hU' x => ?_⟩
  obtain ⟨n, rfl⟩ := hU'
  obtain ⟨m, M, η, hη, hg⟩ := hg
  have h₂ := hβ (ColourProduct.isCommutator (hasTuples_representationFamily X BG)
    (hasTuples_automorphicFamily hG hA) (hasAdditiveJoins_automorphicFamily hG) h₁ hθ' M)
  obtain ⟨c₁, hc₁, a, ha, v, D, hD, p, q, hpq⟩ := h₂
  obtain ⟨P, -, ⟨adjJ⟩⟩ := exists_halfTwistedIntegral X (Labels.{u} (m + 1)) L
  obtain ⟨ζ, ζ', hζ', hφ'⟩ := hc₁.exists_universal_value hI hU hG hLS adjJ
    (((hoHeckeValue hG a).map ((StableHomotopy.map _
      (isStableCategory_fibre_automorphicFamily hG _) D).map κ)).app F)
  obtain ⟨p₁, p₂, h₃⟩ := exists_comp_leibniz_commutator t hs hθ M hη hg hb (ζ := p.hom ≫ ζ)
    (ζ' := q.inv ≫ ζ') ((Functor.IsUniversalArrowTo.precomp_iff _ _).2 hζ')
      (φ := (toColours _).map ((StableHomotopy.map _ _ c).map ((StableHomotopy.map _ _ P).map
        (((hoHeckeValue hG a).map ((StableHomotopy.map _
          (isStableCategory_fibre_automorphicFamily hG _) D).map κ)).app F)))) (by
        rw [hpq]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, hφ'])
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (localSystems X BG)) hc₁.preservesSmallColimits_base
  exact comp_eq_zero_of_twist r (fun i y => comp_map_eq_zero_of_adjunction adj (fun f =>
    comp_map_colourProduct_eq_zero hG hS hU ha₀ hy ha hI hκ hD adjJ f) y) h₃ x

end SatakeTheory.MainEquivalence

end
