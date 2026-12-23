import Canon.Lemmas.MainEquivalence.Action.Proofs.LabelledLanglands
import Canon.Lemmas.MainEquivalence.Action.Proofs.LabelledPairs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsLeftAdjoint

/-!
# The kernel of a Langlands functor and left adjoints of others

Every value of the left adjoint of a Langlands functor has a part in the kernel of a given one.
These parts form an exact functor with labels: it keeps exterior products with crystals on the
tuples of points, and takes tensor products with dualisable colours to the actions of these colours.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.exists_labelledAdjoint`: left adjoints.
* `SatakeTheory.CoarseFunctor.exists_kernelFunctor`: parts in the kernel.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits Pretriangulated SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement ClassicalLanglands LanglandsTheory
  LanglandsSpectral MainEquivalence
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {coeff coeff' : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c c' : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

/-- **The left adjoint of a Langlands functor** is a functor with labels: it comes with that of a
functor with labels. -/
theorem exists_labelledAdjoint (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    (hS : IsSatakeMap P Pd η S) (hc₀ : SSet.PreservesSmallColimits.{u} c)
    (hc : HasLanglandsLaws η S coeff c)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)} (adj : e ⊣ StableHomotopy.map _ _ c)
    (hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (m : ℕ) :
    ∃ (c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
        QCoh (localSystemsWithTuples X BG (Labels.{u} m)))
      (e₁ : StableHomotopy (isStableCategory_qcoh (localSystemsWithTuples X BG (Labels.{u} m))) ⥤
        StableHomotopy (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))))
      (_ : e₁ ⊣ StableHomotopy.map _ _ c₁), IsLabelledFunctor hS.1 hC c c₁ ∧
        IsLabelledPair hS.1 hC (restrictToTuple X BG (Labels.{u} m)) e e₁ := by
  have : Algebra.Smooth k Hd := hGd.1
  have hLS := isPerfectArtinStack_localSystems (X := X) hGd hη
  have hX := (leftFibrations_chains (X := X) hG).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hU := isUnitalAt_satakeFamily_of_actsAsProjection hχ hC hX hA hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hG hS hχ hC hX hA)
  obtain ⟨c₁, hc₁⟩ := exists_labelledFunctor hG hS hLS hc hC m
  obtain ⟨e₁, ⟨adj₁⟩⟩ := hc₁.exists_leftAdjoint hG hL hLS hS.2.1 hU hc₀ adj
  exact ⟨c₁, e₁, adj₁, hc₁, hc₁.isLabelledPair hG hL hLS hS.2.1 hU hc₀ adj adj₁
    fun e _ hO N => isAction_of_sheafClass_eq_one hC hX hG hS hA e N hO⟩

/-- **The parts in the kernel of a Langlands functor** of the values of the left adjoint of another
one form a functor with labels. -/
theorem exists_kernelFunctor (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    (hS : IsSatakeMap P Pd η S) (hcoeff : IsCompactlyCorepresented coeff)
    (hc₀ : SSet.PreservesSmallColimits.{u} c) (hc : HasLanglandsLaws η S coeff c)
    {ℓ : StableHomotopy (isStableCategory_halfTwisted L) ⥤ _} {v : 𝟭 _ ⟶ ℓ}
    (hℓ : Triangulated.IsLocalisation (StableHomotopy.map _ (isStableCategory_qcoh _)
      c).kernel.leftOrthogonal v)
    (hc₀' : SSet.PreservesSmallColimits.{u} c') (hc' : HasLanglandsLaws η S coeff' c')
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)} (adj' : e ⊣ StableHomotopy.map _ _ c')
    (hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (m : ℕ) :
    ∃ (P₁ : StableHomotopy (isStableCategory_qcoh (localSystemsWithTuples X BG (Labels.{u} m))) ⥤
        StableHomotopy (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))))
      (_ : P₁.CommShift ℤ), P₁.IsTriangulated ∧
        (∀ J : Type u, PreservesColimitsOfShape (Discrete J) P₁) ∧
        IsLabelledPair hS.1 hC (restrictToTuple X BG (Labels.{u} m)) (e ⋙ ℓ) P₁ := by
  have : Algebra.Smooth k Hd := hGd.1
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have hLS := isPerfectArtinStack_localSystems (X := X) hGd hη
  have hX := (leftFibrations_chains (X := X) hG).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hU := isUnitalAt_satakeFamily_of_actsAsProjection hχ hC hX hA hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hG hS hχ hC hX hA)
  have := isRightAdjoint_map_of_hasLanglandsLaws hG hGd hη hS hcoeff hc hc₀
  let C₁ := isStableCategory_qcoh (localSystemsWithTuples X BG (Labels.{u} m))
  let D₁ := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))
  let adj := Adjunction.ofIsRightAdjoint (StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  obtain ⟨c₁, r₁, adj₁, hc₁, hr⟩ := exists_labelledAdjoint hG hGd hη hL hS hc₀ hc adj hC m
  obtain ⟨c₁', e₁, adj₁', hc₁', he⟩ := exists_labelledAdjoint hG hGd hη hL hS hc₀' hc' adj' hC m
  -- the parts in the kernel with labels
  have hD₁ := isCocomplete_halfTwistedProd L (pointsStack X (Labels.{u} m))
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := D₁) hD₁
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := C₁) (isCocomplete_qcoh _)
  obtain ⟨_, h₁⟩ := exists_isPresentable_halfTwistedProd hG L (Labels.{u} m)
  have : LocallySmall.{u} (StableHomotopy D₁) := locallySmall_hoFunctor h₁.2.1
  obtain ⟨-, _, G₁, hG₁, hG₁'⟩ := hasCompactGenerators_localSystemsWithTuples hLS (Labels.{u} m)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := D₁) (hD := C₁)
    hc₁.preservesSmallColimits
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := D₁) (hD := C₁) hD₁
    hc₁.preservesSmallColimits
  obtain ⟨ℓ₁, v₁, _, _, _, hℓ₁⟩ := Triangulated.exists_isLocalisation_kernel.{u} adj₁ hG₁ hG₁'
  -- the left adjoint of the second functor is exact
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := D₁) (hD := C₁)
    hc₁'.preservesSmallColimits
  let _ := adj₁'.leftAdjointCommShift ℤ
  have := adj₁'.commShift_of_rightAdjoint ℤ
  have := adj₁'.isTriangulated_leftAdjoint
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) e₁ :=
    adj₁'.leftAdjoint_preservesColimits.1
  exact ⟨e₁ ⋙ ℓ₁, inferInstance, inferInstance, inferInstance,
    hr.comp_kernelPart hG hL hLS hS.2.1 hU hc₁ hc₀ adj adj₁ he hℓ hℓ₁⟩

end SatakeTheory.CoarseFunctor

end
