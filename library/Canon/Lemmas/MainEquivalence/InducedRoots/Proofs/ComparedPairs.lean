import Canon.Lemmas.MainEquivalence.Families.Proofs.PartComparisons
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ImagedTransports

/-!
# Comparisons on parts of the induced pairs

A comparison of readings at induced pairs is an isomorphism on each part that goes to one where the
comparison at a part of the operation is one.  Where the chains on the curve correspond the converse
holds.

## Main results

* `MainEquivalence.isIso_restrictPairs_along`, `MainEquivalence.isIso_restrictPairs_of_along`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.MainEquivalence
  SatakeTheory.CoarseFunctor LanglandsStatement.HeckeActionOperad InfinityCat

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ))}
  {χ : RatioFamily.{u, u + 1} L₂} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L}
  {hχ' : IsDetRatio χ'} {hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))}
  {ρ σ : ModuleOperation.{u + 1}} {o : ρ ⟶ σ}
  {A : ObjectProperty (rootedCurveFibre L ρ).obj}
  {hA : ∀ {x y : (rootedCurveFibre L ρ).obj}, (x ⟶ y) → A x → A y}
  {B : ObjectProperty (rootedCurveFibre L σ).obj}
  {hB : ∀ {x y : (rootedCurveFibre L σ).obj}, (x ⟶ y) → B x → B y}

include hB in
/-- Parts of the chains on the curve give parts of the induced pairs. -/
theorem imagedCurve_part (h : ∀ y, A y → B ((rootedCurveTransport L o).obj y))
    (z : (imagedPairs i hG hM ρ).obj) (hz : A ((imagedCurve i hG hM ρ).obj z)) :
    B ((imagedCurve i hG hM σ).obj ((imagedPairsPart i hG hM o).obj z)) := by
  obtain ⟨α⟩ := nonempty_imagedCurve_transport i hG hM o
  exact hB (α.toNatTrans.app z) (h _ hz)

include hB in
/-- Parts of the chains on the curve that correspond give parts of the induced pairs that do. -/
theorem imagedCurve_part_iff (h : ∀ y, A y ↔ B ((rootedCurveTransport L o).obj y))
    (z : (imagedPairs i hG hM ρ).obj) : A ((imagedCurve i hG hM ρ).obj z) ↔
      B ((imagedCurve i hG hM σ).obj ((imagedPairsPart i hG hM o).obj z)) := by
  obtain ⟨α⟩ := nonempty_imagedCurve_transport i hG hM o
  exact (h _).trans ⟨hB (α.toNatTrans.app z), hB ((invTransformation α).toNatTrans.app z)⟩

variable [CharZero k] {𝒴₁ 𝒴₂ : Type*} [Category* 𝒴₁] [Category* 𝒴₂]
  {P₁ : 𝒴₁ ⥤ HeckeActionOperad.{u + 1}} {P₂ : 𝒴₂ ⥤ HeckeActionOperad.{u + 1}}
  {R₁ : ImagedReadings (InducedPair.exists_isHomLift (i := i) hG hM)
    (InducedPair.existsUnique_factor (i := i) hG hM) P₁}
  {R₂ : ImagedReadings (InducedPair.exists_isHomLift (i := i) hG hM)
    (InducedPair.existsUnique_factor (i := i) hG hM) P₂}
  {Z : ObjectProperty (Operation HeckeActionOperad.toFinPtd.{u + 1})} {x₁ : 𝒴₁} {x₂ : 𝒴₂}
  {c : Comparison R₁ R₂ Z x₁ x₂} (hρ : Z ρ.toOperationObj) (hσ : Z σ.toOperationObj)
  {Y : RootTuple σ.toOperationObj} {h₁ : P₁.obj x₁ = Y.tuple.whole}
  {h₂ : P₂.obj x₂ = Y.tuple.whole}

/-- **Comparisons at tuples for a part** are isomorphisms on each part of the induced pairs that
goes to one where those at this part are. -/
theorem isIso_restrictPairs_along (h : ∀ y, A y → B ((rootedCurveTransport L o).obj y))
    (hc : IsIso ((restrictImaged (restrictPairsι i hG hM B hB)).map (c.app hσ Y h₁ h₂))) :
    IsIso ((restrictImaged (restrictPairsι i hG hM A hA)).map
      (c.app hρ ((RootTuple.along (ModuleOperation.toOperation.map o)).obj Y) h₁ h₂)) :=
  Comparison.isIso_restrict_along (hA := fun m => hA ((imagedCurve i hG hM ρ).map m))
    (hB := fun m => hB ((imagedCurve i hG hM σ).map m)) hρ hσ (imagedCurve_part (hB := hB) h) hc

/-- **Comparisons at a part** are isomorphisms on a part of the induced pairs if those at the whole
are on one that corresponds. -/
theorem isIso_restrictPairs_of_along (ho : IsPointEquivalence (rootedCurveTransport L o))
    (h : ∀ y, A y ↔ B ((rootedCurveTransport L o).obj y))
    (hc : IsIso ((restrictImaged (restrictPairsι i hG hM A hA)).map
      (c.app hρ ((RootTuple.along (ModuleOperation.toOperation.map o)).obj Y) h₁ h₂))) :
    IsIso ((restrictImaged (restrictPairsι i hG hM B hB)).map (c.app hσ Y h₁ h₂)) :=
  Comparison.isIso_restrict_of_along (hA := fun m => hA ((imagedCurve i hG hM ρ).map m))
    (hB := fun m => hB ((imagedCurve i hG hM σ).map m)) hρ hσ
    (isPointEquivalence_imagedPairsPart i hG hM ho) (imagedCurve_part_iff (hB := hB) h) hc

end MainEquivalence

end
