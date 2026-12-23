import Canon.Lemmas.MainEquivalence.Hecke.Proofs.KeptComparisons
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ComparedPairs
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.KeptDegrees
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingImages

/-!
# Comparisons of colours on the chains that lose a given degree

Let `M → G` be a map of groups, and let colours be read at the chains for `M` with the chains that
they induce for `G`.  If a comparison of colours is an isomorphism on the chains by which one colour
acts on a module without other labels, and which lose a given degree along the line of a character,
then it is one on such chains for all labels of the module.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ColourComparison.IsIsoLosing`: these comparisons.
* `SatakeTheory.MainEquivalence.ColourComparison.IsIsoLosing.isIso_losesDegree`,
  `SatakeTheory.MainEquivalence.ColourComparison.IsIsoLosing.isIso_losingPairs`: all labels.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.MainEquivalence
  SatakeTheory.CoarseFunctor LanglandsStatement.HeckeActionOperad InfinityCat

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ))}
  {χ : RatioFamily.{u, u + 1} L₂} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L}
  {hχ' : IsDetRatio χ'} (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}}
  {R₁ : ColourReadings (InducedPair.exists_isHomLift (i := i) hG hM)
    (InducedPair.existsUnique_factor (i := i) hG hM) P₁}
  {R₂ : ColourReadings (InducedPair.exists_isHomLift (i := i) hG hM)
    (InducedPair.existsUnique_factor (i := i) hG hM) P₂} {K₁ : 𝒳₁} {K₂ : 𝒳₂}

/-- **A comparison of colours is an isomorphism on the chains that lose a given degree.** -/
def _root_.SatakeTheory.MainEquivalence.ColourComparison.IsIsoLosing
    (κ : ColourComparison R₁ R₂ K₁ K₂) (W : FDComod.{u, u} k H₁) (w : ℤ) : Prop :=
  ∀ {n : ℕ} (h₁ : P₁.obj K₁ = (heckeObject n).points) (h₂ : P₂.obj K₂ = (heckeObject n).points),
    IsIso ((restrictImaged (restrictPairsι i hG hM (losesStep L n W w) losesStep.of_hom)).map
      (κ.letter h₁ h₂))

variable (hR₁ : R₁.IsRead) (hR₂ : R₂.IsRead) {κ : ColourComparison R₁ R₂ K₁ K₂}
  {W : FDComod.{u, u} k H₁} {w : ℤ}

include hR₁ hR₂ in
/-- **Such a comparison is an isomorphism on the chains that lose the degree** where the colour acts
at given labels of the module. -/
theorem _root_.SatakeTheory.MainEquivalence.ColourComparison.IsIsoLosing.isIso_losesDegree
    (hκ : κ.IsIsoLosing hG hM W w) {n s : ℕ} (e : Fin (n + 1) → Fin s) (h₁ h₂) :
    IsIso ((restrictImaged (restrictPairsι i hG hM (losesDegree L e W w)
      (losesDegree.of_hom L e W w))).map
        ((κ.app (X := ⟨(heckeObject n).points, s⟩) h₁ h₂).app
          (ρ := (mapOperation (colourAction.{u + 1} n e)).toOperationObj) rfl
            (RootTuple.single (toColourPart e)) rfl rfl)) := by
  let A : ObjectProperty (rootedCurveFibre L (actedModule.{u} n e)).obj :=
    (losesDegree L e W w).inverseImage (rootedCurveTransport L (toColourAction n e)).toFunctor
  have hA {x y} (m : x ⟶ y) : A x → A y :=
    losesDegree.of_hom L e W w ((rootedCurveTransport L (toColourAction n e)).map m)
  have h₀ := isIso_restrictPairs_along (o := toHeckeMap n e) (hA := hA) (hB := losesStep.of_hom)
    (hρ := rfl) (hσ := rfl) (c := κ.app (X := ⟨(heckeObject.{u + 1} n).points, 0⟩) h₁ h₂)
    (Y := RootTuple.single (toActingColour (heckeMap.{u + 1} n) (i := (0 : Fin 1)) rfl)) (h₁ := rfl)
    (h₂ := rfl) losesStep_of_losesDegree (hκ h₁ h₂)
  have h₃ := (κ.isIso_map_relabel_iff hR₁ hR₂ h₁ h₂ (Fin.elim0 : Fin 0 → Fin s)
    (ρ := (actedModule n e).toOperationObj) rfl
    (v := ModuleOperation.toOperation.map (toHeckeMap n e) ≫
      toActingColour (heckeMap.{u + 1} n) (i := (0 : Fin 1)) rfl)
    (w := ModuleOperation.toOperation.map (toColourAction n e) ≫ toColourPart e)
    (inferInstanceAs (Epi (𝟙 (ModuleFibre.withModule (heckeObject.{u + 1} n).points 0) ≫ 𝟙 _)))
    ((congrArg (· ≫ relabelModule _ _) (Category.comp_id _)).trans ((Category.id_comp _).trans
      (Category.comp_id _).symm)) _).1 h₀
  exact isIso_restrictPairs_of_along (o := toColourAction n e) (hA := hA) (Z := moduleOutputs)
    (hB := losesDegree.of_hom L e W w) (hρ := rfl) (hσ := rfl)
    (isPointEquivalence_toColourAction L n e) (fun _ => Iff.rfl) h₃

include hR₁ hR₂ in
/-- **Such a comparison is an isomorphism on the chains that lose the degree**, with their last
bundle in an open part. -/
theorem _root_.SatakeTheory.MainEquivalence.ColourComparison.IsIsoLosing.isIso_losingPairs
    (hκ : κ.IsIsoLosing hG hM W w) {n s : ℕ} (e : Fin (n + 1) → Fin s)
    {O : ObjectProperty (bunStack X (hopfGroup k H₁)).obj}
    (hO : (bunStack X (hopfGroup k H₁)).IsOpenPart O) (h₁ h₂) :
    IsIso ((restrictImaged (losingPairsι i hG hM hO e W w)).map
      ((κ.app (X := ⟨(heckeObject n).points, s⟩) h₁ h₂).app
        (ρ := (mapOperation (colourAction.{u + 1} n e)).toOperationObj) rfl
          (RootTuple.single (toColourPart e)) rfl rfl)) :=
  isIso_restrict_of_le (hT := losingPairs.of_hom) (fun _ h => h.1)
    (hκ.isIso_losesDegree hG hM hR₁ hR₂ e h₁ h₂)

end MainEquivalence

end
