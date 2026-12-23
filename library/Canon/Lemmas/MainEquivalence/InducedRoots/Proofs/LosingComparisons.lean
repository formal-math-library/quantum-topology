import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.KernelSheaves

/-!
# Comparisons of colours on the chains that lose a degree

A comparison of colours is a map of their kernels.  It is an isomorphism on the induced pairs whose
chains lose a given degree if and only if the map of kernels is one on these chains.

## Main result

* `SatakeTheory.MainEquivalence.LetterKernels.isIso_hoPull_kernelMap_iff`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad SatakeTheory.CoarseFunctor
  LanglandsTheory.Hecke SatakeTheory.HeckeKernel SatakeTheory.Tori
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open _root_.MainEquivalence (losesDegreeι losesStep restrictPairsι)

/-- Images of maps that agree up to isomorphisms. -/
theorem CategoryTheory.Functor.isIso_map_conj_iff {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {A A' B B' : C} (i : A ≅ A') (j : B ≅ B') (f : A ⟶ B) :
    IsIso (F.map (i.inv ≫ f ≫ j.hom)) ↔ IsIso (F.map f) := by
  rw [F.map_comp, F.map_comp, isIso_comp_left_iff, isIso_comp_right_iff]

namespace SatakeTheory.MainEquivalence.LetterKernels

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))) {n : ℕ}
  {𝒳₁ 𝒳₂ 𝒜₁ 𝒜₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] [Category* 𝒜₁] [Category* 𝒜₂]
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}}
  {R₁ : ColourReadings (InducedPair.exists_isHomLift (i := i) hG hM)
    (InducedPair.existsUnique_factor (i := i) hG hM) P₁}
  {R₂ : ColourReadings (InducedPair.exists_isHomLift (i := i) hG hM)
    (InducedPair.existsUnique_factor (i := i) hG hM) P₂}
  {c₁ : 𝒜₁ ⥤ 𝒳₁} {c₂ : 𝒜₂ ⥤ 𝒳₂} {𝒦₁ : 𝒜₁ ⥤ StableHomotopy
    (isStableCategory_qcoh (labelsActionFibre L' (id : Fin (n + 1) → Fin (n + 1))).deRham)}
  {𝒦₂ : 𝒜₂ ⥤ StableHomotopy
    (isStableCategory_qcoh (labelsActionFibre L' (id : Fin (n + 1) → Fin (n + 1))).deRham)}
  (l₁ : LetterKernels R₁ c₁ 𝒦₁ (kernelSheaves i hG hM n))
  (l₂ : LetterKernels R₂ c₂ 𝒦₂ (kernelSheaves i hG hM n))

/-- **A comparison of colours is an isomorphism where a degree is lost** if and only if its map of
kernels is. -/
theorem isIso_hoPull_kernelMap_iff (W : FDComod.{u, u} k H') (w : ℤ) {A : 𝒜₁} {B : 𝒜₂}
    (d : ColourComparison R₁ R₂ (c₁.obj A) (c₂.obj B)) :
    IsIso ((hoPull (deRhamMap (losesDegreeι L' id W w))).map
        (kernelMap (isKernelFunctor_kernelSheaves i hG hM n) l₁ l₂ d)) ↔
      IsIso ((restrictImaged (restrictPairsι i hG hM (losesStep L' n W w) losesStep.of_hom)).map
        (d.letter (l₁.obj_eq A) (l₂.obj_eq B))) := by
  rw [← isIso_restrict_kernelSheaves_iff i hG hM W w, map_kernelMap]
  exact Functor.isIso_map_conj_iff _ _ _ _

end SatakeTheory.MainEquivalence.LetterKernels

end
