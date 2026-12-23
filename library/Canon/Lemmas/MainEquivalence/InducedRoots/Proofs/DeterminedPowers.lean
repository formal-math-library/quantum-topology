import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.DeterminedKernels
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.JoinedLosses
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingColours
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingComparisons
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.PowerLosses
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SheafLetters
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelsOfSheaves
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LinearActionKernels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PowerKernelMaps

/-!
# Comparisons of representations of one degree are determined where labels are changed

Let `M` be a Levi subgroup of a reductive group `G`.  The sheaves of representations of a power of
the dual group of `M` are compared with colours for `G`.  For representations of one degree we show
that comparisons are determined where labels are changed, if there is one that is an isomorphism on
the chains that lose the degree.

## Main result

* `SatakeTheory.MainEquivalence.eq_of_commutes_power`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory HopfAlgebra DerivedGeometry
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory SSet SatakeTheory Opposite
  SatakeTheory.HeckeKernel SatakeTheory.Tori LanglandsTheory.Hecke SatakeTheory.CoarseFunctor
  LanglandsStatement.HeckeActionOperad
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.ClassicalPrestack (animatedPointsMap classifyingHom deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh pullbackClass sheafClass)
open LanglandsTheory.RanTuples (Labels)
open LanglandsSpectral.RankOne (ColoursQCoh)
open _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

/-- Maps that a functor takes to isomorphisms have inverses on the maps that it reflects. -/
theorem exists_inverse_of_isIso_map {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A M N : C} {t : N ⟶ M} (ht : IsIso (F.map t))
    (hN : ∀ Z, Function.Bijective (F.map : (Z ⟶ N) → _))
    (hA : Function.Injective (F.map : (A ⟶ M) → _)) :
    ∃ τ : M ⟶ N, t ≫ τ = 𝟙 N ∧ ∀ g : A ⟶ M, g ≫ τ ≫ t = g := by
  obtain ⟨τ, hτ⟩ := (hN M).2 (inv (F.map t))
  exact ⟨τ, (hN N).1 (by simp [hτ]), fun g => hA (by simp [hτ])⟩

/-- Images of composites of isomorphisms with maps. -/
private theorem isIso_map_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {A B E : C}
    (i : A ≅ B) {f : B ⟶ E} (h : IsIso (F.map f)) : IsIso (F.map (i.hom ≫ f)) := by
  rw [F.map_comp]
  infer_instance

variable {k H H' Λ A' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [CommRing A'] [HopfAlgebra k A']
  [ConnectedSpace (PrimeSpectrum A')] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H) (hH' : IsReductive k H')
  (hA' : IsReductive k A') {P' : Pinning k H' Λ} {Pd' : Pinning k A' (Module.Dual ℤ Λ)}
  (hdual' : P'.IsDual Pd') {p : H →ₐc[k] H'} (hp : IsIntegralHom (isogenyHom p).left)
  {BG BM : Prestack k} {η' : classifyingPoints k A' ⟶ BM.obj} (hη' : IsClassifyingStack k A' η')
  -- the Satake functors
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hS' : IsSatakeMap P'.toBorelTorus Pd'.toBorelTorus η' S')
  -- the lines
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X p)))
  {χ : RatioFamily.{u, u + 1} L} {χ' : RatioFamily.{u, u + 1} L'} {hχ : IsDetRatio χ}
  {hχ' : IsDetRatio χ'} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hL' : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H') (X := X))))
  (hF : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hF' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ'))
  (z : RepresentationsAlone hχ S) (z' : RepresentationsAlone hχ' S')
  -- a character
  {W : FDComod.{u, u} k H'} (hW : Module.finrank k W = 1) {ξ : Λ}
  (hW' : FDComod.weightSpace P'.torus W ξ = ⊤) {l : Module.Dual ℤ Λ →+ ℤ}
  (hl : ∀ ν : Module.Dual ℤ Λ, ν ξ = -l ν) {n : ℕ}
  -- a power of the dual group
  {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
  [ConnectedSpace (PrimeSpectrum B)] (hB : IsReductive k B)
  {b : affineGroupFunctor k B ≅ powerGroup k A' (n + 1)} {q : Fin (n + 1) → (A' →ₐc[k] B)}
  (hb : ∀ (R : CommAlgCat.{u} k) (g : HopfAlgebra.Points k B R) i,
    (b.hom.app R).hom g i = pointsPrecomp (q i) R g) {G : _}
  (hR : IsRealisation (Z := prestackPower BM (n + 1))
    (animatedPointsMap (classifyingHom b.hom) ≫ powerClassifyingMap η' (n + 1)) G)
  -- the degree
  {δ : B →ₐc[k] AddMonoidAlgebra k ℤ}
  (hδ : ∀ j, δ.comp (q j) = (AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd'.torus)
  {w : ℤ} {U U' : FDComod.{u, u} k B} (hU : HasWeight δ (-w) U) (hU' : HasWeight δ (-w) U')
  -- colours
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {K : SheafColours (indexFunctor (representationFamily.proj X BG)) (colourPullbacks hm)
    (labelledSpreads X BG) (firstLabels X BG) (secondLabels X BG)}
  (hK : K = (representationReading X BG hm).sheafColours rfl)
  {K' : SheafColours (indexFunctor (representationFamily.proj X BM)) (colourPullbacks hm)
    (labelledSpreads X BM) (firstLabels X BM) (secondLabels X BM)}
  (hK' : K' = (representationReading X BM hm).sheafColours rfl)

attribute [local instance] additiveColours

include hH hH' hA' hp hdual' hη' hW hW' hl hB hb hδ hU hU' hK hK'

/-- **Comparisons of representations of one degree** are determined where labels are changed. -/
theorem eq_of_commutes_power
    {A₀ B₀ : ColoursQCoh hm ((labelledSpreads X BM).obj (op ⟨n, Fin.elim0⟩))}
    (iA : A₀ ≅ (colourPullback (spreadValues X BM n)).obj (hR.sheaves.obj U))
    (iB : B₀ ≅ (colourPullback (spreadValues X BM n)).obj (hR.sheaves.obj U'))
    {T : ColoursQCoh hm ((labelledSpreads X BG).obj (op ⟨n, Fin.elim0⟩))}
    {c₀ : SheafComparison (z'.readings (sourceSatakeReadings i hS'.1 hG hM hL' hF'))
      (z.readings (inducedSatakeReadings i hS hG hM hL hF)) K' K B₀ T}
    (h₀ : c₀.IsIsoLosing hG hM W w)
    {c d : SheafComparison (z'.readings (sourceSatakeReadings i hS'.1 hG hM hL' hF'))
      (z.readings (inducedSatakeReadings i hS hG hM hL hF)) K' K A₀ T}
    {m : ℕ} {s : (⟨n, Fin.elim0⟩ : NewLabels.{u + 1} 0) ⟶ ⟨m, Fin.elim0⟩} {S₁ S₂} {t₁ : _ ⟶ S₁}
    {t₂ : _ ⟶ S₂} (ht₁ : (indexFunctor (representationFamily.proj X BM)).IsStronglyCocartesian
      (NewLabels.colour.map s) t₁)
    (ht₂ : (indexFunctor (representationFamily.proj X BG)).IsStronglyCocartesian
      (NewLabels.colour.map s) t₂) {e}
    (hc : c.Commutes e t₁ t₂) (hd : d.Commutes e t₁ t₂) : c = d := by
  refine (exists_isActionKernel hS'.1.choose hM (id : Fin (n + 1) → _) hL').elim fun 𝒦' h𝒦' => ?_
  refine (exists_isActionKernel hS.choose hG (id : Fin (n + 1) → _) hL).elim fun 𝒦 h𝒦 => ?_
  refine (nonempty_sheafLetters_source i hS'.1 hG hM hL' hF' hK' hH' z' h𝒦').elim fun l' => ?_
  refine (nonempty_sheafLetters_induced i hS hG hM hL hF hK hH z h𝒦).elim fun l => ?_
  have : 𝒦'.Additive := h𝒦'.additive hH' hS'.1
  have hs : IsSeenAtFields (labelsActionFibre L' (id : Fin (n + 1) → _)) :=
    isSeenAtFields_rootedCurveFibre i hp hH' hH _
  have h₃ := bijective_hoPull_power hH' hA' hdual' hη' hW hW' hl hS' h𝒦' hL' hB hb hR hδ hU hs
  have h₄ := bijective_hoPull_power_to hH' hA' hdual' hη' hW hW' hl hS' h𝒦' hL' hB hb hR hδ hU' hs
  let t := 𝒦'.map iB.inv ≫ LetterKernels.kernelMap (isKernelFunctor_kernelSheaves i hG hM n) l' l c₀
  have h₅ := (LetterKernels.isIso_hoPull_kernelMap_iff i hG hM l' l W w c₀).2 (h₀ _ _)
  have ht : IsIso ((hoPull (deRhamMap (losesDegreeι L' id W w))).map t) :=
    isIso_map_comp _ (𝒦'.mapIso iB.symm) h₅
  refine (exists_inverse_of_isIso_map _ ht h₄ (h₃ _).1).elim fun τ hτ => ?_
  have : TensorCat.IsSemisimple (FDComod.{u, u} k B) := hB.isSemisimple_comod
  have : Algebra.Smooth k B := hB.1
  have := hR.additive_sheaves
  have := additive_colourPullback (spreadValues X BM n)
  let V : FDComod.{u, u} k B ⥤ ColoursQCoh hm ((labelledSpreads X BM).obj (op ⟨n, Fin.elim0⟩)) :=
    hR.sheaves ⋙ colourPullback (spreadValues X BM n)
  let _ : V.Monoidal :=
    inferInstanceAs (hR.sheaves ⋙ colourPullback (spreadValues X BM n)).Monoidal
  have hV : ((hR.sheaves ⋙ colourPullback (spreadValues X BM n)) ⋙ 𝒦').Additive := inferInstance
  have : (V ⋙ 𝒦').Additive := hV
  refine (FDComod.nonempty_hasRightDual U).elim fun _ => ?_
  exact eq_of_commutes_kernels hH' hS hS' i hG hM hL hL' hF hF' z z' hK' l' hH l V
    (fun U _ hU g => h𝒦'.eq_zero_of_simple hH' hA' hdual' hη' hS' hL' Function.injective_id hb hR hU
      g) (fun r hr => h𝒦'.eq_zero_of_transport hH' hS' hL' hR _ r hr) iA hτ.1 hτ.2 ht₁ ht₂ hc hd

end SatakeTheory.MainEquivalence

end
