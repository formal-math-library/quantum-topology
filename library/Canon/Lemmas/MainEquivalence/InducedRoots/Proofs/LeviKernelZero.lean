import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.DiscPoints
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.DiscColours
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LostDegrees
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.RootedDegrees
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.AdditiveSheaves
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.GrassmannianLoops
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.InverseColours

/-!
# Kernels that vanish on chains of a Levi subgroup

The kernel of a colour of a reductive group `G` is, up to a line of the curve, a half-twisted
crystal of a crystal `N` on loops.  On the chains of bundles of a Levi subgroup that lose a degree
`d` it only sees the part of degree `d` of `N`.  So it vanishes there when this part is zero.

## Main results

* `MainEquivalence.isZero_rootedCrystals_losesDegree`: half-twisted crystals.
* `MainEquivalence.isZero_losesDegree`: kernels.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Limits HopfAlgebra DerivedGeometry
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory SSet SatakeTheory SatakeTheory.OneLabel
  SatakeTheory.MainEquivalence SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.ModuleFibre
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPointsι)
open DerivedGeometry.Prestack (SheafClasses sheafClass pullbackClass)
open SatakeTheory.LocalHecke (stepPoint)
open LanglandsStatement.FactorisationOperation (identity)
open LanglandsStatement.HeckeActionOperad
open scoped Simplicial TensorProduct

namespace MainEquivalence

/-- The pullback of a product is zero where that of a factor is. -/
theorem isZero_obj_of_pullback_mul {k : Type u} [Field k] [CharZero k] {V W Y : ClassicalPrestack k}
    {P : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌} {S : W.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    {D M : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌} {c : SheafClasses Y.deRham}
    (hP : sheafClass P = pullbackClass (deRhamMap S) (sheafClass D))
    (h : sheafClass D = c * sheafClass M) (G : V.toBasedCategory ⥤ᵇ W.toBasedCategory)
    (hM : IsZero ((crystalPullback (G.comp S)).obj (hoObj M))) :
    IsZero ((crystalPullback G).obj (hoObj P)) := by
  obtain ⟨K, hK⟩ := Prestack.exists_sheafClass_eq (pullbackClass (deRhamMap S) c)
  exact isZero_obj_of_mul_pullback (K := K) (by rw [hP, h, map_mul, hK]) G hM

attribute [local instance] additiveCrystals additive_crystalPullback

section Crystals

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ} (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} (e : Fin 1 → Fin s)
  {x : H} (hx : IsGroupLikeElem k x) {W : FDComod.{u, u} k H} (hW₁ : Module.finrank k W = 1)
  (hW : ∀ w : W, W.coact w = w ⊗ₜ[k] x) {d : ℤ} {N : Crystals (loopPrestack k H (Fin 2))}
  (hN : IsZero ((crystalPullback (restrictPointsι (loopPrestack k H (Fin 2))
    (LoopChain.hasDegree x d (1 : Fin 2) 0) (LoopChain.hasDegree.map hx))).obj N))

include hW₁ hW hN in
/-- **Half-twisted crystals vanish on the chains that lose a degree** in which the crystal on loops
is zero. -/
theorem isZero_rootedCrystals_losesDegree :
    IsZero ((crystalPullback ((losesDegreeι L e W d).comp (curveToDisc hL hG e))).obj
      ((rootedCrystals hH 𝒜 F hasOneLabel_discOperation hL startEnd).obj N)) := by
  have := Prestack.quasicategory_qcoh (loopPrestack k H (Fin 2)).deRham
  have := additive_rootedCrystals hH 𝒜 F hasOneLabel_discOperation hL startEnd
  obtain ⟨Z, hZ⟩ : ∃ Z : Crystals (loopPrestack k H (Fin 2)), IsZero Z :=
    (hasZeroObject_hoFunctor (Prestack.isStableCategory_qcoh _).exists_zero).zero
  obtain ⟨j⟩ := nonempty_rootedCrystals_iso_of_hasDegree hH 𝒜 F hx hL hasOneLabel_discOperation
    (a := (0 : Fin 1)) rfl rfl startEnd ((losesDegreeι L e W d).comp (curveToDisc hL hG e))
    (hasDegree_pointLoops_of_losesDegree hH 𝒜 F hx hL hG e hW₁ hW)
    (hN.iso ((crystalPullback _).map_isZero hZ))
  exact (Functor.map_isZero _ (Functor.map_isZero _ hZ)).of_iso j

end Crystals

section Kernels

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] (hH : IsReductive k H)
  (hH' : IsReductive k H') {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {F' : AdjointForm k H'} {L : StackLine (bunStack X (hopfGroup k H))}
  {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {χ : RatioFamily.{u, u + 1} L} {χ' : RatioFamily.{u, u + 1} L'} {hχ : IsDetRatio χ}
  {hχ' : IsDetRatio χ'} (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hL' : leftFibrations (nerveMap (RootedChainPoint.toBase k H' X)))
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hG' : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))) {s : ℕ} (e : Fin 1 → Fin s)
  (star : Nonempty (rootedCrystals hH 𝒜 F hasOneLabel_discOperation hL startEnd ⋙
      crystalPullback ((inducedFibre i _).comp (curveToDisc hL hG e)) ≅
    (crystalPullback (T' := loopPrestack k H' (Fin 2)) (T := loopPrestack k H (Fin 2))
        (LoopChain.induce π (Fin 2)) ⋙
      rootedCrystals hH' 𝒜 F' hasOneLabel_discOperation hL' startEnd) ⋙
        crystalPullback (curveToDisc hL' hG' e)))
  -- the colours
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  {hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀}
  {l : SheafClasses (LanglandsStatement.schemeDeRham X)} {N : Crystals (loopPrestack k H (Fin 2))}
  (h : sheafClass (discSheaf hL hv₀) = pullbackClass (deRhamMap (stepPoint hL)) l *
    sheafClass ((rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd).obj N).as.as)
  -- the part of degree `d`
  {x : H'} (hx : IsGroupLikeElem k x) {W : FDComod.{u, u} k H'} (hW₁ : Module.finrank k W = 1)
  (hW : ∀ w : W, W.coact w = w ⊗ₜ[k] x) {d : ℤ}
  (hN : ZeroOver Set.univ ((crystalPullback (induceDegree hx d π (1 : Fin 2) 0)).obj N))

include star h hW₁ hW hN in
/-- **A kernel vanishes on the chains of bundles of a Levi subgroup that lose a degree** in which
its crystal is zero. -/
theorem isZero_losesDegree :
    IsZero ((crystalPullback ((losesDegreeι L' e W d).comp (inducedFibre i _))).obj
      (hoObj (labelsChainSheaf hG e hv₀))) := by
  have h₀ := isZero_rootedCrystals_losesDegree hH' 𝒜 F' hL' hG' e hx hW₁ hW
    (N := (crystalPullback (T' := loopPrestack k H' (Fin 2)) (T := loopPrestack k H (Fin 2))
      (LoopChain.induce π (Fin 2))).obj N) ((isZero_iff_zeroOver_univ.2 hN).of_iso
        (eqToIso (Functor.congr_obj (crystalPullback_comp _ _) N).symm))
  obtain ⟨j⟩ := star
  exact isZero_obj_of_pullback_mul (sheafClass_labelsChainSheaf_eq_disc hL hG e hv₀) h _ <|
    h₀.of_iso (eqToIso (Functor.congr_obj (crystalPullback_comp (losesDegreeι L' e W d)
        ((inducedFibre i _).comp (curveToDisc hL hG e))) _) ≪≫
      (crystalPullback (losesDegreeι L' e W d)).mapIso (j.app N) ≪≫
        eqToIso (Functor.congr_obj (crystalPullback_comp (losesDegreeι L' e W d)
          (curveToDisc hL' hG' e)) _).symm)

end Kernels

end MainEquivalence
