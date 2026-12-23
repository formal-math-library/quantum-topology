import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.InducedParts
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.DiscColours
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.DiscPoints
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LostDegrees
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.RootedDegrees
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ShiftedRoots
import Canon.Lemmas.SatakeTheory.DeRhamLine.ConstantSheaves
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.GrassmannianLoops

/-!
# Kernels on chains of a Levi subgroup

The kernel of a colour of a reductive group `G` is, up to a line of the curve, a half-twisted
crystal of a crystal `N` on loops.  On the chains of bundles of a Levi subgroup `M` that lose a
degree `d` it only sees the part of degree `d` of `N`.  If the kernel of a colour of `M` comes from
the shift of this part by `d`, then it is the kernel of `G` there, shifted by `d`.

## Main results

* `MainEquivalence.nonempty_rootedCrystals_losesDegree_iso`: half-twisted crystals.
* `MainEquivalence.pullbackClass_losesDegree`: kernels.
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
open scoped TensorProduct

namespace MainEquivalence

/-- Two classes, each the product of a class and that of a crystal, agree after pullback up to a
constant class `q` as soon as their factors do. -/
theorem pullbackClass_comp_mul_eq {k : Type u} [Field k] [CharZero k]
    {V W W' Y Y' : ClassicalPrestack k} (G : V.toBasedCategory ⥤ᵇ W'.toBasedCategory)
    (I : W'.toBasedCategory ⥤ᵇ W.toBasedCategory) {S : W.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    {S' : W'.toBasedCategory ⥤ᵇ Y'.toBasedCategory} {P : SheafClasses W.deRham}
    {P' : SheafClasses W'.deRham} {c : SheafClasses Y.deRham} {c' : SheafClasses Y'.deRham}
    {M : Crystals Y} {M' : Crystals Y'} {q : SheafClasses (Prestack.point k)}
    (hP : P = pullbackClass (deRhamMap S) (c * sheafClass M.as.as))
    (hP' : P' = pullbackClass (deRhamMap S') (c' * (sheafClass M'.as.as *
      pullbackClass (Prestack.toPoint _) q)))
    (hc : pullbackClass (deRhamMap (I.comp S)) c = pullbackClass (deRhamMap S') c')
    (hM : Nonempty ((crystalPullback (G.comp (I.comp S))).obj M ≅
      (crystalPullback (G.comp S')).obj M')) :
    pullbackClass (deRhamMap (G.comp I)) P * pullbackClass (Prestack.toPoint _) q =
      pullbackClass (deRhamMap G) P' := by
  have hq {A B : Prestack k} (f : A ⟶ B) : pullbackClass f (pullbackClass (Prestack.toPoint B) q) =
      pullbackClass (Prestack.toPoint A) q :=
    (Prestack.pullbackClass_pullbackClass f _ q).trans (congrArg (pullbackClass · q)
      (SatakeTheory.DeRhamLine.comp_toPoint f))
  rw [hP, hP', map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hq, hq, ← hc,
    Tori.pullbackClass_deRhamMap_comp G I, Tori.pullbackClass_deRhamMap_comp I S, mul_assoc]
  refine congrArg (_ * ·) (congrArg (· * _) ?_)
  rw [← Tori.pullbackClass_deRhamMap_comp, ← Tori.pullbackClass_deRhamMap_comp]
  exact (Prestack.pullbackClass_sheafClass _ _).trans ((Prestack.sheafClass_eq_iff.2 hM).trans
    (Prestack.pullbackClass_sheafClass _ _).symm)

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
  {v₀' : partPoints (pullback.fst (automorphicPoints.toAlgebras k H' X) (toAnimated k) ≫
      automorphicPoints.toOperation k H' X) (colourChain.{u} 0) ⟶ moduleFamily k}
  {hv₀' : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H' X) (toAnimated k) ≫
      automorphicPoints.toOperation k H' X)
    (pullback.snd (automorphicPoints.toAlgebras k H' X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀'}
  {l : SheafClasses (LanglandsStatement.schemeDeRham X)} {N : Crystals (loopPrestack k H (Fin 2))}
  {N' D : Crystals (loopPrestack k H' (Fin 2))}
  (h : sheafClass (discSheaf hL hv₀) = pullbackClass (deRhamMap (stepPoint hL)) l *
    sheafClass ((rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd).obj N).as.as)
  (h' : sheafClass (discSheaf hL' hv₀') = pullbackClass (deRhamMap (stepPoint hL')) l *
    sheafClass ((rootedCrystals hH' 𝒜 F' hasOneLabel_identity hL' startEnd).obj N').as.as)
  -- the part of degree `d`
  {x : H'} (hx : IsGroupLikeElem k x) {W : FDComod.{u, u} k H'} (hW₁ : Module.finrank k W = 1)
  (hW : ∀ w : W, W.coact w = w ⊗ₜ[k] x) {d : ℕ} (hD : IsInducedPart hx d π N D)
  (hN : IsShift (Prestack.QCoh (loopPrestack k H' (Fin 2)).deRham : SSet.{u + 1}) d D.as.as
    N'.as.as)
  -- the shifts
  {J : Discrete ℕ ⥤ sheafColours (Prestack.point k)}
  (hJ : ∀ (Y : Prestack k) (n : ℕ) (M N : Prestack.qcohHo.obj (Opposite.op Y)),
    IsShift (Prestack.QCoh Y : SSet.{u + 1}) n M.as.as N.as.as →
      Nonempty ((toSheafColours Y).obj M ⊗
        (colourPullback (Prestack.toPoint Y)).obj (J.obj ⟨n⟩) ≅ (toSheafColours Y).obj N))

include star hW₁ hW hD in
/-- On the chains that lose the degree `d` the half-twisted crystal of `N` is that of its part of
degree `d`. -/
theorem nonempty_rootedCrystals_losesDegree_iso : Nonempty
    ((crystalPullback ((losesDegreeι L' e W d).comp
        ((inducedFibre i _).comp (curveToDisc hL hG e)))).obj
      ((rootedCrystals hH 𝒜 F hasOneLabel_discOperation hL startEnd).obj N) ≅
    (crystalPullback ((losesDegreeι L' e W d).comp (curveToDisc hL' hG' e))).obj
      ((rootedCrystals hH' 𝒜 F' hasOneLabel_discOperation hL' startEnd).obj D)) := by
  obtain ⟨j⟩ := star
  obtain ⟨r⟩ := hD.nonempty_iso
  obtain ⟨t⟩ := nonempty_rootedCrystals_iso_of_hasDegree hH' 𝒜 F' hx hL' hasOneLabel_discOperation
    (a := (0 : Fin 1)) rfl rfl startEnd ((losesDegreeι L' e W d).comp (curveToDisc hL' hG' e))
    (hasDegree_pointLoops_of_losesDegree hH' 𝒜 F' hx hL' hG' e hW₁ hW)
    (N := (crystalPullback (T' := loopPrestack k H' (Fin 2)) (T := loopPrestack k H (Fin 2))
      (LoopChain.induce π (Fin 2))).obj N) (N' := D)
    (eqToIso (Functor.congr_obj (crystalPullback_comp _ _) N).symm ≪≫ r.symm)
  exact ⟨eqToIso (Functor.congr_obj (crystalPullback_comp (losesDegreeι L' e W d)
      ((inducedFibre i _).comp (curveToDisc hL hG e))) _) ≪≫
    (crystalPullback (losesDegreeι L' e W d)).mapIso (j.app N) ≪≫
      eqToIso (Functor.congr_obj (crystalPullback_comp (losesDegreeι L' e W d)
        (curveToDisc hL' hG' e)) _).symm ≪≫ t⟩

include star h h' hW₁ hW hD hN hJ in
/-- **On chains of bundles of a Levi subgroup that lose the degree `d`** the kernel of `G` is that
of `M`, shifted. -/
theorem pullbackClass_losesDegree :
    pullbackClass (deRhamMap ((losesDegreeι L' e W d).comp (inducedFibre i _)))
        (sheafClass (labelsChainSheaf hG e hv₀)) *
          pullbackClass (Prestack.toPoint _) (toSkeleton (J.obj ⟨d⟩)) =
      pullbackClass (deRhamMap (losesDegreeι L' e W d))
        (sheafClass (labelsChainSheaf hG' e hv₀')) :=
  pullbackClass_comp_mul_eq _ _
    ((sheafClass_labelsChainSheaf_eq_disc hL hG e hv₀).trans (congrArg _ h))
    ((sheafClass_labelsChainSheaf_eq_disc hL' hG' e hv₀').trans (congrArg _ (h'.trans
      (congrArg _ (sheafClass_rootedCrystals_of_isShift hH' 𝒜 F' hL' hasOneLabel_identity startEnd
        hN hJ)))))
    (pullbackClass_inducedFibre_stepPoint i hL hL' hG hG' e l)
    (nonempty_rootedCrystals_losesDegree_iso hH hH' i hL hL' hG hG' e star hx hW₁ hW hD)

end Kernels

end MainEquivalence
