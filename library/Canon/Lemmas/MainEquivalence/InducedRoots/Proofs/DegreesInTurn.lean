import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.UnipotentCharacters
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingKernelPairs
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SatakeColours
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SheafDegrees
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelsOfSheaves

/-!
# Colours in turn with given degrees

Let comparisons of two colours be isomorphisms on the chains that lose given degrees.  If the
kernels of the colours of the Levi subgroup live on these chains and those of the group have poles
of at most these orders, then the comparison of the product of the colours is an isomorphism on the
chains that lose the sum of the degrees.

## Main result

* `MainEquivalence.isIsoLosing_of_degrees`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory HopfAlgebra DerivedGeometry FDComod
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory SSet SatakeTheory Opposite
  SatakeTheory.MainEquivalence SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.ModuleFibre
  SatakeTheory.CoarseFunctor LanglandsStatement.HeckeActionOperad
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.Prestack (toPoint point isStableCategory_qcoh)
open SatakeTheory.Parabolic (fixedIdeal innerAction)
open LanglandsTheory.RanTuples (Labels)

namespace MainEquivalence

variable {k H H' Λ A A' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [CommRing A] [HopfAlgebra k A]
  [CommRing A'] [HopfAlgebra k A'] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H) (hH' : IsReductive k H')
  -- the Levi subgroup
  {P : Pinning k H Λ} {P' : Pinning k H' Λ} {l : Λ →+ ℤ} (hl : P.IsDominant l) {π : H →ₐc[k] H'}
  (hπ : Function.Surjective π) (hker : RingHom.ker π = fixedIdeal (innerAction P.torus) l)
  (hP : P'.torus.comp π = P.torus) (hpos : P'.positiveRoots = {α ∈ P.positiveRoots | l α = 0})
  -- the Satake functors
  {Pd : Pinning k A (Module.Dual ℤ Λ)} {Pd' : Pinning k A' (Module.Dual ℤ Λ)} {BG BM : Prestack k}
  {η : classifyingPoints k A ⟶ BG.obj} {η' : classifyingPoints k A' ⟶ BM.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  (hS' : IsSatakeMap P'.toBorelTorus Pd'.toBorelTorus η' S')
  -- the lines
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {χ : RatioFamily.{u, u + 1} L} {χ' : RatioFamily.{u, u + 1} L'} {hχ : IsDetRatio χ}
  {hχ' : IsDetRatio χ'} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hG' : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hL' : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H') (X := X))))
  (hF : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hF' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ'))
  (z : RepresentationsAlone hχ S) (z' : RepresentationsAlone hχ' S')
  -- the degree of a chain
  {W : FDComod.{u, u} k H'} (hW : Module.finrank k W = 1)
  (hW' : FDComod.weightSpace P'.torus W (P.twoRho - P'.twoRho) = ⊤)

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {K : SheafColours (indexFunctor (representationFamily.proj X BG)) (colourPullbacks hm)
    (labelledSpreads X BG) (firstLabels X BG) (secondLabels X BG)}
  (hK : K = (representationReading X BG hm).sheafColours rfl)
  {K' : SheafColours (indexFunctor (representationFamily.proj X BM)) (colourPullbacks hm)
    (labelledSpreads X BM) (firstLabels X BM) (secondLabels X BM)}
  (hK' : K' = (representationReading X BM hm).sheafColours rfl) {n r t : ℕ}
  {M' : sheafColours (spreadPrestack X BM (Labels.{u} n))}
  {N' : sheafColours (spreadPrestack X BM (Labels.{u} r))}
  {M : sheafColours (spreadPrestack X BG (Labels.{u} n))}
  {N : sheafColours (spreadPrestack X BG (Labels.{u} r))} {ν₁ : Fin (n + 1) → ℤ}
  {ν₂ : Fin (r + 1) → ℤ} {v w : ℤ} (hv : ∑ i, ν₁ i = v) (hw : ∑ i, ν₂ i = w)
  (hM' : HasLosses hG' hS'.1.choose M' W v) (hN' : HasLosses hG' hS'.1.choose N' W w)
  (hM : HasSheafPoles hG hS.1.choose M P (P.twoRho - P'.twoRho) ν₁)
  (hN : HasSheafPoles hG hS.1.choose N P (P.twoRho - P'.twoRho) ν₂)

include hH hH' hl hπ hker hP hpos hW hW' hK hK' hv hw hM' hN' hM hN in
/-- **Comparisons of two colours in turn** are isomorphisms on the chains that lose the sum of the
degrees. -/
theorem isIsoLosing_of_degrees {q : Fin (n + r + 1 + 1) → Fin (t + 1)} {hq : Function.Surjective q}
    {T₁ A₁ B₁ J₁ T₂ A₂ B₂ J₂} (hA₁ : (K'.colour ⟨n, Fin.elim0⟩).obj M' = A₁)
    (hA₂ : (K.colour ⟨n, Fin.elim0⟩).obj M = A₂) (hB₁ : (K'.colour ⟨r, Fin.elim0⟩).obj N' = B₁)
    (hB₂ : (K.colour ⟨r, Fin.elim0⟩).obj N = B₂)
    {p : ColourComparison (z'.readings (sourceSatakeReadings i hS'.1 hG hG' hL' hF'))
      (z.readings (inducedSatakeReadings i hS.1 hG hG' hL hF)) T₁ T₂}
    {κ : ColourComparison (z'.readings (sourceSatakeReadings i hS'.1 hG hG' hL' hF'))
      (z.readings (inducedSatakeReadings i hS.1 hG hG' hL hF)) A₁ A₂}
    {ν : ColourComparison (z'.readings (sourceSatakeReadings i hS'.1 hG hG' hL' hF'))
      (z.readings (inducedSatakeReadings i hS.1 hG hG' hL hF)) B₁ B₂}
    {δ : ColourComparison (z'.readings (sourceSatakeReadings i hS'.1 hG hG' hL' hF'))
      (z.readings (inducedSatakeReadings i hS.1 hG hG' hL hF)) J₁ J₂} {a₁ a₂ b₁ b₂}
    {j₁ : T₁ ⟶ J₁} {j₂ : T₂ ⟶ J₂} (h : p.Commutes κ a₁ a₂) (h' : p.Commutes ν b₁ b₂)
    (hδ : p.Commutes δ j₁ j₂)
    (ha₁ : (indexFunctor (representationFamily.proj X BM)).IsStronglyCocartesian (keepFirst n r) a₁)
    (ha₂ : (indexFunctor (representationFamily.proj X BG)).IsStronglyCocartesian (keepFirst n r) a₂)
    (hb₁ : (indexFunctor (representationFamily.proj X BM)).IsStronglyCocartesian
      (actFirstMap n r).points b₁)
    (hb₂ : (indexFunctor (representationFamily.proj X BG)).IsStronglyCocartesian
      (actFirstMap n r).points b₂)
    (hj₁ : (indexFunctor (representationFamily.proj X BM)).IsStronglyCocartesian (pairJoin q hq) j₁)
    (hj₂ : (indexFunctor (representationFamily.proj X BG)).IsStronglyCocartesian (pairJoin q hq) j₂)
    (hκ : κ.IsIsoLosing hG hG' W v) (hν : ν.IsIsoLosing hG hG' W w) {d : ℤ} (hd : v + w = d) :
    δ.IsIsoLosing hG hG' W d := by
  subst hA₁ hA₂ hB₁ hB₂ hd
  refine (exists_simple_coact_eq hH hH' hl hπ hker hP hpos hW hW').elim fun V hV =>
    hV.elim fun v₀ hv₀ => hv₀.elim fun ξ hξ => ?_
  let b := Module.finBasis k V
  refine (exists_isActionKernel hS'.1.choose hG' (q ∘ leftLabel n r) hL').elim fun 𝒦₁' h₁' => ?_
  refine (exists_isActionKernel hS'.1.choose hG' (q ∘ rightLabel n r) hL').elim fun 𝒦₂' h₂' => ?_
  refine (exists_isActionKernel hS.1.choose hG (q ∘ leftLabel n r) hL).elim fun 𝒦₁ h₁ => ?_
  refine (exists_isActionKernel hS.1.choose hG (q ∘ rightLabel n r) hL).elim fun 𝒦₂ h₂ => ?_
  have hT₁ : (indexFunctor (representationFamily.proj X BM)).obj T₁ = (pairObject n r).points :=
    @IsHomLift.domain_eq _ _ _ _ _ _ _ _ _ _ _ ha₁.toIsHomLift
  have hT₂ : (indexFunctor (representationFamily.proj X BG)).obj T₂ = (pairObject n r).points :=
    @IsHomLift.domain_eq _ _ _ _ _ _ _ _ _ _ _ ha₂.toIsHomLift
  have hJ₁ : (indexFunctor (representationFamily.proj X BM)).obj J₁ = (heckeObject t).points :=
    @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ _ hj₁.toIsHomLift
  have hJ₂ : (indexFunctor (representationFamily.proj X BG)).obj J₂ = (heckeObject t).points :=
    @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ _ hj₂.toIsHomLift
  exact ColourComparison.isIsoLosing_of_turn hG hG'
    (ColourReadings.isRead_sourceSatakeReadings i hS'.1 hG hG' hL' hF' hH' z')
    (ColourReadings.isRead_inducedSatakeReadings i hS.1 hG hG' hL hF hH z)
    h h' hδ ha₁ ha₂ hb₁ hb₂ hκ hν
    (isUniversalLosing_source hH hH' hπ i hS'.1 hG hG' hL' hF' hK' q hq hW z'
      (h₁'.isActionKernelClass hL' M') (h₂'.isActionKernelClass hL' N')
      (fun x hx hx' => by_contra fun hf => hx (hM' h₁' hx' hf))
      (fun x hx hx' => by_contra fun hf => hx (hN' h₂' hx' hf)) ha₁ hb₁ hj₁ hT₁ hJ₁)
    (isUniversalLosing_induced hH hH' hπ i hS.1 hG hG' hL hF hK q hq hW hl hker hpos hξ.2.2.1
      hξ.2.2.2.1 hξ.2.2.2.2.1 hξ.2.2.2.2.2.1 hξ.2.2.2.2.2.2 b z (h₁.isActionKernelClass hL M)
      (h₂.isActionKernelClass hL N) hv hw (hM h₁ hξ.1 hξ.2.1 b) (hN h₂ hξ.1 hξ.2.1 b) ha₂ hb₂ hj₂
        hT₂ hJ₂)

end MainEquivalence

end
