import Canon.Lemmas.MainEquivalence.HighestParts.IrreducibleLabels
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.DualPartSheaves
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedLabels
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.DegreesInTurn

/-!
# Irreducible labels in turn

The dual values at an irreducible label are the sheaves of irreducible representations, for a
reductive group and for its Levi subgroup.  So let comparisons of the colours of an irreducible
label and of a word of such labels be isomorphisms on the chains that lose their degrees.  Then the
comparison of the product of these colours is an isomorphism on the chains that lose the sum of the
degrees.

## Main results

* `MainEquivalence.IsIrreducibleLabel.exists_dualValues`
* `MainEquivalence.isIsoLosing_of_irreducible`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory HopfAlgebra DerivedGeometry FDComod
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory SSet SatakeTheory Opposite
  SatakeTheory.MainEquivalence SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.ModuleFibre
  SatakeTheory.CoarseFunctor LanglandsStatement.HeckeActionOperad
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.Prestack (toPoint point)
open SatakeTheory.Parabolic (fixedIdeal innerAction)

namespace MainEquivalence

variable {k H H' Λ A A' Q : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)]
  [CommRing A'] [HopfAlgebra k A'] [CommRing Q] [HopfAlgebra k Q]
  -- the dual group of the Levi subgroup
  (hA : IsReductive k A) {T : BorelTorus k A (Module.Dual ℤ Λ)} {Pd : Pinning k A (Module.Dual ℤ Λ)}
  {Pd' : Pinning k A' (Module.Dual ℤ Λ)} {l : Module.Dual ℤ Λ →+ ℤ} (hl : T.IsDominant l)
  {π : A →ₐc[k] Q} {ι : Q →ₐc[k] A'} {ρ : A' →ₐc[k] Q} {ζ : A' →ₐc[k] AddMonoidAlgebra k ℤ}
  (hD : IsLeviDatum T.torus l π ι ρ ζ)
  (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π))
  (hT : Pd'.torus.comp (ι.comp π) = T.torus)
  (hpos : Pd'.positiveRoots = {α ∈ T.positiveRoots | l α = 0})
  (hPd : Pd.torus = T.torus) (hPdl : Pd.IsDominant (-l))
  (hPd' : Pd'.positiveRoots ⊆ Pd.positiveRoots) {BG BM : Prestack k}
  {η : classifyingPoints k A ⟶ BG.obj} {η' : classifyingPoints k A' ⟶ BM.obj}
  -- the dual sheaves
  {G : _} (hR : IsRealisation η G) {G' : _} (hR' : IsRealisation η' G')
  {V : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    T.torus)).FullSubcategoryᵒᵖ ⥤ sheafColours BG}
  (hV : AreDual (((levelRepresentations _).ι ⋙ corestrict (graphHom (.id k A) 1).toCoalgHom) ⋙
    hR.sheaves) V)
  {V' : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    T.torus)).FullSubcategoryᵒᵖ ⥤ sheafColours BM} (hV' : AreDual (D.functor ⋙ hR'.sheaves) V')

include hA hl hD hT hpos hPd hPdl hPd' hV hV' in
omit [Algebra.FiniteType k H] in
/-- **The dual values at an irreducible label** are the sheaves of irreducible representations. -/
theorem IsIrreducibleLabel.exists_dualValues {ξ : Λ} (hξ : ∀ ν : Module.Dual ℤ Λ, ν ξ = -l ν)
    {d : ℕ} {p : (levelRepresentations
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)).FullSubcategory}
    (hp : IsIrreducibleLabel d p) :
    (∃ U ν, Simple U ∧ Pd.IsHighestWeight U ν ∧ ν ξ ≤ d ∧
        Nonempty (V.obj (op p) ≅ hR.sheaves.obj U)) ∧
      ∃ U, Nonempty (V'.obj (op p) ≅ hR'.sheaves.obj U) ∧
        ((∃ ν, Simple U ∧ Pd'.IsHighestWeight U ν ∧ ν ξ = d) ∨ Subsingleton U) := by
  obtain ⟨U, hU, ⟨i⟩⟩ := hp
  obtain ⟨V₀, V₀', ν, h₀, hν, ⟨a⟩, ⟨a'⟩, h⟩ :=
    exists_dualValues_iso hA hl hD D hT hpos hPd hPdl hPd' hR hR' hV hV' U hU
  refine ⟨⟨V₀, ν, h₀, hν, (hξ ν).trans_le (h.elim (fun h => h.1.le) fun h => h.1.le),
    ⟨V.mapIso i.op ≪≫ a⟩⟩, V₀', ⟨V'.mapIso i.op ≪≫ a'⟩, ?_⟩
  exact h.imp (fun h => ⟨ν, h.2.1, h.2.2, (hξ ν).trans h.1⟩) fun h => h.2

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : IsReductive k H) (hH' : IsReductive k H')
  -- the Levi subgroup
  {P : Pinning k H Λ} {P' : Pinning k H' Λ} {μ : Λ →+ ℤ} (hμ : P.IsDominant μ) {p : H →ₐc[k] H'}
  (hp₀ : Function.Surjective p) (hker : RingHom.ker p = fixedIdeal (innerAction P.torus) μ)
  (hPt : P'.torus.comp p = P.torus) (hPp : P'.positiveRoots = {α ∈ P.positiveRoots | μ α = 0})
  (hlρ : ∀ ν : Module.Dual ℤ Λ, ν (P.twoRho - P'.twoRho) = -l ν)
  (hdual : P.IsDual Pd) (hdual' : P'.IsDual Pd') (hA' : IsReductive k A')
  [Algebra.FiniteType k A'] [ConnectedSpace (PrimeSpectrum A')]
  (hη : IsClassifyingStack k A η) (hη' : IsClassifyingStack k A' η')
  -- the Satake functors
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  (hS' : IsSatakeMap P'.toBorelTorus Pd'.toBorelTorus η' S')
  -- the lines
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X p)))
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
  -- the shifts
  {J : Discrete ℕ ⥤ sheafColours (point k)} (hJ : ∀ n, ∃ E, Nonempty (E ⊗ J.obj n ≅ 𝟙_ _))
  (hJ' : ∀ (Y : Prestack k) (n : ℕ) (M N : Prestack.qcohHo.obj (op Y)),
    IsShift (Prestack.QCoh Y : SSet.{u + 1}) n M.as.as N.as.as →
      Nonempty ((toSheafColours Y).obj M ⊗ (colourPullback (toPoint Y)).obj (J.obj ⟨n⟩) ≅
        (toSheafColours Y).obj N))
  [V.Braided] [V'.Braided]
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {K : SheafColours (indexFunctor (representationFamily.proj X BG)) (colourPullbacks hm)
    (labelledSpreads X BG) (firstLabels X BG) (secondLabels X BG)}
  (hK : K = (representationReading X BG hm).sheafColours rfl)
  {K' : SheafColours (indexFunctor (representationFamily.proj X BM)) (colourPullbacks hm)
    (labelledSpreads X BM) (firstLabels X BM) (secondLabels X BM)}
  (hK' : K' = (representationReading X BM hm).sheafColours rfl)

include hA hl hD hT hpos hPd hPdl hPd' hV hV' hH hH' hμ hp₀ hker hPt hPp hlρ hdual hdual' hA' hη hη'
  hW hW' hJ hJ' hK hK' in
/-- **An irreducible label beside a word of such labels**: if their comparisons are isomorphisms on
the chains that lose their degrees, then that of the product is one on the chains that lose the sum
of the degrees. -/
theorem isIsoLosing_of_irreducible {x : point k ⟶ schemeDeRham X}
    {U : (levelRepresentations
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)).FullSubcategory} {d : ℕ}
    (hU : IsIrreducibleLabel d U) {a : LabelWord x _} {e : Fin (a.length + 1) → ℕ}
    (h₀ : IsIrreducibleLabel (e 0) a.labels.1)
    (he : ∀ j, IsIrreducibleLabel (e j.succ) (a.labels.2 j)) {w : ℕ} (hw : ∑ j, e j = w) {t : ℕ}
    {q : Fin (0 + a.length + 1 + 1) → Fin (t + 1)} {hq : Function.Surjective q} {T₁ J₁ T₂ J₂}
    {c : ColourComparison (z'.readings (sourceSatakeReadings i hS'.1 hG hG' hL' hF'))
      (z.readings (inducedSatakeReadings i hS.1 hG hG' hL hF)) T₁ T₂}
    {κ : ColourComparison (z'.readings (sourceSatakeReadings i hS'.1 hG hG' hL' hF'))
      (z.readings (inducedSatakeReadings i hS.1 hG hG' hL hF))
        ((LabelWord.pointColours V' K').obj (op U))
        ((LabelWord.pointColoursWith V K (J.obj ⟨d⟩)).obj (op U))}
    {ν : ColourComparison (z'.readings (sourceSatakeReadings i hS'.1 hG hG' hL' hF'))
      (z.readings (inducedSatakeReadings i hS.1 hG hG' hL hF))
        ((LabelWord.colours K' V').obj (op (a : Paths (LabelWord x _))))
        ((LabelWord.coloursWith V K (J.obj ⟨w⟩)).obj (op (a : Paths (LabelWord x _))))}
    {δ : ColourComparison (z'.readings (sourceSatakeReadings i hS'.1 hG hG' hL' hF'))
      (z.readings (inducedSatakeReadings i hS.1 hG hG' hL hF)) J₁ J₂} {a₁ a₂ b₁ b₂}
    {j₁ : T₁ ⟶ J₁} {j₂ : T₂ ⟶ J₂} (h : c.Commutes κ a₁ a₂) (h' : c.Commutes ν b₁ b₂)
    (hδ : c.Commutes δ j₁ j₂)
    (ha₁ : (indexFunctor (representationFamily.proj X BM)).IsStronglyCocartesian
      (keepFirst 0 a.length) a₁)
    (ha₂ : (indexFunctor (representationFamily.proj X BG)).IsStronglyCocartesian
      (keepFirst 0 a.length) a₂)
    (hb₁ : (indexFunctor (representationFamily.proj X BM)).IsStronglyCocartesian
      (actFirstMap 0 a.length).points b₁)
    (hb₂ : (indexFunctor (representationFamily.proj X BG)).IsStronglyCocartesian
      (actFirstMap 0 a.length).points b₂)
    (hj₁ : (indexFunctor (representationFamily.proj X BM)).IsStronglyCocartesian (pairJoin q hq) j₁)
    (hj₂ : (indexFunctor (representationFamily.proj X BG)).IsStronglyCocartesian (pairJoin q hq) j₂)
    (hκ : κ.IsIsoLosing hG hG' W d) (hν : ν.IsIsoLosing hG hG' W w) :
    δ.IsIsoLosing hG hG' W (w + d : ℕ) := by
  have hv {d : ℕ} {p} (hp : IsIrreducibleLabel d p) :=
    hp.exists_dualValues hA hl hD D hT hpos hPd hPdl hPd' hR hR' hV hV' hlρ
  have hw' : ∑ j, (e j : ℤ) = w := by rw [← hw, Nat.cast_sum]
  have e₁ : HasSheafPoles hG hS.1.choose (LabelWord.withFactor (J.obj ⟨d⟩)
      (LabelWord.pointValue V U)) P (P.twoRho - P'.twoRho) fun _ => d :=
    HasSheafPoles.withFactor hH hS hJ hJ' (hasSheafPoles_value hH hS hA hdual hη hL hR (hv hU).1) d
  have e₂ : HasSheafPoles hG hS.1.choose (LabelWord.withFactor (J.obj ⟨w⟩) (a.colour V))
      P (P.twoRho - P'.twoRho) fun j => e j :=
    HasSheafPoles.withFactor hH hS hJ hJ' (a.hasSheafPoles_colour hH hS hA hdual hη hL hR (hv h₀).1
      fun j => (hv (he j)).1) w
  have e₃ : HasLosses hG' hS'.1.choose (LabelWord.pointValue V' U) W d :=
    hasLosses_value hH' hS' hA' hdual' hη' hL' hR' hW hW' (hv hU).2
  have e₄ : HasLosses hG' hS'.1.choose (a.colour V') W w :=
    (congrArg (HasLosses hG' hS'.1.choose (a.colour V') W) hw').mp
      (a.hasLosses_colour hH' hS' hA' hdual' hη' hL' hR' hW hW' (hv h₀).2 fun j => (hv (he j)).2)
  have r₁ : (K'.colour ⟨0, Fin.elim0⟩).obj (LabelWord.pointValue V' U) =
    (LabelWord.pointColours V' K').obj (op U) := rfl
  have r₂ : (K.colour ⟨0, Fin.elim0⟩).obj (LabelWord.withFactor (J.obj ⟨d⟩)
      (LabelWord.pointValue V U)) = (LabelWord.pointColoursWith V K (J.obj ⟨d⟩)).obj (op U) := rfl
  have r₃ : (K'.colour ⟨a.length, Fin.elim0⟩).obj (a.colour V') =
    (LabelWord.colours K' V').obj (op (a : Paths (LabelWord x _))) := rfl
  have r₄ : (K.colour ⟨a.length, Fin.elim0⟩).obj (LabelWord.withFactor (J.obj ⟨w⟩) (a.colour V)) =
    (LabelWord.coloursWith V K (J.obj ⟨w⟩)).obj (op (a : Paths (LabelWord x _))) := rfl
  exact fun {_} => isIsoLosing_of_degrees hH hH' hμ hp₀ hker hPt hPp hS hS' i hG hG' hL hL' hF hF' z
    z' hW hW' hK hK' (Fin.sum_univ_one _) hw' e₃ e₄ e₁ e₂ r₁ r₂ r₃ r₄ h h' hδ ha₁ ha₂ hb₁ hb₂ hj₁
      hj₂ hκ hν ((add_comm _ _).trans (Nat.cast_add w d).symm)

end MainEquivalence

end
