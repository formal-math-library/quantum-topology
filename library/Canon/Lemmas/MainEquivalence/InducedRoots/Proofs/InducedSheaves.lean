import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.CrystalMaps
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ComparedSheaves
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TransferredMaps
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordsOnSystems

/-!
# Sheaves of words for two groups

For a map of groups `M → G`, words of labels act on the half-twisted crystals for `G` and for `M`.
Comparisons of the colours of the words give comparisons of the sheaves of their values.  Over an
open part of the bundles for `M` where these are isomorphisms they give natural bijections of the
maps from words.

## Main results

* `SatakeTheory.MainEquivalence.CrystalWords.exists_moduleComparisons`: comparisons of crystals.
* `SatakeTheory.MainEquivalence.CrystalWords.exists_isoAlong`: bijections of the maps from words.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands HopfAlgebra
  InfinityCat LanglandsStatement LanglandsTheory LanglandsSpectral SatakeTheory.ModuleFibre
  SatakeTheory.CoarseFunctor MonoidalCategory
open DerivedGeometry.Prestack (point)
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPointsι)
open MainEquivalence (bundlesOver LabelWord)
open MainEquivalence.LabelWord (ComparedWords ComparedValues)
open MainEquivalence.LeviTwist (halfTwistedAlong rootTwistAlong)
open SatakeTheory.Tori (bunHopfMap)

namespace SatakeTheory.MainEquivalence.CrystalWords

attribute [local instance] quasicategory_dgAlgebra Tori.flat_hopfGroup
  Tori.locallyOfFinitePresentation_hopfGroup

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] {π : H →ₐc[k] H'}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {hH : IsReductive k H} {hH' : IsReductive k H'}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} {BG BM : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hS' : PreservesValuesAndColimits (representationFamily.proj X BM)
    (automorphicFamily.proj k H' X) S'}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))}
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X)))}
  {hL' : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H') (X := X)))}
  {hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)}
  {hA' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ')}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  [BraidedCategory 𝒱] {V : 𝒱ᵒᵖ ⥤ sheafColours BG} [V.Braided] {V' : 𝒱ᵒᵖ ⥤ sheafColours BM}
  [V'.Braided] {U : 𝒱} {W : HoHalfTwisted L ⥤ HoHalfTwisted L}
  {W' : HoHalfTwisted L' ⥤ HoHalfTwisted L'}
  (A : CrystalWords hS hG x V U W (satakeRead hH (isCoCartesianFamily_moduleFamilyProj k) hS))
  (A' : CrystalWords hS' hM x V' U W'
    (satakeRead hH' (isCoCartesianFamily_moduleFamilyProj k) hS'))

/-- **Natural comparisons of crystals** at the point of the words. -/
theorem exists_moduleComparisons {N : HoHalfTwisted L ⥤ HoHalfTwisted L}
    {G : HoHalfTwisted L ⥤ HoHalfTwisted L'}
    (e : G ≅ N ⋙ StableHomotopy.map _ _ (halfTwistedAlong (bunHopfMap X π) i))
    (l : CrystalMaps i hH hH' hS hS' hG hM hL hL' hA hA')
    (hl : ∀ {n x₁ x₂ B A} (e₁ : BundleRead.IsoModule _ _ B x₁) (e₂ : BundleRead.IsoModule _ _ A x₂),
      Function.Bijective fun δ => l.hom (n := n) δ e₁ e₂)
    (hl' : ∀ {s x₁ x₂ B A} {δ : Comparison _ _ moduleOutputs x₁ x₂}
      (e₁ : BundleRead.IsoModule _ _ B x₁) (e₂ : BundleRead.IsoModule _ _ A x₂)
        (_ : IsIso (l.hom (n := s) δ e₁ e₂)) (h h'),
          IsIso (δ.app (ρ := Operation.identity _ (ModuleOperation.modulePosition
            (HeckeActionOperad.moduleObject.{u + 1} s))) rfl (RootTuple.output _) h h')) :
    ∃ ε : ∀ T, Comparison (sourceSatakeReadings i hS' hG hM hL' hA')
        (inducedSatakeReadings i hS hG hM hL hA) moduleOutputs
          ((A'.embedding.functor ⋙ labelledModules hS' hM 1).obj (G.obj T))
          (((N ⋙ A.embedding.functor) ⋙ labelledModules hS hG 1).obj T),
      (∀ {S T} (f : S ⟶ T), (ε S).Commutes (ε T)
        ((A'.embedding.functor ⋙ labelledModules hS' hM 1).map (G.map f))
          (((N ⋙ A.embedding.functor) ⋙ labelledModules hS hG 1).map f)) ∧
      (∀ {S T} (d : Comparison (sourceSatakeReadings i hS' hG hM hL' hA')
        (inducedSatakeReadings i hS hG hM hL hA) moduleOutputs
          ((A'.embedding.functor ⋙ labelledModules hS' hM 1).obj S)
          (((N ⋙ A.embedding.functor) ⋙ labelledModules hS hG 1).obj T)), ∃! f : S ⟶ G.obj T,
            d.Commutes (ε T) ((A'.embedding.functor ⋙ labelledModules hS' hM 1).map f) (𝟙 _)) ∧
      ∀ T h h', IsIso ((ε T).app (ρ := Operation.identity _ (ModuleOperation.modulePosition
        (HeckeActionOperad.moduleObject.{u + 1} 1))) rfl (RootTuple.output _) h h') :=
  have hz : A.tuple = A'.tuple := hom_ext_entryPoint fun j =>
    (A.tuple_comp ⟨j⟩).trans (A'.tuple_comp ⟨j⟩).symm
  have := A'.full_faithful.1
  have := A'.full_faithful.2
  (A.embedding.nonempty_induced_iso i A'.embedding hz e).elim fun j =>
    (l.exists_moduleComparisons (pull_relabel_inducedBundles i _) hl
      (labelledModules_comp_fromPlain hH' hS' hM 1) (labelledModules_comp_fromPlain hH hS hG 1)
        (isHomLift_labelledModules hS' hM) (isHomLift_labelledModules hS hG) j).imp fun _ h =>
          ⟨h.1, h.2.1, fun T =>
            let e₁ := BundleRead.IsoModule.ofEq (N := labelledModules hS' hM 1)
              (T := satakeRead hH' (isCoCartesianFamily_moduleFamilyProj k) hS')
              (labelledModules_comp_fromPlain hH' hS' hM 1) (A'.embedding.functor.obj (G.obj T))
            let e₂ := BundleRead.IsoModule.ofEq (N := labelledModules hS hG 1)
              (T := satakeRead hH (isCoCartesianFamily_moduleFamilyProj k) hS)
              (labelledModules_comp_fromPlain hH hS hG 1) ((N ⋙ A.embedding.functor).obj T)
            hl' e₁ e₂ (h.2.2 T e₁ e₂)⟩

variable {z : RepresentationsAlone hχ S} {z' : RepresentationsAlone hχ' S'}
  {J : Discrete ℕ ⥤ sheafColours (point k)} [J.Monoidal] {m : ℕ} {𝒟 : ℕ → LabelWord x 𝒱 → Prop}
  (κ : ComparedWords (z'.readings (sourceSatakeReadings i hS' hG hM hL' hA'))
    (z.readings (inducedSatakeReadings i hS hG hM hL hA)) (representationColours X BM)
      (representationColours X BG) V' V J 𝒟 U m)
  {N : ℕ → HoHalfTwisted L ⥤ HoHalfTwisted L}
  (B : A.words.ValuesWith J m fun w => N w ⋙ A.embedding.functor ⋙ labelledModules hS hG 1)
  {G : ℕ → HoHalfTwisted L ⥤ HoHalfTwisted L'}
  (e : ∀ w, G w ≅ N w ⋙ StableHomotopy.map _ _ (halfTwistedAlong (bunHopfMap X π) i))

include e

/-- **Comparisons of the values of words** and of their sheaves. -/
theorem exists_along :
    ∃ (ε : ∀ w T, Comparison (sourceSatakeReadings i hS' hG hM hL' hA')
        (inducedSatakeReadings i hS hG hM hL hA) moduleOutputs
          ((A'.embedding.functor ⋙ labelledModules hS' hM 1).obj ((G w).obj T))
          ((N w ⋙ A.embedding.functor ⋙ labelledModules hS hG 1).obj T))
      (τ : ∀ w, G (w + m) ⋙ W' ⟶ W ⋙ G w) (c : ComparedValues κ A'.words B ε τ),
      (∀ w T h h', IsIso ((ε w T).app (ρ := Operation.identity _ (ModuleOperation.modulePosition
        (HeckeActionOperad.moduleObject.{u + 1} 1))) rfl (RootTuple.output _) h h')) ∧
      ∀ {E : ℕ → LabelWord x 𝒱 → Prop} (hE : ∀ {d a}, E d a → 𝒟 (m * d) a),
        ∃ r : BundleRead.WordModules.Along A.modules A'.modules (splitProd X (squareRootGerbe L))
          (splitProd X (squareRootGerbe L'))
            (deRhamMap_timesMap_base (rootTwistAlong (bunHopfMap X π) i))
              (deRhamMap_timesMap_tuple (rootTwistAlong (bunHopfMap X π) i)) (fun d => G (m * d))
                (fun d => τ (m * d)) E,
          ∀ {O : ObjectProperty (bunStack X (hopfGroup k H')).obj}
            (hO : (bunStack X _).IsOpenPart O) {d a} (h : E d a) (T)
            (_ : ∀ h₁ h₂, IsIso ((restrictImaged (bundlesOver i hG hM
              (mapOperation (colourAction.{u + 1} a.length id)) hO)).map ((c.app (hE h) T).app
                (ρ := Operation.identity _ (ModuleOperation.modulePosition
                  (HeckeActionOperad.moduleObject.{u + 1} (a.length + 1)))) rfl
                    (RootTuple.output _) h₁ h₂))),
            IsIso ((colourPullback (deRhamMap (timesMap (squareRootGerbeMap
              (restrictPointsι _ O hO.of_hom) (.refl _)) (pointsStack X (ULift.{u} (Fin
                (a.length + 1))))))).map (r.app h T)) := by
  refine (exists_crystalMaps i hH hH' hS hS' hG hM hL hL' hA hA').elim fun l hl => ?_
  choose ε h₁ h₂ h₃ using fun w => exists_moduleComparisons i A A' (e w) l hl.1 hl.2.1
  refine (A.toPointWords.exists_comparedValues i hH hH' A'.toPointWords κ B h₁ h₂).elim fun τ hc =>
    hc.elim fun c => ⟨ε, τ, c, h₃, fun {E} hE => ?_⟩
  refine (l.exists_along c
    (BundleRead.WordModules.readsValues A'.words.step A'.isHomLift_iso A'.map_iso A'.step_iso)
    (BundleRead.WordModules.readsValues A.words.step A.isHomLift_iso A.map_iso A.step_iso)
    (splitProd X (squareRootGerbe L')) (splitProd X (squareRootGerbe L))
    (deRhamMap_timesMap_base (rootTwistAlong (bunHopfMap X π) i))
    (deRhamMap_timesMap_tuple (rootTwistAlong (bunHopfMap X π) i)) hE).elim fun r hr =>
      ⟨r, fun {O} hO {d a} h T hc => ?_⟩
  exact (congrArg (fun f => IsIso ((colourPullback (deRhamMap (timesMap (squareRootGerbeMap
    (restrictPointsι _ O hO.of_hom) (.refl _)) (pointsStack X (ULift.{u} (Fin
      (a.length + 1))))))).map f)) (hr h T)).mpr (hl.2.2 id _ _ hO hc)

/-- **Natural bijections of the maps from words** over an open part of the bundles where the
comparisons of the values are isomorphisms. -/
theorem exists_isoAlong :
    ∃ (ε : ∀ w T, Comparison (sourceSatakeReadings i hS' hG hM hL' hA')
        (inducedSatakeReadings i hS hG hM hL hA) moduleOutputs
          ((A'.embedding.functor ⋙ labelledModules hS' hM 1).obj ((G w).obj T))
          ((N w ⋙ A.embedding.functor ⋙ labelledModules hS hG 1).obj T))
      (τ : ∀ w, G (w + m) ⋙ W' ⟶ W ⋙ G w) (c : ComparedValues κ A'.words B ε τ),
      (∀ w T h h', IsIso ((ε w T).app (ρ := Operation.identity _ (ModuleOperation.modulePosition
        (HeckeActionOperad.moduleObject.{u + 1} 1))) rfl (RootTuple.output _) h h')) ∧
      ∀ {E : ℕ → LabelWord x 𝒱 → Prop} (hE : ∀ {d a}, E d a → 𝒟 (m * d) a)
        {O : ObjectProperty (bunStack X (hopfGroup k H')).obj} (hO : (bunStack X _).IsOpenPart O)
        {𝒪 : ℕ → ObjectProperty (HoHalfTwisted L)}
        (_ : ∀ {d a} (h : E d a) {T}, 𝒪 d T → ∀ h₁ h₂, IsIso ((restrictImaged (bundlesOver i hG hM
          (mapOperation (colourAction.{u + 1} a.length id)) hO)).map ((c.app (hE h) T).app
            (ρ := Operation.identity _ (ModuleOperation.modulePosition
              (HeckeActionOperad.moduleObject.{u + 1} (a.length + 1)))) rfl
                (RootTuple.output _) h₁ h₂))) (M),
        Nonempty (WordMaps.IsoAlong ((A.modules.values (splitProd X (squareRootGerbe L))).maps
          (gerbePart L' hO ≫ deRhamMap (rootTwistAlong (bunHopfMap X π) i)) M)
            ((A'.modules.values (splitProd X (squareRootGerbe L'))).maps (gerbePart L' hO) M)
              (fun d => G (m * d)) (fun d => τ (m * d)) 𝒪 E) := by
  refine (exists_along i A A' κ B e).imp fun ε h => h.imp fun τ h => h.imp fun c h =>
    ⟨h.1, fun {E} hE {O} hO {𝒪} hC M => (h.2 hE).elim fun r hr => ?_⟩
  exact r.nonempty_isoAlong
    (splitProd X (squareRootGerbe (L'.pullback (restrictPointsι _ O hO.of_hom))))
    (deRhamMap_timesMap_base (squareRootGerbeMap (restrictPointsι _ O hO.of_hom) (.refl _)))
    (deRhamMap_timesMap_tuple (squareRootGerbeMap (restrictPointsι _ O hO.of_hom) (.refl _)))
    (fun h _ hT => hr hO h _ (hC h hT)) M

end SatakeTheory.MainEquivalence.CrystalWords

end
