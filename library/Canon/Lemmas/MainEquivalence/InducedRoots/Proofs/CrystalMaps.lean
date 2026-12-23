import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.CommutingBundles
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.CrystalComparisons
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.RelabelledBundles
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SatakeObjects

/-!
# Comparisons of half-twisted crystals are maps of sheaves

Half-twisted crystals for a group `M` and for a group `G` with a map `M → G` are compared at the
chains of `M`.  These comparisons are the maps from the crystals for `M` to the inverse images of
those for `G`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.CrystalMaps`: comparisons of crystals as maps of sheaves.
* `SatakeTheory.MainEquivalence.exists_crystalMaps`: they are all these maps.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands HopfAlgebra
  InfinityCat LanglandsStatement LanglandsTheory LanglandsSpectral SatakeTheory.ModuleFibre
  SatakeTheory.CoarseFunctor Limits InfinityCat.Operators
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPointsι)
open InfinityCat.SegalFibration (mapHo)
open MainEquivalence (bundlesOver)
open MainEquivalence.LeviTwist (rootTwistAlong)
open SatakeTheory.Tori (bunHopfMap)

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra Tori.flat_hopfGroup
  Tori.locallyOfFinitePresentation_hopfGroup

section Arrows

variable {A₁ A₂ C : Type*} [Category* A₁] [Category* A₂] [Category* C]

private theorem square_of_eq {F₁ : A₁ ⥤ C} {F₂ : A₂ ⥤ C} {x₁ y₁ : A₁} {x₂ y₂ : A₂} {p₁ : x₁ ⟶ y₁}
    {p₂ : x₂ ⟶ y₂} {c c' : F₁.obj x₁ ⟶ F₂.obj x₂} {d d' : F₁.obj y₁ ⟶ F₂.obj y₂} (hc : c = c')
    (hd : d = d') (h : F₁.map p₁ ≫ d' = c' ≫ F₂.map p₂) : F₁.map p₁ ≫ d = c ≫ F₂.map p₂ := by
  subst hc hd
  exact h

private theorem isHomLift_of_eq {p : A₁ ⥤ C} {R S : C} {f : R ⟶ S} {a b : A₁} {φ ψ : a ⟶ b}
    (e : φ = ψ) (h : p.IsHomLift f ψ) : p.IsHomLift f φ := by
  subst e
  exact h

private theorem heq_map_of_eq {N : A₁ ⥤ C} {a b : A₁} {φ ψ : a ⟶ b} (e : φ = ψ) {a' b' : C}
    {φ' ψ' : a' ⟶ b'} (e' : φ' = ψ') (h : ψ' ≍ N.map ψ) : φ' ≍ N.map φ := by
  subst e e'
  exact h

private theorem isIso_of_eq_comp {a b c d : C} {f : a ⟶ d} {i : a ≅ b} {s : b ⟶ c} {j : c ≅ d}
    (h : f = i.hom ≫ s ≫ j.hom) (hs : IsIso s) : IsIso f := by
  subst h
  infer_instance

private theorem isIso_map_of_eq_comp (V : C ⥤ A₁) {a b c d : C} {f : a ⟶ d} {i : a ≅ b} {s : b ⟶ c}
    {j : c ≅ d} (h : f = i.hom ≫ s ≫ j.hom) (hf : IsIso (V.map f)) : IsIso (V.map s) := by
  subst h
  simpa using hf

private theorem isIso_map_of_eq {V W : C ⥤ A₁} (h : V = W) {a b : C} {f : a ⟶ b}
    (hf : IsIso (V.map f)) : IsIso (W.map f) := by
  subst h
  exact hf

private theorem isIso_map_val {P : C ⥤ FinPtd.{u + 1}} {hP : IsOperatorCategory P}
    {x y : Colours hP} {s : x ⟶ y} (h : IsIso s) (V : C ⥤ A₁) : IsIso (V.map s.1) :=
  @Functor.map_isIso _ _ _ _ _ _ (Functor.Fiber.fiberInclusion ⋙ V) s h

end Arrows

/-- Pullbacks of maps of sheaves are isomorphisms if those of their values at points are. -/
theorem isIso_pullback_of_tuples {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k} (g : Z ⟶ Y)
    {x y : sheafColours Y} {s : x ⟶ y}
    (h : IsIso ((pullPointTuples (isCoCartesianFamily_moduleFamilyProj k) g).functor.map
      ((homotopyMap (isSymMonFunctor_toPointwise (isCoCartesianFamily_moduleFamilyProj k)
        Y)).functor.map s.1))) : IsIso ((colourPullback g).map s) := by
  have h' := isIso_map_of_eq (congrArg OperatorMap.functor
    (toPointwise_comp_pullPointTuples (isCoCartesianFamily_moduleFamilyProj k) g)) h
  have h'' : IsIso ((pointReadings (isCoCartesianFamily_moduleFamilyProj k) Z).map
    ((colourPullback g).map s)) := @isIso_colourHom _ _ _ _ _ _ h'
  exact isIso_of_reflects_iso _ (pointReadings (isCoCartesianFamily_moduleFamilyProj k) Z)

/-- Maps of prestacks with points commute with maps of labels. -/
theorem bundleRelabel_comp_timesMap {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {A B : ClassicalPrestack k} (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) {ι κ : Type u}
    (φ : ι → κ) : (Tori.bundleRelabel (X := X) A φ).comp (timesMap F (pointsStack X ι)) =
      (timesMap F (pointsStack X κ)).comp (Tori.bundleRelabel B φ) := rfl

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] {π : H →ₐc[k] H'}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  (hH : IsReductive k H) (hH' : IsReductive k H')
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} {BG BM : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hS' : PreservesValuesAndColimits (representationFamily.proj X BM)
    (automorphicFamily.proj k H' X) S')
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hL' : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H') (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hA' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ'))

/-- The values at points of the inverse images of sheaves for `G`. -/
theorem sheaf_comp_pullInduced (n : ℕ) :
    ((satakeRead (hχ := hχ) hH (isCoCartesianFamily_moduleFamilyProj k) hS).sheaf n).functor ⋙
        (pullPointTuples (isCoCartesianFamily_moduleFamilyProj k)
          (deRhamMap (inducedBundles i n))).functor =
      (ofSymMon (isSymmetricMonoidalFunctor_pullback (deRhamMap (inducedBundles i n)))).functor ⋙
        ((satakeRead (hχ := hχ') hH' (isCoCartesianFamily_moduleFamilyProj k)
          hS').sheaf n).functor :=
  congrArg OperatorMap.functor (toPointwise_comp_pullPointTuples
    (isCoCartesianFamily_moduleFamilyProj k) (deRhamMap (inducedBundles i n)))

/-- They commute with maps of labels. -/
theorem pull_comp_pullInduced {m n : ℕ} (φ : Fin m → Fin n) :
    ((satakeRead (hχ := hχ) hH (isCoCartesianFamily_moduleFamilyProj k) hS).pull φ).functor ⋙
        (pullPointTuples (isCoCartesianFamily_moduleFamilyProj k)
          (deRhamMap (inducedBundles i n))).functor =
      (pullPointTuples (isCoCartesianFamily_moduleFamilyProj k)
          (deRhamMap (inducedBundles i m))).functor ⋙
        ((satakeRead (hχ := hχ') hH' (isCoCartesianFamily_moduleFamilyProj k)
          hS').pull φ).functor := by
  have e := (deRhamMap_comp' (inducedBundles i n) (Tori.bundleRelabel (squareRootGerbe L)
      fun i : ULift.{u} (Fin m) => (⟨φ i.down⟩ : ULift.{u} (Fin n)))).symm.trans
    ((congrArg deRhamMap (bundleRelabel_comp_timesMap (rootTwistAlong (bunHopfMap X π) i)
      fun i : ULift.{u} (Fin m) => (⟨φ i.down⟩ : ULift.{u} (Fin n))).symm).trans
        (deRhamMap_comp' _ (inducedBundles i m)))
  exact (pullValues_comp e).trans (pullValues_comp rfl).symm

/-- **Comparisons of half-twisted crystals as maps of sheaves.** -/
abbrev CrystalMaps := ComparisonMaps (sourceSatakeReadings i hS' hG hM hL' hA')
  (inducedSatakeReadings i hS hG hM hL hA) (fromPlain χ' hχ' S') (fromPlain χ hχ S)
  (satakeRead hH' (isCoCartesianFamily_moduleFamilyProj k) hS')
  (satakeRead hH (isCoCartesianFamily_moduleFamilyProj k) hS)
  (fun n => deRhamMap (inducedBundles i n))

/-- Comparisons of half-twisted crystals are maps of sheaves, with their readings on bundles. -/
private theorem exists_crystalMaps_aux :
    ∃ l : CrystalMaps i hH hH' hS hS' hG hM hL hL' hA hA', ∀ {n x₁ x₂ B A}
      (i₁ : BundleRead.IsoModule _ _ B x₁) (i₂ : BundleRead.IsoModule _ _ A x₂),
      Function.Bijective (fun δ => l.hom (n := n) δ i₁ i₂) ∧ ∃ k₁ k₂,
        ∃ (a : (bundleReadings hA' n).obj ⟨.own n, _, k₁⟩ ≅ ((satakeRead (hχ := hχ') hH'
              (isCoCartesianFamily_moduleFamilyProj k) hS').sheaf n).functor.obj
                ((crystalsAtStart L' n).obj B).1)
          (b : ((satakeRead (hχ := hχ') hH' (isCoCartesianFamily_moduleFamilyProj k)
              hS').sheaf n).functor.obj ((colourPullback (deRhamMap (inducedBundles i n))).obj
                ((crystalsAtStart L n).obj A)).1 ≅ (bundleReadings hA n ⋙
            mapHo (pullValues (deRhamMap (inducedBundles i n)))).obj ⟨.own n, _, k₂⟩),
          ∀ δ, Comparison.onBundles (z₁ := (satakeValues hχ' S').obj x₁)
              (z₂ := (satakeValues hχ S).obj x₂) hA hA' (Comparison.ofCrystals δ) (.own n) k₁ k₂ =
            a.hom ≫ ((satakeRead (hχ := hχ') hH' (isCoCartesianFamily_moduleFamilyProj k)
              hS').sheaf n).functor.map (l.hom δ i₁ i₂).1 ≫ b.hom :=
  have h : ∃ (D : ∀ (n : ℕ) (x₁) (x₂) (_ : Comparison (sourceSatakeReadings i hS' hG hM hL' hA')
      (inducedSatakeReadings i hS hG hM hL hA) moduleOutputs x₁ x₂) (Y : ModuleSlots.{u} (Fin n))
      (k₁) (k₂), BundleComparison i hA hA' (z₁ := (satakeValues hχ' S').obj x₁)
        (z₂ := (satakeValues hχ S).obj x₂) Y k₁ k₂), ∀ n x₁ x₂ δ Y k₁ k₂, D n x₁ x₂ δ Y k₁ k₂ =
          Comparison.onBundles (z₁ := (satakeValues hχ' S').obj x₁)
            (z₂ := (satakeValues hχ S).obj x₂) hA hA' (Comparison.ofCrystals δ) Y k₁ k₂ :=
    ⟨fun _ _ _ δ Y k₁ k₂ => Comparison.onBundles hA hA' (Comparison.ofCrystals δ) Y k₁ k₂,
      fun _ _ _ _ _ _ _ => rfl⟩
  h.elim fun D hD => (exists_comparisonMaps (fun n => toBaseObjects_read hH' hS' hA' n)
      (fun n => toBaseObjects_read hH hS hA n) D
      (fun h _ _ f k₁ k₂ l₁ l₂ i₁ i₂ => square_of_eq (hD _ _ _ _ _ _ _) (hD _ _ _ _ _ _ _)
        (Comparison.Commutes.onBundles (z₁ := (satakeValues hχ' S').obj _)
          (z₂ := (satakeValues hχ S).obj _) (y₁ := (satakeValues hχ' S').obj _)
          (y₂ := (satakeValues hχ S).obj _) hA hA' h.ofCrystals f k₁ k₂ l₁ l₂ i₁ i₂))
      (fun δ Y k₁ k₂ => isHomLift_of_eq (hD _ _ _ δ Y k₁ k₂) (Comparison.isHomLift_onBundles
        (z₁ := (satakeValues hχ' S').obj _) (z₂ := (satakeValues hχ S).obj _) hA hA' _ Y k₁ k₂))
      (fun r δ Y k₁ k₂ => heq_map_of_eq (hD _ _ _ δ Y k₁ k₂) (hD _ _ _ δ _ k₁ k₂)
        (Comparison.relabel_onBundles (z₁ := (satakeValues hχ' S').obj _)
          (z₂ := (satakeValues hχ S).obj _) hA hA' _ r Y k₁ k₂))
      (fun n => pullPointTuples (isCoCartesianFamily_moduleFamilyProj k)
        (deRhamMap (inducedBundles i n))) (fun _ => rfl) (fun _ => rfl)
      (sheaf_comp_pullInduced i hH hH' hS hS') (pull_comp_pullInduced i hH hH' hS hS')).elim
    fun l hl => ⟨l, fun {n x₁ x₂} _ _ i₁ i₂ => (hl i₁ i₂).elim fun k₁ h => h.elim fun k₂ h =>
      ⟨h.1 fun hg => (existsUnique_congr fun c => Eq.congr_left (hD n x₁ x₂ c (.own n) k₁ k₂)).2
        (existsUnique_onBundles_ofCrystals Function.bijective_id
          (fun _ => Subsingleton.elim (α := Fin 1) _ _) k₁ k₂ hg), k₁, k₂,
        h.2.elim fun a h => h.elim fun b h => ⟨a, b, fun δ =>
          (hD n x₁ x₂ δ (.own n) k₁ k₂).symm.trans (h δ)⟩⟩⟩

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- Comparisons of crystals that are isomorphisms over an open part are isomorphisms of sheaves. -/
theorem isIso_pullback_ofCrystals {n s x₁ x₂} (e : Fin (n + 1) → Fin s)
    {δ : Comparison (sourceSatakeReadings i hS' hG hM hL' hA')
      (inducedSatakeReadings i hS hG hM hL hA) moduleOutputs x₁ x₂}
    {O : ObjectProperty (bunStack X (hopfGroup k H')).obj} (hO : (bunStack X _).IsOpenPart O)
    (h : ∀ h h', IsIso ((restrictImaged (bundlesOver i hG hM
      (mapOperation (colourAction.{u + 1} n e)) hO)).map
        (δ.app (ρ := Operation.identity _ (ModuleOperation.modulePosition
          (HeckeActionOperad.moduleObject.{u + 1} s))) rfl (RootTuple.output _) h h')))
    {E : ClassicalPrestack k} {f : E.toBasedCategory ⥤ᵇ (rootedTuples L' s).toBasedCategory}
    (hf : ∀ a, O (f.obj a).fst.point) {B C : sheafColours (rootedTuples L' s).deRham} {g : B ⟶ C}
    {k₁ k₂} {a : (bundleReadings hA' s).obj ⟨.own s, _, k₁⟩ ≅ ((satakeRead (hχ := hχ') hH'
      (isCoCartesianFamily_moduleFamilyProj k) hS').sheaf s).functor.obj B.1}
    {b : ((satakeRead (hχ := hχ') hH' (isCoCartesianFamily_moduleFamilyProj k)
      hS').sheaf s).functor.obj C.1 ≅ (bundleReadings hA s ⋙
        mapHo (pullValues (deRhamMap (inducedBundles i s)))).obj ⟨.own s, _, k₂⟩}
    (h' : Comparison.onBundles (z₁ := (satakeValues hχ' S').obj x₁)
        (z₂ := (satakeValues hχ S).obj x₂) hA hA' (Comparison.ofCrystals δ) (.own s) k₁ k₂ =
      a.hom ≫ ((satakeRead (hχ := hχ') hH' (isCoCartesianFamily_moduleFamilyProj k)
        hS').sheaf s).functor.map g.1 ≫ b.hom) : IsIso ((colourPullback (deRhamMap f)).map g) :=
  isIso_pullback_of_tuples _ (isIso_map_of_eq_comp (mapHo (pullValues (deRhamMap f))) h'
    (isIso_restrict_ofCrystals hO e h hf))

/-- **Half-twisted crystals are compared by maps of sheaves.**  Comparisons are isomorphisms where
these are, also over an open part of the bundles of `M`. -/
theorem exists_crystalMaps :
    ∃ l : CrystalMaps i hH hH' hS hS' hG hM hL hL' hA hA',
      (∀ {n x₁ x₂ B A} (e₁ : BundleRead.IsoModule _ _ B x₁) (e₂ : BundleRead.IsoModule _ _ A x₂),
        Function.Bijective fun δ => l.hom (n := n) δ e₁ e₂) ∧
      (∀ {s x₁ x₂ B A} {δ : Comparison _ _ moduleOutputs x₁ x₂} (e₁ : BundleRead.IsoModule _ _ B x₁)
        (e₂ : BundleRead.IsoModule _ _ A x₂) (_ : IsIso (l.hom (n := s) δ e₁ e₂)) (h h'),
          IsIso (δ.app (ρ := Operation.identity _ (ModuleOperation.modulePosition
            (HeckeActionOperad.moduleObject.{u + 1} s))) rfl (RootTuple.output _) h h')) ∧
      ∀ {n s x₁ x₂ B A} (e : Fin (n + 1) → Fin s) {δ : Comparison _ _ moduleOutputs x₁ x₂}
        (e₁ : BundleRead.IsoModule _ _ B x₁) (e₂ : BundleRead.IsoModule _ _ A x₂)
        {O : ObjectProperty (bunStack X (hopfGroup k H')).obj} (hO : (bunStack X _).IsOpenPart O)
        (_ : ∀ h h', IsIso ((restrictImaged (bundlesOver i hG hM
          (mapOperation (colourAction.{u + 1} n e)) hO)).map
            (δ.app (ρ := Operation.identity _ (ModuleOperation.modulePosition
              (HeckeActionOperad.moduleObject.{u + 1} s))) rfl (RootTuple.output _) h h'))),
        IsIso ((colourPullback (deRhamMap (timesMap (squareRootGerbeMap
          (restrictPointsι _ O hO.of_hom) (.refl _)) (pointsStack X (ULift.{u} (Fin s)))))).map
            (l.hom δ e₁ e₂)) := by
  refine (exists_crystalMaps_aux i hH hH' hS hS' hG hM hL hL' hA hA').elim fun l hl =>
    ⟨l, fun e₁ e₂ => (hl e₁ e₂).1, fun {s x₁ x₂ B A δ} e₁ e₂ h => ?_,
      fun {n s x₁ x₂ B A} e δ e₁ e₂ {O} hO h => ?_⟩
  · exact (hl e₁ e₂).2.elim fun _ h' => h'.elim fun _ h' => h'.elim fun _ h' => h'.elim fun _ h' =>
      isIso_output_ofCrystals (isIso_of_eq_comp (h' δ) (isIso_map_val h _))
  · exact (hl e₁ e₂).2.elim fun _ h' => h'.elim fun _ h' => h'.elim fun _ h' => h'.elim fun _ h' =>
      isIso_pullback_ofCrystals i hH' hS hS' hG hM hL hL' hA hA' e hO h
        (by exact fun a => a.fst.point.2) (h' δ)

end SatakeTheory.MainEquivalence

end
