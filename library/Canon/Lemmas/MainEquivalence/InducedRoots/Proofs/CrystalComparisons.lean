import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedReadings
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.BundlesOver
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ReadComparisons

/-!
# Comparisons of half-twisted crystals, on bundles with points

Half-twisted crystals with labels, for a group `M` and for a group `G` with a map `M → G`, are
modules over Satake maps and are compared at the chains of `M`.  On bundles with points, the
comparisons of two crystals are all maps over an identity, and isomorphisms there are isomorphisms,
also over an open part of the bundles of `M`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.Comparison.ofCrystals`: comparisons of crystals, in the families of
  all Hecke operators.
* `SatakeTheory.MainEquivalence.existsUnique_onBundles_ofCrystals`: they are all maps on bundles.
* `SatakeTheory.MainEquivalence.isIso_output_ofCrystals`: isomorphisms on bundles are isomorphisms.
* `SatakeTheory.MainEquivalence.isIso_restrict_ofCrystals`: isomorphisms over an open part.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands HopfAlgebra
  InfinityCat LanglandsStatement LanglandsTheory LanglandsSpectral SatakeTheory.ModuleFibre
  SatakeTheory.CoarseFunctor Limits
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.SegalFibration (mapHo)
open MainEquivalence (bundlesOver lastPart)
open SatakeTheory.Tori (bunHopfMap)

namespace SatakeTheory.MainEquivalence

/-- A functor makes an arrow an isomorphism if it makes an equal one an isomorphism. -/
private theorem isIso_map_of_heq {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B)
    {a b a' b' : A} (ha : a = a') (hb : b = b') {u : a ⟶ b} {v : a' ⟶ b'} (h : u ≍ v)
    (hu : IsIso (F.map u)) : IsIso (F.map v) := by
  subst ha hb
  obtain rfl := eq_of_heq h
  exact hu

variable {k H H' : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  {i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π))}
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
  {hA' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ')} {x₁ y₁ x₂ y₂}
  {δ : Comparison (sourceSatakeReadings i hS' hG hM hL' hA')
    (inducedSatakeReadings i hS hG hM hL hA) moduleOutputs x₁ x₂}
  {δ' : Comparison (sourceSatakeReadings i hS' hG hM hL' hA')
    (inducedSatakeReadings i hS hG hM hL hA) moduleOutputs y₁ y₂}

variable (δ) in
/-- **Comparisons of crystals**, in the families of all Hecke operators. -/
def Comparison.ofCrystals : Comparison (sourceReadings i hG hM hA') (inducedReadings i hG hM hA)
    moduleOutputs ((satakeValues hχ' S').obj x₁) ((satakeValues hχ S).obj x₂) :=
  δ.ofComap

theorem Comparison.Commutes.ofCrystals {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂} (h : δ.Commutes δ' a₁ a₂) :
    δ.ofCrystals.Commutes δ'.ofCrystals ((satakeValues hχ' S').map a₁)
      ((satakeValues hχ S).map a₂) :=
  h.ofComap

variable {n : ℕ}

/-- **Comparisons of crystals are all maps** on bundles with points. -/
theorem existsUnique_onBundles_ofCrystals {Y : ModuleSlots.{u} (Fin n)}
    (hY : Function.Bijective Y.mark) (hp : ∀ r, r = ModuleOperation.modulePosition Y.operator)
    (k₁ k₂) {g : BundleComparison i hA hA' (z₁ := (satakeValues hχ' S').obj x₁)
      (z₂ := (satakeValues hχ S).obj x₂) Y k₁ k₂}
    (hg : (valuePositions _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) g) :
    ∃! δ : Comparison (sourceSatakeReadings i hS' hG hM hL' hA')
      (inducedSatakeReadings i hS hG hM hL hA) moduleOutputs x₁ x₂, Comparison.onBundles
        (z₁ := (satakeValues hχ' S').obj x₁) (z₂ := (satakeValues hχ S).obj x₂) hA hA'
          δ.ofCrystals Y k₁ k₂ = g :=
  existsUnique_onBundles hA hA' hS hS' hL hL' hY hp k₁ k₂ hg

/-- **Comparisons of crystals are isomorphisms** if they are on bundles with points. -/
theorem isIso_output_ofCrystals {k₁ k₂} (h : IsIso (Comparison.onBundles
      (z₁ := (satakeValues hχ' S').obj x₁) (z₂ := (satakeValues hχ S).obj x₂) hA hA' δ.ofCrystals
        (.own n) k₁ k₂)) (h₁ h₂) :
    IsIso (δ.app (ρ := Operation.identity _ (ModuleOperation.modulePosition
      (HeckeActionOperad.moduleObject.{u + 1} n))) rfl (RootTuple.output _) h₁ h₂) :=
  Comparison.isIso_output_of_onBundles (z₁ := (satakeValues hχ' S').obj x₁)
    (z₂ := (satakeValues hχ S).obj x₂) hA hA' δ.ofCrystals (Y := .own n) Function.bijective_id h
      k₁ k₂

section Restrict

variable {O : ObjectProperty (bunStack X (hopfGroup k H')).obj} (hO : (bunStack X _).IsOpenPart O)

/-- Isomorphisms at the chains over an open part are those on its bundles with points. -/
theorem isIso_restrict_onBundles_ofCrystals {ρ : ModuleOperation.{u + 1}}
    {Y : ModuleSlots.{u} (Fin n)} {m} (hY : (⟨ρ.tgt, m⟩ : ModuleSlots.{u} (Fin n)) = Y) {k₁ k₂}
    (h : ∀ h h', IsIso ((restrictImaged (bundlesOver i hG hM ρ hO)).map (Comparison.app
      (x₁ := (satakeValues hχ' S').obj x₁) (x₂ := (satakeValues hχ S).obj x₂) δ.ofCrystals
        (ρ := ModuleOperation.toOperation.obj (lastPart ρ)) rfl (RootTuple.output _) h h')))
    {B : ClassicalPrestack k} {f : B.toBasedCategory ⥤ᵇ (rootedTuples L' n).toBasedCategory}
    (hf : ∀ a, O (f.obj a).fst.point) :
    IsIso ((mapHo (pullValues (deRhamMap f))).map (Comparison.onBundles
      (z₁ := (satakeValues hχ' S').obj x₁) (z₂ := (satakeValues hχ S).obj x₂) hA hA' δ.ofCrystals
        Y k₁ k₂)) := by
  subst hY
  exact Comparison.isIso_restrict_onBundles (z₁ := (satakeValues hχ' S').obj x₁)
    (z₂ := (satakeValues hχ S).obj x₂) hO hf hA hA' h k₁ k₂

variable {m : ℕ} (e : Fin (m + 1) → Fin n)
  (h : ∀ h h', IsIso ((restrictImaged (bundlesOver i hG hM
    (mapOperation (colourAction.{u + 1} m e)) hO)).map
      (δ.app (ρ := Operation.identity _ (ModuleOperation.modulePosition
        (HeckeActionOperad.moduleObject.{u + 1} n))) rfl (RootTuple.output _) h h')))

include h

/-- Isomorphisms of modules over an open part, in the families of all Hecke operators. -/
theorem isIso_restrict_app_ofCrystals (h₁ h₂) :
    IsIso ((restrictImaged (bundlesOver i hG hM (mapOperation (colourAction.{u + 1} m e)) hO)).map
      (Comparison.app (x₁ := (satakeValues hχ' S').obj x₁) (x₂ := (satakeValues hχ S).obj x₂)
        δ.ofCrystals (ρ := ModuleOperation.toOperation.obj (lastPart
          (mapOperation (colourAction.{u + 1} m e)))) rfl (RootTuple.output _) h₁ h₂)) := by
  have e₁ := Functor.congr_obj (comp_eq_of_isHomLift fun h =>
    (keepsLifts_satakeValues hχ' hS' hM hL' hA').isHomLift_of_comp h) x₁
  have e₂ := Functor.congr_obj (comp_eq_of_isHomLift fun h =>
    (keepsLifts_satakeValues hχ hS hG hL hA).isHomLift_of_comp h) x₂
  exact isIso_map_of_heq _ rfl rfl HEq.rfl (h (e₁.symm.trans h₁) (e₂.symm.trans h₂))

/-- **Isomorphisms over an open part** are isomorphisms on its bundles with points. -/
theorem isIso_restrict_ofCrystals {k₁ k₂} {B : ClassicalPrestack k}
    {f : B.toBasedCategory ⥤ᵇ (rootedTuples L' n).toBasedCategory}
    (hf : ∀ a, O (f.obj a).fst.point) :
    IsIso ((mapHo (pullValues (deRhamMap f))).map (Comparison.onBundles
      (z₁ := (satakeValues hχ' S').obj x₁) (z₂ := (satakeValues hχ S).obj x₂) hA hA' δ.ofCrystals
        (.own n) k₁ k₂)) :=
  isIso_restrict_onBundles_ofCrystals (Y := .own n) hO (m := (id : Fin n → Fin n)) rfl
    (isIso_restrict_app_ofCrystals hO e h) hf

end Restrict

end SatakeTheory.MainEquivalence

end
