import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ComparedBundles

/-!
# Comparisons and their readings on bundles with points

Readings of the families of `M` and of `G` are compared at the chains of `M`.  On bundles with
points, such a comparison is a map over an identity.  At a module it is an isomorphism if this map
is one.

## Main results

* `SatakeTheory.MainEquivalence.Comparison.isHomLift_onBundles`: the map lies over an identity.
* `SatakeTheory.MainEquivalence.Comparison.isIso_output_of_onBundles`: isomorphisms at modules.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsTheory.Hecke
  LanglandsStatement SSet SatakeTheory.ModuleFibre LanglandsSpectral DerivedGeometry
open CategoryTheory.Functor (BaseChange)
open DerivedGeometry.ClassicalPrestack (deRhamMap isWeakEquivalence_fibre_deRhamMap)
open InfinityCat.SegalFibration (mapHo)
open SatakeTheory.Tori (bunHopfMap)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Through

variable {k : Type u} [CommRing k] {O E : Type (u + 1)} [Category.{0} O] [Category.{0} E]
  {π : O ⥤ FinPtd.{u + 1}} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₂ ℰ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] [Category* ℰ] {P₁ : 𝒴₁ ⥤ O} {P₂ : 𝒴₂ ⥤ O}
  {R₁ : ImagedReadings hlift hfac P₁} {R₂ : ImagedReadings hlift hfac P₂}
  {Z : ObjectProperty (Operation π)} {x₁ : 𝒴₁} {x₂ : 𝒴₂} {ρ : Operation π} (hρ : Z ρ)
  {T : E ⥤ RootTuple ρ}
  {N : ((SSet.truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory ⥤ ℰ}
  {G₁ : BaseChange (T ⋙ RootTuple.operator ρ) P₁ ⥤ ℰ}
  {G₂ : BaseChange (T ⋙ RootTuple.operator ρ) P₂ ⥤ ℰ}
  (h₁ : moveBase P₁ T rfl ⋙ R₁.read ρ ⋙ N = G₁) (h₂ : moveBase P₂ T rfl ⋙ R₂.read ρ ⋙ N = G₂)
  (c : Comparison R₁ R₂ Z x₁ x₂) (e : E) {k₁ k₂}

/-- Readings of a comparison that go through others keep the positions. -/
theorem Comparison.isHomLift_through {V : ℰ ⥤ FinPtd.{u + 1}}
    (hV : ∀ {a b : FinPtd.{u + 1}} {f : a ⟶ b} {x y} {φ : x ⟶ y},
      (imagedIndex hlift hfac ρ).IsHomLift f φ → V.IsHomLift f (N.map φ)) :
    V.IsHomLift (𝟙 ((RootTuple.part ρ).obj (T.obj e))) (c.through hρ h₁ h₂ e k₁ k₂) := by
  subst h₁ h₂
  have e₁ : c.through hρ (rfl : moveBase P₁ T rfl ⋙ R₁.read ρ ⋙ N = _)
      (rfl : moveBase P₂ T rfl ⋙ R₂.read ρ ⋙ N = _) e k₁ k₂ = N.map (c.app hρ (T.obj e) k₁ k₂) :=
    (Category.id_comp _).trans (Category.comp_id _)
  rw [e₁]
  exact hV (c.isHomLift hρ _ _ _)

/-- Comparisons are isomorphisms if their readings along an equivalence are. -/
theorem Comparison.isIso_app_of_through (hN : N.ReflectsIsomorphisms) {Y : RootTuple ρ}
    (hY : T.obj e = Y) (h : IsIso (c.through hρ h₁ h₂ e k₁ k₂)) (l₁ l₂) :
    IsIso (c.app hρ Y l₁ l₂) := by
  subst h₁ h₂ hY
  have e₁ : c.through hρ (rfl : moveBase P₁ T rfl ⋙ R₁.read ρ ⋙ N = _)
      (rfl : moveBase P₂ T rfl ⋙ R₂.read ρ ⋙ N = _) e k₁ k₂ = N.map (c.app hρ (T.obj e) l₁ l₂) :=
    (Category.id_comp _).trans (Category.comp_id _)
  rw [e₁] at h
  exact @Functor.ReflectsIsomorphisms.reflects _ _ _ _ N hN _ _ _ h

end Through

variable {k H H' : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  {i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hA' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ')) {n : ℕ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))}
  {z₁ : ((truncation 2).obj (globalAutomorphicFamily χ' hχ' : SSet.{u + 1})).HomotopyCategory}
  {z₂ : ((truncation 2).obj (globalAutomorphicFamily χ hχ : SSet.{u + 1})).HomotopyCategory}
  (c : Comparison (sourceReadings i hG hM hA') (inducedReadings i hG hM hA) moduleOutputs z₁ z₂)

section Ends

variable {E : Type (u + 1)} [Category.{0} E] {s : E ⥤ ModuleSlots.{u} (Fin n)} {e₀ e₁ : E}
  {h₀ : IsInitial e₀} {h₁ : IsTerminal e₁}
  {t : (rootedTuples L' n).toBasedCategory ⥤ᵇ (imagedPrestack _
      (InducedPair.exists_isHomLift (i := i) hG hM) (InducedPair.existsUnique_factor (i := i) hG hM)
        (endsOperation (Ψ := s ⋙ ModuleSlots.forget (Fin n)) h₀
          (ModuleOperation.modulePosition _))).toBasedCategory}
  (ht : (RootTuple.underEnds ((ModuleSlots.position (Fin n)).along s) h₀ h₁ fun _ _ =>
        ModuleOperation.positionsMap_modulePosition _).prod t.toFunctor ⋙
      ImagedObject.imageFunctor _ _ (isStronglyCocartesian_of_factors _
        (InducedPair.existsUnique_factor (i := i) hG hM)) = pairsOfBundles i s) (e : E) {k₁ k₂}

/-- Comparisons at bundles with points, over given tuples, lie over identities. -/
theorem Comparison.isHomLift_atBundles : (valuePositions _).IsHomLift
    (𝟙 (FinPtd.of.{u + 1} 1)) (c.atBundles hA hA' ht e k₁ k₂) := by
  delta Comparison.atBundles
  refine Functor.IsHomLift.comp_right_id (U := FinPtd.of.{u + 1} 1) ?_ ?_
  · exact c.isHomLift_through (Z := moduleOutputs) (N := mapHo (pullValues (deRhamMap t)))
      (V := valuePositions (rootedTuples L' n).deRham) rfl (sourceReadings_pairsOfBundles hA' ht)
        (inducedReadings_pairsOfBundles hA ht) e isHomLift_restrictImaged
  · exact isHomLift_inducedReadingsIso hA s _

/-- Comparisons are isomorphisms if they are at bundles with points whose labels are all named. -/
theorem Comparison.isIso_app_of_atBundles (hs : Function.Bijective (s.obj e₁).mark) {Y}
    (hY : (RootTuple.ofEnds ((ModuleSlots.position (Fin n)).along s) h₀ h₁ fun _ _ =>
      ModuleOperation.positionsMap_modulePosition _).obj e = Y)
    (h : IsIso (c.atBundles hA hA' ht e k₁ k₂)) (l₁ l₂) :
    IsIso (c.app (Z := moduleOutputs) rfl Y l₁ l₂) := by
  have hp := isPointEquivalence_pairsOfBundles (hG := hG) (hM := hM) hs ht
  have hN : (mapHo (pullValues (deRhamMap t))).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_pullValues
      (isWeakEquivalence_fibre_deRhamMap _ fun R _ => hp.isEquivalence_fibre R))
  refine c.isIso_app_of_through (Z := moduleOutputs) (N := mapHo (pullValues (deRhamMap t)))
    (k₁ := k₁) (k₂ := k₂) rfl (sourceReadings_pairsOfBundles hA' ht)
      (inducedReadings_pairsOfBundles hA ht) e inferInstance hY ?_ l₁ l₂
  delta Comparison.atBundles at h
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (by exact NatIso.hom_app_isIso _ _) h

end Ends

/-- **Comparisons at bundles with points lie over identities.** -/
theorem Comparison.isHomLift_onBundles (Y : ModuleSlots.{u} (Fin n)) (k₁ k₂) :
    (valuePositions _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (c.onBundles hA hA' Y k₁ k₂) :=
  c.isHomLift_atBundles hA hA' _ _

/-- **Comparisons of modules are isomorphisms** if they are at bundles with points. -/
theorem Comparison.isIso_output_of_onBundles {Y : ModuleSlots.{u} (Fin n)}
    (hY : Function.Bijective Y.mark) {k₁ k₂} (h : IsIso (c.onBundles hA hA' Y k₁ k₂)) (h₁ h₂) :
    IsIso (c.app (Z := moduleOutputs)
      (ρ := Operation.identity Y.operator (ModuleOperation.modulePosition _)) rfl
        (RootTuple.output _) h₁ h₂) :=
  c.isIso_app_of_atBundles hA hA' _ _ hY (ofEnds_eq_output Y) h h₁ h₂

end SatakeTheory.MainEquivalence

end
