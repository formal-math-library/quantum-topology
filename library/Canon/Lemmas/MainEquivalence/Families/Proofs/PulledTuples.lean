import Canon.Lemmas.MainEquivalence.DegreeParts.IdentifiedActions
import Canon.Lemmas.MainEquivalence.Families.Proofs.ActedKernels
import Canon.Lemmas.MainEquivalence.Families.Proofs.ModuleComponents

/-!
# Inverse images of tuples with an action

A group acts on two prestacks and on a map between them.  Tuples of values with an action have
inverse images.  If they are isomorphic to values of sheaves, then so are the inverse images.  A
module that is read at bundles with points of the target is such an inverse image.

See more: Lurie, *Higher algebra*, Section 2.1.1.

## Main results

* `SatakeTheory.MainEquivalence.exists_iso_ofBase`: sheaves from a base on which the group does not
  act.
* `SatakeTheory.MainEquivalence.exists_iso_pullback`: inverse images of sheaves.
* `SatakeTheory.MainEquivalence.Deck.Marks.IsReadAt.exists_isEquivariant_component`: modules.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
  LanglandsTheory
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre
open InfinityCat.SegalFibration (mapHo)
open LanglandsStatement.HeckeActionOperad (toFinPtd)

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] [CharZero k] {Y Y₁ B B' : Prestack k} {G : Type} [Group G]
  {s : G → (Y ⟶ Y)} {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)} {s₁ : G → (Y₁ ⟶ Y₁)}
  {hs₁ : ∀ σ τ, s₁ σ ≫ s₁ τ = s₁ (σ * τ)} {t : Y ⟶ Y₁} (ht : ∀ σ, s σ ≫ t = t ≫ s₁ σ)
  {r : Y ⟶ B} (hr : ∀ σ, s σ ≫ r = r) {r₁ : Y₁ ⟶ B'} (hr₁ : ∀ σ, s₁ σ ≫ r₁ = r₁)
  {F : sheafColours B} {F₁ : sheafColours B'}

/-- **Inverse images from a base** on which the group does not act. -/
theorem exists_isEquivariant_ofBase
    (h : (colourPullback t).obj ((colourPullback r₁).obj F₁) = (colourPullback r).obj F) :
    ∃ e, (ActedTuple.pull (hs := hs) (ActedSheaf.values (ActedSheaf.ofBase (ht := hs₁) hr₁ F₁))
      ht).IsEquivariant (ActedSheaf.values (ActedSheaf.ofBase (ht := hs) hr F)) (eqToHom e) :=
  ⟨(Functor.congr_obj (sheafValues_pull t) _).symm.trans (congrArg (sheafValues Y).obj h),
    (((ActedObject.isFixed_ofFixed _ F₁).map (sheafValues _) _).map (mapHo (pullValues t))
      _).isEquivariant_eqToHom ((ActedObject.isFixed_ofFixed _ F).map (sheafValues _) _) _⟩

/-- Tuples that are inverse images of sheaves from a base. -/
theorem exists_iso_ofBase {c : ActedTuple hs} {T : ActedTuple hs₁}
    {e : c.obj = (ActedTuple.pull (hs := hs) T ht).obj}
    (he : c.IsEquivariant (ActedTuple.pull (hs := hs) T ht) (eqToHom e))
    {i : (ActedSheaf.values (ActedSheaf.ofBase (ht := hs₁) hr₁ F₁)).obj ≅ T.obj}
    (hi : (valuePositions Y₁).IsHomLift (𝟙 (FinPtd.of 1)) i.hom)
    (hi' : (ActedSheaf.values (ActedSheaf.ofBase (ht := hs₁) hr₁ F₁)).IsEquivariant T i.hom)
    (h : (colourPullback t).obj ((colourPullback r₁).obj F₁) = (colourPullback r).obj F) :
    ∃ i : c.obj ≅ (ActedSheaf.values (ActedSheaf.ofBase (ht := hs) hr F)).obj,
      (valuePositions Y).IsHomLift (𝟙 (FinPtd.of 1)) i.hom ∧
        c.IsEquivariant (ActedSheaf.values (ActedSheaf.ofBase (ht := hs) hr F)) i.hom := by
  obtain ⟨e', h₃⟩ := exists_isEquivariant_ofBase (hs := hs) (hs₁ := hs₁) ht hr hr₁ h
  have h₂ := hi'.inv.map (mapHo (pullValues t)) (hQ := fun σ τ => pullValues_comp (hs σ τ))
    fun σ => (pullValues_comp rfl).trans ((congrArg (fun f => mapHo (pullValues f))
      (ht σ).symm).trans (pullValues_comp rfl).symm)
  have h₄ : (valuePositions Y).IsHomLift (𝟙 (FinPtd.of 1)) ((mapHo (pullValues t)).map i.inv) :=
    isHomLift_pullValues (IsHomLift.lift_id_inv _ _ i)
  refine ⟨eqToIso e ≪≫ (mapHo (pullValues t)).mapIso i.symm ≪≫ eqToIso e', ?_,
    he.comp (h₂.comp h₃)⟩
  have := @IsHomLift.eqToHom_comp_lift _ _ _ _ (valuePositions Y) _ _ _ _ (𝟙 (FinPtd.of 1)) _ h₄ _
    e'
  exact @IsHomLift.comp_eqToHom_lift _ _ _ _ (valuePositions Y) _ _ _ _ (𝟙 (FinPtd.of 1)) _ this _ e

/-- Tuples that are inverse images of values of sheaves. -/
theorem exists_iso_pullback {N : ActedSheaf hs₁} {T : ActedTuple hs₁}
    {i : (ActedSheaf.values N).obj ≅ T.obj}
    (hi : (valuePositions Y₁).IsHomLift (𝟙 (FinPtd.of 1)) i.hom)
    (hi' : (ActedSheaf.values N).IsEquivariant T i.hom) :
    ∃ i : (ActedTuple.pull (hs := hs) T ht).obj ≅ (ActedSheaf.values (N.pullback hs t ht)).obj,
      (valuePositions Y).IsHomLift (𝟙 (FinPtd.of 1)) i.hom ∧
        (ActedTuple.pull (hs := hs) T ht).IsEquivariant
          (ActedSheaf.values (N.pullback hs t ht)) i.hom := by
  have h₂ := hi'.inv.map (mapHo (pullValues t)) (hQ := fun σ τ => pullValues_comp (hs σ τ))
    fun σ => (pullValues_comp rfl).trans ((congrArg (fun f => mapHo (pullValues f))
      (ht σ).symm).trans (pullValues_comp rfl).symm)
  have h₃ := N.isEquivariant_eqToHom_square (fun σ => sheafValues_pull (s₁ σ))
    (hO := fun σ τ => pullValues_comp (hs₁ σ τ)) (hQ := fun σ τ => pullValues_comp (hs σ τ))
    (fun σ => (pullValues_comp rfl).trans ((congrArg (fun f => mapHo (pullValues f))
      (ht σ).symm).trans (pullValues_comp rfl).symm))
    (hR := fun σ τ => colourPullback_of_comp (hs σ τ))
    (fun σ => (colourPullback_of_comp (ht σ).symm).trans (colourPullback_comp rfl))
    (fun σ => sheafValues_pull (s σ)) (sheafValues_pull t).symm
  have h₄ : (valuePositions Y).IsHomLift (𝟙 (FinPtd.of 1)) ((mapHo (pullValues t)).map i.inv) :=
    isHomLift_pullValues (IsHomLift.lift_id_inv _ _ i)
  have e := (Functor.congr_obj (sheafValues_pull t) N.obj).symm
  exact ⟨(mapHo (pullValues t)).mapIso i.symm ≪≫ eqToIso e,
    @IsHomLift.eqToHom_comp_lift _ _ _ _ (valuePositions Y) _ _ _ _ (𝟙 (FinPtd.of 1)) _ h₄ _ e,
    h₂.comp h₃⟩

end

namespace Deck.Marks

variable {S : Type (u + 1)} [Category.{0} S] {F : S ⥤ HeckeActionOperad.{u + 1}} {m : ℕ}
  {h : Action (Equiv.Perm (Fin m)) F} {x : S} {e : Marks h x}
  {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {𝒳 : SSet.{u + 1}} {α : 𝒳 ⟶ nerve HeckeActionOperad.{u + 1}}
  {j : 𝒳 ⟶ correspondenceFamily (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)}
  (hj : j ≫ correspondenceFamily.proj _ _ (moduleFamilyProj k) = α)
  (hα : IsCoCartesianFibration α)
  {Y Y' : Prestack k} {s : Equiv.Perm (Fin m) → (Y ⟶ Y)} {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)}
  {s' : Equiv.Perm (Fin m) → (Y' ⟶ Y')} {hs' : ∀ σ τ, s' σ ≫ s' τ = s' (σ * τ)}
  {R : PointAction (π := toFinPtd) (h.along (parts F)) (partPositions F toFinPtd)
    (globalOperations χ hχ) (globalAlgebras χ hχ) s}
  {t : Y ⟶ Y'} {t' : Y' ⟶ (rootedTuples L m).deRham} (hR : e.IsReadAt R (t ≫ t'))
  (ht : ∀ σ, s σ ≫ t = t ≫ s' σ) (ht' : ∀ σ, s' σ ≫ t' = t' ≫ ModuleSlots.permutePoints m L σ)
  (X₀ : ActedOver (indexFunctor α) fun σ => (h.act σ).app x)

include hR in
/-- The module is read at bundles with points of another prestack. -/
theorem IsReadAt.exists_isEquivariant_component :
    ∃ i : (R.component (x := modulePart F x) hj hα hs X₀).obj =
        (ActedTuple.pull (hs := hs) (ActedTuple.pull (hs := hs')
          (ModuleSlots.tuple hj hα e.permuted X₀) ht') ht).obj,
      (R.component (x := modulePart F x) hj hα hs X₀).IsEquivariant
        (ActedTuple.pull (hs := hs) (ActedTuple.pull (hs := hs')
          (ModuleSlots.tuple hj hα e.permuted X₀) ht') ht) (eqToHom i) := by
  have h₀ (σ) : s σ ≫ t ≫ t' = (t ≫ t') ≫ ModuleSlots.permutePoints m L σ := by
    rw [← Category.assoc, ht, Category.assoc, ht', Category.assoc]
  have h₁ := hR.isEquivariant_component hj hα (hs := hs) h₀ X₀
  have h₂ := (ModuleSlots.tuple hj hα e.permuted X₀).isEquivariant_eqToHom_map
    (hO := fun σ τ => pullValues_comp (hs' σ τ)) (hQ := fun σ τ => pullValues_comp (hs σ τ))
    (t := mapHo (pullValues t')) (r := mapHo (pullValues t)) (p := mapHo (pullValues (t ≫ t')))
    (fun σ => (pullValues_comp rfl).trans
      ((congrArg (fun f => mapHo (pullValues f)) (ht' σ).symm).trans (pullValues_comp rfl).symm))
    (fun σ => (pullValues_comp rfl).trans
      ((congrArg (fun f => mapHo (pullValues f)) (ht σ).symm).trans (pullValues_comp rfl).symm))
    (fun σ => (pullValues_comp rfl).trans
      ((congrArg (fun f => mapHo (pullValues f)) (h₀ σ).symm).trans (pullValues_comp rfl).symm))
    (pullValues_comp rfl).symm
  exact ⟨_, Eq.mp (congrArg _ (eqToHom_trans _ _)) (h₁.comp h₂)⟩

end Deck.Marks

end SatakeTheory.MainEquivalence

end
