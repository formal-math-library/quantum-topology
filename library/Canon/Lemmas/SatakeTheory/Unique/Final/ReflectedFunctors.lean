import Canon.Lemmas.LanglandsTheory.Hecke.UniversalStep
import Canon.Lemmas.SatakeTheory.Existence.Duals.MappedJoins

/-!
# Functors of one label before a fully faithful functor

A functor of one label is fully faithful if it is so after a faithful functor.  The value at the
unit can be dropped if this holds after a fully faithful functor.

## Main results

* `SatakeTheory.OneLabelFunctor.IsFullyFaithful.of_iso_comp`
* `SatakeTheory.OneLabelFunctor.KeepsUnitsIn.of_iso`
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
  LanglandsTheory
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory.OneLabelFunctor

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳] {𝒴 : Type u₃} [Category.{v₃} 𝒴] {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {Q : 𝒴 ⥤ FactorisationOperad.{w}} {I : 𝒴 ⥤ 𝒳} [I.Faithful] {F : OneLabelFunctor C P}
  {G : OneLabelFunctor C Q} (hI : I ⋙ P = Q)

include hI

/-- A functor is fully faithful if it is so after a faithful one. -/
theorem IsFullyFaithful.of_iso_comp (hF : F.IsFullyFaithful) (e : F.toFunctor ≅ G.toFunctor ⋙ I)
    (he : ∀ V, P.IsHomLift (𝟙 (steps 1)) (e.hom.app V)) : G.IsFullyFaithful := by
  intro V W g hg
  have := Hecke.isHomLift_map hI hg
  have := he V
  have h : P.IsHomLift (𝟙 (steps 1)) (e.inv.app W) :=
    have : P.IsHomLift (𝟙 (steps 1)) (e.app W).hom := he W
    IsHomLift.lift_id_inv P (steps 1) (e.app W)
  have key (f : V ⟶ W) : F.toFunctor.map f = e.hom.app V ≫ I.map g ≫ e.inv.app W ↔
      G.toFunctor.map f = g := by
    rw [← NatIso.naturality_2 e f, cancel_epi, cancel_mono]
    exact I.map_injective.eq_iff
  exact (existsUnique_congr key).1 (hF _ inferInstance)

/-- **Units can be dropped** if they can after a fully faithful functor. -/
theorem KeepsUnitsIn.of_iso {𝒬 : ObjectProperty 𝒳} {hP : HasTuples P} (hQ : HasTuples Q) [I.Full]
    (hk : ∀ ⦃R S : FactorisationOperad.{w}⦄ (f : R ⟶ S) (x : 𝒴), KeepsAt Q P I f x)
    (h𝒬 : ∀ y, 𝒬 (I.obj y)) (h : F.KeepsUnitsIn 𝒬 hP)
    (e : F.toFunctor.obj (𝟙_ C) ≅ I.obj (G.toFunctor.obj (𝟙_ C)))
    (he : P.IsHomLift (𝟙 (steps 1)) e.hom) : G.KeepsUnits hQ := by
  subst hI
  intro c hc j
  obtain ⟨u, hu, hn⟩ := h hc j
  have he' : P.IsStronglyCocartesian (𝟙 (steps 1)) e.inv :=
    have : P.IsHomLift (𝟙 (steps 1)) e.inv := IsHomLift.lift_id_inv P (steps 1) e
    inferInstance
  have key (N : 𝒴) : ∃ t : I.obj (G.add hQ N (𝟙_ C)) ⟶ F.add hP (I.obj N) (𝟙_ C),
      P.IsStronglyCocartesian (𝟙 (addStep (P.obj (I.obj N)))) t ∧
        t ≫ F.base hP (I.obj N) (𝟙_ C) = I.map (G.base hQ N (𝟙_ C)) ∧
          t ≫ F.added hP (I.obj N) (𝟙_ C) = I.map (G.added hQ N (𝟙_ C)) ≫ e.inv := by
    have h₁ := hk _ _ _ (G.isStronglyCocartesian_base hQ (A := N) (V := 𝟙_ C) rfl)
    have h₂ := isStronglyCocartesian_comp (hk _ _ _
      (G.isStronglyCocartesian_added hQ (A := N) (V := 𝟙_ C) rfl)) he' (Category.comp_id _).symm
    have hp := F.isStronglyCocartesian_base hP (A := I.obj N) (V := 𝟙_ C) rfl
    have hq := F.isStronglyCocartesian_added hP (A := I.obj N) (V := 𝟙_ C) rfl
    obtain ⟨t, ⟨ht, e₁, e₂⟩, -⟩ := hP.existsUnique_added hp hq (h := 𝟙 _)
      (isHomLift_congr h₁.toIsHomLift (Category.id_comp _).symm)
      (isHomLift_congr h₂.toIsHomLift (Category.id_comp _).symm)
    exact ⟨t, hP.isStronglyCocartesian_added hp hq ht (by rwa [e₁, Category.id_comp])
      (by rwa [e₂, Category.id_comp]), e₁, e₂⟩
  choose t ht h₁ h₂ using key
  refine ⟨fun N hN => I.preimage (t N ≫ u (I.obj N) hN (h𝒬 N)), fun N hN =>
    isStronglyCocartesian_of_map ?_, fun N M hN hM f hf => I.map_injective ?_⟩
  · rw [I.map_preimage]
    exact isStronglyCocartesian_comp (hN ▸ ht N) (hu _ hN _) (Category.id_comp _).symm
  · have h : I.map (G.addMap hQ f (𝟙 (𝟙_ C))) ≫ t M = t N ≫ F.addMap hP (I.map f) (𝟙 _) := by
      refine add_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, h₁, addMap_base, ← I.map_comp, addMap_base, I.map_comp,
          reassoc_of% h₁]
      · rw [Category.assoc, Category.assoc, h₂, addMap_added, ← Category.assoc, ← I.map_comp,
          addMap_added, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.comp_id, Category.comp_id, h₂]
    rw [I.map_comp, I.map_comp, I.map_preimage, I.map_preimage, reassoc_of% h, Category.assoc,
      hn _ _ hN hM (h𝒬 N) (h𝒬 M) _ (Hecke.isHomLift_map rfl hf)]

end SatakeTheory.OneLabelFunctor
