import Canon.Lemmas.CategoryTheory.FiberedCategory.ExplicitLifts
import Canon.Lemmas.MainEquivalence.Reducible.CouniversalSpans
import Canon.Lemmas.MainEquivalence.StepActions.FibreFunctors

/-!
# Couniversal arrows and readings

Let the objects of a category be read as those of another one.  Then couniversal arrows to the
second category come from couniversal arrows to the first one, and from arrows before a
restriction.

## Main results

* `SatakeTheory.MainEquivalence.isCouniversalOver_of_bijective`: arrows read in a base change.
* `SatakeTheory.MainEquivalence.exists_couniversal_restrict`: arrows read after a restriction.
-/

open CategoryTheory Functor

namespace SatakeTheory.MainEquivalence

section BaseChange

variable {𝒮₀ 𝒮 𝒲 𝒵 𝒴 𝒦 𝒬 : Type*} [Category* 𝒮₀] [Category* 𝒮] [Category* 𝒲] [Category* 𝒵]
  [Category* 𝒴] [Category* 𝒦] [Category* 𝒬] {P₁ : 𝒲 ⥤ 𝒮₀} {P₂ : 𝒵 ⥤ 𝒮₀} {S : 𝒲 ⥤ 𝒵}
  {κ : 𝒮₀ ⥤ 𝒮} {P : 𝒴 ⥤ 𝒮} {F : 𝒵 ⥤ 𝒴} {s : 𝒮₀} {I : 𝒦 ⥤ 𝒲} {b : 𝒦 ⥤ 𝒬} {J : 𝒬 ⥤ 𝒴}

/-- **Couniversal arrows** that are read in a base change. -/
theorem isCouniversalOver_of_bijective (hF : IsPullbackFunctor F P₂ κ P)
    (hS : ∀ {x y : 𝒲} {φ : x ⟶ y}, P₁.IsHomLift (𝟙 s) φ → P₂.IsHomLift (𝟙 s) (S.map φ))
    (hI : IsFibreEquivalence P₁ s I)
    (hJ : ∀ {A B : 𝒬} {φ : J.obj A ⟶ J.obj B}, P.IsHomLift (𝟙 (κ.obj s)) φ → ∃! f, J.map f = φ)
    (hJ' : ∀ {A B : 𝒬} (f : A ⟶ B), P.IsHomLift (𝟙 (κ.obj s)) (J.map f)) (e : I ⋙ S ⋙ F ≅ b ⋙ J)
    (he : ∀ x, P.IsHomLift (𝟙 (κ.obj s)) (e.hom.app x)) {T : 𝒦} {Q : 𝒬} {q : b.obj T ⟶ Q}
    (hq : ∀ M, Function.Bijective fun g : M ⟶ T => b.map g ≫ q) {N : 𝒵} {j : F.obj N ≅ J.obj Q}
    (hj : P.IsHomLift (𝟙 (κ.obj s)) j.hom) {ν : S.obj (I.obj T) ⟶ N} (hν : P₂.IsHomLift (𝟙 s) ν)
    (h : F.map ν ≫ j.hom = e.hom.app T ≫ J.map q) : IsCouniversalOver P₁ P₂ S s ν := by
  have comp {C : 𝒦} (r : C ⟶ T) : F.map (S.map (I.map r) ≫ ν) ≫ j.hom =
      e.hom.app C ≫ J.map (b.map r ≫ q) := by
    have := e.hom.naturality_assoc r (J.map q)
    simp only [Functor.comp_map] at this
    rw [F.map_comp, Category.assoc, h, this, J.map_comp]
  intro K hK g hg
  obtain ⟨C, z, hz⟩ := hI.exists_iso hK
  have hz' : P₁.IsHomLift (𝟙 s) z.inv := IsHomLift.lift_id_inv P₁ s z
  have he' : P.IsHomLift (𝟙 (κ.obj s)) (e.app C).inv :=
    @IsHomLift.lift_id_inv _ _ _ _ P _ _ _ (e.app C) (he C)
  have lift {f : S.obj (I.obj C) ⟶ N} (hf : P₂.IsHomLift (𝟙 s) f) :
      P.IsHomLift (𝟙 (κ.obj s)) (F.map f ≫ j.hom) :=
    (κ.map_id s ▸ hF.isHomLift_map (𝟙 s) f hf : P.IsHomLift (𝟙 (κ.obj s)) _).comp_right_id hj
  obtain ⟨f₀, hf₀, -⟩ := hJ ((lift (hg.comp_left_id (hS hz))).comp_left_id he')
  obtain ⟨r, rfl⟩ := (hq C).2 f₀
  have key {r' : C ⟶ T} : S.map (I.map r') ≫ ν = S.map z.hom ≫ g ↔ r' = r := by
    refine ⟨fun h' => (hq C).1 ?_, ?_⟩
    · refine (hJ (hJ' (b.map r' ≫ q))).unique rfl ?_
      rw [hf₀, ← h', comp]
      simp
    · rintro rfl
      refine hF.hom_ext (𝟙 s) ((hS (hI.isHomLift_map _)).comp_right_id hν)
        (hg.comp_left_id (hS hz)) ((cancel_mono j.hom).1 ?_)
      rw [comp, hf₀]
      simp
  refine ⟨z.inv ≫ I.map r, ⟨hz'.comp_right_id (hI.isHomLift_map r), ?_⟩, ?_⟩
  · rw [S.map_comp, Category.assoc, key.2 rfl, ← S.map_comp_assoc, z.inv_hom_id]
    simp
  · rintro f ⟨hf, rfl⟩
    obtain ⟨r', hr', -⟩ := hI.existsUnique (hf.comp_left_id hz)
    have : r' = r := key.1 (by rw [hr', S.map_comp, Category.assoc])
    rw [← this, hr', z.inv_hom_id_assoc]

end BaseChange

section Restriction

variable {𝒞 𝒟 𝒮 𝒮' : Type*} [Category* 𝒞] [Category* 𝒟] [Category* 𝒮] [Category* 𝒮']
  {b : 𝒞 ⥤ 𝒮} {G G₀ : 𝒞 ⥤ 𝒟} {m : 𝒟 ⥤ 𝒮'} {r : 𝒮 ⥤ 𝒮'} {ρ : 𝒮' ⥤ 𝒮}

/-- **Couniversal maps after a restriction** come from couniversal maps before a pullback. -/
theorem exists_couniversal_restrict (φ : r ⋙ ρ ≅ 𝟭 𝒮) (γ : b ⋙ r ≅ G₀ ⋙ m) {ε : G ⟶ G₀}
    (hε : ∀ T, IsIso (ρ.map (m.map (ε.app T)))) {T : 𝒞} {Q : 𝒮}
    {κ : ρ.obj (m.obj (G.obj T)) ⟶ Q}
    (hκ : ∀ M, Function.Bijective fun g : M ⟶ T => ρ.map (m.map (G.map g)) ≫ κ) :
    ∃ κ' : b.obj T ⟶ Q, (∀ M, Function.Bijective fun g : M ⟶ T => b.map g ≫ κ') ∧
      ρ.map (m.map (ε.app T) ≫ γ.inv.app T ≫ r.map κ') ≫ φ.hom.app Q = κ := by
  have : IsIso (Functor.whiskerRight ε (m ⋙ ρ)) := @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ hε
  let j : b ≅ G ⋙ m ⋙ ρ := Functor.isoWhiskerLeft b φ.symm ≪≫ Functor.isoWhiskerRight γ ρ ≪≫
    (asIso (Functor.whiskerRight ε (m ⋙ ρ))).symm
  refine ⟨j.hom.app T ≫ κ, fun M => (congrArg Function.Bijective (funext fun g => ?_)).mp
    ((j.app M).symm.homFromEquiv.bijective.comp (hκ M)), ?_⟩
  · exact (j.hom.naturality_assoc g κ).symm
  · have h := φ.hom.naturality (j.hom.app T ≫ κ)
    simp only [Functor.comp_map, Functor.id_map] at h
    have h₁ : ρ.map (m.map (ε.app T)) ≫ ρ.map (γ.inv.app T) ≫ φ.hom.app (b.obj T) =
        j.inv.app T := by simp [j]
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, h, reassoc_of% h₁,
      Iso.inv_hom_id_app_assoc]

end Restriction

end SatakeTheory.MainEquivalence
