import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtLocalisation
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChernClasses

/-!
# Restriction of classes to a line bundle without its zero section

Let `ρ` be a smooth map of quotient stacks such that the classes on the source are the inverse
images of the classes on the target. Let the line bundle of a character of the target, without its
zero section, map to the source, over the target. Then the Gysin sequence describes the restriction
of the classes on the source to it.

## Main results

* `WebsterWilliamson.QuotientStack.mapExactFunctor_puncture_eq_zero_iff`: the classes with
  restriction zero are the multiples of the Chern class.
* `WebsterWilliamson.QuotientStack.surjective_mapExtAddHom_puncture`: all classes are restrictions,
  if the product with the Chern class is injective.
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology

noncomputable section

/-- The inverse images of sheaves under a composite of continuous functors. -/
theorem CategoryTheory.Functor.sheafPushforwardContinuous_comp_eq {C D E A : Type*} [Category* C]
    [Category* D] [Category* E] [Category* A] {J : GrothendieckTopology C}
    {K : GrothendieckTopology D} {L : GrothendieckTopology E} {f : C ⥤ D} {g : D ⥤ E} {q : C ⥤ E}
    [f.IsContinuous J K] [g.IsContinuous K L] [q.IsContinuous J L] (h : f ⋙ g = q) :
    g.sheafPushforwardContinuous A K L ⋙ f.sheafPushforwardContinuous A J K =
      q.sheafPushforwardContinuous A J L := by
  subst h
  rfl

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S T U : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {ρ : Map S T} (hρ : ρ.IsSmooth)

theorem inverseImage_comp {φ : Map U S} (hφ : φ.IsSmooth) {π : Map U T} (hπ : π.IsSmooth)
    (R : Type) [CommRing R] (h : ρ.comp φ = π) :
    inverseImage hρ R ⋙ inverseImage hφ R = inverseImage (F := F) hπ R := by
  subst h
  exact Functor.sheafPushforwardContinuous_comp_eq rfl

variable {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {P₀ : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])}
  {P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} (e : (inverseImage hρ ℤ_[ℓ]).obj P₀ ≅ P)

/-- The inverse image of the product with the Chern class of a character. -/
theorem extMap_comp_chern (C : ChernClasses k F ℓ) {χ : Character T} {χ' : Character S}
    (hχ : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
      χ.value A (ρ.onGroup A g) = χ'.value A g) {b b' : ℤ} (h : b + 1 = b') {n : ℕ}
    (x : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) P₀ (constantSheaf F ℓ ∅ b) n) :
    extMap ℤ_[ℓ] (inverseImage hρ ℤ_[ℓ]) e (constantIso F hρ ℓ b') (n + 2)
        (x.comp (C.chern χ h) rfl) =
      (extMap ℤ_[ℓ] (inverseImage hρ ℤ_[ℓ]) e (constantIso F hρ ℓ b) n x).comp
        (C.chern χ' h) rfl :=
  (extMap_comp_eq_zsmul ℤ_[ℓ] _ (constantIso F hρ ℓ b') x
    (C.map_chern @hρ (m := 1) (fun A _ _ g ↦ (hχ A g).trans (zpow_one _).symm) h) rfl).trans
      (one_zsmul _)

variable (hρ' : ∀ (b : ℤ) (n : ℕ), Function.Bijective
    ((inverseImage hρ ℤ_[ℓ]).mapExtAddHom P₀ (constantSheaf F ℓ ∅ b) n))

include hρ' in
theorem bijective_extMap (b : ℤ) (n : ℕ) : Function.Bijective
    (extMap ℤ_[ℓ] (inverseImage hρ ℤ_[ℓ]) e (constantIso F hρ ℓ b) n) :=
  ⟨(injective_extMap_iff _ _).2 (hρ' b n).1, (surjective_extMap_iff _ _).2 (hρ' b n).2⟩

section Puncture

variable {χ : Character T} {φ : Map χ.puncture S} (hφ : φ.IsSmooth) (h : inverseImage hρ ℤ_[ℓ] ⋙
    inverseImage hφ ℤ_[ℓ] = inverseImage (F := F) χ.isSmooth_projection ℤ_[ℓ])
  (C : ChernClasses k F ℓ)

include e h C

theorem surjective_mapExtAddHom_puncture_zero (b : ℤ) :
    Function.Surjective ((inverseImage hφ ℤ_[ℓ]).mapExtAddHom P (constantSheaf F ℓ ∅ b) 0) := by
  intro z
  obtain ⟨E, hE⟩ := exists_mapExactFunctor_extMap (R := ℤ_[ℓ]) h e (constantIso F hρ ℓ b) 0
  obtain ⟨z, rfl⟩ := E.surjective z
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
  obtain ⟨f, rfl⟩ := (C.bijective_map χ b P₀).2 g
  exact ⟨_, (hE _).trans (congrArg E (Ext.mapExactFunctor_mk₀ _ _))⟩

include hρ' in
theorem injective_mapExtAddHom_puncture (b : ℤ) {n : ℕ} (hn : n < 2) :
    Function.Injective ((inverseImage hφ ℤ_[ℓ]).mapExtAddHom P (constantSheaf F ℓ ∅ b) n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨x, rfl⟩ := (bijective_extMap hρ e hρ' b n).2 x
  obtain ⟨E, hE⟩ := exists_mapExactFunctor_extMap (R := ℤ_[ℓ]) h e (constantIso F hρ ℓ b) n
  replace hx := (map_eq_zero_iff E E.injective).1 ((hE x).symm.trans hx)
  obtain rfl | rfl : n = 0 ∨ n = 1 := by lia
  · obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_eq_zero_iff] at hx
    rw [(C.bijective_map χ b P₀).1 (hx.trans (Functor.map_zero _ _ _).symm), Ext.mk₀_zero, map_zero]
  · rw [C.injective_map_one χ b P₀ (hx.trans (Ext.mapExactFunctor_zero ..).symm), map_zero]

variable {χ' : Character S} (hχ : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
  χ.value A (ρ.onGroup A g) = χ'.value A g) {b b' : ℤ} (hb : b + 1 = b') {n : ℕ}

include hρ' hχ

/-- The classes that vanish on the line bundle without its zero section are the multiples of the
Chern class. -/
theorem mapExactFunctor_puncture_eq_zero_iff
    (x : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) P (constantSheaf F ℓ ∅ b')
      (n + 2)) : x.mapExactFunctor (inverseImage hφ ℤ_[ℓ]) = 0 ↔
        ∃ y : Ext P (constantSheaf F ℓ ∅ b) n, y.comp (C.chern χ' hb) rfl = x := by
  obtain ⟨x, rfl⟩ := (bijective_extMap hρ e hρ' b' (n + 2)).2 x
  obtain ⟨E, hE⟩ := exists_mapExactFunctor_extMap (R := ℤ_[ℓ]) h e (constantIso F hρ ℓ b') (n + 2)
  rw [hE, map_eq_zero_iff E E.injective, C.map_eq_zero_iff χ hb]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (extMap_comp_chern hρ e C hχ hb y).symm⟩
  · rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := (bijective_extMap hρ e hρ' b n).2 y
    exact ⟨y, (bijective_extMap hρ e hρ' b' (n + 2)).1
      ((extMap_comp_chern hρ e C hχ hb y).trans hy)⟩

/-- If the product with the Chern class is injective, then all classes on the line bundle without
its zero section are restrictions. -/
theorem surjective_mapExtAddHom_puncture
    (hy : ∀ y : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) P
      (constantSheaf F ℓ ∅ b) n, y.comp (C.chern χ' hb) rfl = 0 → y = 0) :
    Function.Surjective ((inverseImage hφ ℤ_[ℓ]).mapExtAddHom P (constantSheaf F ℓ ∅ b')
      (n + 1)) := by
  intro z
  obtain ⟨E, hE⟩ := exists_mapExactFunctor_extMap (R := ℤ_[ℓ]) h e (constantIso F hρ ℓ b') (n + 1)
  obtain ⟨z, rfl⟩ := E.surjective z
  obtain ⟨x, rfl⟩ := (C.surjective_map_iff χ hb P₀ n).2 (fun y h ↦
    (bijective_extMap hρ e hρ' b n).1 ((hy _ ((extMap_comp_chern hρ e C hχ hb y).symm.trans
      ((congrArg _ h).trans (map_zero _)))).trans (map_zero _).symm)) z
  exact ⟨_, hE x⟩

end Puncture

end WebsterWilliamson.QuotientStack
