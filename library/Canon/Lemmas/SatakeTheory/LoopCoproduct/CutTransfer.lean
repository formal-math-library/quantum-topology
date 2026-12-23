/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.CutFibre
import Canon.Lemmas.SatakeTheory.PairData.ReadingSpelling

/-!
# Annihilators go from one fibre to another

A family of pairs of objects has a fibre at the origin and one at a point where the roots are apart.
A class which annihilates the restrictions of a family of classes to the first fibre is carried to
one which annihilates the restrictions to the second fibre. The categories of modules and the
constant sheaves may be spelled in any way.

## Main results

* `SatakeTheory.isFibreClass_of_iso`: restriction to a fibre for any spelling of constant sheaves.
* `SatakeTheory.annihilates_of_hasCutFibre`
-/

universe w t v v' u u' d

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian DerivedCategory LanglandsSatake
open scoped TensorProduct

noncomputable section

namespace SatakeTheory

section Source

variable {D D₀ : Type*} [Category* D] [HasShift D ℤ] [Category* D₀] [HasShift D₀ ℤ] {J : D₀ ⥤ D}
  [J.CommShift ℤ] {O O' K : D} {O₀ O₀' K₀ : D₀} {t : O ⟶ K} {t₀ : O₀ ⟶ K₀} {a e : ℤ}
  {γ : ShiftedHom O (J.obj O₀) e} {γ' : ShiftedHom O' (J.obj O₀') e} {y : ShiftedHom O K a}
  {y₀ : ShiftedHom O₀ K₀ a}

/-- Restriction to a fibre after a change of the constant sheaves. -/
theorem IsFibreClass.comp_left (H : IsFibreClass J γ t t₀ y y₀) {φ : O' ⟶ O} {φ₀ : O₀' ⟶ O₀}
    (h : γ' ≫ (J.map φ₀)⟦e⟧' = φ ≫ γ) :
    IsFibreClass J γ' (φ ≫ t) (φ₀ ≫ t₀) (φ ≫ y) (φ₀ ≫ y₀) := by
  obtain ⟨r, hr, hy⟩ := H
  refine ⟨r, ?_, ?_⟩
  · rw [Category.assoc, hr, ← Category.assoc, ← h, Category.assoc, ← Functor.map_comp, ← J.map_comp]
  · simp only [ShiftedHom.comp, ShiftedHom.map, Functor.map_comp, Category.assoc] at hy ⊢
    rw [hy, ← reassoc_of% h]

end Source

section Cut

variable {C₀ : Type*} [Category* C₀] [Abelian C₀] [HasDerivedCategory C₀]
  {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory C]

/-- The derived form of a class followed by an image. -/
theorem derivedClass_comp_map (j : C₀ ⥤ C) [j.Additive] [PreservesFiniteLimits j]
    [PreservesFiniteColimits j] {M : C} {N N' : C₀} {c : ℕ} (e : Ext.{w} M (j.obj N) c)
    (f : N ⟶ N') : derivedClass j (e.comp (Ext.mk₀ (j.map f)) (add_zero c)) =
      derivedClass j e ≫ (j.mapDerivedCategory.map ((singleFunctor C₀ 0).map f))⟦(c : ℤ)⟧' := by
  rw [derivedClass, derivedClass, Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀, Category.assoc,
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  exact (j.mapDerivedCategorySingleFunctor 0).inv.naturality f

variable {q : C₀ ⥤ C} {s : C ⥤ C} [(q ⋙ s).Additive] [PreservesFiniteLimits (q ⋙ s)]
  [PreservesFiniteColimits (q ⋙ s)] {n : ℕ} {c : ∀ R, Ext.{w} R (s.obj R) n}
  (hc : ∀ {R R' : C} (f : R ⟶ R'), (Ext.mk₀ f).comp (c R') (zero_add n) =
    (c R).comp (Ext.mk₀ (s.map f)) (add_zero n)) {O S : C} {O₀ S₀ : C₀} (e : S ≅ O) (e₀ : S₀ ≅ O₀)
  {K : DerivedCategory C} {K₀ : DerivedCategory C₀} {t : (singleFunctor C 0).obj S ⟶ K}
  {t₀ : (singleFunctor C₀ 0).obj S₀ ⟶ K₀} {a : ℤ} {y : ShiftedHom ((singleFunctor C 0).obj S) K a}
  {y₀ : ShiftedHom ((singleFunctor C₀ 0).obj S₀) K₀ a}

include hc in
/-- Restriction to a fibre cut out by a function, in other spellings of the constant sheaves. -/
theorem isFibreClass_of_iso {r : S ⟶ q.obj S₀}
    (H : IsFibreClass (q ⋙ s).mapDerivedCategory
      (derivedClass (q ⋙ s) ((Ext.mk₀ r).comp (c _) (zero_add n))) t t₀ y y₀) :
    IsFibreClass (q ⋙ s).mapDerivedCategory
      (derivedClass (q ⋙ s) ((Ext.mk₀ (e.inv ≫ r ≫ q.map e₀.hom)).comp (c _) (zero_add n)))
      ((singleFunctor C 0).map e.inv ≫ t) ((singleFunctor C₀ 0).map e₀.inv ≫ t₀)
      ((singleFunctor C 0).map e.inv ≫ y) ((singleFunctor C₀ 0).map e₀.inv ≫ y₀) := by
  refine H.comp_left ?_
  have h : ((Ext.mk₀ (e.inv ≫ r ≫ q.map e₀.hom)).comp (c _) (zero_add n)).comp
      (Ext.mk₀ ((q ⋙ s).map e₀.inv)) (add_zero n) =
        (Ext.mk₀ e.inv).comp ((Ext.mk₀ r).comp (c _) (zero_add n)) (zero_add n) := by
    rw [Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega), Functor.comp_map, ← hc,
      Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc, Category.assoc, Category.assoc,
      ← q.map_comp, e₀.hom_inv_id, q.map_id, Category.comp_id]
  rw [← derivedClass_comp_map, h, ← comp_derivedClass, Ext.mk₀_hom, ShiftedHom.mk₀_comp]

end Cut

section Annihilates

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory C] {O O' M : C}
  {K : DerivedCategory C} {a : ℕ} {t : (singleFunctor C 0).obj O ⟶ K}
  {y : ShiftedHom ((singleFunctor C 0).obj O) K (a : ℤ)} {z : ∀ n, Ext.{w} O M n}

/-- Annihilators after a map. -/
theorem Annihilates.gradedPre (h : Annihilates t y z) (φ : O' ⟶ O) :
    Annihilates ((singleFunctor C 0).map φ ≫ t) ((singleFunctor C 0).map φ ≫ y)
      (LanglandsSatake.gradedPre φ z) := fun n => by
  obtain ⟨g, hg, hy⟩ := h n
  refine ⟨g, ?_, ?_⟩
  · rw [Category.assoc, hg, LanglandsSatake.gradedPre, Ext.comp_hom, Ext.mk₀_hom,
      ShiftedHom.mk₀_comp]
  · simp only [ShiftedHom.comp, Category.assoc] at hy ⊢
    rw [hy, comp_zero]

omit [HasExt.{w} C] in
/-- Classes extend to the constant sheaf in any spelling of it. -/
theorem surjective_comp_iso (e : O' ≅ O) {t : (singleFunctor C 0).obj O' ⟶ K}
    {N : DerivedCategory C} {i : ℤ}
    (h : Function.Surjective fun g : ShiftedHom K N i => t ≫ g) :
    Function.Surjective fun g : ShiftedHom K N i => ((singleFunctor C 0).map e.inv ≫ t) ≫ g :=
  fun z => (h ((singleFunctor C 0).map e.hom ≫ z)).imp fun g hg => by
    change (_ ≫ t) ≫ g = z
    change t ≫ g = _ at hg
    rw [Category.assoc, hg, ← Category.assoc, ← Functor.map_comp, e.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]

end Annihilates

section Transfer

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ} [∀ P, HasExt.{w} (M P)]
  [∀ P, EnoughInjectives (M P)] {k : Type t} [Field k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)]
  {T T₀ T₁ Y : V} {X X' : M T} {X₀ X₀' : M T₀} {X₁ X₁' : M T₁}
  {F₀ : FactorFibre.{t, w} k X X' X₀ X₀'} {F₁ : FactorFibre.{t, w} k X X' X₁ X₁'} {Q Q' : M Y}
  {G₀ : M ((E.tensor.obj T₀).obj Y) ⥤ M ((E.tensor.obj T).obj Y)}
  {G₁ : M ((E.tensor.obj T₁).obj Y) ⥤ M ((E.tensor.obj T).obj Y)}
  {C₀ C₁ : M ((E.tensor.obj T).obj Y) ⥤ M ((E.tensor.obj T).obj Y)}
  {c₀ : ∀ R, Ext.{w} R (C₀.obj R) 1} {c₁ : ∀ R, Ext.{w} R (C₁.obj R) 1}
  (fibre₀ : PairingWindows.HasCutFibre (E := E) F₀ (Q := Q) (Q' := Q') (G := G₀) (G' := C₀) c₀)
  (fibre₁ : PairingWindows.HasCutFibre (E := E) F₁ (Q := Q) (Q' := Q') (G := G₁) (G' := C₁) c₁)
  -- the spellings of the categories
  {𝓟 𝓟₀ 𝓟₁ : Type u} [Category.{v} 𝓟] [Category.{v} 𝓟₀] [Category.{v} 𝓟₁] [Abelian 𝓟]
  [Abelian 𝓟₀] [Abelian 𝓟₁] [Linear k 𝓟] [Linear k 𝓟₀] [Linear k 𝓟₁] [HasExt.{w} 𝓟]
  [HasExt.{w} 𝓟₀] [HasExt.{w} 𝓟₁] [HasDerivedCategory.{d} 𝓟] [HasDerivedCategory.{d} 𝓟₀]
  [HasDerivedCategory.{d} 𝓟₁] (eP : (⟨𝓟⟩ : LinearCategory k) = ⟨M ((E.tensor.obj T).obj Y)⟩)
  (eP₀ : (⟨𝓟₀⟩ : LinearCategory k) = ⟨M ((E.tensor.obj T₀).obj Y)⟩)
  (eP₁ : (⟨𝓟₁⟩ : LinearCategory k) = ⟨M ((E.tensor.obj T₁).obj Y)⟩)
  -- the modules
  {O L S : 𝓟} {O₀ L₀ S₀ : 𝓟₀} {O₁ L₁ S₁ : 𝓟₁} (hO : HEq O (((E.ext T Y).obj X).obj Q))
  (hL : HEq L (((E.ext T Y).obj X').obj Q')) (hO₀ : HEq O₀ (((E.ext T₀ Y).obj X₀).obj Q))
  (hL₀ : HEq L₀ (((E.ext T₀ Y).obj X₀').obj Q')) (hO₁ : HEq O₁ (((E.ext T₁ Y).obj X₁).obj Q))
  (hL₁ : HEq L₁ (((E.ext T₁ Y).obj X₁').obj Q')) (e : S ≅ O) (e₀ : S₀ ≅ O₀) (e₁ : S₁ ≅ O₁)
  (hS : ∀ φ : S ⟶ S, ∃ θ : 𝟭 𝓟 ⟶ 𝟭 𝓟, θ.app S = φ)
  -- the functors
  {q₀ : 𝓟₀ ⥤ 𝓟} {q₁ : 𝓟₁ ⥤ 𝓟} {s₀ s₁ : 𝓟 ⥤ 𝓟} [(q₀ ⋙ s₀).Additive]
  [PreservesFiniteLimits (q₀ ⋙ s₀)] [PreservesFiniteColimits (q₀ ⋙ s₀)] [(q₁ ⋙ s₁).Additive]
  [PreservesFiniteLimits (q₁ ⋙ s₁)] [PreservesFiniteColimits (q₁ ⋙ s₁)] (hq₀ : HEq q₀ G₀)
  (hq₁ : HEq q₁ G₁) (hs₀ : HEq s₀ C₀) (hs₁ : HEq s₁ C₁) {d₀ : ∀ R, Ext.{w} R (s₀.obj R) 1}
  {d₁ : ∀ R, Ext.{w} R (s₁.obj R) 1} (hd₀ : HEq d₀ c₀) (hd₁ : HEq d₁ c₁)
  (nat₀ : ∀ {R R' : 𝓟} (f : R ⟶ R'), (Ext.mk₀ f).comp (d₀ R') (zero_add 1) =
    (d₀ R).comp (Ext.mk₀ (s₀.map f)) (add_zero 1))
  (nat₁ : ∀ {R R' : 𝓟} (f : R ⟶ R'), (Ext.mk₀ f).comp (d₁ R') (zero_add 1) =
    (d₁ R).comp (Ext.mk₀ (s₁.map f)) (add_zero 1))
  -- the products of classes
  {ξ : ∀ n, Ext.{w} X X' n} {u₀ : ∀ n, Ext.{w} X₀ X₀' n} {u₁ : ∀ n, Ext.{w} X₁ X₁' n}
  (hu₀ : ∀ n, gysinClass F₀.push F₀.γ rfl (u₀ n) = (ξ n).comp F₀.cls (add_comm n 1))
  (hu₁ : ∀ n, gysinClass F₁.push F₁.γ rfl (u₁ n) = (ξ n).comp F₁.cls (add_comm n 1))
  {z₀ : (∀ n, Ext.{w} Q Q' n) → ∀ n, Ext.{w} O₀ L₀ n}
  (hz₀ : ∀ v, HEq (z₀ v) (gradedComp (gradedMap ((E.ext T₀ Y).flip.obj Q) u₀)
    (gradedMap ((E.ext T₀ Y).obj X₀') v)))
  {v : ∀ n, Ext.{w} Q Q' n} {z₁ : ∀ n, Ext.{w} O₁ L₁ n}
  (hz₁ : HEq z₁ (gradedComp (gradedMap ((E.ext T₁ Y).flip.obj Q) u₁)
    (gradedMap ((E.ext T₁ Y).obj X₁') v)))
  -- the classes on the closed subsets
  {a : ℕ} {K : DerivedCategory 𝓟} {K₀ : DerivedCategory 𝓟₀} {K₁ : DerivedCategory 𝓟₁}
  {t : (singleFunctor 𝓟 0).obj S ⟶ K} {t₀ : (singleFunctor 𝓟₀ 0).obj S₀ ⟶ K₀}
  {t₁ : (singleFunctor 𝓟₁ 0).obj S₁ ⟶ K₁} {y : ShiftedHom ((singleFunctor 𝓟 0).obj S) K (a : ℤ)}
  {y₀ : ShiftedHom ((singleFunctor 𝓟₀ 0).obj S₀) K₀ (a : ℤ)}
  {y₁ : ShiftedHom ((singleFunctor 𝓟₁ 0).obj S₁) K₁ (a : ℤ)} {r₀ : S ⟶ q₀.obj S₀} [IsIso r₀]
  {r₁ : S ⟶ q₁.obj S₁} [IsIso r₁]
  (hy₀ : IsFibreClass (q₀ ⋙ s₀).mapDerivedCategory
    (derivedClass (q₀ ⋙ s₀) ((Ext.mk₀ r₀).comp (d₀ _) (zero_add 1))) t t₀ y y₀)
  (hy₁ : IsFibreClass (q₁ ⋙ s₁).mapDerivedCategory
    (derivedClass (q₁ ⋙ s₁) ((Ext.mk₀ r₁).comp (d₁ _) (zero_add 1))) t t₁ y y₁)
  (hM : ∀ i : ℤ, Function.Surjective fun g : ShiftedHom K ((singleFunctor 𝓟 0).obj L) i => t ≫ g)
  (hM₀ : ∀ i : ℤ, Function.Injective fun g : ShiftedHom K
    ((q₀ ⋙ s₀).mapDerivedCategory.obj ((singleFunctor 𝓟₀ 0).obj L₀)) i => t ≫ g)
  (hM₁ : ∀ i : ℤ, Function.Injective fun g : ShiftedHom K
    ((q₁ ⋙ s₁).mapDerivedCategory.obj ((singleFunctor 𝓟₁ 0).obj L₁)) i => t ≫ g)
  (hK₁ : ∀ i : ℤ, Function.Surjective fun g : ShiftedHom K₁ ((singleFunctor 𝓟₁ 0).obj L₁) i =>
    t₁ ≫ g)

include fibre₀ fibre₁ eP eP₀ eP₁ e hO hL hO₀ hL₀ hO₁ hL₁ hS hq₀ hq₁ hs₀ hs₁ hd₀ hd₁ nat₀ nat₁
  hu₀ hu₁ hz₀ hz₁ hy₀ hy₁ hM hM₀ hM₁ hK₁ in
/-- **Annihilators go from one fibre to another.** -/
theorem annihilates_of_hasCutFibre (h : ∀ v, Annihilates t₀ y₀ (gradedPre e₀.hom (z₀ v))) :
    Annihilates t₁ y₁ (gradedPre e₁.hom z₁) := by
  cases eP; cases eP₀; cases eP₁; cases hO; cases hL; cases hO₀; cases hL₀; cases hO₁; cases hL₁
  cases hq₀; cases hq₁; cases hs₀; cases hs₁; cases hd₀; cases hd₁; cases hz₁
  have hr₀ : F₀.restrict ξ = u₀ := funext fun n => (F₀.gysin_bijective n).1
    ((gysinClass_fibreRestrict k F₀.push F₀.gysin_bijective F₀.cls ξ n).trans (hu₀ n).symm)
  have hr₁ : F₁.restrict ξ = u₁ := funext fun n => (F₁.gysin_bijective n).1
    ((gysinClass_fibreRestrict k F₁.push F₁.gysin_bijective F₁.cls ξ n).trans (hu₁ n).symm)
  have inj : ∀ {N : DerivedCategory (M ((E.tensor.obj T).obj Y))} {i : ℤ},
      (Function.Injective fun g : ShiftedHom K N i => t ≫ g) →
      Function.Injective fun g : ShiftedHom K N i => ((singleFunctor _ 0).map e.inv ≫ t) ≫ g :=
    fun hi g g' hg => hi ((cancel_epi ((singleFunctor _ 0).map e.inv)).1 (by simpa using hg))
  have h₀ : ∀ v, Annihilates ((singleFunctor _ 0).map e₀.inv ≫ t₀)
      ((singleFunctor _ 0).map e₀.inv ≫ y₀)
      (productClasses k (E.ext T₀ Y) X₀ X₀' Q Q' (F₀.restrict ξ) v) := fun v => by
    have h₁ := (h v).gradedPre e₀.inv
    rw [hr₀]
    rwa [eq_of_heq (hz₀ v), gradedPre_gradedPre, e₀.inv_hom_id, gradedPre_id] at h₁
  have hO : ∀ φ : ((E.ext T Y).obj X).obj Q ⟶ ((E.ext T Y).obj X).obj Q,
      ∃ θ : 𝟭 (M ((E.tensor.obj T).obj Y)) ⟶ 𝟭 _, θ.app (((E.ext T Y).obj X).obj Q) = φ :=
    fun φ => (hS (e.hom ≫ φ ≫ e.inv)).imp fun θ hθ => by
      have h₁ : e.hom ≫ θ.app _ = θ.app S ≫ e.hom := θ.naturality e.hom
      rw [hθ, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id] at h₁
      exact (cancel_epi e.hom).1 h₁
  have h₁ := annihilates_family_of_fibre fibre₀ hO (isFibreClass_of_iso nat₀ e e₀ hy₀)
    (fun i => inj (hM₀ i)) (fun i => surjective_comp_iso e (hM i)) h₀
  have h₂ := (annihilates_fibre_of_family fibre₁ hO (isFibreClass_of_iso nat₁ e e₁ hy₁)
    (fun i => inj (hM₁ i)) (fun i => surjective_comp_iso e₁ (hK₁ i)) h₁ v).gradedPre e₁.hom
  rwa [hr₁, ← Category.assoc, ← Category.assoc, ← Functor.map_comp, e₁.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp] at h₂

end Transfer

end SatakeTheory

end
