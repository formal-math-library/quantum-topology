import Canon.Lemmas.MainEquivalence.Commutators.ActingInTurn
import Canon.Lemmas.MainEquivalence.Commutators.ModuleMaps
import Canon.Lemmas.MainEquivalence.Commutators.TurnMaps

/-!
# Functors of values of colours

The values of colours on a fixed module without labels are a functor of the colours.  If two colours
act in turn, then the second one takes the values of the first to those of their join, also on maps
of the first colours.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ValueFunctor`: the values of colours on a module.
* `SatakeTheory.MainEquivalence.ValueFunctor.IsValue`: values of colours whose images are given.
* `SatakeTheory.MainEquivalence.ValueFunctor.exists_turnValues`: **colours that act in turn.**
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement
open LanglandsTheory.RanTuples (wholeObj)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {𝒳 𝒴 𝒳₁ 𝒴₁ : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒳₁] [Category* 𝒴₁]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳}
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₁' : 𝒴₁ ⥤ PlainOperator.{u + 1}} {c₁ : 𝒴₁ ⥤ 𝒳₁}
  {G : 𝒳 ⥤ 𝒳₁} {H : 𝒴 ⥤ 𝒴₁} {n : ℕ}

variable (P' P₁ P₁' c₁ H) in
/-- The values of colours on the module `F` without labels, naturally in the colours. -/
structure ValueFunctor (F : 𝒴) {ℬ : Type*} [Category* ℬ] (ι : ℬ ⥤ P₁.Fiber (wholeObj.{u} n)) where
  /-- The values. -/
  value : ℬ ⥤ 𝒴
  isHomLift_value {B B' : ℬ} (f : B ⟶ B') :
    P'.IsHomLift (𝟙 (PlainOperator.moduleObject (n + 1))) (value.map f)
  /-- The actions. -/
  action (B : ℬ) : ModuleAction P₁ P₁' c₁ (id : Fin (n + 1) → Fin (n + 1)) Fin.elim0 (ι.obj B).1
    (H.obj F) (H.obj (value.obj B))
  isMap_action {B B' : ℬ} (f : B ⟶ B') :
    (action B).IsMap (action B') (ι.map f).1 (𝟙 _) (H.map (value.map f))

namespace ValueFunctor

variable {F : 𝒴} {ℬ : Type*} [Category* ℬ] {ι : ℬ ⥤ P₁.Fiber (wholeObj.{u} n)}
  (Y : ValueFunctor P' P₁ P₁' c₁ H F ι) {B B' : ℬ} {O O' : 𝒳}
  (hH : KeepsActions P P' c P₁ P₁' c₁ G H)

/-- The action `E` of a colour is that of its image. -/
def IsValue (b : G.obj O ≅ (ι.obj B).1)
    (E : ModuleAction P P' c (id : Fin (n + 1) → Fin (n + 1)) Fin.elim0 O F (Y.value.obj B)) :
    Prop :=
  P₁.IsHomLift (𝟙 (wholeObj.{u} n)) b.hom ∧ (E.image hH).IsMap (Y.action B) b.hom (𝟙 _) (𝟙 _)

variable {hH} in
/-- Colours with given images act with the given values. -/
theorem exists_isValue (hc : IsColouring P P' c) (hc₁ : IsColouring P₁ P₁' c₁)
    (hi : IdentifiesModules P' P₁' H) (hO : P.obj O = wholeObj.{u} n) {b : G.obj O ≅ (ι.obj B).1}
    (hb : P₁.IsHomLift (𝟙 (wholeObj.{u} n)) b.hom) : ∃ E, Y.IsValue hH b E := by
  have hF₁ : P₁'.obj (H.obj F) = PlainOperator.moduleObject 0 :=
    have := (Y.action B).isStronglyCocartesian_module
    IsHomLift.codomain_eq P₁' (PlainOperator.toModule ⟨wholeObj.{u} n, 0⟩) (Y.action B).module
  have hF : P₁'.IsHomLift (𝟙 (P'.obj F)) (H.map (𝟙 F)) := hH.modules.isHomLift (IsHomLift.id rfl)
  have hM := Y.isHomLift_value (𝟙 B)
  obtain ⟨E, hE⟩ := ModuleAction.exists_of_image hc hc₁ hH hi hO
    ((IsHomLift.domain_eq P₁' (𝟙 (P'.obj F)) (H.map (𝟙 F))).symm.trans hF₁)
    (IsHomLift.domain_eq P' (𝟙 (PlainOperator.moduleObject (n + 1))) (Y.value.map (𝟙 B))) hb
    (Y.action B)
  exact ⟨E, hb, hE⟩

variable {Y hH} in
/-- Maps of colours give maps of the values of their images. -/
theorem IsValue.isMap (hc₁ : IsColouring P₁ P₁' c₁) {b : G.obj O ≅ (ι.obj B).1}
    {b' : G.obj O' ≅ (ι.obj B').1}
    {E : ModuleAction P P' c (id : Fin (n + 1) → Fin (n + 1)) Fin.elim0 O F (Y.value.obj B)}
    {E' : ModuleAction P P' c (id : Fin (n + 1) → Fin (n + 1)) Fin.elim0 O' F (Y.value.obj B')}
    (h : Y.IsValue hH b E) (h' : Y.IsValue hH b' E') (f : B ⟶ B') :
    (E.image hH).IsMap (E'.image hH) (b.hom ≫ (ι.map f).1 ≫ b'.inv) (𝟙 _)
      (H.map (Y.value.map f)) := by
  have hF : P₁'.obj (H.obj F) = PlainOperator.moduleObject 0 :=
    have := (E.image hH).isStronglyCocartesian_module
    IsHomLift.codomain_eq P₁' (PlainOperator.toModule ⟨wholeObj.{u} n, 0⟩) (E.image hH).module
  have hM : P₁'.obj (H.obj (Y.value.obj B')) = PlainOperator.moduleObject (n + 1) :=
    have := (E'.image hH).isStronglyCocartesian_value
    IsHomLift.codomain_eq P₁' (actAt id Fin.elim0) (E'.image hH).value
  have := h.2.comp ((Y.isMap_action f).comp (ModuleAction.IsMap.inv hc₁ h'.1 (n := Iso.refl _)
    (IsHomLift.id hF) (f := Iso.refl _) (IsHomLift.id hM) h'.2))
  simpa using this

variable {r q : ℕ} {φ : Fin (r + 1) → Fin (n + 1)} {ψ : Fin (q + 1) → Fin (n + 1)}
  {h : AreJointlySurjective φ ψ} {ℬ₀ : Type*} [Category* ℬ₀]
  {ι₀ : ℬ₀ ⥤ P₁.Fiber (wholeObj.{u} r)} {Y₀ : ValueFunctor P' P₁ P₁' c₁ H F ι₀} {U U' : ℬ₀}
  {A A' V T T' : 𝒳} {x : T ⟶ A} {y : T ⟶ V} {o : T ⟶ O} {x' : T' ⟶ A'} {y' : T' ⟶ V}
  {o' : T' ⟶ O'}

variable {Y hH} in
/-- **Maps of the colours that act first.** -/
theorem exists_turnValues (hc : IsColouring P P' c) (hc₁ : IsColouring P₁ P₁' c₁)
    (hi : IdentifiesModules P' P₁' H) (hP : HasTuples P) (hP₁ : HasTuples P₁)
    (hx : P.IsStronglyCocartesian (positionMap (pairColours.{u + 1} r q) (0 : Fin 2)) x)
    (hy : P.IsStronglyCocartesian (positionMap (pairColours.{u + 1} r q) (1 : Fin 2)) y)
    (ho : P.IsStronglyCocartesian (joinPair.{u + 1} h (Equiv.refl _)) o)
    (hx' : P.IsStronglyCocartesian (positionMap (pairColours.{u + 1} r q) (0 : Fin 2)) x')
    (hy' : P.IsStronglyCocartesian (positionMap (pairColours.{u + 1} r q) (1 : Fin 2)) y')
    (ho' : P.IsStronglyCocartesian (joinPair.{u + 1} h (Equiv.refl _)) o')
    {a : G.obj A ≅ (ι₀.obj U).1} {a' : G.obj A' ≅ (ι₀.obj U').1} {b : G.obj O ≅ (ι.obj B).1}
    {b' : G.obj O' ≅ (ι.obj B').1}
    {E₁ : ModuleAction P P' c (id : Fin (r + 1) → Fin (r + 1)) Fin.elim0 A F (Y₀.value.obj U)}
    {E₁' : ModuleAction P P' c (id : Fin (r + 1) → Fin (r + 1)) Fin.elim0 A' F (Y₀.value.obj U')}
    {E₃ : ModuleAction P P' c (id : Fin (n + 1) → Fin (n + 1)) Fin.elim0 O F (Y.value.obj B)}
    {E₃' : ModuleAction P P' c (id : Fin (n + 1) → Fin (n + 1)) Fin.elim0 O' F (Y.value.obj B')}
    (h₁ : Y₀.IsValue hH a E₁) (h₁' : Y₀.IsValue hH a' E₁') (h₃ : Y.IsValue hH b E₃)
    (h₃' : Y.IsValue hH b' E₃') {κ : U ⟶ U'} {g : B ⟶ B'} {w : G.obj T ⟶ G.obj T'}
    (hwx : w ≫ G.map x' = G.map x ≫ a.hom ≫ (ι₀.map κ).1 ≫ a'.inv)
    (hwy : w ≫ G.map y' = G.map y)
    (hwo : w ≫ G.map o' = G.map o ≫ b.hom ≫ (ι.map g).1 ≫ b'.inv) :
    ∃ (E₂ : ModuleAction P P' c ψ φ V (Y₀.value.obj U) (Y.value.obj B))
      (E₂' : ModuleAction P P' c ψ φ V (Y₀.value.obj U') (Y.value.obj B')),
      ActInTurn x y o E₁ E₂ E₃ ∧ ActInTurn x' y' o' E₁' E₂' E₃' ∧
        E₂.IsMap E₂' (𝟙 V) (Y₀.value.map κ) (Y.value.map g) := by
  obtain ⟨E₂, h₂⟩ := exists_actInTurn hc hP hx hy ho E₁ E₃
  obtain ⟨E₂', h₂'⟩ := exists_actInTurn hc hP hx' hy' ho' E₁' E₃'
  refine ⟨E₂, E₂', h₂, h₂', ?_⟩
  have hV := IsHomLift.codomain_eq P (positionMap (pairColours.{u + 1} r q) (1 : Fin 2)) y
  refine E₂.isMap_of_image hH hc hc₁ hi (IsHomLift.id hV) (Y₀.isHomLift_value κ)
    (Y.isHomLift_value g) ?_
  have := (h₂.image hH).isMap hc₁ hP₁ (hH.colours.isStronglyCocartesian hx')
    (hH.colours.isStronglyCocartesian hy') (h₂'.image hH) hwx hwy hwo
    (hH.modules.isHomLift (Y₀.isHomLift_value κ)) (h₁.isMap hc₁ h₁' κ)
    (hH.modules.isHomLift (Y.isHomLift_value g)) (h₃.isMap hc₁ h₃' g)
  rwa [G.map_id]

end ValueFunctor

end SatakeTheory.MainEquivalence

end
