import Canon.Lemmas.MainEquivalence.Commutators.ModulePairs

/-!
# Images of colours acting on modules

A functor of colours and a functor of modules that keep what acts take the values of colours on
modules to such values, and colours that act in turn to such colours.  If the functor of modules is
an equivalence on those without colours, then maps of values are seen on their images.

## Main definitions and results

* `SatakeTheory.MainEquivalence.KeepsActions`: the functors.
* `SatakeTheory.MainEquivalence.IdentifiesModules`: equivalences on modules without colours.
* `SatakeTheory.MainEquivalence.ModuleAction.image`, `SatakeTheory.MainEquivalence.ActInTurn.image`
* `SatakeTheory.MainEquivalence.ModuleAction.isMap_of_image`: **maps of values are seen on images.**
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement
open LanglandsTheory.RanTuples (wholeObj)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {𝒳 𝒴 𝒳₁ 𝒴₁ : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒳₁] [Category* 𝒴₁]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳}
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₁' : 𝒴₁ ⥤ PlainOperator.{u + 1}} {c₁ : 𝒴₁ ⥤ 𝒳₁}
  {G : 𝒳 ⥤ 𝒳₁} {H : 𝒴 ⥤ 𝒴₁} {r s t q n : ℕ} {e : Fin (r + 1) → Fin t}
  {l : Fin s → Fin t} {φ : Fin (r + 1) → Fin (n + 1)} {ψ : Fin (q + 1) → Fin (n + 1)}
  {A V V' O T : 𝒳} {F N N' M M' : 𝒴}

variable (P P' c P₁ P₁' c₁ G H) in
/-- Functors of colours and of modules, which keep what acts. -/
structure KeepsActions : Prop where
  colours : KeepsLifts P P₁ (𝟭 _) G
  modules : KeepsLifts P' P₁' (𝟭 _) H
  comp_eq : H ⋙ c₁ = c ⋙ G

variable (P' P₁' H) in
/-- The functor `H` is an equivalence on modules without colours. -/
def IdentifiesModules : Prop :=
  ∀ ⦃t : ℕ⦄ ⦃M M' : 𝒴⦄ (_ : P'.obj M = PlainOperator.moduleObject t)
    (_ : P'.obj M' = PlainOperator.moduleObject t) ⦃f : H.obj M ⟶ H.obj M'⦄
    (_ : P₁'.IsHomLift (𝟙 (PlainOperator.moduleObject t)) f),
      ∃! g : M ⟶ M', P'.IsHomLift (𝟙 (PlainOperator.moduleObject t)) g ∧ H.map g = f

variable (hH : KeepsActions P P' c P₁ P₁' c₁ G H)

include hH in
private theorem comp_image {x y : 𝒴} {v w : 𝒳} {a : x ⟶ y} {i : c.obj y ⟶ v} {j : c.obj x ⟶ w}
    {k : w ⟶ v} (h : c.map a ≫ i = j ≫ k) :
    c₁.map (H.map a) ≫ eqToHom (Functor.congr_obj hH.comp_eq y) ≫ G.map i =
      (eqToHom (Functor.congr_obj hH.comp_eq x) ≫ G.map j) ≫ G.map k := by
  have h := congrArg G.map h
  have e : c₁.map (H.map a) = eqToHom (Functor.congr_obj hH.comp_eq x) ≫ G.map (c.map a) ≫
    eqToHom (Functor.congr_obj hH.comp_eq y).symm := Functor.congr_hom hH.comp_eq a
  rw [G.map_comp, G.map_comp] at h
  simp [e, h]

private theorem comp_map {x y z w : 𝒴} {a : x ⟶ y} {b : y ⟶ z} {d : x ⟶ w} {f : w ⟶ z}
    (h : a ≫ b = d ≫ f) : H.map a ≫ H.map b = H.map d ≫ H.map f := by
  rw [← H.map_comp, h, H.map_comp]

include hH in
/-- Images of arrows of colours. -/
private theorem isHomLift_image {x : 𝒴} {X Y : FactorisationOperad.{u + 1}} {f : X ⟶ Y} {y : 𝒳}
    {t : c.obj x ⟶ y} (ht : P.IsHomLift f t) :
    P₁.IsHomLift f (eqToHom (Functor.congr_obj hH.comp_eq x) ≫ G.map t) := by
  have h : P₁.IsHomLift f (G.map t) := hH.colours.isHomLift ht
  infer_instance

namespace ModuleAction

/-- Images of values are values. -/
@[simps]
def image (E : ModuleAction P P' c e l V N M) :
    ModuleAction P₁ P₁' c₁ e l (G.obj V) (H.obj N) (H.obj M) where
  pair := H.obj E.pair
  colour := eqToIso (Functor.congr_obj hH.comp_eq E.pair) ≪≫ G.mapIso E.colour
  isHomLift_colour := isHomLift_image hH E.isHomLift_colour
  module := H.map E.module
  isStronglyCocartesian_module := hH.modules.isStronglyCocartesian E.isStronglyCocartesian_module
  value := H.map E.value
  isStronglyCocartesian_value := hH.modules.isStronglyCocartesian E.isStronglyCocartesian_value

variable {E : ModuleAction P P' c e l V N M} {E' : ModuleAction P P' c e l V' N' M'} {v : V ⟶ V'}
  {n : N ⟶ N'} {f : M ⟶ M'}

/-- Images of maps of values. -/
theorem IsMap.image (h : E.IsMap E' v n f) :
    (E.image hH).IsMap (E'.image hH) (G.map v) (H.map n) (H.map f) := by
  obtain ⟨u, hu, h₁, h₂, h₃⟩ := h
  exact ⟨H.map u, hH.modules.isHomLift hu, comp_image hH h₁, comp_map h₂, comp_map h₃⟩

end ModuleAction

variable {x : T ⟶ A} {y : T ⟶ V} {o : T ⟶ O}
  {E₁ : ModuleAction P P' c (id : Fin (r + 1) → Fin (r + 1)) Fin.elim0 A F M}
  {E₂ : ModuleAction P P' c ψ φ V M N}
  {E : ModuleAction P P' c (id : Fin (n + 1) → Fin (n + 1)) Fin.elim0 O F N}

/-- Images of colours that act in turn. -/
theorem ActInTurn.image (h : ActInTurn x y o E₁ E₂ E) :
    ActInTurn (G.map x) (G.map y) (G.map o) (E₁.image hH) (E₂.image hH) (E.image hH) := by
  obtain ⟨W, a, b, d, t, ha, hb, ht, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  exact ⟨H.obj W, H.map a, H.map b, H.map d, _, hH.modules.isStronglyCocartesian ha,
    hH.modules.isStronglyCocartesian hb, isHomLift_image hH ht, comp_image hH h₁, comp_image hH h₂,
    comp_image hH h₃, comp_map h₄, comp_map h₅, comp_map h₆⟩

/-- **Maps of values are seen on images.** -/
theorem ModuleAction.isMap_of_image (hc : IsColouring P P' c) (hc₁ : IsColouring P₁ P₁' c₁)
    (hi : IdentifiesModules P' P₁' H) {E : ModuleAction P P' c e l V N M}
    {E' : ModuleAction P P' c e l V' N' M'} {v : V ⟶ V'} (hv : P.IsHomLift (𝟙 (wholeObj.{u} r)) v)
    {n : N ⟶ N'} (hn : P'.IsHomLift (𝟙 (PlainOperator.moduleObject s)) n) {f : M ⟶ M'}
    (hf : P'.IsHomLift (𝟙 (PlainOperator.moduleObject t)) f)
    (h : (E.image hH).IsMap (E'.image hH) (G.map v) (H.map n) (H.map f)) : E.IsMap E' v n f := by
  obtain ⟨u', hu', h₁, h₂, h₃⟩ := h
  obtain ⟨w, ⟨hw, hw₁, hw₂⟩, -⟩ := E.existsUnique_pairMap hc E' hv hn
  obtain rfl : u' = H.map w := ((E.image hH).existsUnique_pairMap hc₁ (E'.image hH)
    (hH.colours.isHomLift hv) (hH.modules.isHomLift hn)).unique ⟨hu', h₁, h₂⟩
      ⟨hH.modules.isHomLift hw, comp_image hH hw₁, comp_map hw₂⟩
  obtain ⟨g, ⟨hg, hg'⟩, -⟩ := E.isStronglyCocartesian_value.existsUnique_comp
    (Category.comp_id (actAt e l)) (E'.isStronglyCocartesian_value.toIsHomLift.comp_left_id hw)
  refine ⟨w, hw, hw₁, hw₂, ?_⟩
  rw [← hg']
  refine congrArg (E.value ≫ ·) ((hi (IsHomLift.domain_eq P' (𝟙 _) f)
    (IsHomLift.codomain_eq P' (𝟙 _) f) (hH.modules.isHomLift hf)).unique ⟨hf, rfl⟩ ⟨hg, ?_⟩)
  exact (hH.modules.isStronglyCocartesian E.isStronglyCocartesian_value).hom_ext
    (hH.modules.isHomLift hg) (hH.modules.isHomLift hf)
    (((H.map_comp _ _).symm.trans (congrArg H.map hg')).trans ((H.map_comp _ _).trans h₃.symm))

end SatakeTheory.MainEquivalence

end
