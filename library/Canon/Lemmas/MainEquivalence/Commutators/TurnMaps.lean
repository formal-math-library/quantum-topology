import Canon.Lemmas.MainEquivalence.Commutators.ModuleActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.LabelledActions
import Canon.Lemmas.SatakeTheory.Existence.Exchange.Tuples

/-!
# Maps of two colours that act in turn

Two colours act in turn on a module.  A map of the first colour gives a map of its values on the
module, and so a map of the values of the second colour on these.  It is the map of the values of
the join of both colours.

## Main results

* `SatakeTheory.PlainOperator.hom_ext`, `SatakeTheory.IsColouring.eq_of_parts`: operations, and arrows
  over them, are known by their colours and modules.
* `SatakeTheory.MainEquivalence.ActInTurn.isMap`: maps of the first of two colours.
-/

universe u w

open CategoryTheory InfinityCat LanglandsStatement SatakeTheory.ModuleFibre LanglandsTheory
  FactorisationOperad
open LanglandsTheory.RanTuples (wholeObj)
open LanglandsStatement.HeckeActionOperad (pairObject)

noncomputable section

namespace SatakeTheory

open HeckeActionOperad in
/-- **Operations** without scalars are known by their colours and their modules. -/
theorem PlainOperator.hom_ext {X Y : PlainOperator.{w}} {f g : X ⟶ Y}
    (h : PlainOperator.colours.map f = PlainOperator.colours.map g)
    (h' : f ≫ Y.toModule = g ≫ Y.toModule) : f = g := by
  have act (f : X ⟶ Y) (a : Fin X.points.index.card) :
      compAct f Y.toModule a = HeckeActionOperad.Hom.act f a := by
    rcases hb : (HeckeActionOperad.Hom.points f).index a with _ | b
    · exact (compAct_of_none f Y.toModule hb).trans (congrFun Option.map_id _)
    · exact (compAct_of_index f Y.toModule hb).trans
        (Option.not_isSome_iff_eq_none.1 (not_isSome_act f hb)).symm
  have before (f : X ⟶ Y) (a a' : Fin X.points.index.card) :
      compBefore f Y.toModule a a' ↔ HeckeActionOperad.Hom.before f a a' := by
    refine ⟨fun ⟨h₁, h₂, h⟩ => ?_, fun h => ?_⟩
    · rw [IsActingHecke, act] at h₁ h₂
      rcases h with h | h | ⟨b, -, hb, -⟩
      · exact h.2.2
      · exact absurd h₂.1 h.2
      · exact absurd h₁.1 (not_isSome_act f hb)
    · obtain ⟨h₁, h₂⟩ := HeckeActionOperad.Hom.acting_of_before f a a' h
      exact ⟨⟨(act f a).symm ▸ h₁.1, h₁.2⟩, ⟨(act f a').symm ▸ h₂.1, h₂.2⟩, .inl ⟨h₁.1, h₂.1, h⟩⟩
  have h₁ := fun a => congrFun (congrArg HeckeActionOperad.Hom.act h') a
  have h₂ := fun a a' => congrFun₂ (congrArg HeckeActionOperad.Hom.before h') a a'
  exact HeckeActionOperad.Hom.ext_of h (funext fun i => Fin.elim0 i)
    (fun a => (act f a).symm.trans ((h₁ a).trans (act g a)))
    (congrArg HeckeActionOperad.Hom.label h' :)
    fun a a' => (before f a a').symm.trans ((iff_of_eq (h₂ a a')).trans (before g a a'))

variable {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴]

/-- Arrows to a pair of colours and a module are equal if their colours and modules are. -/
theorem IsColouring.eq_of_parts {P : 𝒳 ⥤ FactorisationOperad.{w}} {P' : 𝒴 ⥤ PlainOperator.{w}}
    {c : 𝒴 ⥤ 𝒳} (hc : IsColouring P P' c) {X : PlainOperator.{w}} {a v z : 𝒴} {m : a ⟶ v}
    (hm : P'.IsStronglyCocartesian X.toModule m) {g g' : z ⟶ a} (h : c.map g = c.map g')
    (h' : g ≫ m = g' ≫ m) : g = g' := by
  obtain rfl := IsHomLift.domain_eq P' X.toModule m
  have h₁ := hc.isHomLift (f := P'.map g) (φ := g) inferInstance
  have h₂ := hc.isHomLift (f := P'.map g') (φ := g') inferInstance
  rw [← h] at h₂
  have h₃ : P'.IsHomLift (P'.map g ≫ (P'.obj a).toModule) (g ≫ m) := inferInstance
  have h₄ : P'.IsHomLift (P'.map g' ≫ (P'.obj a).toModule) (g' ≫ m) := inferInstance
  rw [← h'] at h₄
  have e : P'.map g = P'.map g' := PlainOperator.hom_ext
    ((IsHomLift.fac P _ (c.map g)).trans (IsHomLift.fac P _ (c.map g)).symm)
    ((IsHomLift.fac P' _ (g ≫ m)).trans (IsHomLift.fac P' _ (g ≫ m)).symm)
  exact hc.hom_ext hm (f := P'.map g) inferInstance (e ▸ inferInstance) h h'

namespace MainEquivalence

variable {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳}
  {r q n : ℕ} {φ : Fin (r + 1) → Fin (n + 1)} {ψ : Fin (q + 1) → Fin (n + 1)}
  {A A' V O O' T T' : 𝒳} {F F' N N' M M' : 𝒴} {x : T ⟶ A} {y : T ⟶ V} {o : T ⟶ O} {x' : T' ⟶ A'}
  {y' : T' ⟶ V} {o' : T' ⟶ O'}
  {E₁ : ModuleAction P P' c (id : Fin (r + 1) → Fin (r + 1)) Fin.elim0 A F M}
  {E₁' : ModuleAction P P' c (id : Fin (r + 1) → Fin (r + 1)) Fin.elim0 A' F' M'}
  {E₂ : ModuleAction P P' c ψ φ V M N} {E₂' : ModuleAction P P' c ψ φ V M' N'}
  {E : ModuleAction P P' c (id : Fin (n + 1) → Fin (n + 1)) Fin.elim0 O F N}
  {E' : ModuleAction P P' c (id : Fin (n + 1) → Fin (n + 1)) Fin.elim0 O' F' N'}

/-- **Maps of the first of two colours that act in turn**: the second colour acts on the map of the
values of the first as the join of both colours. -/
theorem ActInTurn.isMap (hc : IsColouring P P' c) (hP : HasTuples P)
    (hx : P.IsStronglyCocartesian (positionMap (pairColours.{u + 1} r q) (0 : Fin 2)) x')
    (hy : P.IsStronglyCocartesian (positionMap (pairColours.{u + 1} r q) (1 : Fin 2)) y')
    (hE : ActInTurn x y o E₁ E₂ E) (hE' : ActInTurn x' y' o' E₁' E₂' E') {κ : A ⟶ A'} {g : O ⟶ O'}
    {w : T ⟶ T'} (hwx : w ≫ x' = x ≫ κ) (hwy : w ≫ y' = y) (hwo : w ≫ o' = o ≫ g) {f : F ⟶ F'}
    {m : M ⟶ M'} (hm' : P'.IsHomLift (𝟙 (PlainOperator.moduleObject (r + 1))) m)
    (hm : E₁.IsMap E₁' κ f m) {m' : N ⟶ N'}
    (hn : P'.IsHomLift (𝟙 (PlainOperator.moduleObject (n + 1))) m') (hg : E.IsMap E' g f m') :
    E₂.IsMap E₂' (𝟙 V) m m' := by
  obtain ⟨W, a, b, d, t, ha, hb, ht, hat, hbt, hdt, hab, had, hbd⟩ := hE
  obtain ⟨W', a', b', d', t', ha', hb', ht', hat', hbt', hdt', hab', had', hbd'⟩ := hE'
  obtain ⟨u₁, hu₁, hu₁c, hu₁m, hu₁v⟩ := hm
  obtain ⟨u, hu, huc, hum, huv⟩ := hg
  have := E₂.isHomLift_colour
  have := E₂'.isHomLift_colour
  -- the map of the second colour beside the values of the first
  obtain ⟨v, ⟨hv, hvc, hvm⟩, -⟩ := hc.existsUnique_id E₂'.isStronglyCocartesian_module
    (γ := E₂.colour.hom ≫ E₂'.colour.inv) inferInstance (b := E₂.module ≫ m)
      (E₂.isStronglyCocartesian_module.toIsHomLift.comp_right_id hm')
  -- the map of both colours beside the module
  have h₀ : P.IsStronglyCocartesian (positionMap (pairObject.{u + 1} r q).points (0 : Fin 2))
      (c.map a' ≫ E₁'.colour.hom) := by
    have := E₁'.isHomLift_colour
    rw [positionMap_pairObject_zero]
    exact (hc.isStronglyCocartesian ha').comp_right_id (U := wholeObj.{u} r) inferInstance
  have h₁ : P.IsStronglyCocartesian (positionMap (pairObject.{u + 1} r q).points (1 : Fin 2))
      (c.map b' ≫ E₂'.colour.hom) := by
    rw [positionMap_pairObject_one]
    exact (hc.isStronglyCocartesian hb').comp_right_id (U := wholeObj.{u} q) inferInstance
  have h₂ : P.IsHomLift (𝟙 _ ≫ positionMap (pairObject.{u + 1} r q).points (0 : Fin 2))
      (c.map a ≫ c.map u₁ ≫ E₁'.colour.hom) := by
    have := E₁'.isHomLift_colour
    have := hc.isHomLift hu₁
    rw [Category.id_comp, positionMap_pairObject_zero]
    exact (hc.isHomLift ha.toIsHomLift).comp_right_id (U := wholeObj.{u} r)
      (this.comp_right_id (U := wholeObj.{u} r) inferInstance)
  have h₃ : P.IsHomLift (𝟙 _ ≫ positionMap (pairObject.{u + 1} r q).points (1 : Fin 2))
      (c.map b ≫ E₂.colour.hom) := by
    rw [Category.id_comp, positionMap_pairObject_one]
    exact (hc.isHomLift hb.toIsHomLift).comp_right_id (U := wholeObj.{u} q) inferInstance
  obtain ⟨p, ⟨hp, hpa, hpb⟩, -⟩ := hP.existsUnique_hom_pair (𝟙 _)
    (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) _ _ h₀ h₁ _ _ h₂ h₃ (by decide : (0 : Fin 2) ≠ 1)
  have e : PlainOperator.besideModule.map (keepFirst.{u + 1} r q) ≫ PlainOperator.toModule _ =
      PlainOperator.toModule (PlainOperator.besideModule.obj (pairObject.{u + 1} r q).points) :=
    (PlainOperator.forgetColours.naturality (keepFirst r q)).trans (Category.comp_id _)
  have h₄ : P'.IsStronglyCocartesian (PlainOperator.toModule (PlainOperator.besideModule.obj
      (HeckeActionOperad.heckeObject.{u + 1} r).points)) E₁'.module :=
    E₁'.isStronglyCocartesian_module
  have h₅ := @Functor.IsStronglyCocartesian.comp _ _ _ _ P' _ _ _ _ _ _ _ _ _ _ ha' h₄
  rw [e] at h₅
  obtain ⟨j, ⟨hj, hjc, hjm⟩, -⟩ := hc.existsUnique_id h₅ hp (b := a ≫ u₁ ≫ E₁'.module)
    (ha.toIsHomLift.comp_of_eq (h₄.toIsHomLift.comp_left_id hu₁) e)
  have hja : j ≫ a' = a ≫ u₁ := hc.eq_of_parts h₄ (by
    rw [← cancel_mono E₁'.colour.hom, c.map_comp, c.map_comp, hjc, Category.assoc, hpa,
      Category.assoc]) (by rw [Category.assoc, hjm, Category.assoc])
  have hjb : j ≫ b' = b ≫ v := hc.eq_of_parts E₂'.isStronglyCocartesian_module (by
    rw [← cancel_mono E₂'.colour.hom, c.map_comp, c.map_comp, hjc, Category.assoc, hpb,
      Category.assoc, hvc]; simp) (by
    rw [Category.assoc, ← hab', reassoc_of% hja, ← hu₁v, reassoc_of% hab, Category.assoc, hvm])
  have hjt : p ≫ t' = t ≫ w := hP.hom_ext_pair (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1)
    (by decide : (0 : Fin 2) ≠ 1) hx hy
    (by rw [Category.assoc, ← hat', hpa, hu₁c, reassoc_of% hat, Category.assoc, hwx])
    (by rw [Category.assoc, ← hbt', hpb, hbt, Category.assoc, hwy])
  have hjd : j ≫ d' = d ≫ u := hc.eq_of_parts E'.isStronglyCocartesian_module (by
    rw [← cancel_mono E'.colour.hom, c.map_comp, c.map_comp, hjc, Category.assoc, hdt',
      Category.assoc, huc, reassoc_of% hdt, reassoc_of% hjt, hwo]) (by
    rw [Category.assoc, ← had', reassoc_of% hja, hu₁m, reassoc_of% had, Category.assoc, hum])
  exact ⟨v, hv, by rw [hvc]; simp, hvm, hb.hom_ext
    (E₂.isStronglyCocartesian_value.toIsHomLift.comp_right_id hn)
    (E₂'.isStronglyCocartesian_value.toIsHomLift.comp_left_id hv)
    (by rw [reassoc_of% hbd, huv, ← reassoc_of% hjd, ← hbd', reassoc_of% hjb])⟩

end MainEquivalence

end SatakeTheory
