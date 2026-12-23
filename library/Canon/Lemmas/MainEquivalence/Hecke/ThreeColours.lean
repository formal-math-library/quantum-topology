import Canon.Lemmas.MainEquivalence.Commutators.TurnMaps
import Canon.Lemmas.MainEquivalence.Hecke.ActingColours
import Canon.Lemmas.MainEquivalence.Hecke.SheavesInTurn

/-!
# Three colours beside a module

Three colours act on a module in turn.  This file has the operations for this, where two of the
colours may be joined at first.  It has the arrows from the three colours with the module to one
colour with a module, which are given by their colours and modules.

## Main results

* `SatakeTheory.MainEquivalence.exists_threeInTurn`: two of three colours are selected, or joined.
* `SatakeTheory.MainEquivalence.exists_actFirst`: the first of three colours acts.
* `SatakeTheory.HasTuples.splitsColours`: pairs of colours are given by their parts.
* `SatakeTheory.ColourValues.exists_hom_pair`: arrows to a colour with a module.
* `SatakeTheory.ColourValues.ActInTurn.comp_act`: two colours act in turn, among others.
-/

universe w u

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad LanglandsTheory
open LanglandsStatement.HeckeActionOperad (pairObject)

noncomputable section

namespace SatakeTheory

open HeckeActionOperad in
/-- **An operation on a module keeps further colours**, if these do not act. -/
theorem PlainOperator.exists_comp_toModule {X : PlainOperator.{w}} {s : ℕ}
    (p : X ⟶ PlainOperator.moduleObject s) {D : FactorisationOperad.{w}} (t : X.points ⟶ D)
    (ht : ∀ x, (HeckeActionOperad.Hom.act p x).isSome → t.index x = none) :
    ∃ f : X ⟶ (⟨D, s⟩ : PlainOperator.{w}), PlainOperator.colours.map f = t ∧
      f ≫ (⟨D, s⟩ : PlainOperator.{w}).toModule = p := by
  let p' : X.operator ⟶ HeckeActionOperad.moduleObject s := p
  let f : X.operator ⟶ ModuleFibre.withModule D s :=
    { points := t
      scalars := fun i => Fin.elim0 i
      act := p'.act
      index_of_act := ht
      cluster_of_act := p'.cluster_of_act
      label := p'.label
      before := p'.before
      acting_of_before := p'.acting_of_before
      before_irrefl := p'.before_irrefl
      before_trans := p'.before_trans
      before_total := p'.before_total }
  have hg (b) : (ModuleFibre.forgetColours D s).act b = none := rfl
  exact ⟨f, rfl, Hom.ext_of (FactorisationOperad.Hom.ext_of (funext fun _ =>
      Subsingleton.elim (α := Option (Fin 0)) _ _) (fun _ b => Fin.elim0 b) fun b => Fin.elim0 b)
    (funext fun i => Fin.elim0 i)
    (fun x => (MainEquivalence.compAct_of_act_eq_none f hg x).trans Option.map_id') rfl
    (MainEquivalence.compBefore_of_act_eq_none f hg)⟩

/-- **Relabellings after an action** are cancelled, if a colour acts at all labels. -/
theorem PlainOperator.eq_of_comp_eq {X : PlainOperator.{w}} {s t : ℕ}
    {p : X ⟶ PlainOperator.moduleObject s} {x} {l} (hx : HeckeActionOperad.Hom.act p x = some l)
    (hl : Function.Surjective l)
    {g g' : PlainOperator.moduleObject s ⟶ PlainOperator.moduleObject t} (h : p ≫ g = p ≫ g') :
    g = g' := by
  have key (g : PlainOperator.moduleObject s ⟶ PlainOperator.moduleObject t) :
      HeckeActionOperad.Hom.act (p ≫ g) x = some fun i => HeckeActionOperad.Hom.label g (l i) :=
    (HeckeActionOperad.compAct_of_none p g
      (Option.eq_none_iff_forall_ne_some.2 fun b => b.elim0)).trans (congrArg (Option.map _) hx)
  refine HeckeActionOperad.Hom.ext_of (FactorisationOperad.Hom.ext_of (funext fun _ =>
      Subsingleton.elim (α := Option (Fin 0)) _ _) (fun _ b => Fin.elim0 b) fun b => Fin.elim0 b)
    (funext fun i => Fin.elim0 i) (fun a => Fin.elim0 a) (hl.injective_comp_right ?_)
      fun a => Fin.elim0 a
  exact Option.some_injective _ ((key g).symm.trans
    ((congrArg (HeckeActionOperad.Hom.act · x) h).trans (key g')))

namespace MainEquivalence

variable {r n : ℕ}

variable (r n) in
/-- A couple of colours, as two colours that act in turn. -/
def coupleInTurn : pairColours.{w} r n ⟶ (pairObject.{w} r n).points :=
  ofOrder (fun a : Fin 2 => some a)
    (fun (a : Fin 2) (b : Fin 2) _ => match a, b with
      | 0, 0 => id
      | 1, 1 => id
      | _, _ => fun _ => 0)
    (fun a : Fin 2 => a.val) Fin.val_injective
    (fun a : Fin 2 => match a with | 0 => rfl | 1 => rfl)
    (fun a : Fin 2 => match a with | 0 => rfl | 1 => rfl)
    (fun (a : Fin 2) _ _ _ _ _ => match a with | 0 => trivial | 1 => trivial)
    (fun b : Fin 2 => match b with
      | 0 => fun j => ⟨(0 : Fin 2), rfl, j, rfl⟩
      | 1 => fun j => ⟨(1 : Fin 2), rfl, j, rfl⟩)

/-- It is inverse to `actingPair`. -/
theorem coupleInTurn_comp_actingPair : coupleInTurn.{w} r n ≫ actingPair r n = 𝟙 _ := by
  refine hom_ext_of_injective (of_decide_eq_true rfl) (fun _ _ => Iff.rfl) ?_
  exact fun (a : Fin 2) (b : Fin 2) h _ i => match a, b, h with
    | 0, 0, _ => compLabel_eq (coupleInTurn r n) (actingPair r n) (b := (0 : Fin 2)) rfl rfl i
    | 1, 1, _ => compLabel_eq (coupleInTurn r n) (actingPair r n) (b := (1 : Fin 2)) rfl rfl i

/-- Maps to a couple of colours, as maps to two colours that act in turn. -/
theorem comp_coupleInTurn_comp {X Y : FactorisationOperad.{w}} {f : X ⟶ pairColours r n}
    {g : pairColours.{w} r n ⟶ Y} {g' : (pairObject.{w} r n).points ⟶ Y} {f' : X ⟶ Y}
    (hg : actingPair r n ≫ g = g') (h : f ≫ g = f') : (f ≫ coupleInTurn r n) ≫ g' = f' := by
  subst hg h
  refine (Category.assoc _ _ _).trans (congrArg (f ≫ ·) ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ g) coupleInTurn_comp_actingPair).trans (Category.id_comp g))

open NewLabels

/-- The product of two colours, as a join. -/
theorem actingPair_joinMarked (Q : NewLabels.{w} (r + 1)) :
    actingPair.{w} r Q.card ≫ joinPair (φ := Q.label) (ψ := id) (fun j => .inr ⟨j, rfl⟩)
      (Equiv.refl _) = (joinMarked r).app Q :=
  actingPair_joinPair (NewLabels.Hom.surjective ((joinMarks.{w} r).app Q))
    (funext fun i =>
      congrArg (Sum.elim Q.label id) (Equiv.symm_apply_apply (unionLabels r Q.card) (.inl i)))
    (funext fun i =>
      congrArg (Sum.elim Q.label id) (Equiv.symm_apply_apply (unionLabels r Q.card) (.inr i))) _

/-- **The joins of two of three colours**: `t₁` and `t₂` select the first and the last two, `t₃`
joins the last two, and `t₄` the first two. -/
theorem exists_threeInTurn (Q : NewLabels.{w} (r + 1)) :
    ∃ (t₁ : tripleColours.{w} r r Q.card ⟶ (markedPairs r).obj ⟨r, id⟩)
      (t₂ t₃ t₄ : tripleColours.{w} r r Q.card ⟶ (markedPairs r).obj Q),
      (t₁ ≫ keepLabels.app ((withFirst r).obj ⟨r, id⟩) =
          positionMap (tripleColours r r Q.card) (0 : Fin 3) ∧
        t₁ ≫ keepFurther.app ((withFirst r).obj ⟨r, id⟩) =
          positionMap (tripleColours r r Q.card) (1 : Fin 3)) ∧
      (t₂ ≫ keepLabels.app ((withFirst r).obj Q) =
          positionMap (tripleColours r r Q.card) (1 : Fin 3) ∧
        t₂ ≫ keepFurther.app ((withFirst r).obj Q) =
          positionMap (tripleColours r r Q.card) (2 : Fin 3)) ∧
      (t₃ ≫ keepLabels.app ((withFirst r).obj Q) =
          positionMap (tripleColours r r Q.card) (0 : Fin 3) ∧
        t₃ ≫ keepFurther.app ((withFirst r).obj Q) = t₂ ≫ (joinMarked r).app Q) ∧
      (t₄ ≫ keepLabels.app ((withFirst r).obj Q) = t₁ ≫ (joinMarked r).app ⟨r, id⟩ ∧
        t₄ ≫ keepFurther.app ((withFirst r).obj Q) =
          positionMap (tripleColours r r Q.card) (2 : Fin 3)) ∧
      t₂.index (0 : Fin 3) = none := by
  refine ⟨selectFirst ≫ coupleInTurn r r, selectLast ≫ coupleInTurn r Q.card,
    joinLast (φ := Q.label) (ψ := id) (fun j => .inr ⟨j, rfl⟩) (Equiv.refl _) ≫
      coupleInTurn r Q.card,
    joinFirst (φ := id) (ψ := id) (fun j => .inr ⟨j, rfl⟩) (Equiv.refl _) ≫
      coupleInTurn r Q.card, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl⟩
  · exact comp_coupleInTurn_comp actingPair_positionMap_zero selectFirst_positionMap_zero
  · exact comp_coupleInTurn_comp actingPair_positionMap_one selectFirst_positionMap_one
  · exact comp_coupleInTurn_comp actingPair_positionMap_zero selectLast_positionMap_zero
  · exact comp_coupleInTurn_comp actingPair_positionMap_one selectLast_positionMap_one
  · exact comp_coupleInTurn_comp actingPair_positionMap_zero (joinLast_positionMap_zero _ _)
  · exact (comp_coupleInTurn_comp actingPair_positionMap_one (joinLast_positionMap_one _ _)).trans
      (comp_coupleInTurn_comp (actingPair_joinMarked Q) rfl).symm
  · exact (comp_coupleInTurn_comp actingPair_positionMap_zero
      (joinFirst_positionMap_zero _ _)).trans
        (comp_coupleInTurn_comp (actingPair_joinMarked ⟨r, id⟩) rfl).symm
  · exact comp_coupleInTurn_comp actingPair_positionMap_one (joinFirst_positionMap_one _ _)

/-- **The first of three colours acts**, and the others go along a map of colours. -/
theorem exists_actFirst {D : FactorisationOperad.{u + 1}}
    {t : tripleColours.{u + 1} r r n ⟶ D} (ht : t.index (0 : Fin 3) = none) :
    ∃ f : (PlainOperator.besideLabels (r + 1)).obj (tripleColours.{u + 1} r r n) ⟶
      (PlainOperator.besideLabels (r + 1)).obj D, PlainOperator.colours.map f = t ∧
        f ≫ ((PlainOperator.besideLabels (r + 1)).obj D).toModule =
          (PlainOperator.besideLabels (r + 1)).map
            (positionMap (tripleColours.{u + 1} r r n) (0 : Fin 3)) ≫ actAt.{u} id id := by
  refine PlainOperator.exists_comp_toModule
    (X := (PlainOperator.besideLabels (r + 1)).obj (tripleColours.{u + 1} r r n)) _ t
      fun x hx => ?_
  obtain h | ⟨b, hb, -⟩ := (HeckeActionOperad.isSome_compAct (HeckeActionOperad.ofPoints
    (positionMap (tripleColours.{u + 1} r r n) (0 : Fin 3)) (id : Fin (r + 1) → Fin (r + 1)))
      (actAt.{u} (r := r) (s := r + 1) id id : HeckeActionOperad.Hom _ _) x).1 hx
  · exact nomatch h
  · exact (index_positionMap.1 hb) ▸ ht

/-- **A colour acts at all labels**, if no other one goes to a colour with these labels. -/
theorem exists_act_actMarked {X : PlainOperator.{u + 1}} {s : ℕ} {Q : NewLabels.{u + 1} s}
    (g : X ⟶ (besideMarked s).obj Q) {x : Fin X.points.index.card}
    (hx : ∀ a, (PlainOperator.colours.map g).index a = some (0 : Fin 1) → a = x) :
    ∃ l, HeckeActionOperad.Hom.act (g ≫ (actMarked s).app Q) x = some l ∧
      Function.Surjective l := by
  let t : X.points ⟶ colour.obj ((forgetMarks s).obj Q) := PlainOperator.colours.map g
  obtain ⟨a, ha, -⟩ := t.exists_eq_label (0 : Fin 1) rfl (0 : Fin (Q.card + 1))
  obtain rfl := hx a ha
  refine ⟨_, (HeckeActionOperad.compAct_of_index g ((actMarked s).app Q) ha).trans
    (congrArg (Option.map _) (act_actAt id Q.label 0)), fun j => ?_⟩
  obtain ⟨a', ha', i, -, h⟩ := t.exists_eq_label (0 : Fin 1) rfl j
  obtain rfl := hx a' ha'
  exact ⟨i, h⟩

end MainEquivalence

variable {𝒳 𝒴 𝒜 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒜]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {P' : 𝒴 ⥤ PlainOperator.{w}} {c : 𝒴 ⥤ 𝒳}

/-- **Arrows after an action** are cancelled, if a colour acts at all labels. -/
theorem MainEquivalence.hom_ext_of_act {X : PlainOperator.{w}} {s t : ℕ}
    {p : X ⟶ PlainOperator.moduleObject s} {x} {l} (hx : HeckeActionOperad.Hom.act p x = some l)
    (hl : Function.Surjective l) {S a b : 𝒴} {φ : S ⟶ a} (hφ : P'.IsStronglyCocartesian p φ)
    (hb : P'.obj b = PlainOperator.moduleObject t) {ψ ψ' : a ⟶ b} (h : φ ≫ ψ = φ ≫ ψ') :
    ψ = ψ' := by
  have ha : P'.obj a = PlainOperator.moduleObject s := IsHomLift.codomain_eq P' p φ
  have key (ψ : a ⟶ b) : P'.IsHomLift (eqToHom ha.symm ≫ P'.map ψ ≫ eqToHom hb) ψ := inferInstance
  have h₁ : P'.IsHomLift (p ≫ eqToHom ha.symm ≫ P'.map ψ ≫ eqToHom hb) (φ ≫ ψ) := inferInstance
  have h₂ : P'.IsHomLift (p ≫ eqToHom ha.symm ≫ P'.map ψ' ≫ eqToHom hb) (φ ≫ ψ) :=
    h ▸ inferInstance
  have e := PlainOperator.eq_of_comp_eq hx hl ((@IsHomLift.fac _ _ _ _ P' _ _ _ _ _ _ h₁).trans
    (@IsHomLift.fac _ _ _ _ P' _ _ _ _ _ _ h₂).symm)
  exact hφ.hom_ext (key ψ) (e ▸ key ψ') h

open NewLabels MainEquivalence in
/-- **Pairs of colours** are given by their parts, if all tuples of colours are. -/
theorem HasTuples.splitsColours (hP : HasTuples P) : SplitsColours P where
  exists_parts Z A B hA hB := by
    obtain ⟨T, π, -, h⟩ := hP.exists_tuple (pairObject Z.1.card Z.2.card).points
      (fun b : Fin 2 => match b with | 0 => A | 1 => B)
      (fun b : Fin 2 => match b with | 0 => hA | 1 => hB)
    exact ⟨T, π (0 : Fin 2), π (1 : Fin 2),
      (congrArg (P.IsStronglyCocartesian · _) positionMap_pairObject_zero).mp (h (0 : Fin 2)),
      (congrArg (P.IsStronglyCocartesian · _) positionMap_pairObject_one).mp (h (1 : Fin 2))⟩
  existsUnique {Z T A B a b} ha hb X f T' a' b' ha' hb' := by
    have h₀ : positionMap (pairObject Z.1.card Z.2.card).points (0 : Fin 2) = keepLabels.app Z :=
      positionMap_pairObject_zero
    have h₁ : positionMap (pairObject Z.1.card Z.2.card).points (1 : Fin 2) = keepFurther.app Z :=
      positionMap_pairObject_one
    exact hP.existsUnique_hom_pair f (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) a b (h₀ ▸ ha)
      (h₁ ▸ hb) a' b' (h₀ ▸ ha') (h₁ ▸ hb') (by decide : (0 : Fin 2) ≠ 1)

section

variable {X Y : 𝒜 ⥤ PlainOperator.{w}} {α : X ⟶ Y} {F : 𝒜 ⥤ 𝒳} {M N : 𝒜 ⥤ 𝒴} {Z : 𝒜} {S : 𝒴}
  {X₀ : PlainOperator.{w}}

/-- **Arrows to a colour with a module** are given by the colours and the modules. -/
theorem ColourValues.exists_hom_pair (v : ColourValues P P' c α F M N) (hc : IsColouring P P' c)
    (f : X₀ ⟶ X.obj Z) {q : c.obj S ⟶ F.obj Z} (hq : P.IsHomLift (PlainOperator.colours.map f) q)
    {b : S ⟶ M.obj Z} (hb : P'.IsHomLift (f ≫ (X.obj Z).toModule) b) :
    ∃ s : S ⟶ v.pair.obj Z, P'.IsHomLift f s ∧ c.map s ≫ v.colour.hom.app Z = q ∧
      s ≫ v.toModule.app Z = b := by
  have h : P.IsHomLift (𝟙 (PlainOperator.colours.obj (X.obj Z))) (v.colour.app Z).symm.hom :=
    @IsHomLift.lift_id_inv _ _ _ _ P _ _ _ (v.colour.app Z) (v.isHomLift_colour Z)
  obtain ⟨s, ⟨hs, h₁, h₂⟩, -⟩ := hc.existsUnique (v.isStronglyCocartesian_toModule Z) f
    (γ := q ≫ (v.colour.app Z).symm.hom) inferInstance hb
  refine ⟨s, hs, ?_, h₂⟩
  rw [h₁, Category.assoc]
  exact (congrArg (q ≫ ·) (v.colour.app Z).inv_hom_id).trans (Category.comp_id q)

/-- They are universal if the colours and the modules are. -/
theorem ColourValues.exists_universal_pair (v : ColourValues P P' c α F M N)
    (hc : IsColouring P P' c) (f : X₀ ⟶ X.obj Z) {q : c.obj S ⟶ F.obj Z}
    (hq : P.IsStronglyCocartesian (PlainOperator.colours.map f) q) {b : S ⟶ M.obj Z}
    (hb : P'.IsStronglyCocartesian (f ≫ (X.obj Z).toModule) b) :
    ∃ s : S ⟶ v.pair.obj Z, P'.IsStronglyCocartesian f s ∧ c.map s ≫ v.colour.hom.app Z = q ∧
      s ≫ v.toModule.app Z = b := by
  obtain ⟨s, hs, h₁, h₂⟩ := v.exists_hom_pair hc f hq.toIsHomLift hb.toIsHomLift
  refine ⟨s, hc.isStronglyCocartesian_of_parts (v.isStronglyCocartesian_toModule Z) hs ?_
    (h₂ ▸ hb), h₁, h₂⟩
  have h : P.IsHomLift (𝟙 (PlainOperator.colours.obj (X.obj Z))) (v.colour.app Z).symm.hom :=
    @IsHomLift.lift_id_inv _ _ _ _ P _ _ _ (v.colour.app Z) (v.isHomLift_colour Z)
  have h' : P.IsStronglyCocartesian (PlainOperator.colours.map f ≫ 𝟙 _)
    (q ≫ (v.colour.app Z).symm.hom) := inferInstance
  rw [Category.comp_id, ← h₁, Category.assoc] at h'
  refine (congrArg (P.IsStronglyCocartesian _) ?_).mp h'
  exact (congrArg (c.map s ≫ ·) (v.colour.app Z).hom_inv_id).trans (Category.comp_id _)

end

variable {X₃ X₁ X₂ X Y₁ Y : 𝒜 ⥤ PlainOperator.{w}} {β₁ : X₁ ⟶ Y₁} {β₂ : X₂ ⟶ Y} {β : X ⟶ Y}
  {V C T K : 𝒜 ⥤ 𝒳} {M M₁ N N' : 𝒜 ⥤ 𝒴} {v₁ : ColourValues P P' c β₁ V M M₁}
  {v₂ : ColourValues P P' c β₂ C M₁ N} {v : ColourValues P P' c β T M N'} {π : X₃ ⟶ X₁}
  {α : X₃ ⟶ X₂} {κ : X₃ ⟶ X} {k₁ : K ⟶ V} {k₂ : K ⟶ C} {k : K ⟶ T} {i : N ≅ N'}

/-- **Two colours that act in turn, among others**, act as their product. -/
theorem ColourValues.ActInTurn.comp_act (h : v₁.ActInTurn v₂ v π α κ k₁ k₂ k i)
    (hc : IsColouring P P' c) {Z : 𝒜} {S : 𝒴} {X₀ : PlainOperator.{w}} {f : X₀ ⟶ X₃.obj Z}
    {q : c.obj S ⟶ K.obj Z} (hq : P.IsHomLift (PlainOperator.colours.map f) q)
    {s₁ : S ⟶ v₁.pair.obj Z} {s₂ : S ⟶ v₂.pair.obj Z} {s : S ⟶ v.pair.obj Z}
    (hs : P'.IsHomLift (f ≫ (X₃.obj Z).toModule) (s₁ ≫ v₁.toModule.app Z))
    (e₁ : c.map s₁ ≫ v₁.colour.hom.app Z = q ≫ k₁.app Z)
    (e₂ : c.map s₂ ≫ v₂.colour.hom.app Z = q ≫ k₂.app Z)
    (e : c.map s ≫ v.colour.hom.app Z = q ≫ k.app Z)
    (m₂ : s₂ ≫ v₂.toModule.app Z = s₁ ≫ v₁.act.app Z)
    (m : s ≫ v.toModule.app Z = s₁ ≫ v₁.toModule.app Z) :
    s₂ ≫ v₂.act.app Z ≫ i.hom.app Z = s ≫ v.act.app Z := by
  obtain ⟨W, t, γ, g₁, g₂, g, ht, hγ, -, -, -, c₁, c₂, c₃, t₁, t₂, t₃, h⟩ := h
  have hγ' : P.IsHomLift (𝟙 (PlainOperator.colours.obj (X₃.obj Z))) (γ.app Z).symm.hom :=
    @IsHomLift.lift_id_inv _ _ _ _ P _ _ _ (γ.app Z) (hγ Z)
  obtain ⟨u, ⟨-, hu, hu'⟩, -⟩ := hc.existsUnique (ht Z) f (γ := q ≫ (γ.app Z).symm.hom)
    inferInstance hs
  have key {J : 𝒳} {L : 𝒴} {x : W.obj Z ⟶ L} {y : c.obj L ⟶ J} {z : K.obj Z ⟶ J}
      (hx : c.map x ≫ y = γ.hom.app Z ≫ z) : c.map (u ≫ x) ≫ y = q ≫ z := by
    rw [c.map_comp, hu, Category.assoc, hx]
    simp
  have h₁ : u ≫ g₁.app Z = s₁ := hc.eq_of_parts (v₁.isStronglyCocartesian_toModule Z) (by
      rw [← cancel_mono (v₁.colour.hom.app Z), e₁]
      exact key (NatTrans.congr_app c₁ Z)) (by
    rw [Category.assoc, ← NatTrans.comp_app, t₁, hu'])
  have h₂ : u ≫ g₂.app Z = s₂ := hc.eq_of_parts (v₂.isStronglyCocartesian_toModule Z) (by
      rw [← cancel_mono (v₂.colour.hom.app Z), e₂]
      exact key (NatTrans.congr_app c₂ Z)) (by
    rw [Category.assoc, ← NatTrans.comp_app, t₂, NatTrans.comp_app, reassoc_of% h₁, m₂])
  have h₃ : u ≫ g.app Z = s := hc.eq_of_parts (v.isStronglyCocartesian_toModule Z) (by
      rw [← cancel_mono (v.colour.hom.app Z), e]
      exact key (NatTrans.congr_app c₃ Z)) (by
    rw [Category.assoc, ← NatTrans.comp_app, t₃, hu', m])
  rw [← h₂, ← h₃, Category.assoc, Category.assoc]
  exact congrArg (u ≫ ·) (NatTrans.congr_app h Z)

end SatakeTheory

end
