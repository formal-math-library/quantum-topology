import Canon.Lemmas.CategoryTheory.FiberedCategory.BaseChangeFunctor
import Canon.Lemmas.MainEquivalence.StepActions.StepShape
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.LabelledActions

/-!
# Colours as steps on modules

Let the objects of a category over the operators without scalars be pairs of colours and a module.
Then those with several colours over the label of the module are pairs of the colours and a module
alone.  So the colours act on the modules.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main definitions and results

* `SatakeTheory.MainEquivalence.stepColouring`: the colours of the objects over steps.
* `SatakeTheory.MainEquivalence.isTensored_stepColouring`: objects over steps are pairs.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement SegalAction SatakeTheory.LabelledOperator
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

section BaseChange

variable {𝒟 𝒮 𝒳 : Type*} [Category* 𝒟] [Category* 𝒮] [Category* 𝒳] {κ : 𝒟 ⥤ 𝒮} {P : 𝒳 ⥤ 𝒮}

variable (κ P) in
/-- The base change is the pullback of categories. -/
theorem isPullbackFunctor_toTotal :
    IsPullbackFunctor (BaseChange.toTotal κ P) (BaseChange.toBase κ P) κ P where
  isHomLift_map {R S} f {a b} φ h := by
    obtain ⟨⟩ := h
    exact φ.isHomLift
  exists_obj d e h := ⟨⟨d, e, h⟩, rfl, rfl⟩
  existsUnique_hom {R S} f {a b} ha hb ψ hψ := by
    subst ha hb
    refine ⟨⟨f, ψ, hψ⟩, ⟨IsHomLift.map (BaseChange.toBase κ P) (⟨f, ψ, hψ⟩ : a ⟶ b), rfl⟩,
      fun φ ⟨h, e⟩ => BaseChange.Hom.ext ?_ e⟩
    exact ((IsHomLift.fac' (BaseChange.toBase κ P) f φ).trans (by simp))

private theorem base_eq {x y : BaseChange κ P} {f : x.base ⟶ y.base} {φ : x ⟶ y}
    (h : (BaseChange.toBase κ P).IsHomLift f φ) : φ.base = f :=
  (IsHomLift.fac' (BaseChange.toBase κ P) f φ).trans
    ((Category.id_comp _).trans (Category.comp_id _))

/-- Cocartesian arrows of the base change are cocartesian. -/
theorem isStronglyCocartesian_total (hP : ∀ {S T : 𝒮} (f : S ⟶ T) {a : 𝒳}, P.obj a = S →
      ∃ (b : 𝒳) (φ : a ⟶ b), P.IsStronglyCocartesian f φ) {x y : BaseChange κ P} {R S : 𝒟}
    {f : R ⟶ S} {φ : x ⟶ y} (h : (BaseChange.toBase κ P).IsStronglyCocartesian f φ) :
    P.IsStronglyCocartesian (κ.map f) φ.total := by
  obtain ⟨⟩ := h.toIsHomLift
  obtain ⟨b, ψ, hψ⟩ := hP (κ.map φ.base) x.obj_total
  let z : BaseChange κ P := ⟨y.base, b, IsHomLift.codomain_eq P (κ.map φ.base) ψ⟩
  let ψ' : x ⟶ z := ⟨φ.base, ψ, hψ.toIsHomLift⟩
  have h' : (BaseChange.toBase κ P).IsStronglyCocartesian φ.base ψ' :=
    (isPullbackFunctor_toTotal κ P).isStronglyCocartesian _ _
      (IsHomLift.map (BaseChange.toBase κ P) ψ') hψ
  obtain ⟨i, ⟨hi, ei⟩, -⟩ := h'.existsUnique_comp (Category.comp_id _) h.toIsHomLift
  have hi' := h'.of_comp_of_eq (Category.comp_id _) hi h ei
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso (BaseChange.toBase κ P)
    (𝟙 y.base) i
  have hi₀ : P.IsHomLift (𝟙 (κ.obj y.base)) i.total :=
    κ.map_id y.base ▸ (isPullbackFunctor_toTotal κ P).isHomLift_map _ i hi
  have : IsIso i.total := inferInstanceAs (IsIso ((BaseChange.toTotal κ P).map i))
  have e : ψ ≫ i.total = φ.total := congrArg BaseChange.Hom.total ei
  exact e ▸ hψ.comp_right_id (.of_isIso P (𝟙 (κ.obj y.base)) i.total)

end BaseChange

namespace StepShape

/-- No steps beside a module with one label are the module alone. -/
theorem operators_obj_zero : operators.{w}.obj ⟨0⟩ = PlainOperator.moduleObject 1 :=
  congrArg (fun c => (⟨⟨FinPtd.of 0, c⟩, 1⟩ : PlainOperator.{w})) (funext fun i => i.elim0)

/-- An operation that no colour acts in forgets the colours. -/
private theorem comp_eqToHom_eq_toModule {K : FactorisationOperad.{w}} {Y : PlainOperator.{w}}
    (f : (⟨K, 1⟩ : PlainOperator.{w}) ⟶ Y) (h : ∀ a, HeckeActionOperad.Hom.act f a = none)
    (e : Y = PlainOperator.moduleObject 1) :
    f ≫ eqToHom e = PlainOperator.toModule ⟨K, 1⟩ := by
  subst e
  refine (Category.comp_id f).trans (LanglandsTheory.hom_moduleObject_ext rfl (fun a => h a)
    (funext fun i => Subsingleton.elim (α := Fin 1) _ _) fun a _ ha => ?_)
  exact nomatch (congrArg Option.isSome (h a)).symm.trans ha

/-- Before the first step, all steps are forgotten. -/
theorem map_place_zero (n : ℕ) :
    operators.map (place 0 : (⟨n⟩ : StepShape.{w}) ⟶ ⟨0⟩) ≫ eqToHom operators_obj_zero =
      PlainOperator.toModule (operators.obj ⟨n⟩) :=
  comp_eqToHom_eq_toModule _ (fun a => Option.not_isSome_iff_eq_none.1 fun h =>
    Fin.not_lt_zero _ ((isSome_act_stepOperation (0 : Fin 1) (place 0) a).1 h)) _

end StepShape

variable {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {P' : 𝒴 ⥤ PlainOperator.{w}} {c : 𝒴 ⥤ 𝒳}

private theorem isHomLift_comp_eqToHom {X Y Z : PlainOperator.{w}} {f : X ⟶ Y} (e : Y = Z) {a b : 𝒴}
    {φ : a ⟶ b} (h : P'.IsHomLift f φ) : P'.IsHomLift (f ≫ eqToHom e) φ := by
  subst e
  simpa using h

private theorem isStronglyCocartesian_comp_eqToHom {X Y Z : PlainOperator.{w}} {f : X ⟶ Y}
    (e : Y = Z) {a b : 𝒴} {φ : a ⟶ b} (h : P'.IsStronglyCocartesian f φ) :
    P'.IsStronglyCocartesian (f ≫ eqToHom e) φ := by
  subst e
  simpa using h

private theorem isStronglyCocartesian_of_comp_eqToHom {X Y Z : PlainOperator.{w}} {f : X ⟶ Y}
    (e : Y = Z) {a b : 𝒴} {φ : a ⟶ b} (h : P'.IsStronglyCocartesian (f ≫ eqToHom e) φ) :
    P'.IsStronglyCocartesian f φ := by
  subst e
  simpa using h

variable (P) in
/-- The colours over steps. -/
abbrev stepBase : BaseChange (StepShape.operators ⋙ PlainOperator.colours) P ⥤ StepShape.{w} :=
  BaseChange.toBase _ P

variable (hc : IsColouring P P' c)

/-- The colours of the objects over steps. -/
abbrev stepColouring : BaseChange StepShape.operators P' ⥤
    BaseChange (StepShape.operators ⋙ PlainOperator.colours) P :=
  BaseChange.lift _ P (BaseChange.toBase _ _) (BaseChange.toTotal _ _ ⋙ c)
    fun f => hc.isHomLift f.isHomLift

/-- **Objects over steps are pairs** of the colours and a module alone. -/
theorem isTensored_stepColouring : IsTensored (stepBase P) (stepColouring hc) ⟨0⟩ AtFirstPlace where
  exists_cocartesian x S f := by
    obtain ⟨b, φ, hφ⟩ := hc.exists_lift (StepShape.operators.map f) x.obj_total
    let y : BaseChange StepShape.operators P' :=
      ⟨S, b, IsHomLift.codomain_eq P' (StepShape.operators.map f) φ⟩
    exact ⟨y, ⟨f, φ, hφ.toIsHomLift⟩, (isPullbackFunctor_toTotal _ _).isStronglyCocartesian _ _
      (IsHomLift.map (BaseChange.toBase _ _) (⟨f, φ, hφ.toIsHomLift⟩ : x ⟶ y)) hφ⟩
  map_cocartesian {R S} f {x y} φ hφ := by
    have h := hc.isStronglyCocartesian (isStronglyCocartesian_total hc.exists_lift hφ)
    refine (isPullbackFunctor_toTotal _ _).isStronglyCocartesian _ _ ?_ h
    obtain ⟨⟩ := hφ.toIsHomLift
    exact IsHomLift.map (BaseChange.toBase _ _) ((stepColouring hc).map φ)
  exists_pair {d} t ht a ha m := by
    obtain ⟨n⟩ := d
    obtain ⟨d, K, hK⟩ := a
    obtain rfl : d = ⟨n⟩ := ha
    obtain ⟨⟨d, v, hv⟩, h⟩ := m
    obtain rfl : d = ⟨0⟩ := h
    subst ht
    obtain ⟨y, m, γ, hm, hγ⟩ := hc.exists_pair (StepShape.operators.obj ⟨n⟩) (v := v)
      (hv.trans StepShape.operators_obj_zero) hK
    have hy : P'.obj y = StepShape.operators.obj ⟨n⟩ :=
      IsHomLift.domain_eq P' (PlainOperator.toModule (StepShape.operators.obj ⟨n⟩)) m
    have hm' : P'.IsStronglyCocartesian (StepShape.operators.map (place 0)) m :=
      isStronglyCocartesian_of_comp_eqToHom StepShape.operators_obj_zero
        (StepShape.map_place_zero n ▸ hm)
    have hγ' : P.IsHomLift (𝟙 (PlainOperator.colours.obj (StepShape.operators.obj ⟨n⟩))) γ.hom :=
      hγ
    have h₁ : (StepShape.operators ⋙ PlainOperator.colours).map (𝟙 (⟨n⟩ : StepShape.{w})) =
        𝟙 (PlainOperator.colours.obj (StepShape.operators.obj ⟨n⟩)) :=
      (StepShape.operators ⋙ PlainOperator.colours).map_id _
    have hγ'' : P.IsHomLift (𝟙 (PlainOperator.colours.obj (StepShape.operators.obj ⟨n⟩))) γ.inv :=
      inferInstance
    let η : (⟨⟨n⟩, y, hy⟩ : BaseChange StepShape.operators P') ⟶ ⟨⟨0⟩, v, hv⟩ :=
      ⟨place 0, m, hm'.toIsHomLift⟩
    let α : (stepColouring hc).obj ⟨⟨n⟩, y, hy⟩ ≅ ⟨⟨n⟩, K, hK⟩ :=
      ⟨⟨𝟙 _, γ.hom, h₁ ▸ hγ'⟩, ⟨𝟙 _, γ.inv, h₁ ▸ hγ''⟩,
        BaseChange.Hom.ext (Category.comp_id _) γ.hom_inv_id,
        BaseChange.Hom.ext (Category.comp_id _) γ.inv_hom_id⟩
    exact ⟨_, η, α, (isPullbackFunctor_toTotal _ P').isStronglyCocartesian _ _
      (IsHomLift.map (BaseChange.toBase _ P') η) hm', IsHomLift.map (BaseChange.toBase _ P) α.hom⟩
  existsUnique_lift {d} t ht X Y m η hη R f gA gm hA hm := by
    obtain ⟨n⟩ := d
    obtain ⟨d, m, h₀⟩ := m
    obtain rfl : d = ⟨0⟩ := IsHomLift.codomain_eq (stepColouring hc ⋙ BaseChange.toBase _ P) t η
    obtain ⟨d, Y, hY⟩ := Y
    obtain rfl : d = ⟨n⟩ := IsHomLift.domain_eq (stepColouring hc ⋙ BaseChange.toBase _ P) t η
    obtain rfl : X.base = R := IsHomLift.domain_eq (BaseChange.toBase _ P) f gA
    obtain rfl : gA.base = f := base_eq hA
    subst ht
    have hη' : P'.IsStronglyCocartesian (PlainOperator.toModule (StepShape.operators.obj ⟨n⟩))
        η.total := StepShape.map_place_zero n ▸ isStronglyCocartesian_comp_eqToHom _
      (isStronglyCocartesian_total hc.exists_lift hη)
    have hA' : P.IsHomLift (PlainOperator.colours.map (StepShape.operators.map gA.base)) gA.total :=
      gA.isHomLift
    let f : X.base ⟶ (⟨n⟩ : StepShape.{w}) := gA.base
    have e : StepShape.operators.map (f ≫ place 0) ≫ eqToHom StepShape.operators_obj_zero =
        StepShape.operators.map f ≫ PlainOperator.toModule (StepShape.operators.obj ⟨n⟩) :=
      (congrArg (· ≫ _) (StepShape.operators.map_comp f _)).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (StepShape.map_place_zero n)))
    have hm' : P'.IsHomLift (StepShape.operators.map f ≫
        PlainOperator.toModule (StepShape.operators.obj ⟨n⟩)) gm.total :=
      e ▸ isHomLift_comp_eqToHom StepShape.operators_obj_zero
        ((isPullbackFunctor_toTotal _ P').isHomLift_map _ gm hm)
    obtain ⟨g, ⟨hg, hg₁, hg₂⟩, hu⟩ := hc.existsUnique hη' _ hA' hm'
    refine ⟨⟨gA.base, g, hg⟩, ⟨BaseChange.Hom.ext rfl hg₁, BaseChange.Hom.ext ?_ hg₂⟩,
      fun g' ⟨h₁, h₂⟩ => ?_⟩
    · exact (congrArg (f ≫ ·) (base_eq (P := P') hη.toIsHomLift)).trans
        (base_eq (κ := StepShape.operators) (P := P') (φ := gm) hm).symm
    · have e₁ : g'.base = gA.base := congrArg BaseChange.Hom.base h₁
      exact BaseChange.Hom.ext e₁ (hu _ ⟨e₁ ▸ g'.isHomLift,
        congrArg BaseChange.Hom.total h₁, congrArg BaseChange.Hom.total h₂⟩)

end SatakeTheory.MainEquivalence

end
