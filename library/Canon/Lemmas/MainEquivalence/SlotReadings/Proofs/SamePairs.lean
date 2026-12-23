import Canon.Lemmas.MainEquivalence.Hecke.MarkedLabels
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SheafJoins
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.LanglandsPairs
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.PairTurns
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.StepSheaves

/-!
# Colours with their own labels beside a module

Let a functor take modules with colours to sheaves on spectral spaces, and keep the colours.  If a
colour acts on a module at its own labels, then the value is the tensor product of the restriction
of its sheaf with the module.

## Main definitions and results

* `SatakeTheory.MainEquivalence.SystemPair.ofSame`: the colour of a sheaf with its own labels.
* `SatakeTheory.MainEquivalence.ColouredFunctor.sameIso`: the value is the tensor product.
* `SatakeTheory.MainEquivalence.ColouredFunctor.sameIso_naturality`: this is natural.
* `SatakeTheory.MainEquivalence.ColouredFunctor.sameIso_square`: maps of labels.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)
open SatakeTheory.ModuleFibre (forgetColours)

noncomputable section

namespace SatakeTheory.MainEquivalence

open CommonSlots SystemOp SystemReading

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 𝒴 𝒵 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒵]
  {P' : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*} [∀ n, Category* (𝒞 n)]
  {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P' O}
  {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {c : 𝒴 ⥤ 𝒳} {ℰ : ℕ → Type*} [∀ n, Category* (ℰ n)]
  {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} {T : SystemReading R P c Z} {s t : ℕ}

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem total_eqToHom {D C S : Type*} [Category* D] [Category* C] [Category* S] {κ : D ⥤ S}
    {p : C ⥤ S} {x y : BaseChange κ p} (e : x = y) :
    (eqToHom e).total = eqToHom (congrArg BaseChange.total e) := by
  subst e
  rfl

/-- A surjection of labels. -/
abbrev labelSurjection {t t' : ℕ} {φ : Fin (t + 1) → Fin (t' + 1)} (hφ : Function.Surjective φ) :
    (⟨t, Fin.elim0⟩ : NewLabels.{u + 1} 0) ⟶ ⟨t', Fin.elim0⟩ :=
  (⟨φ, hφ, fun i => i.elim0⟩ : NewLabels.Hom _ _)

/-- The labels of a colour change. -/
def CommonSlots.changePair {t' : ℕ} {φ : Fin (t + 1) → Fin (t' + 1)} (hφ : Function.Surjective φ)
    {l : Fin s → Fin (t + 1)} {l' : Fin s → Fin (t' + 1)} (hl : ∀ i, φ (l i) = l' i) :
    (relabel φ).obj (pairSlots.{u} true id l) ⟶ pairSlots true id l' :=
  ⟨PlainOperator.toHecke.map ((PlainOperator.besideLabels s).map
    (NewLabels.colour.map (labelSurjection hφ))), fun q q' h i => by
      match q, q', h with
      | .colour _, .colour _, _ => rfl
      | .module, .module, _ => exact (hl i).symm⟩

namespace SystemPair

variable {l : Fin s → Fin (t + 1)} {y : 𝒴}
  {C : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t))}
  {D : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin s)))}

/-- A colour with its own labels beside a module, as a map to the colour of a sheaf. -/
abbrev sameMap (hy : P.obj y = ModuleFibre.withModule (oneColour t true) s)
    {γ : c.obj y ⟶ (R.colour t).obj C} (hγ : P'.IsHomLift (𝟙 (wholeObj.{u} t)) γ) :
    (colourObjects T.keepsLifts (t + 1)).obj ⟨pairSlots true id l, y, hy⟩ ⟶ (R.point t).obj C :=
  ⟨⟨𝟙 (wholeObj.{u} t), fun a b h i => by
    obtain rfl := Option.some_injective _ (show some a = some b from h)
    rfl⟩, γ, hγ⟩

/-- **The colour of a sheaf with its own labels** beside a module. -/
def ofSame (hy : P.obj y = ModuleFibre.withModule (oneColour t true) s)
    {γ : c.obj y ⟶ (R.colour t).obj C} (hγ : P'.IsStronglyCocartesian (𝟙 (wholeObj.{u} t)) γ)
    {m : y ⟶ (T.module s).obj D}
    (hm' : P.IsStronglyCocartesian (forgetColours (oneColour t true) s) m) :
    SystemPair T true id l y C D where
  obj_eq := hy
  colour := SheafOp.ofHom R (sameMap (T := T) hy hγ.toIsHomLift)
  isUniversalArrow_colour := SheafOp.isUniversalArrow_ofHom R hγ
  positions_colour := by
    refine (SheafOp.positions_ofHom R _).trans ((congrArg (eqToHom _ ≫ ·) ?_).trans
      (comp_allPoints_of_isIso _))
    funext (p : Fin 1)
    match p with
    | 0 => rfl
  module := m
  isStronglyCocartesian_module := hm'

end SystemPair

variable (R) in
/-- The restriction of the colour of a sheaf to other labels. -/
def restrictColour {t' : ℕ} {φ : Fin (t + 1) → Fin (t' + 1)} (hφ : Function.Surjective φ)
    (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t))) :
    (R.colour t).obj A ⟶ (R.colour t').obj ((sheafRelabel φ).obj A) :=
  (R.restrictHom (labelSurjection hφ) A).total

variable {P₀ : 𝒵 ⥤ PlainOperator.{u + 1}} {c₀ : 𝒵 ⥤ 𝒳} {F : 𝒵 ⥤ 𝒴}

namespace ColouredFunctor

variable (hF : ColouredFunctor P' P₀ c₀ P c F) {l : Fin s → Fin (t + 1)}
  {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t))} {N M : 𝒵}
  (E : ModuleAction P' P₀ c₀ id l ((R.colour t).obj A) N M)
  {D : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin s)))}
  {j : F.obj N ≅ (T.module s).obj D}
  (hj : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} s)) j.hom)
  {K : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin (t + 1))))}
  {m : F.obj M ≅ (T.module (t + 1)).obj K}
  (hk : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (t + 1))) m.hom)

include hF in
theorem isStronglyCocartesian_own : P'.IsStronglyCocartesian (𝟙 (wholeObj.{u} t))
    (hF.colours.hom.app E.pair ≫ E.colour.hom) := by
  have h := E.isHomLift_colour.comp_left_id (hF.isHomLift_colours E.pair)
  infer_instance

/-- A colour with its own labels beside a module, read as two sheaves. -/
def samePair : SystemPair T true id l (F.obj E.pair) A D :=
  .ofSame (@IsHomLift.domain_eq _ _ _ _ P _ _ _ _ _ _
    (hF.isStronglyCocartesian_module E hj).toIsHomLift)
    (hF.isStronglyCocartesian_own E) (hF.isStronglyCocartesian_module E hj)

/-- **The value of the colour on the module is the tensor product** of their sheaves. -/
def sameIso : (systemRestrict hm X W t).obj A ⊗ (systemRelabel l).obj D ≅ K :=
  @asIso _ _ _ _ ((hF.samePair E hj).value (hF.isStronglyCocartesian_value E hk).toIsHomLift)
    ((hF.samePair E hj).isIso_value (hF.isStronglyCocartesian_value E hk))

/-- Maps of colours and of modules give the map of the values. -/
theorem sameIso_naturality {A' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t))} {N' M' : 𝒵}
    {E' : ModuleAction P' P₀ c₀ id l ((R.colour t).obj A') N' M'} {α : A ⟶ A'} {n : N ⟶ N'}
    {f : M ⟶ M'} (h : E.IsMap E' ((R.colour t).map α) n f)
    {D' : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin s)))}
    {j' : F.obj N' ≅ (T.module s).obj D'}
    (hj' : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} s)) j'.hom)
    {K' : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin (t + 1))))}
    {m' : F.obj M' ≅ (T.module (t + 1)).obj K'}
    (hk' : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (t + 1))) m'.hom)
    {β : D ⟶ D'} (hβ : j.hom ≫ (T.module s).map β = F.map n ≫ j'.hom) {κ : K ⟶ K'}
    (hκ : m.hom ≫ (T.module (t + 1)).map κ = F.map f ≫ m'.hom) :
    (hF.sameIso E hj hk).hom ≫ κ = ((systemRestrict hm X W t).map α ⊗ₘ (systemRelabel l).map β) ≫
      (hF.sameIso E' hj' hk').hom := by
  obtain ⟨w, hw, h₁, h₂, h₃⟩ := h
  let x := hF.samePair (T := T) E hj
  let x' := hF.samePair (T := T) E' hj'
  let p : x.object ⟶ x'.object := ⟨𝟙 _, F.map w, hF.keepsLifts.isHomLift hw⟩
  refine (x.isValue _).square (x'.isValue _) x.isUniversalArrow_colourOp x.isUniversalArrow_moduleOp
    ((T.slots (t + 1)).map p) ?_ ?_ ?_
  · have e₁ : c.map (F.map w) ≫ hF.colours.hom.app E'.pair ≫ E'.colour.hom =
        (hF.colours.hom.app E.pair ≫ E.colour.hom) ≫ (R.colour t).map α := by
      rw [Category.assoc, ← h₁]
      exact hF.colours.hom.naturality_assoc w _
    refine (ofColours_comp T p x'.colour).symm.trans ((congrArg (ofColours T) ?_).trans
      (ofColours_map T x.colour _))
    exact (SheafOp.ofHom_comp R _ _).symm.trans ((congrArg (SheafOp.ofHom R)
      (BaseChange.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm) e₁)).trans
        (SheafOp.ofHom_map R _ α))
  · have e₂ : F.map w ≫ F.map E'.module ≫ j'.hom =
        (F.map E.module ≫ j.hom) ≫ (T.module s).map β := by
      rw [Category.assoc, hβ, ← F.map_comp_assoc, h₂, F.map_comp_assoc]
    exact (ofHom_comp T _ _).symm.trans ((congrArg (ofHom T l)
      (BaseChange.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm) e₂)).trans
        (ofHom_map T _ β))
  · have e₃ : F.map w ≫ F.map E'.value ≫ m'.hom =
        (F.map E.value ≫ m.hom) ≫ (T.module (t + 1)).map κ := by
      rw [Category.assoc, hκ, ← F.map_comp_assoc, ← h₃, F.map_comp_assoc]
    have q : p ≫ x'.action (hF.isStronglyCocartesian_value E' hk').toIsHomLift =
        x.action (hF.isStronglyCocartesian_value E hk).toIsHomLift ≫ (T.point (t + 1)).map κ :=
      BaseChange.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm) e₃
    refine Eq.trans ?_ ((congrArg (ofModule T) q).trans (ofModule_map T _ κ))
    exact ((congrArg (· ≫ _) ((T.slots (t + 1)).map_comp p _)).trans (Category.assoc _ _ _)).symm

variable {t' : ℕ} {φ : Fin (t + 1) → Fin (t' + 1)} (hφ : Function.Surjective φ)
  {l' : Fin s → Fin (t' + 1)} (hl : ∀ i, φ (l i) = l' i)
  {A' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t'))} {M' : 𝒵}
  (E' : ModuleAction P' P₀ c₀ id l' ((R.colour t').obj A') N M')
  {f : (sheafRelabel φ).obj A ⟶ A'} {p : E.pair ⟶ E'.pair}
  (hp : P₀.IsHomLift
    ((PlainOperator.besideLabels s).map (NewLabels.colour.map (labelSurjection hφ))) p)
  (hc : c₀.map p ≫ E'.colour.hom = E.colour.hom ≫ restrictColour R hφ A ≫ (R.colour t').map f)
  (hn : p ≫ E'.module = E.module) {v : M ⟶ M'} (hv : E.value ≫ v = p ≫ E'.value)
  {K' : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin (t' + 1))))}
  {m' : F.obj M' ≅ (T.module (t' + 1)).obj K'}
  (hk' : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (t' + 1))) m'.hom)
  {g : (T.module (t + 1)).obj K ⟶ (T.module (t' + 1)).obj K'} (hg : m.hom ≫ g = F.map v ≫ m'.hom)
  (hg' : P.IsHomLift (changeLabels φ).1 g)

include hp hc in
/-- The map of the colours. -/
theorem comp_sameColour :
    let q : (relabelModules P φ).obj (hF.samePair E (T := T) hj).object ⟶
        (hF.samePair E' (T := T) hj).object :=
      ⟨changePair hφ hl, F.map p, hF.keepsLifts.isHomLift hp⟩
    OpTo.comp ((R.read t').map ((colourObjects T.keepsLifts (t' + 1)).map q))
        (hF.samePair E' (T := T) hj).colour =
      OpTo.map (SheafOp.relabel R φ (hF.samePair E (T := T) hj).colour) f := by
  intro q
  let a := SystemPair.sameMap (T := T) (l := l) (hF.samePair E (T := T) hj).obj_eq
    (hF.isStronglyCocartesian_own E).toIsHomLift
  let a' := SystemPair.sameMap (T := T) (l := l') (hF.samePair E' (T := T) hj).obj_eq
    (hF.isStronglyCocartesian_own E').toIsHomLift
  have e : (colourObjects T.keepsLifts (t' + 1)).map q ≫ a' =
      ((relabelObjects φ).map a ≫ R.restrictHom (labelSurjection hφ) A) ≫ (R.point t').map f := by
    refine labelledColour_ext ?_
    have e := hF.colours.hom.naturality_assoc p E'.colour.hom
    refine e.trans ((congrArg (hF.colours.hom.app E.pair ≫ ·) hc).trans ?_)
    have h (z : 𝒳) (g : (R.colour t).obj A ⟶ z) : hF.colours.hom.app E.pair ≫ E.colour.hom ≫ g =
      (hF.colours.hom.app E.pair ≫ E.colour.hom) ≫ g := (Category.assoc _ _ _).symm
    exact (h _ _).trans (Category.assoc _ _ _).symm
  have e₁ := SheafOp.ofHom_comp R ((colourObjects T.keepsLifts (t' + 1)).map q) a'
  have e₂ := SheafOp.ofHom_map R
    ((relabelObjects φ).map a ≫ R.restrictHom (labelSurjection hφ) A) f
  have e₃ := (ofHom_comp_restrictHom (labelSurjection hφ) ((relabelObjects φ).map a)).trans
    (SheafOp.relabel_ofHom R φ a).symm
  exact e₁.symm.trans ((congrArg (SheafOp.ofHom R) e).trans (e₂.trans
    (congrArg (OpTo.map · f) e₃)))

include hp hn in
/-- The map of the modules. -/
theorem comp_sameModule :
    let q : (relabelModules P φ).obj (hF.samePair E (T := T) hj).object ⟶
        (hF.samePair E' (T := T) hj).object :=
      ⟨changePair hφ hl, F.map p, hF.keepsLifts.isHomLift hp⟩
    OpTo.comp ((T.slots (t' + 1)).map q) (hF.samePair E' (T := T) hj).moduleOp =
      OpTo.map (relabel T φ (hF.samePair E (T := T) hj).moduleOp)
        (eqToHom (systemRelabel_comp hl D).symm) := by
  intro q
  let x := hF.samePair E (T := T) hj
  let x' := hF.samePair E' (T := T) hj
  let a : x.object ⟶ (relabelModules P l).obj ((T.point s).obj D) :=
    ⟨pairToModule, x.module, x.isStronglyCocartesian_module.toIsHomLift⟩
  let a' : x'.object ⟶ (relabelModules P l').obj ((T.point s).obj D) :=
    ⟨pairToModule, x'.module, x'.isStronglyCocartesian_module.toIsHomLift⟩
  have e : (relabelModules P φ).obj ((relabelModules P l).obj
      ((T.point s).obj D)) = (relabelModules P l').obj ((T.point s).obj D) :=
    congrArg (fun g => (relabelModules P g).obj ((T.point s).obj D)) (funext hl)
  have h₁ : q ≫ a' = (relabelModules P φ).map a ≫ eqToHom e := by
    refine labelledHom_ext ?_
    have h₂ : F.map p ≫ F.map E'.module ≫ j.hom = F.map E.module ≫ j.hom := by
      rw [← F.map_comp_assoc, hn]
    exact h₂.trans ((Category.comp_id _).symm.trans
      (congrArg ((F.map E.module ≫ j.hom) ≫ ·) (total_eqToHom e).symm))
  refine (ofHom_comp T q a').symm.trans ((congrArg (ofHom T l') h₁).trans ?_)
  rw [relabel_ofHom T hl a e, ← OpTo.map_comp, eqToHom_trans, eqToHom_refl, OpTo.map_id]

include hp hc hn hv hg in
/-- **Maps of labels** commute with the values. -/
theorem sameIso_square :
    μ (systemRelabel φ) _ _ ≫ (systemRelabel φ).map (hF.sameIso E hj hk).hom ≫ labelHom hg' =
      (eqToHom (relabel_restrict φ A).symm ≫
        (systemRestrict hm X W t').map f ⊗ₘ eqToHom (systemRelabel_comp hl D).symm) ≫
          (hF.sameIso E' hj hk').hom := by
  have h : (F.map E.value ≫ m.hom) ≫ g = F.map p ≫ F.map E'.value ≫ m'.hom := by
    rw [Category.assoc, hg, ← F.map_comp_assoc, hv, F.map_comp_assoc]
  have h₁ := hF.comp_sameColour E hj hφ hl E' hp hc
  have h₂ := hF.comp_sameModule E hj hφ hl E' hp hn
  have key := (hF.samePair E hj).value_square (hF.samePair E' hj) _ h₁ h₂
      (hF.isStronglyCocartesian_value E hk).toIsHomLift
        (hF.isStronglyCocartesian_value E' hk').toIsHomLift hg' h
  exact key

end ColouredFunctor

end SatakeTheory.MainEquivalence

end
