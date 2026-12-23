import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SystemTurns

/-!
# Functors that keep colours on modules with colours

Let a functor take modules with colours to sheaves on spectral spaces, and keep the colours.  It
takes the action of a colour on a module to the tensor product with the sheaf of the colour.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ColouredFunctor`: the functors.
* `SatakeTheory.MainEquivalence.ColouredFunctor.pair`: a colour beside a module, read as two sheaves.
* `SatakeTheory.MainEquivalence.ColouredFunctor.valueIso`: the value is the tensor product.
* `SatakeTheory.MainEquivalence.ColouredFunctor.valueIso_naturality`: this is natural.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  InfinityCat LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Functors

variable {𝒳 𝒴 𝒵 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒵]
  (P' : 𝒳 ⥤ FactorisationOperad.{u + 1}) (P₀ : 𝒵 ⥤ PlainOperator.{u + 1}) (c₀ : 𝒵 ⥤ 𝒳)
  (P : 𝒴 ⥤ HeckeActionOperad.{u + 1}) (c : 𝒴 ⥤ 𝒳) (F : 𝒵 ⥤ 𝒴)

/-- The functor `F` of modules with colours keeps the colours and what is carried. -/
structure ColouredFunctor where
  keepsLifts : KeepsLifts P₀ P PlainOperator.toHecke F
  /-- The colours. -/
  colours : F ⋙ c ≅ c₀
  isHomLift_colours (x : 𝒵) : P'.IsHomLift (𝟙 (P'.obj (c₀.obj x))) (colours.hom.app x)

end Functors

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 𝒴 𝒵 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒵]
  {P' : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*} [∀ n, Category* (𝒞 n)]
  {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P' O}
  {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {c : 𝒴 ⥤ 𝒳} {ℰ : ℕ → Type*} [∀ n, Category* (ℰ n)]
  {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} {T : SystemReading R P c Z} {P₀ : 𝒵 ⥤ PlainOperator.{u + 1}}
  {c₀ : 𝒵 ⥤ 𝒳} {F : 𝒵 ⥤ 𝒴} {r s t : ℕ}

open SystemOp

namespace ColouredFunctor

variable (hF : ColouredFunctor P' P₀ c₀ P c F) {e : Fin (r + 1) → Fin (t + 1)}
  {l : Fin s → Fin (t + 1)} {V V' : 𝒳} {N N' M M' : 𝒵} (E : ModuleAction P' P₀ c₀ e l V N M)
  {A A' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))} {i : V ≅ (R.colour r).obj A}
  (hi : P'.IsHomLift (𝟙 (wholeObj.{u} r)) i.hom)
  {D D' : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin s)))}
  {j : F.obj N ≅ (T.module s).obj D}
  (hj : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} s)) j.hom)
  {K K' : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin (t + 1))))}
  {m : F.obj M ≅ (T.module (t + 1)).obj K}
  (hk : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (t + 1))) m.hom)

include hF hi in
theorem isStronglyCocartesian_colour : P'.IsStronglyCocartesian (𝟙 (wholeObj.{u} r))
    (hF.colours.hom.app E.pair ≫ E.colour.hom ≫ i.hom) := by
  have h := (hi.comp_left_id E.isHomLift_colour).comp_left_id (hF.isHomLift_colours E.pair)
  infer_instance

include hF hj in
theorem isStronglyCocartesian_module : P.IsStronglyCocartesian
    (ModuleFibre.forgetColours (oneColour r true) s) (F.map E.module ≫ j.hom) :=
  (hF.keepsLifts.isStronglyCocartesian E.isStronglyCocartesian_module).comp_right_id
    (U := HeckeActionOperad.moduleObject s) (.of_iso _ _ j)

include hF hk in
theorem isStronglyCocartesian_value : P.IsStronglyCocartesian (pairAction true e l)
    (F.map E.value ≫ m.hom) := by
  rw [← actAt_eq]
  exact (hF.keepsLifts.isStronglyCocartesian E.isStronglyCocartesian_value).comp_right_id
    (U := HeckeActionOperad.moduleObject (t + 1)) (.of_iso _ _ m)

/-- A colour beside a module, read as two sheaves. -/
def pair : SystemPair T true e l (F.obj E.pair) ((sheafRelabel e).obj A) D :=
  .ofColour (@IsHomLift.domain_eq _ _ _ _ P _ _ _ _ _ _
    (hF.isStronglyCocartesian_module E hj).toIsHomLift)
    (hF.isStronglyCocartesian_colour E hi) (hF.isStronglyCocartesian_module E hj)

/-- **The value of the colour on the module is the tensor product** of their sheaves. -/
def valueIso : (systemRestrict hm X W t).obj ((sheafRelabel e).obj A) ⊗ (systemRelabel l).obj D ≅
    K :=
  @asIso _ _ _ _ ((hF.pair E hi hj).value (hF.isStronglyCocartesian_value E hk).toIsHomLift)
    ((hF.pair E hi hj).isIso_value (hF.isStronglyCocartesian_value E hk))

/-- Maps of colours and of modules give the map of the values. -/
theorem valueIso_naturality {E : ModuleAction P' P₀ c₀ e l V N M}
    {E' : ModuleAction P' P₀ c₀ e l V' N' M'} {v : V ⟶ V'} {n : N ⟶ N'} {f : M ⟶ M'}
    (h : E.IsMap E' v n f) {i' : V' ≅ (R.colour r).obj A'}
    (hi' : P'.IsHomLift (𝟙 (wholeObj.{u} r)) i'.hom) {j' : F.obj N' ≅ (T.module s).obj D'}
    (hj' : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} s)) j'.hom)
    {m' : F.obj M' ≅ (T.module (t + 1)).obj K'}
    (hk' : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (t + 1))) m'.hom)
    {α : A ⟶ A'} (hα : i.hom ≫ (R.colour r).map α = v ≫ i'.hom) {β : D ⟶ D'}
    (hβ : j.hom ≫ (T.module s).map β = F.map n ≫ j'.hom) {κ : K ⟶ K'}
    (hκ : m.hom ≫ (T.module (t + 1)).map κ = F.map f ≫ m'.hom) :
    (hF.valueIso E hi hj hk).hom ≫ κ =
      ((systemRestrict hm X W t).map ((sheafRelabel e).map α) ⊗ₘ (systemRelabel l).map β) ≫
        (hF.valueIso E' hi' hj' hk').hom := by
  obtain ⟨w, hw, h₁, h₂, h₃⟩ := h
  let x := hF.pair (T := T) E hi hj
  let x' := hF.pair (T := T) E' hi' hj'
  let p : x.object ⟶ x'.object := ⟨𝟙 _, F.map w, hF.keepsLifts.isHomLift hw⟩
  refine (x.isValue _).square (x'.isValue _) x.isUniversalArrow_colourOp x.isUniversalArrow_moduleOp
    ((T.slots (t + 1)).map p) ?_ ?_ ?_
  · have e₁ : c.map (F.map w) ≫ hF.colours.hom.app E'.pair ≫ E'.colour.hom ≫ i'.hom =
        (hF.colours.hom.app E.pair ≫ E.colour.hom ≫ i.hom) ≫ (R.colour r).map α := by
      rw [Category.assoc, Category.assoc, hα, ← reassoc_of% h₁]
      exact hF.colours.hom.naturality_assoc w _
    refine (ofColours_comp T p x'.colour).symm.trans ((congrArg (ofColours T) ?_).trans
      (ofColours_map T x.colour _))
    exact (SheafOp.ofPart_comp R e _ _).symm.trans ((congrArg (SheafOp.ofPart R e)
      (BaseChange.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm) e₁)).trans
        (SheafOp.ofPart_map R e _ α))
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

end ColouredFunctor

end SatakeTheory.MainEquivalence

end
