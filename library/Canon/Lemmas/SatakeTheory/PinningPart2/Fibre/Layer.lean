import Canon.Lemmas.SatakeTheory.PinningPart2.Fibre.Excision
import Canon.Lemmas.SatakeTheory.PinningPart2.Fibre.LayerClasses
import Canon.Lemmas.SatakeTheory.PinningPart2.Fibre.SupportComparison
import Canon.Lemmas.SatakeTheory.PinningPart2.Fibre.SupportKunneth
import Canon.Lemmas.SatakeTheory.PinningPart2.RestrictedClass

/-!
# Classes on a layer that is a product

Let `j` be an open immersion of a product `U × B` into `P`, and `Z` a locally closed subset of its
image which is a product `C × D` there. When `M` and `Y` are external products along `j` and a
class `v` is the product of classes `α` and `β`, the extensions of `M` on `Z` by `Y` are the
products of those of the factors: their parities add, and composition with the restriction of `v`
is onto when composition with the restrictions of `α` and `β` is.

## Main results

* `SatakeTheory.subsingleton_ext_layer`
* `SatakeTheory.surjective_restrictedClass_layer`
* `SatakeTheory.subsingleton_ext_layer_of_lt`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Abelian DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSatake SheafOfModules

noncomputable section

namespace SatakeTheory

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt smooth_prod

variable {k : Type u} [Field k] [CharZero k] {U B P : Over (Spec (CommRingCat.of k))}
  [Smooth U.hom] [Smooth B.hom] [QuasiCompact U.hom] [QuasiCompact B.hom]
  [LocallyOfFiniteType U.hom] [LocallyOfFiniteType B.hom]
  (j : U ⨯ B ⟶ P) [IsOpenImmersion j.left]
  {C : Set U.left} (hC : IsLocallyClosed C) {D : Set B.left} (hD : IsLocallyClosed D)
  {Z : Set P.left} (hZ : IsLocallyClosed Z) (hrange : Z ⊆ Set.range j.left)
  (hjZ : j.left ⁻¹' Z = (prod.fst : U ⨯ B ⟶ U).left ⁻¹' C ∩ (prod.snd : U ⨯ B ⟶ B).left ⁻¹' D)
  {M A₀ Y : SheafOfModules.{u} (differentialOperatorSheaf P)}
  {F F₀ A : SheafOfModules.{u} (differentialOperatorSheaf U)}
  {G G₀ A' : SheafOfModules.{u} (differentialOperatorSheaf B)}
  (θM : (restrictDModules j).obj M ≅ ((externalProduct U B).obj F).obj G)
  (θA : (restrictDModules j).obj A₀ ≅ ((externalProduct U B).obj F₀).obj G₀)
  (θY : (restrictDModules j).obj Y ≅ ((externalProduct U B).obj A).obj A')
  (hA : isQuasicoherentDModule U A) (hA' : isQuasicoherentDModule B A')

include hrange in
omit [CharZero k] [Smooth U.hom] [Smooth B.hom] [QuasiCompact U.hom] [QuasiCompact B.hom]
  [LocallyOfFiniteType U.hom] [LocallyOfFiniteType B.hom] in
/-- Restriction is bijective on the classes on the layer. -/
theorem bijective_restrict_layer (N : SheafOfModules.{u} (differentialOperatorSheaf P))
    (n : ℕ) :
    Function.Bijective ((restrictDModules j).mapExtAddHom ((extendByZero hZ).obj N) Y n) :=
  bijective_mapExtAddHom_restrictDModules j _
    (fun _ hy => isZero_stalkAb_extendByZero hZ N fun h => hy (hrange h)) Y n

include hjZ θM θY hrange in
omit [QuasiCompact U.hom] [QuasiCompact B.hom] [LocallyOfFiniteType U.hom]
  [LocallyOfFiniteType B.hom] in
/-- The classes on a layer are those on the product. -/
theorem exists_bijective_layerClass (n : ℕ) : ∃ Φ : Ext ((extendByZero hZ).obj M) Y n →
    Ext (((externalProduct U B).obj ((extendByZero hC).obj F)).obj ((extendByZero hD).obj G))
      (((externalProduct U B).obj A).obj A') n, Function.Bijective Φ :=
  ⟨_, ExtExternal.bijective_productClass
    (nonempty_boxExtendByZeroIso hC hD (hZ.preimage j.left.continuous) hjZ).some
    (restrictExtendByZeroIso j hZ (hZ.preimage j.left.continuous) rfl) θM θY
    (bijective_restrict_layer j hZ hrange M n)⟩

include hjZ θM θY hrange hA hA' in
/-- **Parities add on a layer.** -/
theorem subsingleton_ext_layer (hF : IsCoherentDModule F) (hG : IsCoherentDModule G) {e₁ e₂ : ℕ}
    (h₁ : ∀ q, Odd (q + e₁) → Subsingleton (Ext ((extendByZero hC).obj F) A q))
    (h₂ : ∀ q, Odd (q + e₂) → Subsingleton (Ext ((extendByZero hD).obj G) A' q)) {q : ℕ}
    (hq : Odd (q + (e₁ + e₂))) : Subsingleton (Ext ((extendByZero hZ).obj M) Y q) :=
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf U)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf B)
  have := ExtExternal.subsingleton_of_parity (k := k) (externalProduct U B)
    (bijective_product_extendByZero hA hA' hF hG hC hD q).2 h₁ h₂ hq
  (exists_bijective_layerClass j hC hD hZ hrange hjZ θM θY q).choose_spec.1.subsingleton

include hjZ θM θY hrange hA hA' in
/-- **No classes below the sum of the bounds on a layer.** -/
theorem subsingleton_ext_layer_of_lt (hF : IsCoherentDModule F) (hG : IsCoherentDModule G)
    {i i' : ℕ} (h₁ : ∀ q < i, Subsingleton (Ext ((extendByZero hC).obj F) A q))
    (h₂ : ∀ q < i', Subsingleton (Ext ((extendByZero hD).obj G) A' q)) {q : ℕ}
    (hq : q < i + i') : Subsingleton (Ext ((extendByZero hZ).obj M) Y q) :=
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf U)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf B)
  have := ExtExternal.subsingleton_of_lt (k := k) (externalProduct U B)
    (bijective_product_extendByZero hA hA' hF hG hC hD q).2 h₁ h₂ hq
  (exists_bijective_layerClass j hC hD hZ hrange hjZ θM θY q).choose_spec.1.subsingleton

include hjZ θM θA θY hrange hA hA' in
/-- **Composition with the restriction of a product class is onto on a layer.** -/
theorem surjective_restrictedClass_layer
    (hF₀ : IsCoherentDModule F₀) (hG₀ : IsCoherentDModule G₀)
    {i i' p : ℕ} {v : Ext A₀ M p} {α : Ext F₀ F i} {β : Ext G₀ G i'} (hp : i + i' = p)
    (hv : (v.mapExactFunctor (restrictDModules j)).comp (Ext.mk₀ θM.hom) (add_zero p) =
      (Ext.mk₀ θA.hom).comp (ExtExternal.pairing (k := k) (externalProduct U B) hp α β)
        (zero_add p))
    (hα : ∀ q q' (hq : i + q = q'), Function.Surjective
      fun a : Ext ((extendByZero hC).obj F) A q => (Strata.restrictedClass hC α).comp a hq)
    (hα₀ : ∀ q < i, Subsingleton (Ext ((extendByZero hC).obj F₀) A q))
    (hβ : ∀ q q' (hq : i' + q = q'), Function.Surjective
      fun b : Ext ((extendByZero hD).obj G) A' q => (Strata.restrictedClass hD β).comp b hq)
    (hβ₀ : ∀ q < i', Subsingleton (Ext ((extendByZero hD).obj G₀) A' q))
    {q r : ℕ} (hqr : p + q = r) :
    Function.Surjective fun b : Ext ((extendByZero hZ).obj M) Y q =>
      (Strata.restrictedClass hZ v).comp b hqr :=
  let hZ' := hZ.preimage j.left.continuous
  have := (preservesFiniteLimits_and_colimits_extendByZero
    (R := differentialOperatorSheaf P) hZ).1
  have := (preservesFiniteLimits_and_colimits_extendByZero
    (R := differentialOperatorSheaf P) hZ).2
  have := (preservesFiniteLimits_and_colimits_extendByZero
    (R := differentialOperatorSheaf (U ⨯ B)) hZ').1
  have := (preservesFiniteLimits_and_colimits_extendByZero
    (R := differentialOperatorSheaf (U ⨯ B)) hZ').2
  have := (preservesFiniteLimits_and_colimits_extendByZero
    (R := differentialOperatorSheaf U) hC).1
  have := (preservesFiniteLimits_and_colimits_extendByZero
    (R := differentialOperatorSheaf U) hC).2
  have := (preservesFiniteLimits_and_colimits_extendByZero
    (R := differentialOperatorSheaf B) hD).1
  have := (preservesFiniteLimits_and_colimits_extendByZero
    (R := differentialOperatorSheaf B) hD).2
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf U)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf B)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf P)
  ExtExternal.surjective_comp_of_product (k := k)
    (nonempty_boxExtendByZeroIso hC hD hZ' hjZ).some
    (restrictExtendByZeroIso j hZ hZ' rfl) θM θY θA hp hv hqr
    (bijective_restrict_layer j hZ hrange M q) (bijective_restrict_layer j hZ hrange A₀ r)
    (bijective_product_extendByZero hA hA' hF₀ hG₀ hC hD r).2 hα hα₀ hβ hβ₀

end SatakeTheory

end
