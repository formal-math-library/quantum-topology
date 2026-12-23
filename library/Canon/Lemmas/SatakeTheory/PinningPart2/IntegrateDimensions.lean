import Canon.Lemmas.LanglandsStatement.Semipurity.PartVanishing
import Canon.Lemmas.SatakeTheory.PushforwardCup
import Canon.Lemmas.SatakeTheory.SchubertCells.ClosedUnionClasses
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateExcision
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.Classes

/-!
# Reaching with values in the functions of one dimension

On a closed `Z` inside the part of dimension `n` classes of a supported module out of `O` are
classes out of `O_n`, and a class reaches the classes with supports in `Z` with values in `O` if
and only if it does so with values in `O_n`.

## Main results

* `SatakeTheory.exists_addEquiv_retraction_comp`
* `SatakeTheory.reaches_retraction_comp`, `SatakeTheory.reaches_ι_comp`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.Strata LanglandsSatake
open Semipurity

namespace SatakeTheory

section Retract

universe v v₁ w

variable {C : Type v} [Category.{v₁} C] {E : C ⥤ C} {A B : C} {ι : A ⟶ B} {π : B ⟶ A}
  (h : ι ≫ π = 𝟙 A)

include h

/-- A functor inverting the inclusion of a retract sends the retraction to the inverse. -/
theorem map_comp_map_eq_id_of_isIso [IsIso (E.map ι)] : E.map π ≫ E.map ι = 𝟙 _ := by
  rw [← cancel_epi (E.map ι), ← Category.assoc, ← E.map_comp, h, E.map_id, Category.id_comp,
    Category.comp_id]

variable [Abelian C] [HasExt.{w} C] {M : C} {p : ℕ}

/-- A class coming through a map to a functor that inverts the inclusion of a retract only sees
the retract. -/
theorem mk₀_comp_mk₀_comp_eq [IsIso (E.map ι)] {r : B ⟶ E.obj B}
    (hr : (π ≫ ι) ≫ r = r ≫ E.map (π ≫ ι)) (v : Ext (E.obj B) M p) :
    (Ext.mk₀ π).comp ((Ext.mk₀ ι).comp ((Ext.mk₀ r).comp v (zero_add p)) (zero_add p))
      (zero_add p) = (Ext.mk₀ r).comp v (zero_add p) := by
  rw [Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc, hr, E.map_comp, map_comp_map_eq_id_of_isIso h,
    Category.comp_id]

variable [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] {q r : ℕ}
  (hr : p + q = r)

/-- Classes with values in an object give the classes with values in a retract. -/
theorem surjective_mapExactFunctor_ι_comp {v : Ext B M p}
    (hv : Function.Surjective fun b : Ext (E.obj M) B q => (v.mapExactFunctor E).comp b hr) :
    Function.Surjective fun b : Ext (E.obj M) A q =>
      (((Ext.mk₀ ι).comp v (zero_add p)).mapExactFunctor E).comp b hr := fun c => by
  obtain ⟨b, hb⟩ := hv ((Ext.mk₀ (E.map π)).comp (c.comp (Ext.mk₀ ι) (add_zero r)) (zero_add r))
  refine ⟨b.comp (Ext.mk₀ π) (add_zero q), ?_⟩
  dsimp only at hb ⊢
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc _ _ b (zero_add p) hr (show 0 + p + q = r by omega), hb,
    Ext.mk₀_comp_mk₀_assoc, ← E.map_comp, h, E.map_id, Ext.mk₀_id_comp,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, h, Ext.comp_mk₀_id]

/-- Classes with values in a retract give all classes when the functor only sees the retract. -/
theorem surjective_mapExactFunctor_π_comp [IsIso (E.map ι)] {v : Ext A M p}
    (hB : Function.Surjective fun c : Ext (E.obj B) A r => c.comp (Ext.mk₀ ι) (add_zero r))
    (hv : Function.Surjective fun b : Ext (E.obj M) A q => (v.mapExactFunctor E).comp b hr) :
    Function.Surjective fun b : Ext (E.obj M) B q =>
      (((Ext.mk₀ π).comp v (zero_add p)).mapExactFunctor E).comp b hr := fun c => by
  obtain ⟨c, rfl⟩ := hB c
  obtain ⟨b, hb⟩ := hv ((Ext.mk₀ (E.map ι)).comp c (zero_add r))
  refine ⟨b.comp (Ext.mk₀ ι) (add_zero q), ?_⟩
  dsimp only at hb ⊢
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc _ _ b (zero_add p) hr (show 0 + p + q = r by omega), hb,
    Ext.mk₀_comp_mk₀_assoc, map_comp_map_eq_id_of_isIso h, Ext.mk₀_id_comp]

end Retract

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {Z : Set X.left} (hZ : IsClosed Z) {n : ℕ}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {p : ℕ}

variable (hn : Z ⊆ dimensionLocus X n)

include hZ hn in
/-- A class into a supported module only sees the part of dimension `n` of the functions. -/
theorem retraction_comp_ι_comp
    (hM : ∀ x, x ∉ Z → IsZero ((SheafOfModules.stalkAb _ x).obj M))
    (v : Ext.{u} (structureModule X) M p) :
    (Ext.mk₀ (structureModuleRetraction X n)).comp
      ((Ext.mk₀ (sectionsSupportedInι (structureModule X) (dimensionLocus X n))).comp v
        (zero_add p)) (zero_add p) = v := by
  obtain ⟨v', rfl⟩ := (bijective_restrictToClosed_comp hZ hM (structureModule X) p).2 v
  have := isIso_map_sectionsSupportedInι (X := X) hZ.isLocallyClosed hn
  exact mk₀_comp_mk₀_comp_eq (ι_comp_retraction X n) (restrictToClosed_naturality _ hZ) v'

include hZ hn in
/-- Classes of a supported module out of `O_n` are classes out of `O`. -/
theorem exists_addEquiv_retraction_comp
    (hM : ∀ x, x ∉ Z → IsZero ((SheafOfModules.stalkAb _ x).obj M)) (q : ℕ) :
    ∃ e : Ext.{u} (structureModuleOfDim X n) M q ≃+ Ext.{u} (structureModule X) M q,
      ∀ v, e v = (Ext.mk₀ (structureModuleRetraction X n)).comp v (zero_add q) :=
  ⟨{  toFun := fun v => (Ext.mk₀ (structureModuleRetraction X n)).comp v (zero_add q)
      invFun := fun v => (Ext.mk₀
        (sectionsSupportedInι (structureModule X) (dimensionLocus X n))).comp v (zero_add q)
      left_inv := fun v => (Ext.mk₀_comp_mk₀_assoc _ _ _).trans ((congrArg
        (fun z => Ext.comp (Ext.mk₀ z) v (zero_add q)) (ι_comp_retraction X n)).trans
          (Ext.mk₀_id_comp v))
      right_inv := fun v => retraction_comp_ι_comp hZ hn hM v
      map_add' := fun a b => Ext.comp_add _ a b _ }, fun _ => rfl⟩

/-- **Values in `O` give values in `O_n`.** -/
theorem reaches_ι_comp {v : Ext.{u} (structureModule X) M p}
    (hv : Reaches hZ.isLocallyClosed v (structureModule X)) :
    Reaches hZ.isLocallyClosed
      ((Ext.mk₀ (sectionsSupportedInι (structureModule X) (dimensionLocus X n))).comp v
        (zero_add p)) (structureModuleOfDim X n) := by
  obtain ⟨_, _⟩ := preservesFiniteLimits_and_colimits_extendByZero
    (R := differentialOperatorSheaf X) hZ.isLocallyClosed
  exact fun q r h => surjective_mapExactFunctor_ι_comp (ι_comp_retraction X n) h (hv q r h)

include hZ hn in
/-- **Values in `O_n` give values in `O`.** -/
theorem reaches_retraction_comp {v : Ext.{u} (structureModuleOfDim X n) M p}
    (hv : Reaches hZ.isLocallyClosed v (structureModuleOfDim X n)) :
    Reaches hZ.isLocallyClosed
      ((Ext.mk₀ (structureModuleRetraction X n)).comp v (zero_add p)) (structureModule X) := by
  obtain ⟨U, hd, hc⟩ := exists_opens_compl_dimensionLocus (X := X) n
  obtain ⟨_, _⟩ := preservesFiniteLimits_and_colimits_extendByZero
    (R := differentialOperatorSheaf X) hZ.isLocallyClosed
  have := isIso_map_sectionsSupportedInι (X := X) hZ.isLocallyClosed hn
  exact fun q r h => surjective_mapExactFunctor_π_comp (ι_comp_retraction X n) h
    (bijective_comp_sectionsSupportedInι hd hc
      (fun x hx => isZero_stalkAb_extendByZero hZ.isLocallyClosed _ fun hxZ => hx (hn hxZ)) _ r).2
    (hv q r h)

end SatakeTheory

end
