import Canon.ClassicalLanglands.DModule.Linear
import Canon.Lemmas.ClassicalLanglands.DModule.StructureEndomorphisms
import Canon.Lemmas.SatakeTheory.CohomologyNotions.OddClasses
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# De Rham cohomology of an affine curve with a coordinate

On an affine curve with a coordinate over a field of characteristic zero every function gives a
class in `Ext¹(O, O)`, every class comes from a function, and the class is zero exactly for the
derivatives. If the functions without derivative are the constants, then so is `Hom(O, O)`.

## Main definitions

* `SatakeTheory.functionClass`: the class of a function.

## Main results

* `SatakeTheory.functionClass_eq_zero_iff`, `SatakeTheory.functionClass_surjective`.
* `SatakeTheory.bijective_smul_id_of_deriv`: the endomorphisms of `O`.
-/

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry TopologicalSpace
  Opposite ClassicalLanglands
open ClassicalLanglands.SixOperations ClassicalLanglands.SixOperations.RightQuotient
  ClassicalLanglands.SixOperations.SheafRightQuotient
  ClassicalLanglands.SixOperations.RelativeDeRham ClassicalLanglands.SixOperations.FunctionsQuotient

namespace SatakeTheory

section Connecting

variable {k : Type u} [CommRing k] {C : Type*} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C] {S : ShortComplex C} (hS : S.ShortExact) {M O : C} (e : S.X₃ ≅ O)

variable (k) in
/-- The classes of degree one of the maps out of the first term of a short exact sequence. -/
def connecting : (S.X₁ ⟶ M) →ₗ[k] Ext.{w} O M 1 :=
  (Ext.mk₀ e.inv).precompOfLinear k M (zero_add 1) ∘ₗ
    hS.extClass.precompOfLinear k M (add_zero 1) ∘ₗ (Ext.linearEquiv₀ (R := k)).symm.toLinearMap

/-- The class, as a composition. -/
theorem connecting_apply (g : S.X₁ ⟶ M) : connecting k hS e g =
    (Ext.mk₀ e.inv).comp (hS.extClass.comp (Ext.mk₀ g) (add_zero 1)) (zero_add 1) :=
  rfl

/-- The class is zero exactly for the maps that extend to the second term. -/
theorem connecting_eq_zero_iff (g : S.X₁ ⟶ M) :
    connecting k hS e g = 0 ↔ ∃ h : S.X₂ ⟶ M, S.f ≫ h = g := by
  constructor
  · intro h0
    have h1 : hS.extClass.comp (Ext.mk₀ g) (add_zero 1) = 0 := by
      have h2 := congrArg (fun z => (Ext.mk₀ e.hom).comp z (zero_add 1)) h0
      simpa [connecting_apply] using h2
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS M (Ext.mk₀ g) (add_zero 1) h1
    obtain ⟨h, rfl⟩ := Ext.addEquiv₀.symm.surjective y
    exact ⟨h, (Ext.mk₀_bijective _ _).1 ((Ext.mk₀_comp_mk₀ _ _).symm.trans hy)⟩
  · rintro ⟨h, rfl⟩
    have h0 : hS.extClass.comp (Ext.mk₀ (S.f ≫ h)) (add_zero 1) = 0 := by
      rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, hS.extClass_comp, Ext.zero_comp]
    rw [connecting_apply, h0, Ext.comp_zero]

/-- Every class of degree one comes from a map if the second term has none. -/
theorem connecting_surjective [Subsingleton (Ext S.X₂ M 1)] :
    Function.Surjective (connecting (M := M) k hS e) := fun x => by
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hS M
    ((Ext.mk₀ e.hom).comp x (zero_add 1)) (Subsingleton.elim _ _) (add_zero 1)
  obtain ⟨g, rfl⟩ := Ext.addEquiv₀.symm.surjective y
  refine ⟨g, ?_⟩
  have h := congrArg (fun z => (Ext.mk₀ e.inv).comp z (zero_add 1)) hy
  exact h.trans (by simp)

end Connecting

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (hX : IsAffineOpen (⊤ : X.left.Opens)) {n : ℕ}

/-- The map out of the bottom of the resolution with a given value. -/
def functionHom (c : CoordinateSystem k Γ(X.left, ⊤) (Fin (n + 1))) :
    Γ(X.left, ⊤) →ₗ[k] ((coordinateTower hX c).obj 0 ⟶ structureModule X) where
  toFun f := (towerValue hX c (structureModule X)).symm f
  map_add' f g := map_add (towerValue hX c (structureModule X)).symm f g
  map_smul' a f := by
    refine (towerValue hX c (structureModule X)).injective ?_
    refine ((towerValue hX c (structureModule X)).apply_symm_apply _).trans (Eq.symm ?_)
    have h : a • (towerValue hX c (structureModule X)).symm f =
        (towerValue hX c (structureModule X)).symm f ≫ (a • 𝟙 (structureModule X)) := by simp
    refine (congrArg _ h).trans ((sectionsEquiv_comp _ _ _ _).trans ?_)
    refine (constantSmul_app a (𝟙 (structureModule X)) (op ⊤) _).trans ?_
    refine (congrArg (constantOperator X (op ⊤) a • ·)
      ((towerValue hX c (structureModule X)).apply_symm_apply f)).trans ?_
    rfl

/-- The endomorphisms of the resolution act as the coordinate derivations. -/
theorem functionHom_deriv (c : CoordinateSystem k Γ(X.left, ⊤) (Fin (n + 1))) (i : Fin (n + 1))
    (f : Γ(X.left, ⊤)) :
    (coordinateTower hX c).endo i 0 ≫ functionHom hX c f = functionHom hX c (c.deriv i f) := by
  refine (towerValue hX c (structureModule X)).injective ((towerValue_endo hX c i _).trans ?_)
  refine Eq.trans ?_ ((towerValue hX c (structureModule X)).apply_symm_apply _).symm
  exact congrArg (c.deriv i) ((towerValue hX c (structureModule X)).apply_symm_apply f)

include hX in
/-- **The endomorphisms of `O` are the scalars** on an affine scheme with coordinates if the
functions without derivatives are the constants. -/
theorem bijective_smul_id_of_deriv [Nontrivial Γ(X.left, ⊤)]
    (c : CoordinateSystem k Γ(X.left, ⊤) (Fin n))
    (hc : ∀ f, (∀ i, c.deriv i f = 0) → ∃ a : k, algebraMap k Γ(X.left, ⊤) a = f) :
    Function.Bijective fun a : k => a • 𝟙 (structureModule X) :=
  bijective_smul_id_of_forall_value fun f => hc _ fun i => by
    have h := (f.val.app (op ⊤)).hom.map_smul (chartOps X hX c id i) (1 : Γ(X.left, ⊤))
    refine (differentialFrameOn_op_apply X hX c i _).symm.trans (h.symm.trans ?_)
    refine (congrArg (f.val.app (op ⊤)).hom ((differentialFrameOn_op_apply X hX c i 1).trans
      (c.deriv i).map_one_eq_zero)).trans (map_zero _)

variable (c : CoordinateSystem k Γ(X.left, ⊤) (Fin 1))

/-- The class of degree one of a function on an affine curve with a coordinate. -/
def functionClass : Γ(X.left, ⊤) →ₗ[k] Ext (structureModule X) (structureModule X) 1 :=
  connecting k ((coordinateTower hX c).shortExact 0) (quotStructureIso hX c) ∘ₗ functionHom hX c

/-- The class is zero exactly for the derivatives. -/
theorem functionClass_eq_zero_iff (f : Γ(X.left, ⊤)) :
    functionClass hX c f = 0 ↔ ∃ h, c.deriv 0 h = f := by
  refine (connecting_eq_zero_iff _ _ _).trans ⟨fun ⟨g, hg⟩ => ?_, fun ⟨h, hh⟩ => ?_⟩
  · refine ⟨towerValue hX c (structureModule X) g, (towerValue_endo hX c 0 g).symm.trans ?_⟩
    exact (congrArg _ hg).trans ((towerValue hX c (structureModule X)).apply_symm_apply f)
  · exact ⟨functionHom hX c h, (functionHom_deriv hX c 0 h).trans (congrArg _ hh)⟩

/-- Every class of degree one comes from a function. -/
theorem functionClass_surjective : Function.Surjective (functionClass hX c) := by
  have h0 : ∀ x : Ext ((coordinateTower hX c).obj 0) (structureModule X) 1, x = 0 :=
    ext_quot_zero_eq_zero _ _ (subsingleton_ext_free X hX (structureModule X)
      (DModule.structureSheaf X).property) 1 one_ne_zero
  have : Subsingleton (Ext ((coordinateTower hX c).obj ((0 : Fin 1) : ℕ)) (structureModule X) 1) :=
    ⟨fun x y => (h0 x).trans (h0 y).symm⟩
  refine (connecting_surjective ((coordinateTower hX c).shortExact 0)
    (quotStructureIso hX c)).comp fun g => ?_
  exact ⟨towerValue hX c (structureModule X) g,
    (towerValue hX c (structureModule X)).symm_apply_apply g⟩

end SatakeTheory

end
