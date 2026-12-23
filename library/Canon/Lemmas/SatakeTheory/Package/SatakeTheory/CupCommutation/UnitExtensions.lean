import Canon.Lemmas.LanglandsSatake.Fibre.ProjectionFormula
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Products of two extensions of a unit by a unit are central

Let `T` be a bifunctor on an abelian category with a right unit `v` and a left unit `l` at `o`
which agree at `o`, and `0 → N → D → o → 0`, `0 → o → E → N → 0` short exact sequences that stay
short exact under every `T M` and whose terms make `T (-) N`, `T (-) D` and `T (-) E` exact. The
product of their two classes then commutes with every class in `Ext (o, o)`: it is the value at
`o` of natural classes `M ⟶ M` of degree two, which commute with all classes.

## Main results

* `SatakeTheory.extClass_comp_mapExactFunctor`: a natural short exact sequence of exact functors
  gives classes that commute with all classes up to sign.
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits Abelian

namespace SatakePackage.SatakeTheory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]

section Sequence

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D] {F₁ F₂ F₃ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteLimits F₂] [PreservesFiniteLimits F₃]
  [PreservesFiniteColimits F₁] [PreservesFiniteColimits F₂] [PreservesFiniteColimits F₃]
  {f : F₁ ⟶ F₂} {g : F₂ ⟶ F₃} {z : ∀ Y, f.app Y ≫ g.app Y = 0}
  (h : ∀ Y, (ShortComplex.mk (f.app Y) (g.app Y) (z Y)).ShortExact)

include h in
/-- The classes of a natural short exact sequence of exact functors commute with every class up to
the sign of its degree. -/
theorem extClass_comp_mapExactFunctor {M N : C} {n m : ℕ} (x : Ext.{w} M N n) (hm : n + 1 = m) :
    (x.mapExactFunctor F₃).comp (h N).extClass hm =
      ((-1 : ℤ) ^ n) • (h M).extClass.comp (x.mapExactFunctor F₁) ((add_comm 1 n).trans hm) := by
  have := LanglandsSatake.comp_commutes_signed F₃ F₁ (q := 1) (fun Y => (h Y).extClass)
    (fun {M N} φ => (ShortComplex.ShortExact.extClass_naturality (h M) (h N)
      { τ₁ := F₁.map φ
        τ₂ := F₂.map φ
        τ₃ := F₃.map φ
        comm₁₂ := f.naturality φ
        comm₂₃ := g.naturality φ }).symm)
    (fun {S} hS => by
      rw [Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass, pow_one, neg_one_smul]
      exact eq_neg_of_add_eq_zero_right (ExtExternal.extClass_anticomm h hS))
    x hm
  rwa [one_mul] at this

end Sequence

/-- The identity functor maps every class to itself. -/
theorem mapExactFunctor_id {M N : C} {n : ℕ} (x : Ext.{w} M N n) :
    x.mapExactFunctor (𝟭 C) = x := by
  induction n generalizing N with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective M N).2 x
    exact Ext.mapExactFunctor_mk₀ _ _
  | succ n ih =>
    obtain ⟨y, rfl⟩ := ExtExternal.exists_comp_extClass x
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, ih]
    rfl

end SatakePackage.SatakeTheory

end
