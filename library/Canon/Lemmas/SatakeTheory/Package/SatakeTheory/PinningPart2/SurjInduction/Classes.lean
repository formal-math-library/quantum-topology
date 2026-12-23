import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.RestrictedClass
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ZeroExtension

/-!
# Classes that reach every class with supports

A class `v ∈ Ext^p(B, M)` reaches every class with supports in `Z` with values in `Y` when every
element of `Ext(B_Z, Y)` is the composite of `v_Z` with one of `Ext(M_Z, Y)`. The property passes
from a stratification to its closed unions, and from a class of a convolution to a class through
which it factors: no splitting of the convolution is needed.

## Main results

* `SatakeTheory.Reaches.of_comp`
* `SatakeTheory.reaches_closedUnion`
-/

set_option maxSynthPendingDepth 3

noncomputable section

universe s u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
  LanglandsStatement

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] SheafOfModules.hasExt

variable {X : Scheme.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- Composition with the restriction of `v` to `Z` gives every class out of `B_Z`. -/
def Reaches {Z : Set X} (hZ : IsLocallyClosed Z) {B M : SheafOfModules.{u} R} {p : ℕ}
    (v : Ext B M p) (Y : SheafOfModules.{u} R) : Prop :=
  ∀ q r (hqr : p + q = r), Function.Surjective
    fun b : Ext ((zeroExtension hZ).obj M) Y q => (v.mapExactFunctor (zeroExtension hZ)).comp b hqr

/-- **A class reaches every class with supports as soon as its image under a map does.** -/
theorem Reaches.of_comp {Z : Set X} {hZ : IsLocallyClosed Z} {B M N : SheafOfModules.{u} R}
    {Y : SheafOfModules.{u} R} {p : ℕ} {v : Ext B M p} {f : M ⟶ N}
    (h : Reaches hZ (v.comp (Ext.mk₀ f) (add_zero p)) Y) : Reaches hZ v Y := by
  intro q r hqr x
  obtain ⟨b, rfl⟩ := h q r hqr x
  refine ⟨(Ext.mk₀ ((zeroExtension hZ).map f)).comp b (zero_add q), ?_⟩
  simp [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_second_deg_zero]

/-- The closed unions of strata: parity and the strata suffice. -/
theorem reaches_closedUnion {Λ : Type s} [PartialOrder Λ] [Finite Λ]
    (S : Strata X.toPresheafedSpace.carrier Λ)
    {B M Y : SheafOfModules.{u} R} {p : ℕ} (v : Ext B M p) (e : ℕ) (C : LowerSet Λ)
    (hpar : ∀ a ∈ C, ∀ q, Odd (q + e) →
      Subsingleton (Ext ((zeroExtension (S.isLocallyClosed a)).obj M) Y q))
    (hstr : ∀ a ∈ C, Reaches (S.isLocallyClosed a) v Y) :
    Reaches (S.isClosed_closedUnion C).isLocallyClosed v Y :=
  fun _ _ hqr => S.surjective_restrictedClass_comp Y e v C hpar hstr hqr

end SatakePackage.SatakeTheory

end
