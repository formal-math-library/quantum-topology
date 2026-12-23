import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.ClassicalLanglands.DModule.Grothendieck
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenDirectImageHolonomic
import Canon.Lemmas.LanglandsSatake.Fibre.FibreClass
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.TensorSupport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.OpenPartClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceImage
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SupportedCuts

/-!
# Supports of classes of a family specialise

Let `ξ` be a class of a family and `c` a class from its module into one that is determined on an
open `D`, as the class of a function is on the open where the function is invertible. If `ξ ≫ c`
lives outside an open containing `Ω ⊓ D`, what follows it dies on the closed subsets of `Ω`. So the
restriction of `ξ` to a fibre which factors through `c`, read through a bijective Gysin map, dies
on the closed subsets of the fibre that go into those. A class dying on the closures of all
semi-infinite orbits but one of its degree is of that weight.

## Main results

* `LanglandsSatake.comp_comp_restrictToClosed_eq_zero_of_local`: the family.
* `LanglandsSatake.comp_comp_eq_zero_of_gysinClass`: the fibre.
* `LanglandsSatake.isZero_stalkAb_sliceImage`: the supports of the slice.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard sectionsAlgebra
  stalkFunctionModule

section Local

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {D : X.left.Opens} (hD : ∀ V, IsAffineOpen V → IsAffineOpen (D ⊓ V))
  {O L K K' : SheafOfModules.{u} (differentialOperatorSheaf X)}
  (hK : isQuasicoherentDModule X K)
  [IsIso ((extendFromOpenUnit D (differentialOperatorSheaf X)).app K)]

omit [CharZero k] [Smooth X.hom] in
include hD hK in
/-- **A class into a module determined on `D`, supported off `Ω` there, dies on closed subsets
of `Ω` after every map.** -/
theorem comp_comp_restrictToClosed_eq_zero_of_local {Ω U : X.left.Opens} (hU : Ω ⊓ D ≤ U)
    {Z : Set X.left} (hZ : IsClosed Z) (hZΩ : Z ⊆ Ω) {m d n : ℕ} (ξ : Ext O L m) (c : Ext L K d)
    (hn : m + d = n) (hξ : FactorsOutside U (ξ.comp c hn).hom) (f : K ⟶ K') :
    (ξ.comp (c.comp (Ext.mk₀ f) (add_zero d)) hn).comp (Ext.mk₀ (restrictToClosed K' hZ))
      (add_zero n) = 0 := by
  have h := comp_restrictToClosed_eq_zero_of_inf (D := D) hU hZ hZΩ (ξ.comp c hn)
    (fun C hC g => eq_zero_of_supportOutside_of_isIso_unit
      (structureToDifferentialOperatorSheaf X) _ hD hK hC _ g) hξ
  rw [← Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀, restrictToClosed_naturality, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero, h, Ext.zero_comp]

end Local

section Fibre

variable {T T₀ : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  {R₀ : Sheaf (Opens.grothendieckTopology T₀) RingCat.{u}}
  (j : SheafOfModules.{u} R₀ ⥤ SheafOfModules.{u} R) [j.Additive] [PreservesFiniteLimits j]
  [PreservesFiniteColimits j] {Z : Set T} (hZ : IsClosed Z) {Z₀ : Set T₀} (hZ₀ : IsClosed Z₀)

/-- **Classes of a fibre whose Gysin maps die on `Z` die on the closed subsets going into `Z`**:
their restrictions pair to zero with the classes into every object at which the Gysin map is
injective. -/
theorem comp_comp_eq_zero_of_gysinClass
    {O : SheafOfModules.{u} R} {O₀ M N : SheafOfModules.{u} R₀} {c m i l n r : ℕ}
    (hj : ∀ y, y ∉ Z → IsZero ((SheafOfModules.stalkAb R y).obj
      (j.obj ((extendByZero hZ₀.isLocallyClosed).obj M))))
    (γ : Ext O (j.obj O₀) c) (h : c + m = n) (hl : m + i = l) (hr : c + l = r)
    (hγ : Function.Injective (gysinClass j γ (N := N) hr)) (z : Ext O₀ M m)
    (hz : (gysinClass j γ h z).comp (Ext.mk₀ (restrictToClosed (j.obj M) hZ)) (add_zero n) = 0)
    (ψ : Ext ((extendByZero hZ₀.isLocallyClosed).obj M) N i) :
    z.comp ((Ext.mk₀ (restrictToClosed M hZ₀)).comp ψ (zero_add i)) hl = 0 := by
  let E := extendByZero (R := R) hZ.isLocallyClosed
  let E₀ := (extendByZero hZ₀.isLocallyClosed).obj M
  have := isIso_restrictToClosed (M := j.obj E₀) hZ hj
  have hθ : j.map (restrictToClosed M hZ₀) = restrictToClosed (j.obj M) hZ ≫
      E.map (j.map (restrictToClosed M hZ₀)) ≫ inv (restrictToClosed (j.obj E₀) hZ) := by
    rw [← Category.assoc, ← restrictToClosed_naturality, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  refine hγ ?_
  rw [← gysinClass_postcomp j γ h z _ hl (show n + i = r by omega), Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc _ _ _ (add_zero n) (zero_add i) (by omega), hθ,
    ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, hz, Ext.zero_comp, Ext.zero_comp]
  simp [gysinClass]

end Fibre

section Slice

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Z.hom] (p : Z ⟶ X) (s : Γ(Z.left, ⊤))

/-- The slice of a module has no stalks over the points where the module has none. -/
theorem isZero_stalkAb_sliceImage {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {y : Z.left} (hN : IsZero
        ((SheafOfModules.stalkAb (differentialOperatorSheaf X) (p.left y)).obj N)) :
    IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf Z) y).obj
      ((sliceImage p s).obj N)) := by
  have : Subsingleton (StalkModule Z ((modulePullback p).obj N) y) :=
    subsingleton_stalk_transferPullback p N (AddCommGrpCat.subsingleton_of_isZero hN)
  have : Subsingleton (TensorProduct (Z.left.presheaf.stalk y)
      (StalkModule Z ((modulePullback p).obj N) y)
      (StalkModule Z (localQuotient s) y)) :=
    subsingleton_of_forall_eq 0 fun w => by
      induction w using TensorProduct.induction_on with
      | zero => rfl
      | add a b ha hb => rw [ha, hb, add_zero]
      | tmul a b => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
  have : Subsingleton ↑((SheafOfModules.stalkAb (differentialOperatorSheaf Z) y).obj
      ((sliceImage p s).obj N)) :=
    (tensorStalkEquiv ((modulePullback p).obj N) (localQuotient s) y
      ).toEquiv.symm.subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

end Slice

end SatakePackage.LanglandsSatake

end
