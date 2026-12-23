import Canon.Lemmas.LanglandsSatake.InverseImage.SmoothPullbackSingle
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ProductParts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapUnits
import Mathlib.Tactic.Clean

/-!
# Families graded by codimension along an isomorphism of spaces

Let `e : P ⟶ W` be an isomorphism, `f : W ⟶ Z` a map of smooth varieties and `m : e^* A ≅ B`. As
`e` pulls the parts of relative dimension of `f` back to those of `e ≫ f` and `e^*` is an
equivalence, `x ↦ m ∘ e^* x` is a bijection from the families `f^* M ⟶ A` graded by codimension to
the families `(e ≫ f)^* M ⟶ B` graded by codimension with the same shift.

## Main results

* `LanglandsSatake.mem_codimensionClasses_iso_comp_iff`
* `LanglandsSatake.bijOn_gradedPost_gradedMap_codimensionClasses`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt SheafOfModules.isGrothendieckAbelian
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

variable {k : Type u} [Field k] [CharZero k] {P W Z : Over (Spec (CommRingCat.of k))}
  [Smooth P.hom] [Smooth W.hom] [Smooth Z.hom] (e : P ⟶ W) [IsIso e.left] [Smooth e.left]
  (f : W ⟶ Z) {δ : ℕ} {M : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {A : SheafOfModules.{u} (differentialOperatorSheaf W)}
  {B : SheafOfModules.{u} (differentialOperatorSheaf P)}
  (m : (modulePullback e).obj A ⟶ B) [IsIso m]
  (γ : (modulePullback (e ≫ f)).obj M ⟶ (modulePullback e).obj ((modulePullback f).obj M))
  [IsIso γ]

omit [Smooth P.hom] [Smooth Z.hom] in
/-- Pulling back along an isomorphism and composing with isomorphisms on both sides is a bijection
of classes. -/
theorem bijective_mk₀_comp_mapExactFunctor_iso (n : ℕ) :
    Function.Bijective fun x : Ext ((modulePullback f).obj M) A n =>
      (Ext.mk₀ γ).comp ((x.mapExactFunctor (modulePullback e)).comp (Ext.mk₀ m) (add_zero n))
        (zero_add n) := by
  have := isEquivalence_modulePullback_of_isIso e
  have hγ : Function.Bijective fun y : Ext ((modulePullback e).obj ((modulePullback f).obj M)) B
      n =>
      (Ext.mk₀ γ).comp y (zero_add n) :=
    Function.bijective_iff_has_inverse.2 ⟨fun y => (Ext.mk₀ (inv γ)).comp y (zero_add n),
      fun y => (Ext.mk₀_comp_mk₀_assoc (inv γ) γ y).trans
        ((congrArg (fun t => (Ext.mk₀ t).comp y (zero_add n)) (IsIso.inv_hom_id γ)).trans
          (Ext.mk₀_id_comp y)),
      fun y => (Ext.mk₀_comp_mk₀_assoc γ (inv γ) y).trans
        ((congrArg (fun t => (Ext.mk₀ t).comp y (zero_add n)) (IsIso.hom_inv_id γ)).trans
          (Ext.mk₀_id_comp y))⟩
  have hm : Function.Bijective fun y : Ext ((modulePullback e).obj ((modulePullback f).obj M))
      ((modulePullback e).obj A) n => y.comp (Ext.mk₀ m) (add_zero n) :=
    Function.bijective_iff_has_inverse.2 ⟨fun y => y.comp (Ext.mk₀ (inv m)) (add_zero n),
      fun y => by simp [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀],
      fun y => by simp [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]⟩
  exact hγ.comp (hm.comp
    (Functor.mapExt_bijective_of_preservesInjectiveObjects (modulePullback e) _ A n))

/-- **Along an isomorphism a family is graded by codimension exactly when its image is.** -/
theorem mem_codimensionClasses_iso_comp_iff (x : ∀ n, Ext ((modulePullback f).obj M) A n) :
    gradedPre γ (gradedPost (LanglandsSatake.gradedMap (modulePullback e) x) m) ∈
        codimensionClasses (e ≫ f) δ M B ↔ x ∈ codimensionClasses f δ M A := zeta% clean% by
  have h₁ := mem_codimensionClasses_iff_post (f := e ≫ f) (δ := δ) (M := M) (N := B)
    (x := gradedPre γ (gradedPost (LanglandsSatake.gradedMap (modulePullback e) x) m))
  have h₂ := mem_codimensionClasses_iff_post (f := f) (δ := δ) (M := M) (N := A) (x := x)
  refine h₁.trans (Iff.trans (forall_congr' fun n => ?_) h₂.symm)
  have hW := isClosed_codimensionLocus f δ n
  have hW' : IsClosed ((e.left ⁻¹ᵁ codimensionLocus f δ n : P.left.Opens) : Set P.left) :=
    hW.preimage e.left.continuous
  have hl : codimensionLocus (e ≫ f) δ n = e.left ⁻¹ᵁ codimensionLocus f δ n := by
    rw [codimensionLocus_eq_relativeDimensionPart, codimensionLocus_eq_relativeDimensionPart,
      relativeDimensionPart_iso_comp]
  rw [clopenProjection_congr hl _ hW']
  refine Iff.trans (Eq.congr_left ?_)
    (bijective_mk₀_comp_mapExactFunctor_iso e f m γ n).1.eq_iff
  have hn : m ≫ (clopenProjection _ hW').app B =
      (clopenProjection _ hW').app ((modulePullback e).obj A) ≫ m :=
    (clopenProjection _ hW').naturality m
  simp only [gradedPre, gradedPost, LanglandsSatake.gradedMap, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  rw [sheafTensorOnSheaves_map_clopenProjection (transferBimodule e) hW hW']
  exact congrArg (fun t => (Ext.mk₀ γ).comp
    (((x n).mapExactFunctor (modulePullback e)).comp (Ext.mk₀ t) (add_zero n)) (zero_add n)) hn

/-- **Pulling back along an isomorphism is a bijection of families graded by codimension.** -/
theorem bijOn_gradedPost_gradedMap_codimensionClasses :
    Set.BijOn (fun x => gradedPre γ (gradedPost (LanglandsSatake.gradedMap (modulePullback e) x) m))
      (codimensionClasses f δ M A : Set _) (codimensionClasses (e ≫ f) δ M B : Set _) :=
          zeta% reduceProj% clean% by
  refine ⟨fun x hx => (mem_codimensionClasses_iso_comp_iff e f m γ x).2 hx,
    fun x _ y _ h => funext fun n =>
      (bijective_mk₀_comp_mapExactFunctor_iso e f m γ n).1 (congr_fun h n), fun y hy => ?_⟩
  choose x hx using fun n => (bijective_mk₀_comp_mapExactFunctor_iso e f m γ n).2 (y n)
  have h : gradedPre γ (gradedPost (LanglandsSatake.gradedMap (modulePullback e) x)
      m) = y := funext hx
  exact ⟨x, (mem_codimensionClasses_iso_comp_iff e f m γ x).1 (h.symm ▸ hy), h⟩

end SatakePackage.LanglandsSatake

end
