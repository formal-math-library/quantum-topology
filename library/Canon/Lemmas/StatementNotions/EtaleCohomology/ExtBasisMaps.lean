import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtBasis
import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtMap
import Canon.Lemmas.StatementNotions.EtaleCohomology.ResolutionExt

/-!
# Bases of extensions and further exact functors

If an exact functor does not change extensions, then its composite with another one has the same
bases of extensions. The same holds for the two sides of a square of exact functors.

## Main results

* `EtaleCohomology.isExtBasis_comp_iff`: composites.
* `EtaleCohomology.isExtBasis_of_square`: squares.
-/

universe w w' wa wb v v' va vb u u' ua ub

open CategoryTheory Limits Abelian

noncomputable section

namespace StatementNotions.EtaleCohomology

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] [EnoughInjectives A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasExt.{w'} B] {C : Type ub} [Category.{vb} C]
  [Abelian C] [HasExt.{wb} C] {U : A ⥤ B} [U.Additive] [PreservesFiniteLimits U]
  [PreservesFiniteColimits U] {W : B ⥤ C} [W.Additive] [PreservesFiniteLimits W]
  [PreservesFiniteColimits W] {ι : Type*} [Fintype ι] {M : ι → A} {N : B} {d : ι → ℕ}
  {x : ∀ i, Ext (U.obj (M i)) N (d i)} {N' : C} (f : W.obj N ≅ N') {P : A} {n : ℕ}

theorem mk₀_comp_extMap (R : Type*) [CommRing R] [Linear R B] [Linear R C] [W.Linear R] {Y Y' : B}
    {K M' : C} (z : Ext Y N n) (v : Y' ⟶ Y) (u : K ⟶ W.obj Y') {e : W.obj Y ≅ M'} {g : K ⟶ M'}
    (h : u ≫ W.map v ≫ e.hom = g) :
    (Ext.mk₀ u).comp ((((Ext.mk₀ v).comp z (zero_add n)).mapExactFunctor W).comp (Ext.mk₀ f.hom)
      (add_zero n)) (zero_add n) = (Ext.mk₀ g).comp (extMap R W e f n z) (zero_add n) := by
  rw [← h, extMap_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc,
    Ext.mk₀_comp_mk₀_assoc, Category.assoc, Category.assoc, e.hom_inv_id, Category.comp_id]

section Composite

variable {V : A ⥤ C} [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
  (α : V ≅ U ⋙ W) {x' : ∀ i, Ext (V.obj (M i)) N' (d i)}
  (hx : ∀ i, (Ext.mk₀ (α.hom.app (M i))).comp (((x i).mapExactFunctor W).comp (Ext.mk₀ f.hom)
    (add_zero _)) (zero_add _) = x' i)

include hx

theorem restrictExt_extSum {P' : C} (j : P' ⟶ V.obj P)
    (y : ∀ i : {i // d i ≤ n}, Ext P (M i) (n - d i)) :
    (restrictExt W (j ≫ α.hom.app P) N n (extSum U x P n y)).comp (Ext.mk₀ f.hom) (add_zero n) =
      (Ext.mk₀ j).comp (extSum V x' P n y) (zero_add n) := by
  have := comp_preservesFiniteLimits U W
  have := comp_preservesFiniteColimits U W
  rw [extSum_apply, extSum_apply, map_sum, Ext.sum_comp, Ext.comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [restrictExt_comp, restrictExt_apply, ← mapExactFunctor_functor_comp, ← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_third_deg_zero, ← hx, ← Ext.comp_assoc_of_second_deg_zero,
    mapExactFunctor_comp_mk₀_app α.hom, Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ j),
    Ext.comp_assoc _ _ _ _ _ (by have := i.2; lia)]

/-- Bases of extensions for a composite of exact functors. -/
theorem isExtBasis_comp_iff (hP : Function.Bijective (W.mapExtAddHom (U.obj P) N n)) :
    IsExtBasis V x' P n ↔ IsExtBasis U x P n := by
  rw [isExtBasis_iff, isExtBasis_iff]
  have h₁ : Function.Bijective fun z : Ext (W.obj (U.obj P)) (W.obj N) n ↦
      (Ext.mk₀ (𝟙 _ ≫ α.hom.app P)).comp z (zero_add n) :=
    Function.bijective_iff_has_inverse.2 ⟨(Ext.mk₀ (α.inv.app P)).precomp _ (zero_add n),
      fun z ↦ by simp, fun z ↦ by simp⟩
  have h₂ := (bijective_comp_mk₀ (V.obj P) n f.hom).comp (h₁.comp hP)
  rw [← Function.Bijective.of_comp_iff' h₂]
  exact iff_of_eq (congrArg Function.Bijective (funext fun y ↦
    ((restrictExt_extSum f α hx (𝟙 _) y).trans (Ext.mk₀_id_comp _)).symm))

end Composite

/-- Bases of extensions in a square of exact functors. -/
theorem isExtBasis_of_square {A' : Type ua} [Category.{va} A'] [Abelian A'] [HasExt.{wa} A']
    {G : A ⥤ A'} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] {V : A' ⥤ C}
    [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V] (α : G ⋙ V ≅ U ⋙ W)
    {M' : ι → A'} {x' : ∀ i, Ext (V.obj (M' i)) N' (d i)} (e : ∀ i, G.obj (M i) ≅ M' i)
    (hx : ∀ i, (Ext.mk₀ (α.hom.app (M i))).comp (((x i).mapExactFunctor W).comp (Ext.mk₀ f.hom)
      (add_zero _)) (zero_add _) = (Ext.mk₀ (V.map (e i).hom)).comp (x' i) (zero_add _))
    {P' : A'} {j : P' ⟶ G.obj P} (h₁ : ∀ i m, Function.Bijective (restrictExt G j (M i) m))
    (h₂ : Function.Bijective (restrictExt W (V.map j ≫ α.hom.app P) N n))
    (h₃ : IsExtBasis V x' P' n) : IsExtBasis U x P n := by
  rw [isExtBasis_iff] at h₃ ⊢
  have := comp_preservesFiniteLimits G V
  have := comp_preservesFiniteColimits G V
  have hr := Function.Bijective.piMap fun i : {i // d i ≤ n} ↦
    (bijective_comp_mk₀ P' (n - d i) (e i).hom).comp (h₁ i (n - d i))
  refine (Function.Bijective.of_comp_iff' ((bijective_comp_mk₀ _ n f.hom).comp h₂) _).1 ?_
  refine (congrArg Function.Bijective (funext fun y ↦ ?_)).mpr (h₃.comp hr)
  refine (restrictExt_extSum f α hx (V.map j) y).trans ?_
  rw [extSum_apply, Ext.comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h₄ : ((restrictExt G j (M i) (n - d i) (y i)).comp (Ext.mk₀ (e i).hom)
      (add_zero _)).mapExactFunctor V = (Ext.mk₀ (V.map j)).comp
        (((y i).mapExactFunctor (G ⋙ V)).comp (Ext.mk₀ (V.map (e i).hom)) (add_zero _))
          (zero_add _) := by
    rw [mapExactFunctor_functor_comp, restrictExt_apply, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
      Ext.comp_assoc_of_third_deg_zero]
  refine Eq.trans ?_ (congrArg (fun z ↦ z.comp (x' i) (Nat.sub_add_cancel i.2)) h₄).symm
  rw [Ext.comp_assoc _ _ _ _ (Nat.sub_add_cancel i.2) (by have := i.2; lia),
    Ext.comp_assoc_of_second_deg_zero]

end StatementNotions.EtaleCohomology
