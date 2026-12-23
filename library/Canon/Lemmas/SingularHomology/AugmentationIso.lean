/-
The augmentation of the singular homology of degree zero is an isomorphism exactly for the
path-connected spaces.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

/-!
# The augmentation of singular homology in degree zero

The singular homology of degree zero of a space is the coproduct of copies of the coefficients
indexed by the path components, and the augmentation `TopCat.singularHomology₀ε` adds the
coefficients.  Over a nontrivial ring it is an isomorphism exactly when the space is
path-connected.

## Main results

* `TopCat.pathConnectedSpace_of_isIso_singularHomology₀ε`: a space whose augmentation is an
  isomorphism is path-connected.
* `TopCat.isIso_singularHomology₀ε_iff`: the converse included.
-/

universe u

open CategoryTheory Limits

namespace TopCat

variable (R : Type u) [CommRing R] (X : Type u) [TopologicalSpace X]

/-- A space whose augmentation of the singular homology of degree zero, with coefficients in a
nontrivial ring, is an isomorphism is path-connected. -/
theorem pathConnectedSpace_of_isIso_singularHomology₀ε [Nontrivial R]
    (h : IsIso (singularHomology₀ε (TopCat.of X) (ModuleCat.of R R))) : PathConnectedSpace X := by
  have hiso : IsIso (Sigma.desc fun _ : ZerothHomotopy (TopCat.of X) => 𝟙 (ModuleCat.of R R)) := by
    have e : (Sigma.desc fun _ : ZerothHomotopy (TopCat.of X) => 𝟙 (ModuleCat.of R R)) =
        (singularHomology₀Iso (TopCat.of X) (ModuleCat.of R R)).inv ≫
          singularHomology₀ε (TopCat.of X) (ModuleCat.of R R) := by
      rw [← singularHomology₀Iso_sigma_desc_id, Iso.inv_hom_id_assoc]
    rw [e]
    infer_instance
  have hnonzero : ¬ IsZero (ModuleCat.of R R) := fun hz =>
    one_ne_zero (α := R) (Subsingleton.elim (h := ModuleCat.isZero_iff_subsingleton.1 hz) _ _)
  have hne : Nonempty (ZerothHomotopy (TopCat.of X)) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hZ : IsZero (∐ fun _ : ZerothHomotopy (TopCat.of X) => ModuleCat.of R R) :=
      (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun a => isEmptyElim a)
    exact hnonzero (hZ.of_iso (asIso
      (Sigma.desc fun _ : ZerothHomotopy (TopCat.of X) => 𝟙 (ModuleCat.of R R))).symm)
  have hsub : Subsingleton (ZerothHomotopy (TopCat.of X)) := by
    refine ⟨fun a b => ?_⟩
    by_contra hab
    have e : Sigma.ι (fun _ : ZerothHomotopy (TopCat.of X) => ModuleCat.of R R) a =
        Sigma.ι (fun _ : ZerothHomotopy (TopCat.of X) => ModuleCat.of R R) b := by
      rw [← cancel_mono (Sigma.desc fun _ : ZerothHomotopy (TopCat.of X) =>
        𝟙 (ModuleCat.of R R))]
      simp
    classical
    have e' := congrArg (· ≫ Sigma.desc fun c : ZerothHomotopy (TopCat.of X) =>
      if c = a then 𝟙 (ModuleCat.of R R) else 0) e
    simp only [colimit.ι_desc, Cofan.mk_ι_app, if_true, if_neg (Ne.symm hab)] at e'
    have h1 := congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R R => f.hom (1 : R)) e'
    exact one_ne_zero (α := R) h1
  exact pathConnectedSpace_iff_zerothHomotopy.2 ⟨hne, hsub⟩

/-- Over a nontrivial ring the augmentation of the singular homology of degree zero of a space
is an isomorphism exactly when the space is path-connected. -/
theorem isIso_singularHomology₀ε_iff [Nontrivial R] :
    IsIso (singularHomology₀ε (TopCat.of X) (ModuleCat.of R R)) ↔ PathConnectedSpace X :=
  ⟨pathConnectedSpace_of_isIso_singularHomology₀ε R X, fun h =>
    haveI : PathConnectedSpace (TopCat.of X) := h
    inferInstance⟩

end TopCat
