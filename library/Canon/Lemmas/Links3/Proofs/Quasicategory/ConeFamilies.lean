import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeRestriction
import Canon.Published3.InfinityCategory.ConeSlice

/-!
# Cone families and the fat slice over a diagram

For a map `a : W ⟶ X` of simplicial sets the proofs on restriction of cocones use
`SSet.coneFamily a`, the pairs of a simplex of `X` and a family of cylinders on `W` over it from the
constant map to `a`. They are the simplices of the official fat slice `InfinityCat.altSliceOver a`,
and restriction along a map `W' ⟶ W` is the official one.

## Main definitions and results

* `Published3.Links.ConeFamilies.iso`: the cone families are the fat slice.
* `Published3.Links.ConeFamilies.restrict_iso`: restriction is the same.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat SSet.coneFamily

namespace Published3.Links.ConeFamilies

variable {W W' X : SSet.{u}} (a : W ⟶ X)

/-- The simplices of the fat slice are families of cylinders. -/
noncomputable def simplexEquiv (n : SimplexCategoryᵒᵖ) :
    (SSet.coneFamily a : SSet.{u}).obj n ≃ (altSliceOver a).obj n where
  toFun s := ⟨⟨unshuffle _ W ≫ cylinder (SSet.yonedaEquiv.symm s), point (SSet.yonedaEquiv.symm s)⟩,
    ι₀_unshuffle (ι₀_cylinder _), ι₁_unshuffle (ι₁_cylinder _)⟩
  invFun s := SSet.yonedaEquiv
    (liftHom a s.1.2 (shuffle _ W ≫ s.1.1) (ι₀_shuffle s.2.1) (ι₁_shuffle s.2.2))
  left_inv s := by
    refine (Equiv.eq_symm_apply _).1 (SSet.coneFamily.hom_ext ?_ ?_)
    · exact point_liftHom _ _ _ _
    · exact (cylinder_liftHom _ _ _ _).trans (shuffle_unshuffle_assoc _)
  right_inv s := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · dsimp only
      rw [Equiv.symm_apply_apply, cylinder_liftHom]
      exact SSet.hom_ext fun _ ↦ rfl
    · dsimp only
      rw [Equiv.symm_apply_apply, point_liftHom]

/-- The family of cylinders of a simplex of the fat slice. -/
theorem simplexEquiv_apply (n : SimplexCategoryᵒᵖ) (s : (SSet.coneFamily a : SSet.{u}).obj n)
    {φ : SSet.stdSimplex.obj n.unop ⟶ SSet.coneFamily a} (h : SSet.yonedaEquiv.symm s = φ) :
    (simplexEquiv a n s).1 = (unshuffle _ W ≫ cylinder φ, point φ) :=
  h ▸ rfl

/-- The simplices of the cone families and of the fat slice have the same faces and degeneracies. -/
theorem simplexEquiv_map {n m : SimplexCategoryᵒᵖ} (g : n ⟶ m)
    (s : (SSet.coneFamily a : SSet.{u}).obj n) :
    simplexEquiv a m ((SSet.coneFamily a : SSet.{u}).map g s) =
      (altSliceOver a).map g (simplexEquiv a n s) := by
  refine Subtype.ext ((simplexEquiv_apply a m _
    (SSet.yonedaEquiv_symm_naturality_left g.unop s).symm).trans ?_)
  change _ = ((SSet.stdSimplex.map g.unop ▷ W) ▷ Δ[1] ≫ (simplexEquiv a n s).1.1,
    SSet.stdSimplex.map g.unop ≫ (simplexEquiv a n s).1.2)
  rw [simplexEquiv_apply a n s rfl, cylinder_comp]
  have h : unshuffle _ W ≫ (W ⊗ Δ[1]) ◁ SSet.stdSimplex.map g.unop =
      (SSet.stdSimplex.map g.unop ▷ W) ▷ Δ[1] ≫ unshuffle _ W := SSet.hom_ext fun _ ↦ rfl
  exact Prod.ext ((reassoc_of% h) _) (Category.assoc _ _ _)

/-- **The fat slice.** The cone families of the proofs are the official fat slice over `a`. -/
noncomputable def iso : (SSet.coneFamily a : SSet.{u}) ≅ altSliceOver a :=
  NatIso.ofComponents (fun n ↦ (simplexEquiv a n).toIso)
    fun g ↦ ConcreteCategory.hom_ext _ _ fun s ↦ simplexEquiv_map a g s

/-- **Restriction** of cone families along a map `j` is the official restriction of cones. -/
theorem restrict_iso (j : W' ⟶ W) :
    SSet.coneFamily.restrict a j ≫ (iso (j ≫ a)).hom = (iso a).hom ≫ ConeSlice.restrict j a := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext ?_
  refine (simplexEquiv_apply (j ≫ a) n _
    (SSet.yonedaEquiv_symm_comp s (SSet.coneFamily.restrict a j)).symm).trans ?_
  change _ = ((SSet.stdSimplex.obj n.unop ◁ j) ▷ Δ[1] ≫ (simplexEquiv a n s).1.1,
    (simplexEquiv a n s).1.2)
  rw [simplexEquiv_apply a n s rfl, cylinder_restrict, point_restrict]
  have h : unshuffle _ W' ≫ (j ▷ Δ[1]) ▷ SSet.stdSimplex.obj n.unop =
      (SSet.stdSimplex.obj n.unop ◁ j) ▷ Δ[1] ≫ unshuffle _ W := SSet.hom_ext fun _ ↦ rfl
  exact Prod.ext ((reassoc_of% h) _) rfl

end Published3.Links.ConeFamilies
