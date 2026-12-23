/-
Morphisms out of the structure sheaf of a point.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SingleHom
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PointLikeKernels
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.ShiftTwistHomology

/-!
# Morphisms out of the structure sheaf of a point

The modules on a point-like diagram are split, so a morphism in the derived category is zero as
soon as it is zero in cohomology.  So a shift of the structure sheaf maps to nothing without
cohomology in its degree, and its nonzero endomorphisms are invertible, being scalars.

## Main results

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.hom_shiftTwist_unit_eq_zero`
* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.isIso_end_unitObject`
-/

open CategoryTheory Limits

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

open KernelCalculus

variable {P : Type} [Preorder P] [Nonempty P] {Z : GradedRingDiagram P} [IsPointLike Z]

/-- On a point a morphism that is zero in cohomology is zero. -/
theorem eq_zero_of_homology_map_eq_zero {A B : DerivedCategory Z.Modules} (f : A ⟶ B)
    (h : ∀ i, (DerivedCategory.homologyFunctor Z.Modules i).map f = 0) : f = 0 := by
  have := DerivedCategory.splitMonoCategory_of_equivalence_graded
    ((pointLikeEquivalence Z).trans pointEquivalence)
  have := DerivedCategory.isEquivalence_gradedHomologyFunctor Z.Modules
  refine (DerivedCategory.gradedHomologyFunctor Z.Modules).map_injective (funext fun i => ?_)
  exact (h i).trans (Functor.map_zero _ _ _).symm

omit [Nonempty P] [IsPointLike Z] in
/-- A shift and a twist of the structure sheaf has cohomology in one degree only. -/
theorem isZero_homology_shiftTwist_unit {s t i : ℤ} (h : s + i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor Z.Modules i).obj
      ((Z.shiftTwist s t).obj (unitObject Z))) := by
  refine isZero_homology_shiftTwist rfl ?_
  rcases h.lt_or_gt with h | h
  · exact DerivedCategory.isZero_of_isGE _ 0 _ h
  · exact DerivedCategory.isZero_of_isLE _ 0 _ h

/-- **A shift and a twist of the structure sheaf maps to nothing without cohomology in its
degree.** -/
theorem hom_shiftTwist_unit_eq_zero {A : DerivedCategory Z.Modules} {s t : ℤ}
    (hA : IsZero ((DerivedCategory.homologyFunctor Z.Modules (-s)).obj A))
    (f : (Z.shiftTwist s t).obj (unitObject Z) ⟶ A) : f = 0 := by
  refine eq_zero_of_homology_map_eq_zero f fun i => ?_
  by_cases hi : s + i = 0
  · obtain rfl : i = -s := by omega
    exact hA.eq_of_tgt _ _
  · exact (isZero_homology_shiftTwist_unit hi).eq_of_src _ _

/-- An endomorphism of the structure sheaf of a point is a scalar. -/
theorem exists_eq_smul_id_unitSheaf (g : unitSheaf Z ⟶ unitSheaf Z) :
    ∃ c : ℂ, g = c • 𝟙 (unitSheaf Z) := by
  let U₀ := Classical.arbitrary P
  let one : (unitSheaf Z).obj.obj (⟨U₀, 0⟩ : Z.Site) := unitOne U₀
  refine ⟨(Z.constEquiv U₀).symm
    (unitValue (⟨U₀, 0⟩ : Z.Site) ((g.hom.app (⟨U₀, 0⟩ : Z.Site)).hom one)), ?_⟩
  ext A x
  by_cases hA : A.wt = 0
  · obtain rfl : A = ⟨U₀, 0⟩ := site_eq_of_wt_eq (Z := Z) hA
    have hx : x = ((Z.constEquiv U₀).symm (unitValue (⟨U₀, 0⟩ : Z.Site) x) : ℂ) • one := by
      refine unitValue_injective _ ?_
      rw [map_smul, Algebra.smul_def, algebraMap_constEquiv_symm]
      exact (mul_one _).symm
    let a : ℂ := (Z.constEquiv U₀).symm
      (unitValue (⟨U₀, 0⟩ : Z.Site) ((g.hom.app (⟨U₀, 0⟩ : Z.Site)).hom one))
    refine unitValue_injective (⟨U₀, 0⟩ : Z.Site) ?_
    show unitValue (⟨U₀, 0⟩ : Z.Site) ((g.hom.app (⟨U₀, 0⟩ : Z.Site)).hom x) =
      unitValue (⟨U₀, 0⟩ : Z.Site) (a • x)
    conv_lhs => rw [hx, map_smul]
    rw [map_smul, map_smul, Algebra.smul_def, Algebra.smul_def, algebraMap_constEquiv_symm,
      algebraMap_constEquiv_symm]
    exact mul_comm _ _
  · have : Subsingleton ((unitSheaf Z).obj.obj A) := ⟨fun y z => unitValue_injective A <|
      (pointLike_eq_zero_of_mem_piece hA (unitValue_mem A y)).trans
        (pointLike_eq_zero_of_mem_piece hA (unitValue_mem A z)).symm⟩
    exact Subsingleton.elim _ _

/-- **A nonzero endomorphism of the structure sheaf of a point is invertible.** -/
theorem isIso_end_unitObject (f : unitObject Z ⟶ unitObject Z) (hf : f ≠ 0) : IsIso f := by
  refine DerivedCategory.isIso_of_single_end (fun g hg => ?_) f hf
  obtain ⟨c, rfl⟩ := exists_eq_smul_id_unitSheaf g
  have hc : c ≠ 0 := fun h => hg (by rw [h, zero_smul])
  exact ⟨c⁻¹ • 𝟙 _, by simp [smul_smul, hc], by simp [smul_smul, hc]⟩

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
