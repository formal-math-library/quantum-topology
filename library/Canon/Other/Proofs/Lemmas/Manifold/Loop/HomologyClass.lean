import Canon.Other.Proofs.Manifold.LoopHomology

/-!
# Naturality of the homology class of a loop

A continuous map takes the homology class of a closed curve to the class of the image curve, and
the curve run backwards has the opposite class.
-/

noncomputable section

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The class of a closed curve is the image of the class of the circle. -/
theorem loopHomologyClass_eq_map (γ : C(Circle, X)) :
    loopHomologyClass γ = singularHomologyMap 1 γ (loopHomologyClass (ContinuousMap.id Circle)) := by
  have h := Hurewicz.toHomology_naturality (x₀ := (1 : Circle)) γ
    (abelianizedClass (curveClass (ContinuousMap.id Circle)))
  have hm : AbelianizedFundamentalGroup.map γ 1 (abelianizedClass
    (curveClass (ContinuousMap.id Circle))) =
      abelianizedClass (curveClass γ) := by
    simp only [AbelianizedFundamentalGroup.map, abelianizedClass, curveClass]
    induction (FundamentalGroup.fromPath ⟦circlePath⟧) using Quotient.inductionOn
    rfl
  rw [hm] at h
  simp only [loopHomologyClass, hurewiczHom_eq_toHomology]
  exact h.symm

/-- A map takes the class of a closed curve to the class of its image. -/
theorem singularHomologyMap_loopHomologyClass (f : C(X, Y)) (γ : C(Circle, X)) :
    singularHomologyMap 1 f (loopHomologyClass γ) = loopHomologyClass (f.comp γ) := by
  rw [loopHomologyClass_eq_map γ, loopHomologyClass_eq_map (f.comp γ), singularHomologyMap_comp]

/-- The circle run clockwise has the opposite class. -/
lemma loopHomologyClass_inv {X : Type} [TopologicalSpace X] (γ : C(Circle, X)) :
    loopHomologyClass (γ.comp ⟨fun w ↦ w⁻¹, continuous_inv⟩) = -loopHomologyClass γ := by
  rw [loopHomologyClass_eq_map γ, ← map_neg, ← singularHomologyMap_loopHomologyClass γ
    ⟨fun w ↦ w⁻¹, continuous_inv⟩]
  congr 1
  let ι : C(Circle, Circle) := ⟨fun w ↦ w⁻¹, continuous_inv⟩
  have h1 : ι 1 = 1 := inv_one
  have hid : curveClass (ContinuousMap.id Circle) = FundamentalGroup.fromPath ⟦circlePath⟧ :=
    congrArg (Quotient.mk _) (Path.ext rfl)
  have key : ∀ {y : Circle} (h : ι 1 = y), loopHomologyClass ι =
      hurewiczHom y (abelianizedClass (FundamentalGroup.mapOfEq ι h
        (FundamentalGroup.fromPath ⟦circlePath⟧))) := by
    intro y h
    subst h
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  have hrev : FundamentalGroup.mapOfEq ι h1 (FundamentalGroup.fromPath ⟦circlePath⟧) =
      (FundamentalGroup.fromPath ⟦circlePath⟧)⁻¹ := by
    refine (FundamentalGroup.mapOfEq_apply _ _ _).trans ?_
    refine congrArg (Quotient.mk _) (Path.ext (funext fun t ↦ ?_))
    show (Circle.exp (2 * Real.pi * t))⁻¹ = Circle.exp
      (2 * Real.pi * (unitInterval.symm t : unitInterval))
    rw [← Circle.exp_neg, unitInterval.coe_symm_eq,
      show 2 * Real.pi * (1 - (t : ℝ)) = -(2 * Real.pi * t) + 2 * Real.pi by ring,
      Circle.exp_add, Circle.exp_two_pi, mul_one]
  rw [show loopHomologyClass (ContinuousMap.id Circle) =
    hurewiczHom (1 : Circle) (abelianizedClass (curveClass (ContinuousMap.id Circle))) from rfl,
    key h1, hrev, hid, abelianizedClass, abelianizedClass, map_inv, ← map_neg]
  rfl

end Canon

end
