import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.Iso
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjection

/-!
# Inverse images of coherent D-modules along smooth maps are coherent

In coordinates the sections of the inverse image along a smooth map `f` are the base change of
those of the module, and the vector fields act by the chain rule through a Jacobian with a left
inverse.  So the images of generators generate: the pullback of a good filtration is good.

## Main results

* `SatakeTheory.isCoherentDModule_transferPullback`: for modules.
* `SatakeTheory.boundedCoherent_derivedInverseImage`: for bounded complexes.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry ClassicalLanglands

namespace SatakeTheory

attribute [local instance] sectionsAlgebra operatorsRing
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  [Smooth X.hom] [Smooth Y.hom] [Smooth f.left]
  {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}

/-- On a chart over a chart the inverse image of a coherent module is finitely generated. -/
theorem finite_dSections_transferPullback (hM : IsCoherentDModule M) {V : Y.left.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : CoordinateSystem k Γ(Y.left, V) (Fin n))
    {W : X.left.Opens} (hW : IsAffineOpen W) {m : ℕ}
    (e : CoordinateSystem k Γ(X.left, W) (Fin m)) (h : W ≤ f.left ⁻¹ᵁ V) :
    Module.Finite (differentialOperatorsOn X W) (dSections (transferPullback f M) W) := by
  let := pullAlgebra f h
  have := pullAlgebra_isScalarTower f h
  have : Algebra.Smooth k Γ(Y.left, V) := smooth_sections hV
  have : Algebra.Smooth k Γ(X.left, W) := smooth_sections hW
  have : Algebra.Smooth Γ(Y.left, V) Γ(X.left, W) := f.left.smooth_appLE hV hW h
  obtain ⟨a, ha⟩ := c.exists_leftInverse_jacobian e
  have : Module.Finite (differentialOperatorsOn Y V) (dSections M V) := hM.finite hV
  obtain ⟨G, hG⟩ := DifferentialFrame.exists_isGood (differentialFrameOn Y hV c) (dSections M V)
  refine (hG.pullback (Φ := differentialFrameOn Y hV c) (Ψ := differentialFrameOn X hW e)
    (c := fun i l => e.deriv i (algebraMap Γ(Y.left, V) Γ(X.left, W) (c.coord l)))
    (ℓ := transferUnitOn f M h) (fun r x => ?_) (fun i x => ?_) ?_ ha).finite
  · rw [coe_differentialFrameOn_coeff, coe_differentialFrameOn_coeff]
    exact transferUnitOn_functionSMul f M h r x
  · simp only [coe_differentialFrameOn_coeff]
    refine (operatorSMul_transferUnitOn f hV c h (v := (differentialFrameOn X hW e).op i)
      (fun T => isVectorField_restrictOperators_op hW e (le_refl W) i T) M x).trans
        (Finset.sum_congr rfl fun l _ => ?_)
    exact congrArg (fun b => functionSMul (transferPullback f M) b _)
      (differentialFrameOn_op_apply X hW e i _)
  · simp only [coe_differentialFrameOn_coeff]
    exact closure_range_transferUnitOn f hM.1 hV hW h

/-- **The inverse image of a coherent module along a smooth morphism is coherent.** -/
theorem isCoherentDModule_transferPullback (hM : IsCoherentDModule M) :
    IsCoherentDModule (transferPullback f M) := by
  refine ⟨isQuasicoherent_transferPullback f M hM.1, fun x => ?_⟩
  obtain ⟨V, hxV, hV, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem (X := Y) (f.left x)
  obtain ⟨W, hxW, hWV, hW, m, ⟨e⟩⟩ :=
    exists_coordinateSystem_le (Y := X) (V := f.left ⁻¹ᵁ V) (y := x) hxV
  exact ⟨W, hxW, hW, finite_dSections_transferPullback f hM hV c hW e hWV⟩

/-- **Inverse images along smooth maps keep bounded complexes with coherent cohomology.** -/
theorem boundedCoherent_derivedInverseImage
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hN : DerivedCategory.boundedHomologyIn IsCoherentDModule N) :
    DerivedCategory.boundedHomologyIn IsCoherentDModule ((derivedInverseImage f).obj N) := by
  have hT := isStalkFlat_transferBimodule f
  have := hT.preservesFiniteLimits_sheafTensorOnSheaves
  have := hT.preservesFiniteColimits_sheafTensorOnSheaves
  refine (DerivedCategory.boundedHomologyIn _).prop_of_iso
    ((hT.derivedTensorIsoOfFlat (constantsHom Y)).app ⟨N, hN.1.2⟩).symm ?_
  exact DerivedCategory.boundedHomologyIn_mapDerivedCategory
    (transferBimodule f).sheafTensorOnSheaves
    (fun N hN => isCoherentDModule_transferPullback f hN) hN

end SatakeTheory

end
