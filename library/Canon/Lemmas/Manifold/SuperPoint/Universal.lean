import Canon.Lemmas.Manifold.SuperPoint.Grassmann
import Canon.Lemmas.Manifold.SuperPoint.Value

/-!
# The universal point over a point of the manifold

Over `x₀` there is a point with values in the exterior algebra of the cotangent space: functions
go to their values at `x₀` and their derivation to their differentials at `x₀`.  The value of a
form of degree `k` there has the form at `x₀` as its component of degree `k` and no other, so a
form is determined by its values.

## Main results

* `Manifold.SuperPoint.toForms_formValue_universal`: the value at the universal point is the form.
-/

open Filter Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.SuperPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
/-- The homomorphism of the universal point over `x₀`: evaluation at `x₀`. -/
def universalHom (x₀ : M) : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ExteriorAlgebra ℝ (Module.Dual ℝ E) :=
  (Algebra.ofId ℝ _).comp ((Pi.evalAlgHom ℝ (fun _ : M => ℝ) x₀).comp ContMDiffMap.coeFnAlgHom)

variable (I) in
/-- The derivation of the universal point over `x₀`: the differential at `x₀`. -/
def universalDer (x₀ : M) : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] ExteriorAlgebra ℝ (Module.Dual ℝ E) where
      toFun f := ExteriorAlgebra.ι ℝ (show Module.Dual ℝ E from (mvfderiv I f x₀).toLinearMap)
      map_add' f g := by
        rw [ContMDiffMap.coe_add, mvfderiv_add (f.contMDiff.mdifferentiableAt (by simp))
          (g.contMDiff.mdifferentiableAt (by simp)), ← map_add]
        rfl
      map_smul' c f := by
        have h : mvfderiv I (⇑(c • f)) x₀ = c • mvfderiv I f x₀ := by
          rw [show ⇑(c • f) = (fun _ : M => c) • ⇑f from rfl,
            mvfderiv_smul mdifferentiableAt_const (f.contMDiff.mdifferentiableAt (by simp)),
            mvfderiv_const]
          ext v
          simp
        rw [RingHom.id_apply, ← map_smul, h]
        rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The homomorphism of the universal point is evaluation. -/
theorem universalHom_apply (x₀ : M) (f : C^∞⟮I, M; ℝ⟯) :
    universalHom I x₀ f = algebraMap ℝ _ (f x₀) :=
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The universal point lies over `x₀`. -/
theorem algebraMapInv_universalHom (x₀ : M) (f : C^∞⟮I, M; ℝ⟯) :
    ExteriorAlgebra.algebraMapInv (universalHom I x₀ f) = f x₀ :=
  ExteriorAlgebra.algebraMap_leftInverse _ (f x₀)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The values of the homomorphism of the universal point are central. -/
theorem commute_universalHom (x₀ : M) (f g : C^∞⟮I, M; ℝ⟯) :
    Commute (universalHom I x₀ f) (universalDer I x₀ g) :=
  Algebra.commute_algebraMap_left (f x₀) (universalDer I x₀ g)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The values of the derivation of the universal point anticommute. -/
theorem anticommute_universalDer (x₀ : M) (f g : C^∞⟮I, M; ℝ⟯) :
    universalDer I x₀ f * universalDer I x₀ g = -(universalDer I x₀ g * universalDer I x₀ f) :=
  eq_neg_of_add_eq_zero_left
    (ExteriorAlgebra.ι_add_mul_swap (R := ℝ) (M := Module.Dual ℝ E) (mvfderiv I f x₀).toLinearMap
      (mvfderiv I g x₀).toLinearMap)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The derivation of the universal point is a derivation. -/
theorem universalDer_mul (x₀ : M) (f g : C^∞⟮I, M; ℝ⟯) :
    universalDer I x₀ (f * g) = universalDer I x₀ f * universalHom I x₀ g +
      universalHom I x₀ f * universalDer I x₀ g := by
  rw [universalHom_apply, universalHom_apply, ← Algebra.commutes, ← Algebra.smul_def,
    ← Algebra.smul_def]
  show ExteriorAlgebra.ι ℝ (mvfderiv I (f * g : C^∞⟮I, M; ℝ⟯) x₀).toLinearMap = _
  rw [ContMDiffMap.coe_mul, mvfderiv_mul (f.contMDiff.mdifferentiableAt (by simp))
    (g.contMDiff.mdifferentiableAt (by simp))]
  show ExteriorAlgebra.ι ℝ (f x₀ • (mvfderiv I g x₀).toLinearMap +
    g x₀ • (mvfderiv I f x₀).toLinearMap) = _
  rw [map_add, map_smul, map_smul, add_comm]
  rfl

variable [I.Boundaryless] [T2Space M] {k : ℕ}

/-- **The value at the universal point is the form**: in degree `k` it is the form at `x₀`, and
in every other degree it is zero. -/
theorem toForms_formValue_universal (x₀ : M) (η : smoothForms I M k) :
    ExteriorAlgebra.toForms (LinearEquiv.refl ℝ (Module.Dual ℝ E))
        (formValue x₀ (universalHom I x₀) (universalDer I x₀) η) =
      Pi.single (M := fun q => E [⋀^Fin q]→L[ℝ] ℝ) k (η.1 x₀) := by
  obtain ⟨f, g, hfg⟩ := exists_eventually_eq_sum_monomial I x₀ η.2
  rw [formValue_eq ExteriorAlgebra.ker_algebraMapInv_pow_eq_bot (algebraMapInv_universalHom x₀)
    (universalDer_mul x₀) (commute_universalHom x₀) (anticommute_universalDer x₀) η f g hfg,
    map_sum]
  funext q
  ext v
  let ev : ((q : ℕ) → E [⋀^Fin q]→L[ℝ] ℝ) →+ ℝ :=
    { toFun := fun ζ => ζ q v, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine (map_sum ev _ _).trans ?_
  have hterm : ∀ s, evalMonomial (universalHom I x₀) (universalDer I x₀) (f s) (g s) =
      f s x₀ • ExteriorAlgebra.ιMulti ℝ k fun a => (mvfderiv I (g s a) x₀).toLinearMap := fun s => by
    rw [evalMonomial, universalHom_apply, ← Algebra.smul_def, ExteriorAlgebra.ιMulti_apply]
    rfl
  have hgen : ∀ (a : ℝ) (w : Fin k → Module.Dual ℝ E),
      ExteriorAlgebra.toForms (LinearEquiv.refl ℝ (Module.Dual ℝ E))
          (a • ExteriorAlgebra.ιMulti ℝ k w) q v =
        a * ExteriorAlgebra.formCoeff (LinearEquiv.refl ℝ _)
          (exteriorPower.ιMulti ℝ q v) (ExteriorAlgebra.ιMulti ℝ k w) := fun a w => by
    rw [ExteriorAlgebra.toForms_apply, map_smul, smul_eq_mul]
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (?_ : (∑ s, f s x₀ *
    ExteriorAlgebra.formCoeff (LinearEquiv.refl ℝ _) (exteriorPower.ιMulti ℝ q v)
      (ExteriorAlgebra.ιMulti ℝ k fun a => (show Module.Dual ℝ E from
        (mvfderiv I (g s a) x₀).toLinearMap))) = _)
  · rw [hterm]
    exact hgen (f s x₀) _
  by_cases hq : q = k
  · subst hq
    refine Eq.trans ?_ (congrArg (fun z : E [⋀^Fin q]→L[ℝ] ℝ => z v)
      (Pi.single_eq_same (M := fun q => E [⋀^Fin q]→L[ℝ] ℝ) q (η.1 x₀))).symm
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (hfg.self_of_nhds v).symm
    rw [ExteriorAlgebra.formCoeff_ιMulti, diffWedge_apply (g s) x₀ v, ← Matrix.det_transpose]
    rfl
  · refine Eq.trans (Finset.sum_eq_zero fun s _ => ?_) (congrArg (fun z : E [⋀^Fin q]→L[ℝ] ℝ => z v)
      (Pi.single_eq_of_ne (M := fun q => E [⋀^Fin q]→L[ℝ] ℝ) hq (η.1 x₀))).symm
    rw [ExteriorAlgebra.formCoeff_ιMulti_of_ne _ (Ne.symm hq), mul_zero]

end Manifold.SuperPoint

end
