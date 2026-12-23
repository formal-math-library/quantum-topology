/-
Counting points and push-forwards carried along homeomorphisms.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.DeligneMumford
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.SingularCohomology.RingMap

/-!
# Transfer along homeomorphisms

A functional carried along a homeomorphism counts the images of the points it counted, and the
push-forward of the unit class is carried to the push-forward along the corresponding map.

## Main results

* `CountsPoint.map_homeomorph`, `IsPushforward.map_homeomorph`.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableMappingClass

open _root_.ModuliIntersectionData

variable {X X' Y Y' : Type u} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
  [TopologicalSpace Y']

/-- **Counting a point, carried along a homeomorphism.** -/
theorem CountsPoint.map_homeomorph {d a : ℕ} (e : X ≃ₜ Y)
    {φ : Metric.ball (0 : Fin d → ℂ) 1 → Y} {I : ComplexCohomology X →ₗ[ℂ] ℂ}
    (h : CountsPoint (fun b => e.symm (φ b)) a I) :
    CountsPoint φ a (I.comp (ComplexCohomology.pullback ⟨e, e.continuous⟩).toLinearMap) := by
  intro p hp s hs u hu
  set s' : (TopCat.toSSet.obj (TopCat.of X)) _⦋2 * d⦌ :=
    SingularSimplex.ofMap ⟨fun w => e.symm (SingularSimplex.toMap s w), by fun_prop⟩
  have hs' : IsAffineSimplex (fun b => e.symm (φ b)) p s' := fun w hw => by
    change SingularSimplex.toMap s' w = _
    rw [SingularSimplex.toMap_ofMap]
    exact congrArg e.symm (hs w hw)
  have key := h p hp s' hs' (singularCocycleMap ℂ ℂ _ ⟨e, e.continuous⟩ u) <|
    mem_relativeCochains_iff_forall.2 fun σ hσ => by
      rw [coe_singularCocycleMap, singularCochainMap_apply]
      exact mem_relativeCochains_iff_forall.1 hu _ fun t heq => hσ t (by
        have h' : e (SingularSimplex.toMap σ t) = φ ⟨0, by simp⟩ := heq
        exact (e.symm_apply_apply _).symm.trans (congrArg e.symm h'))
  rw [coe_singularCocycleMap, singularCochainMap_apply] at key
  convert key using 2
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    exact (congrArg I ((singularCohomologyRingMap_of ℂ _ _ _).trans
      (congrArg _ (singularCohomologyB.map_mk ..))))
  · refine SingularSimplex.ext_toMap fun t => Eq.symm ?_
    change e (SingularSimplex.toMap s' t) = _
    rw [SingularSimplex.toMap_ofMap]
    exact e.apply_symm_apply _

/-- **A push-forward of the unit class, carried along homeomorphisms.** -/
theorem IsPushforward.map_homeomorph (e₁ : X ≃ₜ X') (e₂ : Y ≃ₜ Y') {s : C(X, Y)} {s' : C(X', Y')}
    (hs : ∀ x, e₂ (s x) = s' (e₁ x)) {I : ComplexCohomology X →ₗ[ℂ] ℂ}
    {J : ComplexCohomology Y →ₗ[ℂ] ℂ} {D : ComplexCohomology Y} (h : IsPushforward s I J 1 D) :
    IsPushforward s' (I.comp (ComplexCohomology.pullback ⟨e₁, e₁.continuous⟩).toLinearMap)
      (J.comp (ComplexCohomology.pullback ⟨e₂, e₂.continuous⟩).toLinearMap) 1
      (ComplexCohomology.pullback ⟨e₂.symm, e₂.symm.continuous⟩ D) := fun γ => by
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, one_mul]
  rw [singularCohomologyRingMap_map, singularCohomologyRingMap_map,
    show (⟨e₂.symm, e₂.symm.continuous⟩ : C(Y', Y)).comp ⟨e₂, e₂.continuous⟩ = .id _ from
      ContinuousMap.ext e₂.symm_apply_apply,
    singularCohomologyRingMap_id]
  rw [AlgHom.id_apply, h, one_mul, singularCohomologyRingMap_map]
  exact congrArg (fun f => I (singularCohomologyRingMap ℂ f γ)) (ContinuousMap.ext hs)

end StableMappingClass
