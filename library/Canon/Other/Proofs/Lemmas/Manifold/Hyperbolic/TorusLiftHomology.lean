import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.TorusLift
import Canon.Other.Proofs.Manifold.FirstHomology

/-!
# Periods of null-homologous curves

Homomorphisms to commutative groups kill the deck transformation of a null-homologous curve of an
orbit space.

## Main results

* `Canon.IsTorusLift.map_eq_one_of_isNullHomologousCurve`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {X : Type*} [TopologicalSpace X]
  {f : C(Torus, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)}
  {w : C(ℝ × ℝ, UpperHalfSpace3)} {m l : Γ}

/-- If the first circle of a lifted map of the torus is null-homologous, homomorphisms to
commutative groups kill its period. -/
theorem IsTorusLift.map_eq_one_of_isNullHomologousCurve (hw : IsTorusLift f w m l)
    (hΓ : IsUniformizingGroup Γ X)
    (hn : IsNullHomologousCurve (f.comp ⟨fun z : Circle => (z, 1), by fun_prop⟩))
    {G : Type*} [CommGroup G] (χ : Γ →* G) : χ l = 1 := by
  have := hΓ.properlyDiscontinuous
  have : IsCancelSMul Γ UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 hΓ.eq_one_of_smul_eq
  have hq : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3)) Γ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ) (E := UpperHalfSpace3)
  set γ : C(Circle, MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    f.comp ⟨fun z : Circle => (z, 1), by fun_prop⟩ with hγ
  have h0 : Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (w (0, 0)) = γ 1 :=
    (hw.2 _).trans (congrArg f (by simp [Gaussian.torusExp]))
  have h1 : Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (l • w (0, 0)) = γ 1 :=
    (hq.map_smul l).trans h0
  let e₀ : Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) ⁻¹' {γ 1} := ⟨w (0, 0), h0⟩
  let e₁ : Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) ⁻¹' {γ 1} := ⟨l • w (0, 0), h1⟩
  let L : Path (w (0, 0)) (l • w (0, 0)) :=
    { toFun := fun t => w (t, 0)
      continuous_toFun := w.continuous.comp (by fun_prop)
      source' := by simp
      target' := by simpa using (hw.1 0 0).1 }
  have hΘ : hq.fundamentalGroupToMulOpposite e₀ (curveClass γ) = MulOpposite.op l := by
    rw [IsQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff]
    refine (congrArg Subtype.val (hq.isCoveringMap.monodromy_eq_of_map_eq (ey := e₁)
      (Path.Homotopic.Quotient.mk L) ?_)).symm
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    show Quotient.mk _ (w (t, 0)) = γ (Circle.exp (2 * Real.pi * t))
    refine (hw.2 _).trans (congrArg f ?_)
    simp [Gaussian.torusExp]
  let ψ : FundamentalGroup (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) (γ 1) →* Gᵐᵒᵖ :=
    (MonoidHom.op χ).comp (hq.fundamentalGroupToMulOpposite e₀)
  have h : Abelianization.lift ψ (Abelianization.of (curveClass γ)) = 1 := by
    rw [show Abelianization.of (curveClass γ) = 1 from hn, map_one]
  rw [Abelianization.lift_apply_of] at h
  have h2 : MulOpposite.op (χ l) = 1 := by
    rw [← h]
    show _ = (MonoidHom.op χ) (hq.fundamentalGroupToMulOpposite e₀ (curveClass γ))
    rw [hΘ]
    rfl
  exact MulOpposite.op_injective h2

end Canon

end
