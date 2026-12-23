/-
A boundary-unipotent representation without a common conjugator.
-/
import Canon.Lemmas.Ptolemy.BoundaryUnipotentRepresentatives
import Canon.Lemmas.Surface.PointPush.PantsGroup
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The conjugator of a boundary-unipotent representation depends on the path

The fundamental group of the plane without `0` and `1` is free on the loops around the two points.
The representation that sends the loop around `0` to a shear and the loop around `1` to a quarter
turn is unipotent on the part of the plane around `0`. The loop around `1` carries the subgroup of
this part to another one, which goes into another conjugate of the group `N` of upper unitriangular
matrices, and no conjugate of `N` contains both images.

## Main results

* `FundamentalGroup.exists_isUnipotentOn_forall_conjugator`
-/

noncomputable section

open Matrix Surface.PointPush

namespace FundamentalGroup

/-- A representation can be unipotent on a path connected subset although no single conjugate of
`N` contains the images of all its peripheral subgroups. -/
theorem exists_isUnipotentOn_forall_conjugator :
    ∃ ρ : FundamentalGroup ↥twicePuncturedPlane pantsBase →* SpecialLinearGroup (Fin 2) ℂ,
      IsUnipotentOn pantsLeft ρ ∧ ∀ P : SpecialLinearGroup (Fin 2) ℂ,
        ∃ (a : pantsLeft) (γ : Path (a : ↥twicePuncturedPlane) pantsBase),
          ∃ z ∈ peripheralSubgroupB pantsLeft a γ,
            P⁻¹ * ρ z * P ∉ Ptolemy.unipotentSubgroup 2 := by
  let s : SpecialLinearGroup (Fin 2) ℂ := ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩
  let w : SpecialLinearGroup (Fin 2) ℂ := ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩
  have hs : s ∈ Ptolemy.unipotentSubgroup 2 :=
    ⟨⟨s, fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [s]⟩,
      funext fun i => by fin_cases i <;> rfl, rfl⟩
  have hN : ∀ g : SpecialLinearGroup (Fin 2) ℂ, g ∈ Ptolemy.unipotentSubgroup 2 →
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
    rintro _ ⟨b, hb, rfl⟩
    rw [trace_fin_two]
    exact (congrArg₂ (· + ·) (congrFun hb 0) (congrFun hb 1)).trans one_add_one_eq_two
  obtain ⟨ρ, h0, h1⟩ := exists_monoidHom_pantsLoop s w
  let a : pantsLeft := ⟨pantsBase, pantsBase_mem_pantsLeft⟩
  let z₀ := fromPath (Path.Homotopic.Quotient.mk pantsLoopZero)
  let z₁ := fromPath (Path.Homotopic.Quotient.mk pantsLoopOne)
  have hz₀ : z₀ ∈ peripheralSubgroupB pantsLeft a (Path.refl pantsBase) :=
    mem_peripheralSubgroup_iff.2 ⟨fromPath (Path.Homotopic.Quotient.mk
      (pantsLoopZero.subtypeMk pantsLoopZero_mem_pantsLeft)),
      fundamentalGroupMulEquivOfPath_refl _⟩
  refine ⟨ρ, ?_, fun P => ?_⟩
  · have := isPathConnected_iff_pathConnectedSpace.1 isPathConnected_pantsLeft
    refine (isUnipotentOn_iff_of_representatives ρ (fun _ : Unit => a)
      (fun _ => Path.refl pantsBase) fun b _ => ⟨(), PathConnectedSpace.joined a b⟩).2
      fun _ => ⟨1, fun z hz => ?_⟩
    obtain ⟨l, rfl⟩ := mem_peripheralSubgroup_iff.1 hz
    obtain ⟨k, rfl⟩ := exists_zpow_eq_pantsLeft l
    rw [fundamentalGroupMulEquivOfPath_refl, map_zpow, map_zpow, inv_one, one_mul, mul_one]
    exact Subgroup.zpow_mem _ (h0.symm ▸ hs) k
  · by_contra! h
    have e₁ := h a (Path.refl pantsBase) z₀ hz₀
    have e₂ := h a ((Path.refl pantsBase).trans pantsLoopOne) (z₁ * z₀ * z₁⁻¹)
      (peripheralSubgroup_trans_loop pantsLeft a (Path.refl pantsBase) pantsLoopOne ▸
        ⟨z₀, hz₀, rfl⟩)
    rw [map_mul, map_mul, map_inv, h0, h1] at e₂
    rw [h0] at e₁
    -- conjugate matrices have the same trace, and the trace of `s (w s w⁻¹)` is one
    have e := hN _ (Subgroup.mul_mem _ e₁ e₂)
    have e' : ∀ g : SpecialLinearGroup (Fin 2) ℂ,
        Matrix.trace (P⁻¹ * g * P).1 = Matrix.trace g.1 := fun g => by
      rw [Matrix.SpecialLinearGroup.coe_mul, trace_mul_comm, ← Matrix.SpecialLinearGroup.coe_mul,
        mul_inv_cancel_left]
    rw [show P⁻¹ * s * P * (P⁻¹ * (w * s * w⁻¹) * P) = P⁻¹ * (s * (w * s * w⁻¹)) * P by group,
      e'] at e
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv] at e
    simp [s, w, trace_fin_two, adjugate_fin_two] at e

end FundamentalGroup

end
