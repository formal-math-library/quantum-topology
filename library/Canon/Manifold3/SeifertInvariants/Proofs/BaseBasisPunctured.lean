/-
A basis of the base less the centres from a basis of the base less one point.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.OuterDisc
import Canon.Lemmas.NormalSurfaces.SeifertClass.StandardBasis
import Canon.Manifold3.SeifertInvariants.Proofs.BaseBasis
import Mathlib.Analysis.Complex.Isometry

/-!
# From one point left out to all centres

The base less the point `J 0` is the base less a disc round all centres, by a homeomorphism that
moves nothing far out. So a standard basis of the base less one point gives the basis of the base
less all centres, and the loops of its generators move along the homeomorphism.

## Main results

* `NormalSurfaces.SeifertClass.exists_basis_centresCompl`.
* `NormalSurfaces.SeifertClass.exists_basis_centresCompl_orientable`.
-/

open Set Metric Topology FundamentalGroup
open Canon.AxisPunctures (base lasso)
open scoped ComplexConjugate

noncomputable section

namespace NormalSurfaces.SeifertClass

variable {B : Type*} [TopologicalSpace B] [T2Space B] {J : ℂ → B} {ε : Bool} {g r : ℕ}

/-- **The basis of the base less the centres from one of the base less `J 0`.** -/
theorem exists_basis_centresCompl (hJ : IsOpenEmbedding J)
    (hconn : IsPathConnected (outerPart J r)) (x₀ : ↥({J 0}ᶜ : Set B))
    (ψ₀ : FundamentalGroup ↥({J 0}ᶜ : Set B) x₀ ≃* FreeGroup (Gen ε g 0))
    (hψ₀ : ∀ μ : C(Circle, ↥({J 0}ᶜ : Set B)),
      (∀ z, (μ z : B) = J (((r : ℕ) + 5) * conj (z : ℂ))) →
        RepresentsLoop (ψ₀.symm (surfaceWord ε g 0)) μ) :
    ∃ h : ↥({J 0}ᶜ : Set B) ≃ₜ ↥(outerPart J r),
      (∀ b : ↥({J 0}ᶜ : Set B), (b : B) ∉ J '' ball 0 (r + 5) → (h b : B) = b) ∧
      ∃ ψ : FundamentalGroup ↥(centresCompl J r)
          (centresMap hJ.continuous hJ.injective r (base (r + 1))) ≃* FreeGroup (Gen ε g r),
        (∀ i : Fin r, ψ (map (centresMap hJ.continuous hJ.injective r) _
          (lasso (r + 1) i.castSucc)) = FreeGroup.of (cone i)) ∧
        ψ (map (centresMap hJ.continuous hJ.injective r) _ (lasso (r + 1) (Fin.last r))) =
          surfaceWord ε g r * (baseWord ε g r)⁻¹ * (surfaceWord ε g r)⁻¹ ∧
        ∀ (p : Fin g × cond ε Bool Unit) (μ : C(Circle, ↥({J 0}ᶜ : Set B))),
          RepresentsLoop (ψ₀.symm (FreeGroup.of (Sum.inr p))) μ →
            RepresentsLoop (ψ.symm (FreeGroup.of (Sum.inr p)))
              (((ContinuousMap.inclusion outerPart_subset_centresCompl).comp
                (h : C(↥({J 0}ᶜ : Set B), ↥(outerPart J r)))).comp μ) := by
  have hr : (r : ℝ) + 2 < r + 5 := by norm_num
  obtain ⟨h, hh⟩ := exists_homeomorph_compl_disc (R := (r : ℝ) + 2) (R' := r + 5)
    (by positivity) hr hJ
  let e := MulEquiv.ofBijective (map (h : C(↥({J 0}ᶜ : Set B), ↥(outerPart J r))) x₀)
    (map_homeomorph_bijective h x₀)
  have hmap : ∀ (w : FreeGroup (Gen ε g 0)) (μ : C(Circle, ↥({J 0}ᶜ : Set B))),
      RepresentsLoop (ψ₀.symm w) μ → RepresentsLoop ((e.symm.trans ψ₀).symm w)
        ((h : C(↥({J 0}ᶜ : Set B), ↥(outerPart J r))).comp μ) := fun w μ hμ => hμ.map _
  obtain ⟨ψ, h₁, h₂, h₃⟩ := exists_basis_of_outer hJ hconn (h x₀) (e.symm.trans ψ₀) fun μ hμ => by
    have hne : ∀ z : Circle, J (((r : ℕ) + 5) * conj (z : ℂ)) ≠ J 0 := fun z e => by
      have := hJ.injective e
      simp only [mul_eq_zero, map_eq_zero, Circle.coe_ne_zero, or_false] at this
      exact Nat.cast_add_one_ne_zero (R := ℂ) (r + 4) (by push_cast; linear_combination this)
    let ν : C(Circle, ↥({J 0}ᶜ : Set B)) := ⟨fun z => ⟨_, hne z⟩, by
      refine Continuous.subtype_mk (hJ.continuous.comp ?_) _
      fun_prop⟩
    have hν : ∀ z, ((h : C(↥({J 0}ᶜ : Set B), ↥(outerPart J r))).comp ν) z = μ z⁻¹ := fun z => by
      refine Subtype.ext ((hh (ν z) ?_).trans ?_)
      · rintro ⟨w, hw, e⟩
        rw [hJ.injective e, mem_ball_zero_iff, norm_mul, Complex.norm_conj, Circle.norm_coe,
          mul_one] at hw
        norm_cast at hw
        exact lt_irrefl _ hw
      · rw [hμ, Circle.coe_inv_eq_conj]
        rfl
    rw [map_inv]
    exact (hmap _ ν (hψ₀ ν fun z => rfl)).inv fun z => by rw [hν, inv_inv]
  exact ⟨h, hh, ψ, h₁, h₂, fun p μ hμ => h₃ p _ (hmap _ μ hμ)⟩

/-- **The basis for an orientable base.** -/
theorem exists_basis_centresCompl_orientable (hT : Surface.IsOfType B g 0 0)
    (hJ : IsOpenEmbedding J) (hconn : IsPathConnected (outerPart J r)) :
    ∃ ψ : FundamentalGroup ↥(centresCompl J r)
        (centresMap hJ.continuous hJ.injective r (base (r + 1))) ≃* FreeGroup (Gen true g r),
      (∀ i : Fin r, ψ (map (centresMap hJ.continuous hJ.injective r) _
        (lasso (r + 1) i.castSucc)) = FreeGroup.of (cone i)) ∧
      ψ (map (centresMap hJ.continuous hJ.injective r) _ (lasso (r + 1) (Fin.last r))) =
        surfaceWord true g r * (baseWord true g r)⁻¹ * (surfaceWord true g r)⁻¹ := by
  let L : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.trans Complex.conjLIE.toHomeomorph
  have h5 : (r : ℂ) + 5 ≠ 0 := by exact_mod_cast (show r + 5 ≠ 0 by omega)
  let D : EuclideanSpace ℝ (Fin 2) → B := fun v => J (((r : ℕ) + 5) * L v)
  have hD : IsOpenEmbedding D :=
    hJ.comp ((Homeomorph.mulLeft₀ _ h5).isOpenEmbedding.comp L.isOpenEmbedding)
  have hD0 : D 0 = J 0 := by simp [D, L]
  obtain ⟨v, hv⟩ := hconn.nonempty
  have hx₀ : v ≠ J 0 := fun e => hv ⟨0, mem_closedBall_self (by positivity), e.symm⟩
  obtain ⟨ψ₀, hψ₀⟩ := exists_basis_punctured hT (ι := (Subtype.val : ↥({J 0}ᶜ : Set B) → B))
    IsEmbedding.subtypeVal hD (by rw [Subtype.range_coe, hD0]) ⟨v, hx₀⟩
  obtain ⟨-, -, ψ, h₁, h₂, -⟩ := exists_basis_centresCompl hJ hconn _ ψ₀ fun μ hμ =>
    hψ₀ μ fun z => by
      rw [hμ]
      refine congrArg (fun w => J (((r : ℕ) + 5) * w)) ?_
      have : Complex.orthonormalBasisOneI.repr.symm (Surface.circlePlane z) = (z : ℂ) := by
        rw [LinearIsometryEquiv.symm_apply_eq]
        ext i
        fin_cases i <;> simp [Surface.circlePlane]
      simp [L, this]
  exact ⟨ψ, h₁, h₂⟩

end NormalSurfaces.SeifertClass
