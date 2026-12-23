/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Words
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Basic

/-!
# Flat bundles in trivialisations

A flat bundle that is glued by a point `γ` of the group over the overlap of two charts has
trivialisations over the charts.  In them its frames are functions on the half-plane with values in
the group, which change by the representation and differ by the values of `γ`.

## Main results

* `UnitaryBundles.Cover.IsFlatAt.exists_points`: the functions.
-/

noncomputable section

open HopfAlgebra TensorProduct UpperHalfPlane
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)
open scoped MatrixGroups

namespace UnitaryBundles

variable {Γ : Type} [Group Γ] {j : Γ →* SL(2, ℝ)} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  {K : Type} [Group K] {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} {ρ : Γ →* K}

/-- In a trivialisation a flat frame is a function with values in the group that changes by the
representation. -/
theorem IsFlatFrame.pointsMap_homPoint_mul {D : Set ℍ} {B : Type} [CommRing B] [Algebra ℂ B]
    {v : {z // z ∉ D} → B →ₐ[ℂ] ℂ} {P : AffineTorsor ℂ A B} {σ : {z // z ∉ D} → P →ₐ[ℂ] ℂ}
    (h : IsFlatFrame j ι ρ v P σ)
    (τ : AffineTorsor.Hom (Algebra.ofId ℂ B) (AffineTorsor.unit ℂ A) P) {γ : Γ}
    {z z' : {z // z ∉ D}} (hz : j γ • z.1 = z') :
    pointsMap ℂ A (σ z') (AffineTorsor.homPoint τ) * Points.ofAlgHom ℂ A (ι (ρ γ)).ofConv =
      pointsMap ℂ A (σ z) (AffineTorsor.homPoint τ) := by
  have h1 := congrArg (pointsMap ℂ A (Algebra.TensorProduct.lift (σ z') (ι (ρ γ)).ofConv
    fun _ _ => .all _ _)) (AffineTorsor.algHom_homPoint τ)
  rw [map_mul, pointsMap_pointsMap_apply, pointsMap_pointsMap_apply,
    Algebra.TensorProduct.lift_comp_includeLeft] at h1
  rw [← h.apply_smul γ z z' hz]
  refine Eq.trans (congrArg _ ?_) h1.symm
  exact Points.toAlgHom_injective (AlgHom.ext fun a => by simp)

/-- **A flat bundle glued by a point of the group**, in trivialisations over the two charts. -/
theorem Cover.IsFlatAt.exists_points {C : TwoChartCurve ℂ} {U : Cover j C}
    {T : TwoChartTorsor A C ℂ} (hT : U.IsFlatAt ι ρ T (AlgHom.id ℂ ℂ))
    {γ : Points ℂ A (ℂ ⊗[ℂ] C.A)} (hγ : T.IsGluedBy γ) :
    ∃ (g₀ : {z // z ∉ U.D₀} → Points ℂ A ℂ) (g₁ : {z // z ∉ U.D₁} → Points ℂ A ℂ),
      (∀ a, ∃ n, HasPoles n fun z => (g₀ z).toAlgHom a) ∧
      (∀ a, ∃ n, HasPoles n fun z => (g₁ z).toAlgHom a) ∧
      (∀ δ (z z' : {z // z ∉ U.D₀}), j δ • z.1 = z' →
        g₀ z' * Points.ofAlgHom ℂ A (ι (ρ δ)).ofConv = g₀ z) ∧
      ∀ z : {z // z ∉ U.D₀ ∪ U.D₁}, g₀ ⟨z, fun h => z.2 (.inl h)⟩ =
        pointsMap ℂ A (Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) (U.v z) fun _ _ => .all _ _) γ *
          g₁ ⟨z, fun h => z.2 (.inr h)⟩ := by
  obtain ⟨σ₀, σ₁, σ, h₀, h₁, h, e₀, e₁⟩ := hT
  obtain ⟨τ₀, τ₁, hτ⟩ := hγ
  refine ⟨fun z => pointsMap ℂ A (σ₀ z) (AffineTorsor.homPoint τ₀),
    fun z => pointsMap ℂ A (σ₁ z) (AffineTorsor.homPoint τ₁), fun a => h₀.exists_hasPoles _,
    fun a => h₁.exists_hasPoles _, fun δ z z' hz => h₀.pointsMap_homPoint_mul τ₀ hz, fun z => ?_⟩
  have h2 := congrArg (fun τ => pointsMap ℂ A (σ z) (AffineTorsor.homPoint τ)) hτ
  simp only [AffineTorsor.homPoint_translateLeft, map_mul, pointsMap_pointsMap_apply] at h2
  refine Eq.trans ?_ (h2.symm.trans (congrArg₂ (· * ·) ?_ ?_))
  · exact Points.toAlgHom_injective (AlgHom.ext fun a => (e₀ z _).symm)
  · exact congrArg (fun f => pointsMap ℂ A f γ) (AlgHom.ext (h.apply_algebraMap z))
  · exact Points.toAlgHom_injective (AlgHom.ext fun a => e₁ z _)

end UnitaryBundles
