import Canon.Lemmas.Hyperbolic.CuspDeformationPath
import Canon.Lemmas.Hyperbolic.LiftedHolonomy
import Canon.Lemmas.Links5.Proofs.ConeDeformation.ComplexLength

/-!
# The complex lengths of a tube end and of a cusp

If `m` and `l` generate the group of a cusp of the complete structure, then for another structure
the complex length of the end is zero at a cusp, and at a tube end it is the linear map with the
complex lengths of the tube as values or its negative, one for each direction of the axis. Half the
complex length is, up to sign, a logarithm of an eigenvalue of the holonomy.
-/

open Hyperbolic
open scoped MatrixGroups

namespace Links5.ConeDeformation

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {P : DevelopingPair S.homeomorph} {m l : S.Γ} {L : ℝ × ℝ →ₗ[ℝ] ℂ}

/-- **The complex lengths of a tube end.** The linear maps that are the complex length of the end
for some direction of the axis are the one with the complex lengths `u` and `v` of the tube as its
values at `m` and `l`, and its negative. -/
theorem exists_isComplexLength_iff_of_isTubeEnd {u v : ℂ} (hS : S.IsCuspGenerators m l)
    (h : P.IsTubeEnd m l u v) :
    (∃ g, P.IsComplexLength m l g L) ↔
      (L (1, 0) = u ∧ L (0, 1) = v) ∨ (L (1, 0) = -u ∧ L (0, 1) = -v) := by
  obtain ⟨g₀, a, b, hc⟩ := exists_isCuspFrame hS
  obtain ⟨g, L₀, h₀, rfl, rfl⟩ := exists_isComplexLength_of_isTubeEnd hc h
  refine ⟨fun ⟨_, hL⟩ => eq_or_eq_neg_of_isComplexLength hc h₀ hL, ?_⟩
  rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
  · obtain rfl : L = L₀ := LinearMap.prod_ext (by ext; exact h₁) (by ext; exact h₂)
    exact ⟨g, h₀⟩
  · obtain rfl : L = -L₀ := LinearMap.prod_ext (by ext; exact h₁) (by ext; exact h₂)
    exact ⟨_, isComplexLength_neg h₀⟩

/-- **The complex length of a cusp** is zero. -/
theorem isComplexLength_iff_of_isCuspEnd {g : SL(2, ℂ)} (hS : S.IsCuspGenerators m l)
    (h : P.IsCuspEnd m l) : P.IsComplexLength m l g L ↔ L = 0 :=
  let ⟨_, _, _, hc⟩ := exists_isCuspFrame hS
  ⟨eq_zero_of_isCuspEnd hc h, fun h₀ => ⟨hS, Or.inl ⟨h₀, h⟩⟩⟩

/-- **The trace formula.** A matrix of determinant one that acts on hyperbolic space as the holonomy
of `m ^ a * l ^ b` has the trace `exp (u / 2) + exp (-u / 2)` up to sign for the complex length
`u = L (a, b)`. -/
theorem trace_eq_or_of_isComplexLength {g M : SL(2, ℂ)} (h : P.IsComplexLength m l g L) (a b : ℤ)
    (hM : moebius M = P.hol (m ^ a * l ^ b)) :
    M.1.trace = Complex.exp (L (a, b) / 2) + Complex.exp (-(L (a, b) / 2)) ∨
      M.1.trace = -(Complex.exp (L (a, b) / 2) + Complex.exp (-(L (a, b) / 2))) := by
  obtain ⟨hS, ⟨rfl, hc⟩ | ⟨-, _, _, _, _, _, _, hL⟩⟩ := h
  · obtain ⟨_, _, _, hS⟩ := exists_isCuspFrame hS
    obtain ⟨g, u, v, _, _, hψ, -⟩ := exists_isCuspChart_of_isCuspEnd hS hc
    refine trace_eq_or_of_forall_moebius_smul (g := g) (c := a * u + b * v) fun p => ?_
    rw [hM, map_mul, map_zpow, map_zpow, zpow_mul_zpow_apply_smul hψ.hol_left hψ.hol_right,
      LinearMap.zero_apply, ← shift_axial_eq_affineMatrix_smul, axial_eq_affineMatrix_smul,
      affineMatrix_zero_zero, one_smul]
  · exact trace_eq_or_of_forall_moebius_smul (g := g) (c := 0) fun p => by
      rw [hM, (hL a b).1, axial_eq_affineMatrix_smul]

end Links5.ConeDeformation
