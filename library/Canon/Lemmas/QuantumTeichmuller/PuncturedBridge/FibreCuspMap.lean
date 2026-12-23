/-
The cusp map of the holonomy of a fibre.
-/
import Canon.Lemmas.FareySet.LiftEquivariance
import Canon.Lemmas.Hyperbolic.FibreDeckHolonomy
import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.CuspMapSymmetry
import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.Stabilizer

/-!
# The cusp map of the holonomy of a fibre

Let `ρ` be the holonomy of the monodromy `f` of a surface of type `(g, 0, p)`, read on the deck
group, and let a lift `Φ` of `f` induce the permutation `φ` of the cusps.  Then `ρ` is injective,
has normalised equivariant vectors of the cusps and one equivariant cusp map `z`, which is
injective, has squared trace `4` at the stabilisers, and is moved by `φ` through a Möbius
transformation that conjugates `ρ` to its pull back by `φ` (Bonahon–Liu, Section 8).

## Main results

* `FareySet.IdealTriangulation.exists_cuspMap_of_fibreHolonomy`.
-/

open Hyperbolic MulOpposite
open scoped Manifold MatrixGroups

universe u

namespace FareySet

namespace IdealTriangulation

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
  {G : Type*} {C : Type*} [Group G] [CircularOrder C] [MulAction G C] {E : Type*}
  [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {ι : Type*} {g₀ p₀ : ℕ}

/-- **The cusp map of the holonomy of a fibre.** -/
theorem exists_cuspMap_of_fibreHolonomy (T : IdealTriangulation G p cusp ι)
    (hS : Surface.IsOfType S g₀ 0 p₀) {o : Manifold.Orientation 𝓘(ℝ, ℂ) S} {f : S ≃ₜ S} {x₀ : S}
    {r : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hr : IsFibreHolonomy o f r) (e : p ⁻¹' {x₀})
    {ρ : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hρ : ∀ c, ρ (unop (T.isQuotientCoveringMap.fundamentalGroupToMulOpposite e c))⁻¹ = r c)
    {Φ : E ≃ₜ E} (hΦ : ∀ a, p (Φ a) = f (p a)) {φ : C ≃ C}
    (hφ : ∀ c, Filter.map Φ (cusp c) = cusp (φ c)) :
    Function.Injective ρ ∧ ∃ (W : C → ℂ × ℂ) (z : C → OnePoint ℂ),
      (∀ c, W c ≠ 0) ∧
      (∀ g, ∃ A : SL(2, ℂ), (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ g ∧
        ∀ c, W (g • c) = vecAct A (W c) ∨ W (g • c) = -vecAct A (W c)) ∧
      (∀ u v, u ≠ v → 1 ≤ ‖FareySet.Developing.hdet (W u) (W v)‖) ∧
      (∀ R : ℝ, {c | ‖(W c).1‖ ≤ R ∧ ‖(W c).2‖ ≤ R}.Finite) ∧
      (∀ c, ∃ l : ℂ, l ≠ 0 ∧ homogeneousCoord (z c) = l • W c) ∧
      Function.Injective z ∧ (∀ g c, z (g • c) = pslBoundary (ρ g) (z c)) ∧
      (∀ (c : C) (g : G), g • c = c → ∀ A : SL(2, ℂ),
        QuotientGroup.mk A = ρ g → (A 0 0 + A 1 1) ^ 2 = 4) ∧
      (∃ (α : G ≃* G) (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
        (∀ g c, φ (g • c) = α g • φ c) ∧ (∀ g, ρ (α g) = A * ρ g * A⁻¹) ∧
        ∀ c, z (φ c) = pslBoundary A (z c)) ∧
      ∀ z' : C → OnePoint ℂ, (∀ g c, z' (g • c) = pslBoundary (ρ g) (z' c)) → z' = z := by
  obtain ⟨α, hα, hφα⟩ := T.exists_mulEquiv_of_lift hΦ hφ
  obtain ⟨hinj, A, hA⟩ := hr.exists_conj_deck (Φ := (Φ : C(E, E))) hρ hΦ hα
  obtain ⟨-, Γ, -, -, hpd, hmem⟩ := hr.exists_discrete_group
  have hρΓ : ∀ g, pslIsometry (ρ g) ∈ Γ := fun g => by
    obtain ⟨c, hc⟩ :=
      T.isQuotientCoveringMap.fundamentalGroupToMulOpposite_surjective e (op g⁻¹)
    have h := hρ c
    rw [hc, unop_op, inv_inv] at h
    rw [h]
    exact hmem c
  obtain ⟨n, U, π, hU⟩ := T.exists_isPatternUnder hS
  have := hU.finite_orbits
  have hcusp : ∀ c : C, ∃ g : G, MulAction.stabilizer G c = Subgroup.zpowers g ∧
      ∀ M : SL(2, ℂ), (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ g →
        (Matrix.SpecialLinearGroup.toGL M).IsParabolic := fun c => by
    obtain ⟨g, hgen, hinf⟩ := hU.exists_stabilizer_eq_zpowers c
    exact ⟨g, hgen, fun M hM =>
      hr.isParabolic_deck_stabilizer (Φ := (Φ : C(E, E))) hρ hΦ hα hφα hgen hinf hM⟩
  obtain ⟨W, z, hW, hWr, hsep, hfin, hpt, hzi, hze, huniq⟩ :=
    exists_cuspVector hpd hρΓ hinj (fun g c c' h => T.eq_one_of_smul_eq g c c' h) hcusp
  exact ⟨hinj, W, z, hW, hWr, hsep, hfin, hpt, hzi, hze,
    trace_sq_eq_four_of_cuspVector hW hWr,
    ⟨α, A, hφα, hA, apply_symm_eq_pslBoundary hze huniq hφα hA⟩, huniq⟩

end IdealTriangulation

end FareySet
