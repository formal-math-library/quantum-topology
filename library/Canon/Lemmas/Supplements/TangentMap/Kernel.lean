/-
The kernel of the tangent map of the irreducible locus.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Tangent

/-!
# The kernel of the tangent map

A linear map from the cocycles onto the tangent vectors of the irreducible locus that takes the
velocities of curves of connections to those of their classes vanishes exactly on the coboundaries.

## Main result

* `Supplements.TangentMap.eq_zero_iff_isCoboundary`
-/

open FurtherTheory.Faithful FlatConnection Module QuantumRep.SUn
open scoped Manifold

noncomputable section

namespace Supplements.TangentMap

variable {g n : ℕ} {d : ZMod n}

/-- Without handles every cocycle is zero; otherwise the cocycles modulo the coboundaries have the
dimension of the moduli space. -/
theorem exists_surjective_isCoboundary (ρ : IrreducibleRep g n d) :
    ∃ (m : ℕ) (T : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin m)), m ≤ moduliDim g n ∧
      Function.Surjective T ∧ ∀ c, T c = 0 ↔ IsCoboundary c := by
  rcases g.eq_zero_or_pos with rfl | hg
  · refine ⟨0, 0, Nat.zero_le _, fun v => ⟨0, Subsingleton.elim _ _⟩, fun c => ⟨fun _ => ?_, ?_⟩⟩
    · rw [tangentCocycles_ext (c := c) (c' := 0) fun x => x.1.elim0]
      exact ⟨0, by simp, by simp, fun w => by simp⟩
    · exact fun _ => rfl
  · obtain ⟨e, hρ, hF⟩ := exists_chart hg ρ
    obtain ⟨T, hT, hT₀, -⟩ := e.exists_surjective_coordMap hρ hF
    exact ⟨_, T, le_rfl, hT, hT₀⟩

/-- **The kernel consists of the coboundaries.** -/
theorem eq_zero_iff_isCoboundary
    [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
    {ρ : IrreducibleRep g n d}
    {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hs : Function.Surjective L)
    (hL : ∀ (γ : ℝ → IrreducibleRep g n d) (hγ : IsSmoothRepCurve γ) (h : γ 0 = ρ),
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ) :
        EuclideanSpace ℝ (Fin (moduliDim g n))) = L (hγ.velocityCocycle h))
    (c : ρ.tangentCocycles) : L c = 0 ↔ IsCoboundary c := by
  obtain ⟨m, T, hm, hT, hT₀⟩ := exists_surjective_isCoboundary ρ
  let v : ρ.tangentCocycles →ₗ[ℝ] Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun c x => c.1 (FreeGroup.of x), map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : FiniteDimensional ℝ ρ.tangentCocycles :=
    FiniteDimensional.of_injective v fun c c' h => tangentCocycles_ext fun x => congrFun h x
  have hle : LinearMap.ker T ≤ LinearMap.ker L := fun c hc => by
    obtain ⟨X, hX, hX₀, hc⟩ := (hT₀ c).1 hc
    obtain ⟨γ, hγ, h, hv, hγ'⟩ := exists_conjugateCurve ρ ⟨X, hX, hX₀⟩
    rw [LinearMap.mem_ker, show c = coboundary ρ ⟨X, hX, hX₀⟩ from Subtype.ext (funext hc), ← hv,
      ← hL γ hγ h, show (fun t => (γ t).toModuli) = fun _ => ρ.toModuli from funext hγ',
      mfderiv_const]
    rfl
  have h₁ := LinearMap.finrank_range_add_finrank_ker L
  have h₂ := LinearMap.finrank_range_add_finrank_ker T
  rw [LinearMap.range_eq_top.2 hs, finrank_top, finrank_euclideanSpace_fin] at h₁
  rw [LinearMap.range_eq_top.2 hT, finrank_top, finrank_euclideanSpace_fin] at h₂
  rw [← hT₀, ← LinearMap.mem_ker, ← LinearMap.mem_ker,
    Submodule.eq_of_le_of_finrank_le hle (by omega)]

end Supplements.TangentMap

end
