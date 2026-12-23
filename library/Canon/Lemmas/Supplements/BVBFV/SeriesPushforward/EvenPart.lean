/-
The power of the square root of the formal parameter in a BV pushforward.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.LagrangianUnique
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward

/-!
# The even coordinates of a Lagrangian subspace

The lines of even degree in a frame of a Lagrangian subspace are a basis of its even part.  So the
pushforward over it has an odd power of `√ħ` exactly if the even part has odd dimension.

## Main results

* `Supplements.SeriesPushforward.finrank_evenPart_span`: the dimension of the even part.
* `Supplements.SeriesPushforward.even_finrank_iff`: the parity of the power of `√ħ`.
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements.SeriesPushforward

open BVBFV QuantisationTheory.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ']
  {deg : ρ → ℕ} {deg' : ρ' → ℕ} {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ} {m : ℕ} {de : Fin m → ℤ}

/-- The lines of even degree are a basis of the even part of their span. -/
theorem finrank_evenPart_span {e f : Fin m → Bool × ι × ρ → ℝ}
    (hdeg : ∀ r y, coordinateDegree deg y ≠ de r → e r y = 0)
    (hdual : ∀ r s, coordinatePairing n deg (e r) (f s) = if r = s then 1 else 0) :
    finrank ℝ ↥(Submodule.span ℝ (Set.range e) ⊓
        Submodule.pi {y | Odd (coordinateDegree deg y)} fun _ => ⊥) =
      Fintype.card {r // Even (de r)} := by
  classical
  have hi := linearIndependent_lines hdual
  rw [← finrank_span_eq_card (hi.comp (Subtype.val : {r // Even (de r)} → Fin m)
    Subtype.val_injective)]
  refine congrArg (fun V : Submodule ℝ (Bool × ι × ρ → ℝ) => finrank ℝ V) (le_antisymm ?_ ?_)
  · rintro v ⟨hv, hv'⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
    have h0 : ∑ r, (if Even (de r) then 0 else c r) • e r = 0 := by
      funext y
      by_cases hy : Even (coordinateDegree deg y)
      · rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun r _ => ?_
        split_ifs with hr
        · simp
        · simp [hdeg r y fun h => hr (h ▸ hy)]
      · refine Eq.trans ?_ ((Submodule.mem_bot ℝ).1 (hv' y (Int.not_even_iff_odd.1 hy)))
        rw [Finset.sum_apply, Finset.sum_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs with hr
        · simp [hdeg r y fun h => hy (h ▸ hr)]
        · rfl
    refine Submodule.sum_mem _ fun r _ => ?_
    by_cases hr : Even (de r)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩)
    · rw [show c r = 0 by simpa [hr] using Fintype.linearIndependent_iff.1 hi _ h0 r, zero_smul]
      exact Submodule.zero_mem _
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨r, rfl⟩
    refine ⟨Submodule.subset_span ⟨r.1, rfl⟩, fun y hy => ?_⟩
    exact hdeg r.1 y fun h => Int.not_even_iff_odd.2 hy (h ▸ r.2)

/-- **The power of `√ħ`** in a pushforward has the parity of the number of even coordinates of the
Lagrangian subspace. -/
theorem even_finrank_iff {L : Submodule ℝ (Bool × ι × ρ → ℝ)}
    {F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
    {Φ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing} {p : ℕ}
    (h : IsSeriesPushforward n aPart deg deg' M L F Φ p) :
    Even (finrank ℝ ↥(L ⊓ Submodule.pi {y | Odd (coordinateDegree deg y)} fun _ => ⊥)) ↔
      Even p := by
  obtain ⟨-, hM, m, de, e, f, σ, q, g, z, d, Ψ, ⟨rfl, hdeg, -, hdual, hspan⟩, hpar, hq, -, -, -, hc,
    -⟩ := h
  rw [finrank_evenPart_span (fun r y => (hdeg r y).1) fun r s => (hdual r s).2]
  exact ((gaussianIntegral_mul_eq_iff hq q.det_ne_zero
    (frameBerezinian_pos hM.1 hdeg hspan hpar)).1 hc).1

end Supplements.SeriesPushforward
