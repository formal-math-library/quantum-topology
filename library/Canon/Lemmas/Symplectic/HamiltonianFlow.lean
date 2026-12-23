/-
Hamiltonian isotopies are the flows of functions with compact support.
-/
import Canon.Lemmas.Symplectic.HamiltonianIsotopy

/-!
# Hamiltonian isotopies

A Hamiltonian isotopy of a symplectic submanifold `Y` is the flow of the Hamiltonian vector field of
a smooth function on `[0, 1] × Y` with compact support.

## Main results

* `EmbeddedKahler.hasCompactlySupportedPath_iff`: compact support in Mathlib's sense.
* `EmbeddedKahler.exists_field_isHamiltonianFlow_iff`: Hamiltonian isotopies.
-/

open Function Set
open scoped ContDiff

namespace EmbeddedKahler

/-- The support of `H` is compact in Mathlib's sense, as a function on the product of the time
interval and `Y`. -/
theorem hasCompactlySupportedPath_iff {E : Type*} [NormedAddCommGroup E] (Y : Set E)
    (H : ℝ → E → ℝ) : HasCompactlySupportedPath Y H ↔
      HasCompactSupport fun p : Icc (0 : ℝ) 1 × Y => H p.1 p.2 := by
  refine ⟨fun ⟨K, hKY, hK, h⟩ => ?_, fun h => ?_⟩
  · refine HasCompactSupport.intro (isCompact_univ.prod
      (Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKY))) fun p hp => ?_
    exact h p.1 p.1.2 p.2 p.2.2 fun hK' => hp ⟨mem_univ _, hK'⟩
  · refine ⟨Subtype.val '' (Prod.snd '' tsupport fun p : Icc (0 : ℝ) 1 × Y => H p.1 p.2),
      by simp [image_subset_iff], (h.isCompact.image continuous_snd).image continuous_subtype_val,
      fun s hs y hy hyK => ?_⟩
    by_contra h0
    exact hyK ⟨⟨y, hy⟩, ⟨(⟨s, hs⟩, ⟨y, hy⟩), subset_tsupport _ h0, rfl⟩, rfl⟩

/-- **Hamiltonian isotopies.**  Let `H` be a smooth time-dependent function with compact support on
a symplectic submanifold `Y`, and `X` its Hamiltonian vector field, tangent to `Y` with
`ω(X_s, ·) = dH_s`.  The Hamiltonian isotopies along `H` are the smooth paths of diffeomorphisms
`Φ_s` of `Y`, with inverses `Ψ_s`, that start at the identity and are the flow of `X`. -/
theorem exists_field_isHamiltonianFlow_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {Y : Set E} (hY : IsSymplecticSubmanifold Y) {H : ℝ → E → ℝ}
    (hH : ContDiffOn ℝ ∞ (uncurry H) (univ ×ˢ Y))
    (hc : HasCompactSupport fun p : Icc (0 : ℝ) 1 × Y => H p.1 p.2) :
    ∃ X : ℝ → E → E, ContDiffOn ℝ ∞ (uncurry X) (univ ×ˢ Y) ∧
      (∀ s, ∀ y ∈ Y, ∀ v, v = X s y ↔ v ∈ tangent Y y ∧
        ∀ w ∈ tangent Y y, symplecticForm v w = fderivWithin ℝ (H s) Y y w) ∧
      ∀ Φ : ℝ → E → E, IsHamiltonianFlow Y H Φ ↔
        (ContDiffOn ℝ ∞ (uncurry Φ) (Icc 0 1 ×ˢ Y) ∧ ∃ Ψ : ℝ → E → E,
          ContDiffOn ℝ ∞ (uncurry Ψ) (Icc 0 1 ×ˢ Y) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (Φ s) Y Y ∧ MapsTo (Ψ s) Y Y ∧ InvOn (Ψ s) (Φ s) Y Y) ∧
        (∀ y ∈ Y, Φ 0 y = y) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Y,
          HasDerivWithinAt (fun r => Φ r y) (X s (Φ s y)) (Icc 0 1) s := by
  obtain ⟨X, hX, hu, h⟩ := exists_field_isExactHamiltonianIsotopy_iff hY hH
  exact ⟨X, hX, hu, fun Φ => ⟨fun hΦ => (h Φ).1 hΦ.toIsExactHamiltonianIsotopy,
    fun hΦ => ⟨(h Φ).2 hΦ, (hasCompactlySupportedPath_iff Y H).2 hc⟩⟩⟩

end EmbeddedKahler
