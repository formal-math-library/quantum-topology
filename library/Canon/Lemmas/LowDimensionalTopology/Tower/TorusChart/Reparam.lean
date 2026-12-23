/-
Charts of a torus from parametrisations with pieces.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.InversePieces
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusLift

/-!
# Charts from parametrisations

A doubly periodic parametrisation of a torus with boundedly many pieces on the square is a chart:
it is injective on the half open square, which is convex, so its inverse there has boundedly many
pieces.  So a chart composed with an affine map of the plane that keeps the lattice is a chart.

## Main results

* `LowDimensionalTopology.Tower.exists_isTorusChart`: the chart of a parametrisation.
* `LowDimensionalTopology.Tower.IsTorusChart.exists_comp_affine`: a change of coordinates.

This file contains auxiliary lemmas only.
-/

open Set Complex

noncomputable section

namespace LowDimensionalTopology.Tower

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {T : Set W}
  {c : ℂ → W}

/-- **The chart of a parametrisation.**  A doubly periodic parametrisation with `K` pieces on the
square has a section with boundedly many pieces. -/
theorem exists_isTorusChart {K : ℕ} (hc : Continuous c) (hrange : range c = T)
    (heq : ∀ z w, c z = c w ↔ ∃ a b : ℤ, z - w = a + b * I)
    (hK : HasPiecesOn K c (Icc 0 1 ×ℂ Icc 0 1)) :
    ∃ d, IsTorusChart (K + 3 ^ (Module.finrank ℝ W * K ^ 2)) T c d := by
  let P : Fin 1 → Set ℂ := fun _ => Ico 0 1 ×ℂ Ico 0 1
  have hsub : ⋃ i, P i ⊆ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := iUnion_subset fun _ z hz =>
    mem_reProdIm.2 ⟨Ico_subset_Icc_self hz.1, Ico_subset_Icc_self hz.2⟩
  have hinj : InjOn c (⋃ i, P i) := by
    intro z hz w hw h
    obtain ⟨_, hz'⟩ := mem_iUnion.1 hz
    obtain ⟨_, hw'⟩ := mem_iUnion.1 hw
    obtain ⟨a, b, hab⟩ := (heq z w).1 h
    have key : ∀ {r s : ℝ} {n : ℤ}, r ∈ Ico (0 : ℝ) 1 → s ∈ Ico (0 : ℝ) 1 → r - s = n → r = s :=
      fun {r s n} hr hs e => by
        have h1 : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith [hr.1, hs.2])
        have h2 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith [hr.2, hs.1])
        obtain rfl : n = 0 := by omega
        simpa [sub_eq_zero] using e
    exact Complex.ext (key hz'.1 hw'.1 (by simpa using congrArg Complex.re hab))
      (key hz'.2 hw'.2 (by simpa using congrArg Complex.im hab))
  have hmem : ∀ x ∈ T, ∃ z ∈ ⋃ i, P i, c z = x := fun x hx => by
    obtain ⟨z, rfl⟩ := hrange.symm.subset hx
    refine ⟨z - ((⌊z.re⌋ : ℤ) + (⌊z.im⌋ : ℤ) * I), mem_iUnion.2 ⟨0, mem_reProdIm.2 ?_⟩,
      (heq _ _).2 ⟨-⌊z.re⌋, -⌊z.im⌋, by push_cast; ring⟩⟩
    simp [Int.self_sub_floor, Int.fract_nonneg, Int.fract_lt_one]
  have himage : c '' ⋃ i, P i = T :=
    Subset.antisymm (image_subset_iff.2 fun z _ => hrange.subset (mem_range_self z)) hmem
  have hinv := HasPiecesOn.invFunOn (P := P)
    (fun _ => ((convex_Ico _ _).linear_preimage reLm).inter
      ((convex_Ico _ _).linear_preimage imLm))
    (hK.mono_set hsub) (fun _ => hc.continuousOn) hinj
  rw [himage, one_mul] at hinv
  exact ⟨_, hc, hrange, heq, hK.mono (Nat.le_add_right _ _), hinv.mono (Nat.le_add_left _ _),
    fun x hx => ⟨Function.invFunOn_eq (hmem x hx), hsub (Function.invFunOn_mem (hmem x hx))⟩⟩

/-- **A change of coordinates.**  A chart composed with an affine bijection of the plane that
keeps the lattice, and carries the square into the box of size `R`, is a chart. -/
theorem IsTorusChart.exists_comp_affine {N R : ℕ} {d : W → ℂ} (hT : IsTorusChart N T c d)
    (L : ℂ →ᵃ[ℝ] ℂ) (hL : Function.Surjective L)
    (hlattice : ∀ z w,
      (∃ a b : ℤ, L z - L w = a + b * I) ↔ ∃ a b : ℤ, z - w = a + b * I)
    (hbox : ∀ z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1, |(L z).re| ≤ R ∧ |(L z).im| ≤ R) :
    ∃ d', IsTorusChart ((2 * R + 3) ^ 2 * N +
      3 ^ (Module.finrank ℝ W * ((2 * R + 3) ^ 2 * N) ^ 2)) T (c ∘ L) d' := by
  refine exists_isTorusChart (hT.continuous.comp L.continuous_of_finiteDimensional)
    (by rw [range_comp, hL.range_eq, image_univ, hT.range_eq])
    (fun z w => (hT.eq_iff _ _).trans (hlattice z w)) ?_
  refine ((hT.hasPiecesOn_box R).comp (hasPiecesOn_affine L _) hbox).mono (le_of_eq ?_)
  ring

end LowDimensionalTopology.Tower
