/-
The level `ζ = 1` is a strong Kirby level of every simple Lie algebra.
-/
import Canon.Lemmas.QuantumInvariant.LevelOne
import Canon.Lemmas.QuantumInvariant.HighestWeightSumExists
import Canon.Lemmas.QuantumInvariant.ColourModule

/-!
# The level `ζ = 1` of a simple Lie algebra

For a Cartan datum of finite type the quantum group over the rational functions has a colour
module at every `ζ`: the box of the Kirby colour is a finite set of dominant weights, so there is
a sum of highest weight modules whose colours are the weights of the box
(`QuantumInvariant.exists_isHighestWeightSum`), and a datum of finite type has a reduced word of
the longest element.  With `WRT.Lie.isStrongKirbyLevel_one` this makes `ζ = 1` a strong Kirby
level of every simple Lie algebra.

## Main results

* `WRT.Lie.exists_isColourModule`: a colour module exists at every `ζ`, in finite type.
* `WRT.Lie.isStrongKirbyLevel_one_of_isSimple`: `1` is a strong Kirby level of the Cartan datum
  of every simple Lie algebra.
* `WRT.Lie.exists_forall_isValue_one_iff`: the invariants of a simple Lie algebra at the level
  `1` are the numbers `c ^ (m - σ₊ - σ₋)`, for one positive integer `c`.
-/

open scoped Manifold ContDiff
open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue

namespace WRT

namespace Lie

open IsStrongKirbyLevel IsValue

universe u

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- In finite type the quantum group over the rational functions has a colour module at every
`ζ`: a sum of highest weight modules whose colours are exactly the weights of the box of the
Kirby colour, which are dominant, with a reduced word of the longest element. -/
theorem exists_isColourModule (hC : C.IsFiniteType) (ζ : ℂ) :
    ∃ (N : ℕ)
      (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
        Matrix (Fin N) (Fin N) (RatFunc ℂ))
      (col : Fin N → I → ℤ) (w₀ : List I), IsColourModule C ζ ρ col w₀ := by
  classical
  obtain ⟨w₀, hw₀⟩ := hC.exists_isLongestWord
  obtain ⟨N, ρ, col, hρ, hcol⟩ := exists_isHighestWeightSum C ratParam hC
    (fun n hn => pow_index_pow_ne_one C ratParam hC not_isOfFinOrder_ratFuncX n hn)
    (Fintype.piFinset fun _ : I =>
      Finset.Ico (0 : ℤ) (2 * (orderOf (ζ ^ (2 * C.index)) : ℤ) * C.index))
    fun μ hμ i => (Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hμ i)).1
  exact ⟨N, ρ, col, w₀, hρ, hw₀, fun μ hμ =>
    (hcol μ).1 (Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 (hμ i))⟩

/-- **The level `ζ = 1` of a simple Lie algebra.**  The number `1` is a strong Kirby level of
the Cartan datum of every simple Lie algebra. -/
theorem isStrongKirbyLevel_one_of_isSimple (hC : C.IsSimple) : IsStrongKirbyLevel C 1 :=
  isStrongKirbyLevel_one hC (exists_isColourModule C hC.1 1)

/-- **The invariant of a simple Lie algebra at the level `ζ = 1`.**  There is a positive integer
`c`, the invariant of the unknot with framing `0` coloured by the Kirby colour, such that the
invariants of an oriented 3-manifold at the level `1` are the numbers `c ^ (m - σ₊ - σ₋)`, for
its presentations by surgery along the closure of a braid word with `m` components whose linking
matrix has `σ₊` positive and `σ₋` negative eigenvalues. -/
theorem exists_forall_isValue_one_iff (hC : C.IsSimple) :
    ∃ c : ℕ, 0 < c ∧ ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (z : ℂ),
      IsValue C 1 M o z ↔
        ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)), Braid.IsClosureSurgery w M o ∧
          z = (c : ℂ) ^ (Fintype.card (ReshetikhinTuraev.Component w) -
            ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia -
            ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia) := by
  obtain ⟨N₀, ρ₀, col₀, w₀₀, h₀⟩ := exists_isColourModule C hC.1 1
  obtain ⟨c, hc0, hc⟩ := exists_sum_box_card_eq h₀
  refine ⟨c, hc0, fun M _ _ _ o z => ⟨?_, ?_⟩⟩
  · rintro ⟨-, N, ρ, col, w₀, n, w, hρ, hs, hz⟩
    exact ⟨n, w, hs, by rw [hz, hρ.surgeryValue_eq h₀ w, surgeryValue_one h₀ w, hc]⟩
  · rintro ⟨n, w, hs, hz⟩
    exact ⟨isStrongKirbyLevel_one_of_isSimple C hC, N₀, ρ₀, col₀, w₀₀, n, w, h₀, hs, by
      rw [hz, surgeryValue_one h₀ w, hc]⟩

end Lie

end WRT
