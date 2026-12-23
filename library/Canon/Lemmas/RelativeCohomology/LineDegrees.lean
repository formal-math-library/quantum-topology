/-
The cohomology of the line relative to the complement of the origin, outside degree one.
-/
import Canon.Lemmas.RelativeCohomology.ComplRestrict
import Canon.Lemmas.RelativeCohomology.LineGenerator
import Canon.Lemmas.RelativeCohomology.VectorSpace

/-!
# The pair `(ℝ^1, ℝ^1 ∖ 0)` outside degree one

The cohomology of `ℝ^1` relative to the complement of the origin is concentrated in degree `1`:
in degree `0` because `ℝ^1` is path-connected and the subspace has a point, and in the degrees
`m + 2` because it is the cohomology of degree `m + 1` of the half-line `(0, ∞)`, by the
connecting homomorphism of the triple `(ℝ, ℝ ∖ 0, (-∞, 0))` and excision, and the half-line
contracts to a point.

## Main results

* `AlgebraicTopology.relativeCohomology.subsingleton_euclidean_one_of_ne`: the group
  `H^n(ℝ^1, ℝ^1 ∖ 0)` vanishes for `n ≠ 1`.
-/

universe u

namespace AlgebraicTopology

open relativeCohomology

variable (R : Type u) [CommRing R]

/-- The cohomology of the half-line `(0, ∞)`, relative to a subset without points, vanishes in
positive degrees: the half-line contracts to the point `1`. -/
theorem relativeCohomology.subsingleton_Ioi_zero {S : Set ↥(Set.Ioi (0 : ℝ))} (hS : S = ∅)
    {n : ℕ} (hn : n ≠ 0) : Subsingleton (relativeCohomology R ↥(Set.Ioi (0 : ℝ)) R S n) := by
  refine relativeCohomology.subsingleton_of_contraction R R hS
    ⟨fun p => ⟨(1 - (p.1 : ℝ)) * p.2.1 + p.1, ?_⟩, ?_⟩ ⟨1, Set.mem_Ioi.2 one_pos⟩
    (fun x => Subtype.ext (by
      change (1 - ((0 : unitInterval) : ℝ)) * x.1 + ((0 : unitInterval) : ℝ) = x.1
      simp))
    (fun x => Subtype.ext (by
      change (1 - ((1 : unitInterval) : ℝ)) * x.1 + ((1 : unitInterval) : ℝ) = 1
      simp)) hn
  · have h0 : (0 : ℝ) ≤ p.1 := p.1.2.1
    have h1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
    have hx : (0 : ℝ) < p.2.1 := p.2.2
    rcases h0.eq_or_lt with h | h
    · rw [Set.mem_Ioi, ← h]
      simpa using hx
    · exact Set.mem_Ioi.2 (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h1) hx.le) h)
  · exact Continuous.subtype_mk (by fun_prop) _

/-- **The line outside degree one.**  The group `H^n(ℝ^1, ℝ^1 ∖ 0; R)` vanishes for `n ≠ 1`. -/
theorem relativeCohomology.subsingleton_euclidean_one_of_ne {n : ℕ} (hn : n ≠ 1) :
    Subsingleton (relativeCohomology R (Fin 1 → ℝ) R ({0}ᶜ : Set (Fin 1 → ℝ)) n) := by
  match n, hn with
  | 0, _ =>
    exact relativeCohomology.subsingleton_zero_of_nonempty R R
      ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0)⟩
  | m + 2, _ =>
    have h1 := relativeCohomology.subsingleton_Ioi_zero R positiveHalfLineInclusion_preimage
      (n := m + 1) (Nat.succ_ne_zero m)
    have h2 : Subsingleton (relativeCohomology R ↥({0}ᶜ : Set ℝ) R
        (Subtype.val ⁻¹' Set.Iio (0 : ℝ)) (m + 1)) :=
      (bijective_map_positiveHalfLineInclusion R (m + 1)).1.subsingleton
    have h3 : Subsingleton (relativeCohomology R ℝ R ({0}ᶜ : Set ℝ) (m + 1 + 1)) :=
      (bijective_connecting_of_subsingleton (R := R) (A := R) (S := ({0}ᶜ : Set ℝ))
        (T := Set.Iio (0 : ℝ)) (fun _ hx => ne_of_lt hx) (subsingleton_line_Iio R)
        (m + 1)).2.subsingleton
    exact (bijective_map_apply_zero R (m + 2)).2.subsingleton

end AlgebraicTopology
