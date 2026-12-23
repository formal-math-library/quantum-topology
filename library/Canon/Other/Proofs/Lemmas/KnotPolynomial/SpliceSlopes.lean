import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesDegree
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QuasiPolynomial
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SpliceColoredJones
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Slopes of the degrees of a product of coloured Jones polynomials

A sequence that is a sum of two sequences of at most quadratic growth has its slopes among the
sums of theirs: along a subsequence that realises a slope of the sum both summands have further
subsequences that converge. So the Jones slopes of a spliced diagram are sums of Jones slopes of
the two diagrams, for either extreme degree and without any quasi-polynomiality.

## Main results

* `Canon.exists_add_of_mem_degreeSlopes`
* `Canon.LinkDiagram.exists_add_of_coloredJones_mul`:
  slopes when coloured Jones polynomials multiply.
-/

noncomputable section

namespace Canon

open Filter Topology

/-- A slope of a sum of sequences of at most quadratic growth is a sum of slopes of the two. -/
theorem exists_add_of_mem_degreeSlopes {δ₁ δ₂ : ℕ → ℚ}
    (h₁ : ∃ C : ℚ, ∀ n : ℕ, 1 ≤ n → |δ₁ n| ≤ C * (n : ℚ) ^ 2) {x : ℝ}
    (hx : x ∈ degreeSlopes fun n ↦ δ₁ n + δ₂ n) :
    ∃ a ∈ degreeSlopes δ₁, ∃ b ∈ degreeSlopes δ₂, x = a + b := by
  obtain ⟨C, hC⟩ := h₁
  set u : (ℕ → ℚ) → ℕ → ℝ := fun δ n ↦ ((4 * δ n / (n : ℚ) ^ 2 : ℚ) : ℝ)
  obtain ⟨φ, hφ, hlim⟩ := MapClusterPt.tendsto_subseq
    (show MapClusterPt x atTop (u fun n ↦ δ₁ n + δ₂ n) from hx)
  have hbound : ∀ k, 1 ≤ k → |u δ₁ k| ≤ 4 * (C : ℝ) := fun k hk ↦ by
    have hn : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    have h : |(δ₁ k : ℝ)| ≤ C * (k : ℝ) ^ 2 := by exact_mod_cast hC k hk
    simp only [u]
    push_cast
    rw [abs_div, abs_of_pos hn, abs_mul, div_le_iff₀ hn, abs_of_pos (four_pos (α := ℝ))]
    linarith
  have hmem : ∀ᶠ k in atTop, u δ₁ (φ k) ∈ Set.Icc (-(4 * (C : ℝ))) (4 * C) :=
    (hφ.tendsto_atTop.eventually (eventually_ge_atTop 1)).mono fun k hk ↦ abs_le.1 (hbound _ hk)
  obtain ⟨a, -, ψ, hψ, ha⟩ :=
    tendsto_subseq_of_frequently_bounded (Metric.isBounded_Icc _ _) hmem.frequently
  have hb : Tendsto (u δ₂ ∘ φ ∘ ψ) atTop (𝓝 (x - a)) := by
    refine ((hlim.comp hψ.tendsto_atTop).sub ha).congr fun k ↦ ?_
    simp only [Function.comp_apply, u]
    push_cast
    ring
  exact ⟨a, ha.mapClusterPt.of_comp (hφ.comp hψ).tendsto_atTop, x - a,
    hb.mapClusterPt.of_comp (hφ.comp hψ).tendsto_atTop, (add_sub_cancel a x).symm⟩

namespace LinkDiagram

variable {D D₁ D₂ : LinkDiagram}

/-- When the reduced coloured Jones polynomials multiply, a slope of the highest degree of the
product is the sum of one of each factor, and the same for the lowest degree. -/
theorem exists_add_of_coloredJones_mul (hK : D.IsKnotDiagram) (hK₁ : D₁.IsKnotDiagram)
    (hK₂ : D₂.IsKnotDiagram)
    (h : ∀ n : ℕ, 1 ≤ n → D.coloredJones n * bracketQInt n =
        D₁.coloredJones n * D₂.coloredJones n) :
    (∀ x ∈ degreeSlopes (fun n ↦ maxQDegree (D.coloredJones n)),
      ∃ a ∈ degreeSlopes (fun n ↦ maxQDegree (D₁.coloredJones n)),
        ∃ b ∈ degreeSlopes (fun n ↦ maxQDegree (D₂.coloredJones n)), x = a + b) ∧
    ∀ x ∈ degreeSlopes (fun n ↦ minQDegree (D.coloredJones n)),
      ∃ a ∈ degreeSlopes (fun n ↦ minQDegree (D₁.coloredJones n)),
        ∃ b ∈ degreeSlopes (fun n ↦ minQDegree (D₂.coloredJones n)), x = a + b := by
  have hne := fun n (hn : 1 ≤ n) ↦ And.intro (coloredJones_ne_zero hK hn)
    (And.intro (coloredJones_ne_zero hK₁ hn) (coloredJones_ne_zero hK₂ hn))
  have hlin : ∀ n : ℕ, 1 ≤ n →
      |maxQDegree (bracketQInt n)| ≤ (n : ℚ) ∧ |minQDegree (bracketQInt n)| ≤ (n : ℚ) := by
    intro n hn
    rw [maxQDegree, minQDegree, invert_bracketQInt,
      (hasTopTerm_bracketQInt hn).degree_eq one_ne_zero, WithBot.unbotD_coe]
    push_cast [Nat.cast_sub hn]
    have h1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  constructor
  · intro x hx
    refine exists_add_of_mem_degreeSlopes (exists_abs_maxQDegree_le hK₁) ?_
    rwa [degreeSlopes_congr (C := 1) (δ' := fun n ↦ maxQDegree (D.coloredJones n))]
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨h0, h1, h2⟩ := hne n hn
    rw [← maxQDegree_mul h1 h2, ← h n hn, maxQDegree_mul h0 (bracketQInt_ne_zero hn),
      add_sub_cancel_left, one_mul]
    exact (hlin n hn).1
  · intro x hx
    refine exists_add_of_mem_degreeSlopes (exists_abs_minQDegree_le hK₁) ?_
    rwa [degreeSlopes_congr (C := 1) (δ' := fun n ↦ minQDegree (D.coloredJones n))]
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨h0, h1, h2⟩ := hne n hn
    rw [← minQDegree_mul h1 h2, ← h n hn, minQDegree_mul h0 (bracketQInt_ne_zero hn),
      add_sub_cancel_left, one_mul]
    exact (hlin n hn).2

end LinkDiagram

end Canon

end
