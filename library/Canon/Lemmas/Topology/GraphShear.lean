/-
A family of homeomorphisms that pushes the graph of a small Lipschitz function onto its axis.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.UnitInterval

/-!
# Shearing a graph onto a line

Let `e` be a unit vector of an inner product space, `v` a point and `u` a function on the real
line with values orthogonal to `e`: its graph over the line through `v` in the direction `e` is
the set of the points `v + x • e + u x`.  If `u` is Lipschitz with a small constant and small in
norm, the graph is pushed onto the line by homeomorphisms of the space that move only the points
near the graph: `p ↦ p - τ • χ p • u ⟪p - v, e⟫`, where `χ` is a cut-off that is `1` on the graph
and vanishes at distance `ρ` from it.

* `Homeomorph.exists_family_graph_shear`: the family of homeomorphisms.
-/

open scoped NNReal

/-- Let `e` be a unit vector of a complete inner product space `E`, `v` a point, `ρ > 0`, and
`u : ℝ → E` a function with values orthogonal to `e`, Lipschitz with constant `1/8` and bounded
in norm by `ρ / 16`.  Then there is a jointly continuous family `Φ τ`, `0 ≤ τ ≤ 1`, of
homeomorphisms of `E`, with `Φ 0` the identity, such that `Φ 1` maps the point `v + x • e + u x`
of the graph of `u` to the point `v + x • e` of the line, for every real `x`; every `Φ τ` moves
every point by at most `ρ / 16`; and a point `p` that some `Φ τ` moves has a coordinate
`x = ⟪p - v, e⟫` with `u x ≠ 0` and lies at distance less than `ρ` from the point
`v + x • e + u x` of the graph. -/
theorem Homeomorph.exists_family_graph_shear {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v e : E) (he : ‖e‖ = 1) {ρ : ℝ} (hρ : 0 < ρ)
    (u : ℝ → E) (hu : LipschitzWith (1 / 8) u) (hperp : ∀ x, inner ℝ (u x) e = 0)
    (hbound : ∀ x, ‖u x‖ ≤ ρ / 16) :
    ∃ Φ : unitInterval → E ≃ₜ E, Continuous (fun q : unitInterval × E => Φ q.1 q.2) ∧
      Φ 0 = Homeomorph.refl E ∧ (∀ x : ℝ, Φ 1 (v + x • e + u x) = v + x • e) ∧
      (∀ (τ : unitInterval) (p : E), ‖Φ τ p - p‖ ≤ ρ / 16) ∧
      ∀ (τ : unitInterval) (p : E), Φ τ p ≠ p →
        u (inner ℝ (p - v) e) ≠ 0 ∧
          ‖p - (v + inner ℝ (p - v) e • e + u (inner ℝ (p - v) e))‖ < ρ := by
  -- the coordinate along `e`, the vector from the graph, the cut-off and the displacement
  let x : E → ℝ := fun p => inner ℝ (p - v) e
  let g : E → E := fun p => p - (v + x p • e + u (x p))
  let χ : ℝ → ℝ := fun s => max 0 (min 1 (2 - 2 * s))
  let D : E → E := fun p => χ (‖g p‖ / ρ) • u (x p)
  have hu' : ∀ a b : ℝ, ‖u a - u b‖ ≤ 1 / 8 * |a - b| := by
    intro a b
    have h := hu.dist_le_mul a b
    rw [dist_eq_norm, Real.dist_eq] at h
    simpa using h
  have hx : ∀ p q : E, |x p - x q| ≤ ‖p - q‖ := by
    intro p q
    have h1 : x p - x q = inner ℝ (p - q) e := by
      show inner ℝ (p - v) e - inner ℝ (q - v) e = inner ℝ (p - q) e
      rw [← inner_sub_left]
      congr 1
      abel
    rw [h1]
    calc |inner ℝ (p - q) e| ≤ ‖p - q‖ * ‖e‖ := abs_real_inner_le_norm _ _
      _ = ‖p - q‖ := by rw [he, mul_one]
  have hux : ∀ p q : E, ‖u (x p) - u (x q)‖ ≤ 1 / 8 * ‖p - q‖ := fun p q =>
    (hu' _ _).trans (mul_le_mul_of_nonneg_left (hx p q) (by norm_num))
  have hg : ∀ p q : E, ‖g p - g q‖ ≤ 17 / 8 * ‖p - q‖ := by
    intro p q
    have h1 : g p - g q = (p - q) - (x p - x q) • e - (u (x p) - u (x q)) := by
      show p - (v + x p • e + u (x p)) - (q - (v + x q • e + u (x q))) = _
      rw [sub_smul]
      abel
    have h2 : ‖(x p - x q) • e‖ ≤ ‖p - q‖ := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs]
      exact hx p q
    rw [h1]
    calc ‖(p - q) - (x p - x q) • e - (u (x p) - u (x q))‖
        ≤ ‖p - q‖ + ‖(x p - x q) • e‖ + ‖u (x p) - u (x q)‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ 17 / 8 * ‖p - q‖ := by linarith [hux p q]
  have hχ : ∀ s t : ℝ, |χ s - χ t| ≤ 2 * |s - t| := by
    intro s t
    have h1 : LipschitzWith 2 fun s : ℝ => 2 - 2 * s := by
      refine LipschitzWith.of_dist_le_mul fun s t => ?_
      rw [Real.dist_eq, Real.dist_eq]
      have h2 : 2 - 2 * s - (2 - 2 * t) = -(2 * (s - t)) := by ring
      rw [h2, abs_neg, abs_mul]
      simp
    have h := ((h1.const_min 1).const_max 0).dist_le_mul s t
    rw [Real.dist_eq, Real.dist_eq] at h
    simpa using h
  have hχ0 : ∀ s, 0 ≤ χ s := fun s => le_max_left _ _
  have hχ1 : ∀ s, χ s ≤ 1 := fun s => max_le zero_le_one (min_le_left _ _)
  have hχ_zero : χ 0 = 1 := by simp [χ]
  have hχ_ge : ∀ s, 1 ≤ s → χ s = 0 := fun s hs =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hD : ∀ p q : E, ‖D p - D q‖ ≤ 25 / 64 * ‖p - q‖ := by
    intro p q
    have h1 : D p - D q = (χ (‖g p‖ / ρ) - χ (‖g q‖ / ρ)) • u (x p) +
        χ (‖g q‖ / ρ) • (u (x p) - u (x q)) := by
      show χ (‖g p‖ / ρ) • u (x p) - χ (‖g q‖ / ρ) • u (x q) = _
      rw [sub_smul, smul_sub]
      abel
    have h2 : |χ (‖g p‖ / ρ) - χ (‖g q‖ / ρ)| ≤ 2 * (17 / 8 * ‖p - q‖ / ρ) := by
      refine (hχ _ _).trans ?_
      have h3 : |‖g p‖ / ρ - ‖g q‖ / ρ| ≤ 17 / 8 * ‖p - q‖ / ρ := by
        rw [← sub_div, abs_div, abs_of_pos hρ]
        exact div_le_div_of_nonneg_right ((abs_norm_sub_norm_le _ _).trans (hg p q)) hρ.le
      linarith
    have h4 : |χ (‖g q‖ / ρ)| ≤ 1 := by
      rw [abs_of_nonneg (hχ0 _)]
      exact hχ1 _
    rw [h1]
    calc ‖(χ (‖g p‖ / ρ) - χ (‖g q‖ / ρ)) • u (x p) + χ (‖g q‖ / ρ) • (u (x p) - u (x q))‖
        ≤ |χ (‖g p‖ / ρ) - χ (‖g q‖ / ρ)| * ‖u (x p)‖ +
            |χ (‖g q‖ / ρ)| * ‖u (x p) - u (x q)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 2 * (17 / 8 * ‖p - q‖ / ρ) * (ρ / 16) + 1 * (1 / 8 * ‖p - q‖) :=
          add_le_add (mul_le_mul h2 (hbound _) (norm_nonneg _) (by positivity))
            (mul_le_mul h4 (hux p q) (norm_nonneg _) zero_le_one)
      _ = 25 / 64 * ‖p - q‖ := by
          field_simp
          ring
  have hDcont : Continuous D :=
    (LipschitzWith.of_dist_le_mul (K := 25 / 64) fun p q => by
      rw [dist_eq_norm, dist_eq_norm]
      simpa using hD p q).continuous
  -- the maps `p ↦ p - τ • D p` are homeomorphisms
  have happ : ∀ τ : unitInterval, ApproximatesLinearOn (fun p => p - (τ : ℝ) • D p)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) _root_.Set.univ (25 / 64) := by
    intro τ p _ q _
    have h1 : p - (τ : ℝ) • D p - (q - (τ : ℝ) • D q) - (p - q) = -((τ : ℝ) • (D p - D q)) := by
      rw [smul_sub]
      abel
    show ‖p - (τ : ℝ) • D p - (q - (τ : ℝ) • D q) - (p - q)‖ ≤ ((25 / 64 : ℝ≥0) : ℝ) * ‖p - q‖
    rw [h1, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg τ.2.1]
    calc (τ : ℝ) * ‖D p - D q‖ ≤ 1 * (25 / 64 * ‖p - q‖) :=
          mul_le_mul τ.2.2 (hD p q) (norm_nonneg _) zero_le_one
      _ = ((25 / 64 : ℝ≥0) : ℝ) * ‖p - q‖ := by simp
  have hc : Subsingleton E ∨
      (25 / 64 : ℝ≥0) < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · right
      have h1 : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 :=
        ContinuousLinearMap.nnnorm_id
      rw [h1, inv_one]
      norm_num
  have hΦ : ∀ (τ : unitInterval) (p : E),
      (happ τ).toHomeomorph _ hc p = p - (τ : ℝ) • D p := fun τ p => rfl
  refine ⟨fun τ => (happ τ).toHomeomorph _ hc, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hΦ]
    exact continuous_snd.sub
      ((continuous_subtype_val.comp continuous_fst).smul (hDcont.comp continuous_snd))
  · ext p
    exact (hΦ 0 p).trans (by simp)
  · intro t
    have h1 : x (v + t • e + u t) = t := by
      show inner ℝ (v + t • e + u t - v) e = t
      have h2 : v + t • e + u t - v = t • e + u t := by abel
      rw [h2, inner_add_left, hperp, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
      ring
    have h2 : g (v + t • e + u t) = 0 := by
      show v + t • e + u t - (v + x (v + t • e + u t) • e + u (x (v + t • e + u t))) = 0
      rw [h1, sub_self]
    have h3 : D (v + t • e + u t) = u t := by
      show χ (‖g (v + t • e + u t)‖ / ρ) • u (x (v + t • e + u t)) = u t
      rw [h2, h1, norm_zero, zero_div, hχ_zero, one_smul]
    rw [hΦ, h3]
    simp
  · intro τ p
    rw [hΦ, sub_sub_cancel_left, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg τ.2.1, abs_of_nonneg (hχ0 _)]
    calc (τ : ℝ) * (χ (‖g p‖ / ρ) * ‖u (x p)‖) ≤ 1 * (1 * (ρ / 16)) :=
          mul_le_mul τ.2.2 (mul_le_mul (hχ1 _) (hbound _) (norm_nonneg _) zero_le_one)
            (mul_nonneg (hχ0 _) (norm_nonneg _)) zero_le_one
      _ = ρ / 16 := by ring
  · intro τ p hp
    have hDp : D p ≠ 0 := by
      intro h0
      apply hp
      rw [hΦ, h0, smul_zero, sub_zero]
    have h1 : χ (‖g p‖ / ρ) ≠ 0 := fun h0 => hDp (by
      show χ (‖g p‖ / ρ) • u (x p) = 0
      rw [h0, zero_smul])
    have h2 : u (x p) ≠ 0 := fun h0 => hDp (by
      show χ (‖g p‖ / ρ) • u (x p) = 0
      rw [h0, smul_zero])
    refine ⟨h2, ?_⟩
    by_contra hge
    rw [not_lt] at hge
    exact h1 (hχ_ge _ ((one_le_div hρ).2 hge))
