/-
The column over a crossing of regular shadows.
-/
import Canon.Lemmas.Skein.Fibred.ChartFacts

/-!
# The column over a crossing

Let the shadows under a fibred map of a core system be regular, and let two different parameter
points have the same shadow `y₀`, a crossing.  The points of the cores whose shadows are close to
`y₀` have parameters close to those of the crossing: no other part of the cores comes over a
small neighbourhood of the crossing.

## Main results

* `Skein.Fibred.IsRegularOver.exists_isOpen_column`: a neighbourhood of the crossing over which
  the cores are the two short arcs through the crossing.
* `Skein.Fibred.IsRegularOver.exists_pos_column`: the same over a small disc about the crossing
  in the base chart of a fibre chart.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- The real numbers at distance less than `δ` from a translate of `t` by an integer form an open
set. -/
theorem isOpen_setOf_exists_abs_sub_intCast_lt (t δ : ℝ) :
    IsOpen {s : ℝ | ∃ k : ℤ, |s - t - k| < δ} := by
  have h : {s : ℝ | ∃ k : ℤ, |s - t - k| < δ} = ⋃ k : ℤ, {s : ℝ | |s - t - k| < δ} := by
    ext s
    simp
  rw [h]
  exact isOpen_iUnion fun k => isOpen_lt (by fun_prop) continuous_const

/-- **The column over a crossing.**  If two different parameter points of a core system with
regular shadows have the same shadow, then this crossing has an open neighbourhood `W` such that
every point of the cores with shadow in `W` has its parameter within `δ` of one of the two
parameters of the crossing, up to an integer. -/
theorem IsRegularOver.exists_isOpen_column [T2Space F] {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsFibred o p) {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (hreg : IsRegularOver o p c Set.univ) {i₁ i₂ : Fin n} {t₁ t₂ : ℝ}
    (h12 : p (c i₁ t₁) = p (c i₂ t₂)) (hne : ¬ (i₁ = i₂ ∧ ∃ k : ℤ, t₂ = t₁ + k)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ W : Set F, IsOpen W ∧ p (c i₁ t₁) ∈ W ∧ ∀ j s, p (c j s) ∈ W →
      (j = i₁ ∧ ∃ k : ℤ, |s - t₁ - k| < δ) ∨ (j = i₂ ∧ ∃ k : ℤ, |s - t₂ - k| < δ) := by
  -- the parameters near the crossing, and the compact set of the others in `[0, 1]`
  set U : Fin n → Set ℝ := fun j =>
    {s | (j = i₁ ∧ ∃ k : ℤ, |s - t₁ - k| < δ) ∨ (j = i₂ ∧ ∃ k : ℤ, |s - t₂ - k| < δ)} with hU
  have hUopen : ∀ j, IsOpen (U j) := by
    intro j
    have h1 : IsOpen {s : ℝ | j = i₁ ∧ ∃ k : ℤ, |s - t₁ - k| < δ} := by
      by_cases hj : j = i₁
      · simpa [hj] using isOpen_setOf_exists_abs_sub_intCast_lt t₁ δ
      · simp [hj]
    have h2 : IsOpen {s : ℝ | j = i₂ ∧ ∃ k : ℤ, |s - t₂ - k| < δ} := by
      by_cases hj : j = i₂
      · simpa [hj] using isOpen_setOf_exists_abs_sub_intCast_lt t₂ δ
      · simp [hj]
    exact h1.union h2
  have hclosed : ∀ j, IsClosed ((fun s => p (c j s)) '' (Icc (0 : ℝ) 1 \ U j)) := fun j =>
    ((isCompact_Icc.diff (hUopen j)).image (hp.continuous_comp_core hc j)).isClosed
  refine ⟨⋂ j, ((fun s => p (c j s)) '' (Icc (0 : ℝ) 1 \ U j))ᶜ,
    isOpen_iInter_of_finite fun j => (hclosed j).isOpen_compl, ?_, fun j s hs => ?_⟩
  · -- no third parameter point lies over the crossing
    rw [mem_iInter]
    rintro j ⟨s, ⟨-, hsU⟩, hs⟩
    have hs' : p (c i₂ t₂) = p (c j s) := by rw [← h12]; exact hs.symm
    apply hsU
    rcases hreg.2.2 i₁ i₂ j t₁ t₂ s (mem_univ _) h12 hs' with h | ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩
    · exact absurd h hne
    · exact Or.inr ⟨rfl, m, by rw [hm]; simpa using hδ⟩
    · exact Or.inl ⟨rfl, m, by rw [hm]; simpa using hδ⟩
  · -- reduce the parameter to `[0, 1]`
    rw [mem_iInter] at hs
    have hfr : c j (Int.fract s) = c j s := by
      have := hc.apply_add_intCast j (Int.fract s) ⌊s⌋
      rw [Int.fract_add_floor] at this
      exact this.symm
    have hmem : Int.fract s ∈ U j := by
      by_contra hcon
      exact hs j ⟨Int.fract s, ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, hcon⟩,
        by simp only [hfr]⟩
    have hfl : Int.fract s = s - ⌊s⌋ := rfl
    rcases hmem with ⟨hj, k, hk⟩ | ⟨hj, k, hk⟩
    · refine Or.inl ⟨hj, k + ⌊s⌋, ?_⟩
      have e1 : s - t₁ - ((k + ⌊s⌋ : ℤ) : ℝ) = Int.fract s - t₁ - k := by
        rw [hfl]
        push_cast
        ring
      rw [e1]
      exact hk
    · refine Or.inr ⟨hj, k + ⌊s⌋, ?_⟩
      have e1 : s - t₂ - ((k + ⌊s⌋ : ℤ) : ℝ) = Int.fract s - t₂ - k := by
        rw [hfl]
        push_cast
        ring
      rw [e1]
      exact hk

/-- **The column over a small disc at a crossing.**  In the base chart `e` of a fibre chart about
a crossing of regular shadows there is a radius `r > 0` such that every point of the cores whose
shadow lies in the domain of `e` and, read in `e`, within `r` of the crossing has its parameter
within `δ` of one of the two parameters of the crossing, up to an integer. -/
theorem IsRegularOver.exists_pos_column [T2Space F] {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsFibred o p) {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (hreg : IsRegularOver o p c Set.univ) {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (h : IsFibreChart o p e ψ) {i₁ i₂ : Fin n} {t₁ t₂ : ℝ}
    (hsrc : p (c i₁ t₁) ∈ e.source) (h12 : p (c i₁ t₁) = p (c i₂ t₂))
    (hne : ¬ (i₁ = i₂ ∧ ∃ k : ℤ, t₂ = t₁ + k)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ j s, p (c j s) ∈ e.source →
      dist (e (p (c j s))) (e (p (c i₁ t₁))) ≤ r →
        (j = i₁ ∧ ∃ k : ℤ, |s - t₁ - k| < δ) ∨ (j = i₂ ∧ ∃ k : ℤ, |s - t₂ - k| < δ) := by
  obtain ⟨W, hW, hyW, hcol⟩ := hreg.exists_isOpen_column hp hc h12 hne hδ
  have hopen : IsOpen (e.symm ⁻¹' W) := hW.preimage h.continuous_symm
  have hmem : e (p (c i₁ t₁)) ∈ e.symm ⁻¹' W := by
    rw [mem_preimage, e.left_inv hsrc]
    exact hyW
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen _ hmem
  refine ⟨ε / 2, half_pos hε, fun j s hjs hd => hcol j s ?_⟩
  have h1 : e (p (c j s)) ∈ e.symm ⁻¹' W := hball (Metric.mem_ball.2 (by linarith))
  rwa [mem_preimage, e.left_inv hjs] at h1

end Skein.Fibred
