/-
A strand of shadows of a core system whose first coordinate in a fibre chart is monotone is the
graph of a smooth function.
-/
import Canon.Lemmas.Diagram.EventWindow
import Canon.Lemmas.Skein.BandWindow
import Canon.Lemmas.Skein.Fibred.Crossings

/-!
# Strands of shadows are graphs

The shadow of a curve of a core system, read in the base chart of a fibre chart, is a smooth
plane curve as long as it stays in the domain of the chart.  Over a closed interval of
parameters on which its first coordinate has nowhere vanishing derivative it is the graph of a
smooth function of the first coordinate.

## Main results

* `Skein.Fibred.IsFibreChart.exists_graph_of_strand`: a strand of shadows with monotone first
  coordinate is a graph.

The shadow in the chart is defined only where the curve lies over the domain of the chart, an
open set of parameters which contains the closed interval; it is cut off to a smooth plane curve
on the whole line, equal to the shadow near the interval, to which
`Diagram.exists_graph_of_deriv_ne_zero` applies.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.Fibred

open Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {n : ℕ}

/-- A map of the line which is smooth on an open set containing the interval `[a, b]` agrees
near every point of the interval with a smooth map of the whole line. -/
theorem exists_contDiff_eventuallyEq_of_Icc_subset {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {P : ℝ → V} {U : Set ℝ} (hU : IsOpen U) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ U) (hP : ∀ x ∈ U, ContDiffAt ℝ ∞ P x) :
    ∃ Q : ℝ → V, ContDiff ℝ ∞ Q ∧ ∀ t ∈ Icc a b, Q =ᶠ[𝓝 t] P := by
  -- a margin about the interval inside the open set
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.1 hU a (hsub ⟨le_rfl, hab⟩)
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.1 hU b (hsub ⟨hab, le_rfl⟩)
  set ε := min ε₁ ε₂ / 2 with hε
  have hεpos : 0 < ε := by positivity
  have hεle₁ : ε < ε₁ := by
    have := min_le_left ε₁ ε₂
    linarith
  have hεle₂ : ε < ε₂ := by
    have := min_le_right ε₁ ε₂
    linarith
  have hmargin : Icc (a - ε) (b + ε) ⊆ U := by
    intro x hx
    rcases lt_or_ge x a with h1 | h1
    · refine hball₁ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith⟩
    · rcases le_or_gt x b with h2 | h2
      · exact hsub ⟨h1, h2⟩
      · refine hball₂ ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith [hx.2]⟩
  -- the cut-off
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := exists_contDiff_bump_Icc (p₁ := a - ε) (q₁ := a - ε / 2)
    (q₂ := b + ε / 2) (p₂ := b + ε) (by linarith) (by linarith)
  refine ⟨fun s => χ s • P s, contDiff_iff_contDiffAt.2 fun x => ?_, fun t ht => ?_⟩
  · by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (hP x hx)
    · have hxI : x ∈ (Icc (a - ε) (b + ε))ᶜ := fun h => hx (hmargin h)
      have h0 : (fun s => χ s • P s) =ᶠ[𝓝 x] fun _ => (0 : V) := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hxI] with y hy
        rw [hχ0 y fun h => hy ⟨h.1.le, h.2.le⟩, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · have htI : t ∈ Ioo (a - ε / 2) (b + ε / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    filter_upwards [isOpen_Ioo.mem_nhds htI] with y hy
    rw [hχ1 y ⟨hy.1.le, hy.2.le⟩, one_smul]

/-- **A strand of shadows with nowhere vertical velocity is a graph.**  Let the shadow of the
`i`-th curve of a core system lie, for the parameters in `[a, b]`, in the domain of the base
chart of a fibre chart, let its first coordinate in the chart be strictly monotone there, in
the direction `ς`, with nowhere vanishing derivative, and run from the left of `-ℓ` to the right
of `ℓ` (from the right to the left if `ς = -1`).  Then there are a smooth function `f` on the
line and `ℓ' > ℓ` such that the shadows of the parameters in `[a, b]` whose first coordinate is
less than `ℓ'` in absolute value lie on the graph of `f`, and every number of `[-ℓ, ℓ]` is the
first coordinate of the shadow of a parameter strictly between `a` and `b`. -/
theorem IsFibreChart.exists_graph_of_strand (hp : IsFibred o p) (hψ : IsFibreChart o p e ψ)
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) {i : Fin n} {a b ς ℓ : ℝ} (hab : a < b)
    (hς : ς = 1 ∨ ς = -1) (hsrc : ∀ s ∈ Icc a b, p (c i s) ∈ e.source)
    (hder : ∀ s ∈ Icc a b, 0 < ς * deriv (fun s => e (p (c i s)) 0) s)
    (hleft : ς * e (p (c i a)) 0 < -ℓ) (hright : ℓ < ς * e (p (c i b)) 0) :
    ∃ (f : ℝ → ℝ) (ℓ' : ℝ), ContDiff ℝ ∞ f ∧ ℓ < ℓ' ∧
      (∀ s ∈ Icc a b, |e (p (c i s)) 0| < ℓ' → e (p (c i s)) 1 = f (e (p (c i s)) 0)) ∧
      ∀ ξ, |ξ| ≤ ℓ → ∃ s ∈ Ioo a b, e (p (c i s)) 0 = ξ := by
  -- the shadow in the chart is smooth on the open set of the parameters over the chart
  have hU : IsOpen {s : ℝ | p (c i s) ∈ e.source} :=
    e.open_source.preimage (hp.continuous_comp_core hc i)
  have hP : ∀ s ∈ {s : ℝ | p (c i s) ∈ e.source}, ContDiffAt ℝ ∞ (fun s => e (p (c i s))) s :=
    fun s hs => hψ.contDiffAt_comp (hc.1 i) (hc.2.2.2.2 i s) hs
  obtain ⟨Q, hQ, hQP⟩ := exists_contDiff_eventuallyEq_of_Icc_subset hU hab.le hsrc hP
  have hQeq : ∀ t ∈ Icc a b, Q t = e (p (c i t)) := fun t ht => (hQP t ht).eq_of_nhds
  have hamem : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hbmem : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  -- the derivative of the first coordinate of the cut-off curve
  have hderQ : ∀ t ∈ Icc a b, 0 < ς * deriv Q t 0 := by
    intro t ht
    have hd : DifferentiableAt ℝ (fun s => e (p (c i s))) t :=
      (hP t (hsrc t ht)).differentiableAt (by simp)
    rw [(hQP t ht).deriv_eq, ← (hasDerivAt_apply hd 0).deriv]
    exact hder t ht
  obtain ⟨f, ℓ', hf, hℓ, hgraph, hsurj⟩ := exists_graph_of_deriv_ne_zero hQ hab hς hderQ
    (x₀ := 0) (r₁ := ℓ) (by rw [hQeq a hamem, sub_zero]; exact hleft)
    (by rw [hQeq b hbmem, sub_zero]; exact hright)
  refine ⟨f, ℓ', hf, hℓ, fun s hs hlt => ?_, fun ξ hξ => ?_⟩
  · have h := hgraph s hs (by rw [hQeq s hs, sub_zero]; exact hlt)
    rwa [hQeq s hs] at h
  · obtain ⟨s, hs, hsξ⟩ := hsurj ξ (by rw [sub_zero]; exact hξ)
    exact ⟨s, hs, by rw [← hQeq s (Ioo_subset_Icc_self hs)]; exact hsξ⟩

end Skein.Fibred
