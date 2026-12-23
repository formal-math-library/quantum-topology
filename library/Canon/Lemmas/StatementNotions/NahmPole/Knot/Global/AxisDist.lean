/-
The distance to the axis in two charts that straighten a knot.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Elliptic

/-!
# The distance to the axis in two straightening charts

A change of charts that keeps the axis is continuously differentiable up to the boundary, so near
a point of the axis it multiplies the distance to the axis by at most a constant.

## Main results

* `KapustinWitten.exists_axisDist_change_le`: the bound in one direction.
* `KapustinWitten.exists_axisDist_comparable`: both bounds, for two straightening charts.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace KapustinWitten

/-- The Euclidean distance to the axis lies between the supremum of the three coordinates and
twice that. -/
theorem axisDist_le_norm_tail (z : Coord) :
    axisDist z ≤ 2 * ‖Fin.tail z‖ ∧ ‖Fin.tail z‖ ≤ axisDist z := by
  have h : ∀ a : Fin 3, |Fin.tail z a| ≤ ‖Fin.tail z‖ := fun a => norm_le_pi_norm (Fin.tail z) a
  have hs : ∀ a : Fin 3, Fin.tail z a ^ 2 ≤ z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := fun a => by
    have := sq_nonneg (z 1); have := sq_nonneg (z 2); have := sq_nonneg (z 3)
    fin_cases a <;> simp [Fin.tail] <;> linarith
  refine ⟨Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩,
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a => Real.abs_le_sqrt (hs a)⟩
  have h' : ∀ a : Fin 3, z a.succ ^ 2 ≤ ‖Fin.tail z‖ ^ 2 := fun a => by
    simpa [sq_abs, Fin.tail] using pow_le_pow_left₀ (abs_nonneg _) (h a) 2
  have := h' 0; have := h' 1; have := h' 2; simp at *
  nlinarith

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}

/-- If the change from `φ` to `ψ` sends the axis into the axis, near a point of the axis it
multiplies the distance to it by at most a constant. -/
theorem exists_axisDist_change_le (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z₀ : Coord} (hz₀ : z₀ ∈ domain φ)
    (hzψ : param φ z₀ ∈ ψ.source) (h0 : Fin.tail z₀ = 0)
    (hax : ∀ z ∈ domain φ, param φ z ∈ ψ.source → Fin.tail z = 0 →
      Fin.tail (coords ψ (param φ z)) = 0) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ z in 𝓝[domain φ] z₀, param φ z ∈ ψ.source ∧
      axisDist (coords ψ (param φ z)) ≤ L * axisDist z := by
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
  have hdom : 𝓝[domain φ] z₀ = 𝓝[{z : Coord | 0 ≤ z 3}] z₀ := by
    rw [hUe, inter_comm]
    exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hUe ▸ hz₀).1))
  have hO := overlap_mem_nhdsWithin hφ hz₀ hzψ
  set T := fun z => Fin.tail (coords ψ (param φ z))
  set D := fderivWithin ℝ T (domain φ ∩ param φ ⁻¹' ψ.source) z₀
  have hev := KnotElliptic.eventually_norm_sub_le (f := T) h0 (hdom ▸ hO)
    (uniqueDiffOn_overlap hφ ψ)
    (contDiffOn_pi.2 fun a => (contDiffOn_pi.1 (contDiffOn_coords_param hφ hψ) a.succ).of_le
      (by simp)) (fun z hz => hax z hz.1 hz.2) one_pos
  refine ⟨2 * (‖D‖ + 1), by positivity, ?_⟩
  filter_upwards [hdom ▸ hev, hO] with z hz hzO
  refine ⟨hzO.2, ?_⟩
  obtain ⟨h1, -⟩ := axisDist_le_norm_tail (coords ψ (param φ z))
  obtain ⟨-, h2⟩ := axisDist_le_norm_tail z
  have h3 : ‖(Fin.cons 0 (Fin.tail z) : Fin 4 → ℝ)‖ ≤ ‖Fin.tail z‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      (Fin.cases (by simp) fun a => by simpa using norm_le_pi_norm (Fin.tail z) a)
  have h4 : ‖T z‖ ≤ (‖D‖ + 1) * ‖Fin.tail z‖ := by
    refine (norm_le_norm_add_norm_sub' (T z) (D (Fin.cons 0 (Fin.tail z)))).trans ?_
    rw [add_mul]
    exact add_le_add ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg D))) hz
  calc axisDist (coords ψ (param φ z)) ≤ 2 * ‖T z‖ := h1
    _ ≤ 2 * ((‖D‖ + 1) * axisDist z) := by
        gcongr
        exact h4.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = _ := by ring

/-- Two charts that straighten the same set have comparable distances to the axis near each of
its points. -/
theorem exists_axisDist_comparable (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {S : Set W} (hφS : IsStraightAlong φ S)
    (hψS : IsStraightAlong ψ S) {x : W} (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source) (hx : x ∈ S) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ z in 𝓝[domain φ] (coords φ x), param φ z ∈ ψ.source ∧
      axisDist (coords ψ (param φ z)) ≤ L * axisDist z ∧
      axisDist z ≤ L * axisDist (coords ψ (param φ z)) := by
  have hmem : ∀ {χ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}, IsStraightAlong χ S →
      ∀ {y : W}, y ∈ χ.source → (y ∈ S ↔ Fin.tail (coords χ y) = 0) := fun h _ hy =>
    KnotElliptic.mem_iff_tail_eq_zero h hy
  have hax : ∀ {χ χ' : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}, IsStraightAlong χ S →
      IsStraightAlong χ' S → ∀ z ∈ domain χ, param χ z ∈ χ'.source → Fin.tail z = 0 →
        Fin.tail (coords χ' (param χ z)) = 0 := fun {χ χ'} h h' z hz hz' h0 =>
    (hmem h' hz').1 ((hmem h (param_mem_source hz)).2 (by rw [coords_param hz]; exact h0))
  obtain ⟨L₁, hL₁, h₁⟩ := exists_axisDist_change_le hφ hψ (coords_mem_domain hxφ)
    (by rwa [param_coords hxφ]) ((hmem hφS hxφ).1 hx) (hax hφS hψS)
  obtain ⟨L₂, hL₂, h₂⟩ := exists_axisDist_change_le hψ hφ (coords_mem_domain hxψ)
    (by rwa [param_coords hxψ]) ((hmem hψS hxψ).1 hx) (hax hψS hφS)
  have hlim : Tendsto (fun z => coords ψ (param φ z)) (𝓝[domain φ] (coords φ x))
      (𝓝[domain ψ] (coords ψ x)) := by
    have hO := overlap_mem_nhdsWithin hφ (coords_mem_domain hxφ)
      (show param φ (coords φ x) ∈ ψ.source by rwa [param_coords hxφ])
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((contDiffOn_coords_param hφ hψ).continuousOn (coords φ x)
        ⟨coords_mem_domain hxφ, by simpa [param_coords hxφ]⟩).tendsto
      simp only [Function.comp_apply, param_coords hxφ] at h
      exact h.mono_left (le_inf inf_le_left (le_principal_iff.2 hO))
    · filter_upwards [hO] with z hz using coords_mem_domain hz.2
  refine ⟨max L₁ L₂, lt_max_of_lt_left hL₁, ?_⟩
  filter_upwards [h₁, hlim.eventually h₂, self_mem_nhdsWithin] with z ⟨hz, h1⟩ h2' hzd
  obtain ⟨-, h2⟩ := h2'
  refine ⟨hz, h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)), ?_⟩
  rw [param_coords hz, coords_param hzd] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

end KapustinWitten

end
