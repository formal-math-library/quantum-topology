/-
Sections with the phases of the solutions at the ends of a surface.
-/
import Canon.Lemmas.SeibergWitten.LargeField.FrameEstimates
import Canon.Lemmas.SeibergWitten.LargeField.Zeros
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceStart
import Canon.Lemmas.SeibergWitten.VortexSurface.SteadyEnds

/-!
# Sections at the ends of a surface

The solutions near a surface of zeros come to rest at both ends. There the phase of their spinor is
that of the section with these zeros, and near the zeros of the field it is that of the vacuum. We
describe sections on the three-manifold with all these phases.

## Main definition

* `SeibergWitten.VortexEnd.StillSet.IsEndSection`: these sections.

## Main results

* `SeibergWitten.VortexEnd.StillSet.IsEndSection.exists_norm_sub_le`,
  `SeibergWitten.VortexEnd.StillSet.IsEndSection.eventually_abs_sub_le`: the field near its limit.
-/

open Filter Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J : Type*}

/-- At the end of the sign `ς` the field `μ v` comes to rest at the field `G`, and in the domain of
`N` the field of `N` is `G`. Off the set of `N` the section `s` has the phase of the limit of `σ`,
and in it that of the vacuum. -/
structure StillSet.IsEndSection (N : StillSet he u J) (v : ℝ → Y → Fin 3 → ℝ) (μ : ℝ → Y → ℝ)
    (σ : ℝ → Y → ℍ[ℝ]) (ς : ℝ) (G : Y → Fin 3 → ℝ) (s : Y → ℍ[ℝ]) : Prop where
  field_eq (y : Y) (hy : y ∈ N.domain) : N.field y = G y
  tendsto_field (y : Y) (hy : y ∉ interior N.carrier) :
    Tendsto (fun t => μ (ς * t) y • v (ς * t) y) atTop (𝓝 (G y))
  exists_limit : ∃ s₀ : Y → ℍ[ℝ], TendstoUniformly (fun t y => σ (ς * t) y) s₀ atTop ∧
    ∀ y ∉ interior N.carrier, ∃ r ∈ Icc (0 : ℝ) 1, s y = r • s₀ y
  exists_eq_smul_vacuum (y : Y) (hy : y ∈ N.carrier) (h : s y ≠ 0) :
    y ∈ N.core ∧ ∃ r > (0 : ℝ), s y = r • N.vacuum y

variable {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {σ : ℝ → Y → ℍ[ℝ]} {ς : ℝ}
  {G : Y → Fin 3 → ℝ} {s : Y → ℍ[ℝ]} (hs : N.IsEndSection v μ σ ς G s)

include hs

/-- The length of the vacuum is that of the limit of the field. -/
theorem StillSet.IsEndSection.norm_vacuum_sq
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {y : Y} (hy : y ∈ N.core) :
    ‖N.vacuum y‖ ^ 2 = √(G y ⬝ᵥ G y) := by
  have h := congrArg norm (N.eventually_vacuum.self_of_nhdsSet y hy).2.2.2
  rw [norm_mul, norm_mul, norm_star, norm_imQ (hn y), mul_one, norm_imQ_eq,
    hs.field_eq y (.inl hy)] at h
  rw [← h, sq]

variable [CompactSpace Y] [T2Space Y] (hς : ς = 1 ∨ ς = -1) {ι : Type*} {T : ι → LinearTube e}
  {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} (h : N.HasSurface v μ T k m m' ν V Z a a' σ)

include hς h

/-- The field tends to its limit exponentially. -/
theorem StillSet.IsEndSection.exists_norm_sub_le : ∃ δ > 0, ∃ C, ∀ t, 0 ≤ t →
    ∀ y ∉ interior N.carrier, ‖μ (ς * t) y • v (ς * t) y - G y‖ ≤ C * Real.exp (-(δ * t)) := by
  have h0 := h.isSteady_length.bilin he h.isSteady_field (.lsmul ℝ ℝ)
  obtain ⟨δ, hδ, h1⟩ := h0.exists_velocity
  obtain ⟨C, hC⟩ := h1 []
  have h2 (t : ℝ) (y : Y) : DifferentiableAt ℝ (fun t => μ t y • v t y) t :=
    (h0.contMDiff.comp (f := fun t : ℝ => (t, y))
      (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) t
  have h3 : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
  have h4 (t : ℝ) (ht : 0 ≤ t) (y : Y) : ‖deriv (fun t => μ (ς * t) y • v (ς * t) y - G y) t‖ ≤
      C * Real.exp (-(δ * t)) := by
    have h4 := hC (ς * t, y) trivial
    rw [pathDerivs, pathDeriv_unit_zero] at h4
    rw [deriv_sub_const, deriv_comp_mul_left ς (fun t => μ t y • v t y) t, norm_smul,
      Real.norm_eq_abs, h3, one_mul]
    simpa [abs_mul, h3, abs_of_nonneg ht] using h4
  exact ⟨δ, hδ, C / δ, fun t ht y hy => norm_le_of_norm_deriv_le_exp hδ
    (fun t => ((h2 (ς * t) y).comp t (by fun_prop)).sub_const _) (fun t ht => h4 t ht y)
    (tendsto_sub_nhds_zero_iff.2 (hs.tendsto_field y hy)) ht⟩

/-- The length of the field tends to that of its limit uniformly. -/
theorem StillSet.IsEndSection.eventually_abs_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ y ∉ interior N.carrier, |μ (ς * t) y - √(G y ⬝ᵥ G y)| ≤ ε := by
  obtain ⟨δ, hδ, C, hC⟩ := hs.exists_norm_sub_le hς h
  obtain ⟨c, hc, hμ⟩ := h.exists_pos
  have h1 : Tendsto (fun t => 2 * (C * Real.exp (-(δ * t)))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hδ)).const_mul C).const_mul 2
  filter_upwards [h1.eventually_le_const hε, eventually_ge_atTop 0] with t ht ht0 y hy
  have h2 := abs_norm_sub_norm_le (imQ (μ (ς * t) y • v (ς * t) y)) (imQ (G y))
  rw [norm_imQ_eq, norm_imQ_eq, smul_dotProduct, dotProduct_smul, h.dotProduct_self, smul_eq_mul,
    smul_eq_mul, mul_one, Real.sqrt_mul_self (hc.le.trans (hμ _ _)),
    show imQ (μ (ς * t) y • v (ς * t) y) - imQ (G y) = imQ (μ (ς * t) y • v (ς * t) y - G y) from
      (map_sub imQCLM _ _).symm] at h2
  exact (h2.trans (norm_imQ_le_of_abs_le fun k =>
    (norm_le_pi_norm _ k).trans (hC t ht0 y hy))).trans ht

end SeibergWitten.VortexEnd
