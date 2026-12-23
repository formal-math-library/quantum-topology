/-
The projective connection in a rescaled coordinate.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.PoleSphere
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Connection

/-!
# The weight of the projective connection

The coordinate `a ξ`, for `a ≠ 0`, is Möbius related to `ξ`, so its series has no Schwarzian term:
the coefficient of degree `k` is divided by `a ^ (k + 2)`, as for a quadratic differential.

## Main results

* `QuantisationTheory.ProjectiveConnection.isNormalisedSecondKind_scaled`: the forms with one pole.
* `QuantisationTheory.ProjectiveConnection.exists_series_scaled`: the series of `a ξ`.
* `QuantisationTheory.ProjectiveConnection.series_scaled_coeff`: the only series of `a ξ`.
-/

open AlgebraicTopology BordismB FarTopology.ConformalBlocks Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace QuantisationTheory.ProjectiveConnection

variable {S : BordismB.ClosedOrientedManifold 2} (C : ComplexStructure S)
  {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)} {x : S.carrier}
  {ξ : OpenPartialHomeomorph S.carrier ℂ} {a : ℂ}

/-- The coordinate `a ξ`. -/
abbrev scaled (ξ : OpenPartialHomeomorph S.carrier ℂ) (ha : a ≠ 0) :
    OpenPartialHomeomorph S.carrier ℂ :=
  ξ ≫ₕ (Homeomorph.mulLeft₀ a ha).toOpenPartialHomeomorph

/-- A multiple of a holomorphic coordinate is one. -/
theorem scaled_mem_maximalAtlas (ha : a ≠ 0)
    (hξ : letI := C.chartedSpace; ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier) :
    letI := C.chartedSpace
    scaled ξ ha ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  refine FarTopology.PoleSphere.trans_mem_maximalAtlas hξ
    (differentiable_id.const_mul a).differentiableOn ?_
  exact ((differentiable_id.const_mul a⁻¹).differentiableOn).congr fun z _ => by simp

/-- The differential of `a ξ` is `a` times that of `ξ`. -/
theorem coordinateDifferential_scaled (ha : a ≠ 0)
    (hξ : letI := C.chartedSpace; ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier)
    {y : S.carrier}
    (hy : y ∈ ξ.source) (v : TangentSpace (𝓡 2) y) :
    coordinateDifferential (scaled ξ ha) y v = a * coordinateDifferential ξ y v := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  rw [coordinateDifferential_change C.hasRegularCharts hξ (scaled_mem_maximalAtlas C ha hξ) hy
    (show y ∈ (scaled ξ ha).source from ⟨hy, trivial⟩)]
  congr 1
  have hev : (⇑(ξ.symm ≫ₕ scaled ξ ha) : ℂ → ℂ) =ᶠ[𝓝 (ξ y)] fun z => a * z := by
    filter_upwards [ξ.open_target.mem_nhds (ξ.map_source hy)] with z hz
    simp [ξ.right_inv hz]
  rw [hev.deriv_eq, deriv_const_mul_id']

/-- Dividing the normalised form of order `m + 2` by `a ^ (m + 1)` gives that of `a ξ`. -/
theorem isNormalisedSecondKind_scaled (ha : a ≠ 0)
    (hξ : letI := C.chartedSpace; ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier) {m : ℕ}
    {η : CovectorField S.carrier} {c : LaurentSeries ℂ}
    (h : letI := C.chartedSpace; IsNormalisedSecondKind S L x ξ m η c) :
    letI := C.chartedSpace
    ∃ d, (∀ k, d.coeff k = c.coeff k / a ^ (k + (m + 2 : ℤ))) ∧
      IsNormalisedSecondKind S L x (scaled ξ ha) m ((a ^ (m + 1))⁻¹ • η) d := by
  let := C.chartedSpace
  obtain ⟨hol, hper, hpol, f, hf, hfη⟩ := h
  let d : LaurentSeries ℂ := HahnSeries.ofSuppBddBelow
    (fun k => c.coeff k / a ^ (k + (m + 2 : ℤ)))
    ⟨-((m : ℤ) + 2), fun k hk => le_of_not_gt fun hlt => hk (by
      simp [hpol k (by omega), show ¬ k = -2 + -(m : ℤ) by omega])⟩
  have hd : ∀ k, d.coeff k = c.coeff k / a ^ (k + (m + 2 : ℤ)) := fun k => rfl
  refine ⟨d, hd, hol.const_smul _, fun b hb γ hγ hγx => ?_, fun k hk => ?_,
    fun z => f (z / a) / a ^ (m + 2 : ℤ), ?_, fun y hy v => ?_⟩
  · exact (intervalIntegral.integral_const_mul _ _).trans
      ((congrArg _ (hper b hb γ hγ hγx)).trans (mul_zero _))
  · rw [hd, hpol k hk]
    split_ifs with e
    · simp [e]
    · simp
  · have ht : Tendsto (fun z : ℂ => z / a) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_id.div_const a).tendsto' 0 0 (zero_div a)).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z hz => div_ne_zero hz ha⟩
    filter_upwards [ht.eventually hf, self_mem_nhdsWithin] with z hz (hz0 : z ≠ 0)
    refine (hz.div_const (a ^ (m + 2 : ℤ))).congr_fun fun k => ?_
    rw [hd, div_zpow, zpow_add₀ ha]
    field_simp
  · have hyξ : y ∈ ξ.source \ {x} := ⟨hy.1.1, hy.2⟩
    show (a ^ (m + 1))⁻¹ * η y v = _
    rw [hfη y hyξ v, coordinateDifferential_scaled C ha hξ hyξ.1]
    simp only [show (scaled ξ ha y / a) = ξ y by simp [ha], zpow_add₀ ha, zpow_natCast,
      show a ^ (2 : ℤ) = a * a by rw [zpow_two], pow_succ]
    field_simp

/-- **The connection has weight two**: the coefficient of degree `k` in the coordinate `a ξ` is
that in `ξ` divided by `a ^ (k + 2)`. -/
theorem exists_series_scaled (ha : a ≠ 0) {s : LaurentSeries ℂ}
    (h : letI := C.chartedSpace; IsProjectiveConnectionSeries S L x ξ s) :
    letI := C.chartedSpace
    ∃ s', IsProjectiveConnectionSeries S L x (scaled ξ ha) s' ∧
      ∀ k, s'.coeff k = s.coeff k / a ^ (k + 2) := by
  let := C.chartedSpace
  obtain ⟨⟨hξ, hx, hξx⟩, η, c, hc, hneg, hs⟩ := h
  choose d hd hdn using fun m => isNormalisedSecondKind_scaled C ha hξ (hc m)
  let s' : LaurentSeries ℂ := HahnSeries.ofSuppBddBelow (fun k => s.coeff k / a ^ (k + 2))
    ⟨0, fun k hk => le_of_not_gt fun hlt => hk (by simp [hneg k hlt])⟩
  have hs' : ∀ k, s'.coeff k = s.coeff k / a ^ (k + 2) := fun k => rfl
  refine ⟨s', ⟨⟨scaled_mem_maximalAtlas C ha hξ, ⟨hx, trivial⟩, by simp [hξx]⟩, _, d, hdn,
    fun k hk => by simp [hs', hneg k hk], fun k => ?_⟩, hs'⟩
  rw [hs', hs k, mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hd m, show (k : ℤ) - m + (m + 2) = k + 2 by ring]
  ring

/-- **The series in `a ξ`**, for a Lagrangian subgroup, where it is the only one. -/
theorem series_scaled_coeff (hL : S.IsCupLagrangian L) (ha : a ≠ 0) {s t : LaurentSeries ℂ}
    (h : letI := C.chartedSpace; IsProjectiveConnectionSeries S L x ξ s)
    (ht : letI := C.chartedSpace; IsProjectiveConnectionSeries S L x (scaled ξ ha) t) (k : ℤ) :
    t.coeff k = s.coeff k / a ^ (k + 2) := by
  obtain ⟨s', hs', he⟩ := exists_series_scaled C ha h
  rw [isProjectiveConnectionSeries_unique C hL EventuallyEq.rfl ht hs', he]

end QuantisationTheory.ProjectiveConnection

end
