/-
The smooth part of a kernel on the diagonal as a limit.
-/
import Canon.Lemmas.Gauge.GraphForm
import Canon.Lemmas.StatementNotions.AxelrodSinger.PolarBoundary
import Canon.Lemmas.StatementNotions.AxelrodSinger.TotalKernel
import Canon.Manifold.Orientation.Prod
import Canon.StatementNotions.SmoothPartOnDiagonal

/-!
# The smooth part of a kernel on the diagonal as a limit

Let `ρ` be the smooth part on the diagonal of the kernel `L`.  On the pairs `(v, v)`, `(w, w)` of
vectors tangent to the diagonal the part of `L (x, y)` antisymmetric in the indices tends to that of
`ρ`, as `y` tends to `x` from any direction.

## Main results

* `StatementNotions.AxelrodSinger.polarPullback_horizontal`: the kernel in polar coordinates.
* `StatementNotions.AxelrodSinger.tendsto_antisymm_smoothPart`: the limit.
-/

open Set Filter Gauge Gauge.AxelrodSinger Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.AxelrodSinger

set_option maxSynthPendingDepth 3

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The derivative of the polar map. -/
theorem fderiv_polarMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (q a : V × ℝ × V) :
    fderiv ℝ Manifold.polarMap q a = (a.1, a.1 + (q.2.1 • a.2.2 + a.2.1 • q.2.2)) := by
  have h₁ : HasFDerivAt (fun q : V × ℝ × V => q.2.1) _ q :=
    ((ContinuousLinearMap.fst ℝ ℝ V).comp (ContinuousLinearMap.snd ℝ V (ℝ × V))).hasFDerivAt
  have h₂ : HasFDerivAt (fun q : V × ℝ × V => q.2.2) _ q :=
    ((ContinuousLinearMap.snd ℝ ℝ V).comp (ContinuousLinearMap.snd ℝ V (ℝ × V))).hasFDerivAt
  have h : HasFDerivAt Manifold.polarMap _ q :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_fst.add (h₁.smul h₂))
  rw [h.fderiv]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A two-form on pairs of points in polar coordinates at `x`, on vectors with constant direction
and distance: its value on vectors equal in the chart at `x`. -/
theorem polarPullback_horizontal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] V) {x y : M}
    (hy : y ∈ (extChartAt (𝓡 3) x).source) {r : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
    (hru : extChartAt (𝓡 3) x x + r • u = extChartAt (𝓡 3) x y) (v w : EuclideanSpace ℝ (Fin 3)) :
    Manifold.polarPullback x η (extChartAt (𝓡 3) x x, r, u) ![(v, 0, 0), (w, 0, 0)] =
      η (x, y) ![(v, tangentCoordChange (𝓡 3) x y y v), (w, tangentCoordChange (𝓡 3) x y y w)] := by
  have hp : Manifold.polarMap (extChartAt (𝓡 3) x x, r, u) =
      (extChartAt (𝓡 3) x x, extChartAt (𝓡 3) x y) := Prod.ext rfl hru
  have hxy : (extChartAt ((𝓡 3).prod (𝓡 3)) (x, x)).symm
      (extChartAt (𝓡 3) x x, extChartAt (𝓡 3) x y) = (x, y) := by
    rw [extChartAt_prod]
    exact Prod.ext (extChartAt_to_inv x) ((extChartAt (𝓡 3) x).left_inv hy)
  have hd : ∀ a : E₃, fderiv ℝ Manifold.polarMap (extChartAt (𝓡 3) x x, r, u) (a, 0, 0) = (a, a) :=
    fun a => by rw [fderiv_polarMap]; simp
  unfold Manifold.polarPullback Manifold.formInChartB
  rw [hp, hxy, tangentCoordChange_prod (p := (x, x)) (q := (x, y)) (z := (x, y))
    ⟨mem_extChartAt_source x, mem_extChartAt_source x⟩ ⟨hy, mem_extChartAt_source y⟩]
  refine congrArg (η (x, y)) (funext fun j => ?_)
  fin_cases j
  · exact (congrArg (ContinuousLinearMap.prodMap _ _) (hd v)).trans
      (Prod.ext (tangentCoordChange_self (v := v) (mem_extChartAt_source (I := 𝓡 3) x)) rfl)
  · exact (congrArg (ContinuousLinearMap.prodMap _ _) (hd w)).trans
      (Prod.ext (tangentCoordChange_self (v := w) (mem_extChartAt_source (I := 𝓡 3) x)) rfl)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

/-- **The antisymmetric part of the smooth part is a limit**: on vectors tangent to the diagonal the
part of the kernel antisymmetric in the indices tends to that of its smooth part. -/
theorem tendsto_antisymm_smoothPart (h : HasSmoothPartOnDiagonal Θ B L ρ)
    (hB : ∀ ξ ζ, B ξ ζ = B ζ ξ) {U : Set M} {s : M → P.E} (hs : IsParallelSection Θ U s) {x : M}
    (hx : x ∈ U) (v w : EuclideanSpace ℝ (Fin 3)) (ξ ζ : E) :
    Tendsto (fun y =>
        (L (s x) (s y) ![(v, tangentCoordChange (𝓡 3) x y y v),
            (w, tangentCoordChange (𝓡 3) x y y w)] ξ ζ -
          L (s x) (s y) ![(v, tangentCoordChange (𝓡 3) x y y v),
            (w, tangentCoordChange (𝓡 3) x y y w)] ζ ξ) / 2)
      (𝓝[≠] x) (𝓝 ((ρ (s x) ![v, w] ξ ζ - ρ (s x) ![v, w] ζ ξ) / 2)) := by
  obtain ⟨μ, -, h⟩ := h.2.2 x
  obtain ⟨-, F, hF, hpos, hface⟩ := h U s hs
  set e := extChartAt (𝓡 3) x
  set z₀ : E₃ := e x with hz₀
  let Δ : M → E₃ := fun y => e y - z₀
  have hsrc : ∀ᶠ y in 𝓝[≠] x, y ∈ e.source ∧ y ∈ U ∧ Δ y ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds (extChartAt_source_mem_nhds (I := 𝓡 3) x),
      nhdsWithin_le_nhds (hs.1.mem_nhds hx), self_mem_nhdsWithin] with y hy hyU hne
    exact ⟨hy, hyU, sub_ne_zero.2 fun h => hne (e.injOn hy (mem_extChartAt_source x) h)⟩
  have hΔ : Tendsto (fun y => ‖Δ y‖) (𝓝[≠] x) (𝓝 0) := by
    have h : Tendsto Δ (𝓝[≠] x) (𝓝 (z₀ - z₀)) :=
      ((continuousAt_extChartAt (I := 𝓡 3) x).sub continuousAt_const).tendsto.mono_left
        nhdsWithin_le_nhds
    rw [sub_self] at h
    simpa using h.norm
  -- the value in polar coordinates
  let V : Fin 2 → E₃ × ℝ × E₃ := ![(v, 0, 0), (w, 0, 0)]
  let S : Set (ℝ × E₃) := {a | (z₀, a.1, a.2) ∈ pairDomain x U}
  let Z : ℝ × E₃ → ℝ := fun a => (F (z₀, a.1, a.2) V ξ ζ - F (z₀, a.1, a.2) V ζ ξ) / 2
  have hZ : ContinuousOn Z S := by
    have hc : ContinuousOn (fun a : ℝ × E₃ => F (z₀, a.1, a.2) V) S :=
      (ContinuousAlternatingMap.apply ℝ _ _ V).continuous.comp_continuousOn
        (hF.continuousOn.comp (by fun_prop) fun a ha => ha)
    exact (((hc.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
      ((hc.clm_apply continuousOn_const).clm_apply continuousOn_const)).div_const 2
  have hzero : ∀ u : E₃, u ≠ 0 → (0, u) ∈ S ∧
      Z (0, u) = (ρ (s x) ![v, w] ξ ζ - ρ (s x) ![v, w] ζ ξ) / 2 := by
    intro u hu
    have hcp : Manifold.polarMap (z₀, (0 : ℝ), u) = (z₀, z₀) := by simp [Manifold.polarMap]
    have hq : (z₀, (0 : ℝ), u) ∈ pairDomain x U := by
      refine ⟨⟨mem_extChartAt_target x, ?_, le_rfl, hu⟩, ?_, ?_⟩
      · rw [hcp]; exact mem_extChartAt_target x
      · rw [hcp]; simpa [z₀, e] using hx
      · rw [hcp]; simpa [z₀, e] using hx
    refine ⟨hq, ?_⟩
    have hσ : Manifold.formInChartB (𝓡 3) x (fun x => ρ (s x)) z₀ ![v, w] = ρ (s x) ![v, w] :=
      formInChartB_self (fun x => ρ (s x)) x ![v, w]
    have h0 := hface _ _ hq (v, 0) (w, 0)
    show (F (z₀, 0, u) V ξ ζ - F (z₀, 0, u) V ζ ξ) / 2 = _
    rw [h0, h0, hσ, hB ζ ξ]
    ring
  have hpoint : ∀ᶠ y in 𝓝[≠] x, (‖Δ y‖, ‖Δ y‖⁻¹ • Δ y) ∈ S ∧ Z (‖Δ y‖, ‖Δ y‖⁻¹ • Δ y) =
      (L (s x) (s y) ![(v, tangentCoordChange (𝓡 3) x y y v),
            (w, tangentCoordChange (𝓡 3) x y y w)] ξ ζ -
          L (s x) (s y) ![(v, tangentCoordChange (𝓡 3) x y y v),
            (w, tangentCoordChange (𝓡 3) x y y w)] ζ ξ) / 2 := by
    filter_upwards [hsrc] with y hy
    obtain ⟨hye, hyU, hne⟩ := hy
    have hru : e x + ‖Δ y‖ • ‖Δ y‖⁻¹ • Δ y = e y := by
      rw [smul_inv_smul₀ (norm_ne_zero_iff.2 hne)]
      exact add_sub_cancel _ _
    have hcp : Manifold.polarMap (z₀, ‖Δ y‖, ‖Δ y‖⁻¹ • Δ y) = (z₀, e y) := Prod.ext rfl hru
    have hq : (z₀, ‖Δ y‖, ‖Δ y‖⁻¹ • Δ y) ∈ pairDomain x U := by
      refine ⟨⟨mem_extChartAt_target x, ?_, norm_nonneg _,
        smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hne)) hne⟩, ?_, ?_⟩
      · rw [hcp]; exact e.map_source hye
      · rw [hcp]; simpa [z₀, e] using hx
      · rw [hcp]
        exact (e.left_inv hye).symm ▸ hyU
    refine ⟨hq, ?_⟩
    show (F (z₀, ‖Δ y‖, ‖Δ y‖⁻¹ • Δ y) V ξ ζ - F (z₀, ‖Δ y‖, ‖Δ y‖⁻¹ • Δ y) V ζ ξ) / 2 = _
    rw [hpos _ hq (norm_pos_iff.2 hne), polarPullback_horizontal _ hye hru]
    rfl
  refine Tendsto.congr' (hpoint.mono fun y h => h.2)
    ((tendsto_iff_ultrafilter _ _ _).2 fun 𝒰 h𝒰 => ?_)
  obtain ⟨u, hu, hlim⟩ := (isCompact_sphere (0 : E₃) 1).ultrafilter_le_nhds
    (𝒰.map fun y => ‖Δ y‖⁻¹ • Δ y) (le_principal_iff.2 (h𝒰 (hsrc.mono fun y hy =>
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hy.2.2))))
  obtain ⟨huS, huZ⟩ := hzero u fun h => by simp [h] at hu
  rw [← huZ]
  exact (hZ (0, u) huS).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨(hΔ.mono_left h𝒰).prodMk_nhds hlim, h𝒰 (hpoint.mono fun y h => h.1)⟩)

end StatementNotions.AxelrodSinger

end
