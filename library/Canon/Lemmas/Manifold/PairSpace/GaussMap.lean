/-
The Gauss map of the compactified space of pairs.
-/
import Canon.Lemmas.Manifold.PairSpace.Direction
import Canon.Lemmas.Manifold.PairSpace.Distinct
import Canon.Lemmas.Manifold.PairSpace.Lifts
import Canon.Lemmas.Manifold.PairSpace.Sections

/-!
# The Gauss map of the compactified space of pairs

On the boundary of the compactified space of pairs of distinct finite points a framing standard at
infinity gives the direction from the first to the second point: the limit of the directions as
pairs of distinct finite points tend to the boundary point.

## Main definitions

* `Manifold.PairSpace.gaussMap he τ`: this map to the unit sphere.

## Main results

* `Manifold.PairSpace.tendsto_gaussMap`, `.norm_gaussMap`: the limit exists and is a unit vector.
* `Manifold.PairPolar.IsStandard.liftsTo`: in polar coordinates it is the direction from which a
  propagator is pulled back.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

namespace PairSpace

/-- The **Gauss map** of the framing `τ`: at a boundary point of the compactified space of pairs,
the limit of the directions from the first to the second point, as pairs of distinct finite points
tend to it.  Its values elsewhere play no part. -/
def gaussMap (he : IsEndParametrisation o e) (τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (c : PairSpace he) : E₃ :=
  limUnder (𝓝[blowDown he ⁻¹' finitePairs e] c) fun c' =>
    NormedSpace.normalize (framedDifference e τ (blowDown he c) (blowDown he c'))

private theorem exists_tendsto (h : IsStandardAtInfinity o e r τ) {c : PairSpace h.1}
    (hc : blowDown h.1 c ∉ finitePairs e) :
    ∃ v : E₃, ‖v‖ = 1 ∧ Tendsto (fun c' => NormedSpace.normalize
      (framedDifference e τ (blowDown h.1 c) (blowDown h.1 c')))
      (𝓝[blowDown h.1 ⁻¹' finitePairs e] c) (𝓝 v) := by
  obtain ⟨P, _, _, p, hp, U, hU, hcU, σ, hσ, hσp⟩ := exists_hasSection τ h.1 h.2.1 hc
  have hreg := hp.isPolarMap h
  set φ := extChartAt pairModel c
  have hev : ∀ᶠ c' in 𝓝 c, φ c' ∈ U ∧ c' ∈ φ.source :=
    ((continuousAt_extChartAt c).eventually (hU.mem_nhds hcU)).and (extChartAt_source_mem_nhds c)
  have key : ∀ c', φ c' ∈ U → c' ∈ φ.source →
      σ (φ c') ∈ p.domain ∧ p.pair (σ (φ c')) = blowDown h.1 c' := fun c' h1 h2 => by
    have := hσp _ h1 (φ.map_source h2)
    rwa [φ.left_inv h2] at this
  obtain ⟨h1, h2⟩ := key c hcU (mem_extChartAt_source c)
  have hb : σ (φ c) ∈ p.boundary := by
    refine ⟨h1, ?_⟩
    by_contra hn
    push Not at hn
    refine hc (h2 ▸ (hreg.mem_iff _ h1).2 fun i => ?_)
    exact (hreg.depth_nonneg h1 i).lt_of_ne' (hn i)
  have ht : Tendsto (fun c' => σ (φ c')) (𝓝[blowDown h.1 ⁻¹' finitePairs e] c)
      (𝓝[{q | ∀ i, 0 < p.depth i q}] (σ (φ c))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(ContinuousAt.comp (g := σ) (f := φ)
      (hσ.continuousOn.continuousAt (hU.mem_nhds hcU))
      (continuousAt_extChartAt c)).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with c' hc' hf
    obtain ⟨h3, h4⟩ := key c' hc'.1 hc'.2
    exact (hreg.mem_iff _ h3).1 (h4.symm ▸ hf)
  obtain ⟨h3, h4⟩ := hp.hasDirectionAt h hb
  refine ⟨_, NormedSpace.norm_normalize h3, (h4.comp ht).congr' ?_⟩
  filter_upwards [nhdsWithin_le_nhds hev] with c' hc'
  rw [Function.comp_apply, h2, (key c' hc'.1 hc'.2).2]

/-- **The limit exists.** -/
theorem tendsto_gaussMap (h : IsStandardAtInfinity o e r τ) {c : PairSpace h.1}
    (hc : blowDown h.1 c ∉ finitePairs e) :
    Tendsto (fun c' => NormedSpace.normalize
      (framedDifference e τ (blowDown h.1 c) (blowDown h.1 c')))
      (𝓝[blowDown h.1 ⁻¹' finitePairs e] c) (𝓝 (gaussMap h.1 τ c)) :=
  let ⟨v, _, hv⟩ := exists_tendsto h hc
  tendsto_nhds_limUnder ⟨v, hv⟩

/-- The Gauss map is a map of the boundary to the unit sphere. -/
theorem norm_gaussMap (h : IsStandardAtInfinity o e r τ) {c : PairSpace h.1}
    (hc : blowDown h.1 c ∉ finitePairs e) : ‖gaussMap h.1 τ c‖ = 1 := by
  obtain ⟨v, h1, hv⟩ := exists_tendsto h hc
  have := mem_closure_iff_nhdsWithin_neBot.1 (dense_blowDown_preimage h.1 c)
  rw [tendsto_nhds_unique (tendsto_gaussMap h hc) hv, h1]

end PairSpace

/-- **The Gauss map in polar coordinates**: the standard polar coordinates lift to the compactified
space, and there the Gauss map is the direction from which a propagator is pulled back. -/
theorem PairPolar.IsStandard.liftsTo (h : IsStandardAtInfinity o e r τ) {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {p : PairPolar M P} (hp : p.IsStandard e r τ) :
    LiftsTo pairModel (PairSpace.blowDown h.1) (PairSpace.gaussMap h.1 τ) p.pair p.domain p.depth
      p.direction := by
  intro a ha _
  have hreg := hp.isPolarMap h
  obtain ⟨c, U, ν, hU, haU, hν, hνp⟩ := hp.exists_lift h.1 h.2.2.1 ha
  refine ⟨c, U, ν, hU, haU, hν, fun b hb => ⟨(hνp b hb).1, (hνp b hb).2, fun hb0 => ?_⟩⟩
  obtain ⟨h1, h2⟩ := hνp b hb
  set φ := extChartAt pairModel c
  have hc : PairSpace.blowDown h.1 (φ.symm (ν b)) ∉ finitePairs e := by
    rw [h2, hreg.mem_iff _ hb.2]
    obtain ⟨i, hi⟩ := hb0
    exact fun hpos => (hpos i).ne' hi
  set S := {q ∈ p.domain | ∀ i, 0 < p.depth i q}
  have : (𝓝[S] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hreg.subset_closure hb.2)
  have hUS : U ∩ p.domain ∈ 𝓝[S] b := by
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hb.1), self_mem_nhdsWithin] with x hx hxS
    exact ⟨hx, hxS.1⟩
  have ht : Tendsto (fun b' => φ.symm (ν b')) (𝓝[S] b)
      (𝓝[PairSpace.blowDown h.1 ⁻¹' finitePairs e] (φ.symm (ν b))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : ContinuousWithinAt (φ.symm ∘ ν) (U ∩ p.domain) b :=
        (continuousOn_extChartAt_symm c).comp hν.continuousOn (fun x hx => (hνp x hx).1) b hb
      exact h3.tendsto.mono_left (nhdsWithin_le_iff.2 hUS)
    · filter_upwards [hUS, self_mem_nhdsWithin] with x hx hxS
      show PairSpace.blowDown h.1 (φ.symm (ν x)) ∈ finitePairs e
      rw [(hνp x hx).2]
      exact (hreg.mem_iff _ hxS.1).2 hxS.2
  have h3 := (PairSpace.tendsto_gaussMap h hc).comp ht
  have h4 := (hp.hasDirectionAt h ⟨hb.2, hb0⟩).2.mono_left
    (nhdsWithin_mono b fun x (hx : x ∈ S) => hx.2)
  have h5 : PairSpace.gaussMap h.1 τ (φ.symm (ν b)) = NormedSpace.normalize (p.direction b) := by
    refine tendsto_nhds_unique h3 (h4.congr' ?_)
    filter_upwards [hUS] with x hx
    rw [Function.comp_apply, h2, (hνp x hx).2]
  rw [h5, NormedSpace.norm_smul_normalize]

end Manifold
