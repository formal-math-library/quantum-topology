/-
A side of a triangle crosses a curve which meets it once from one side of the curve to the other.
-/
import Canon.Lemmas.Skein.Cut.CrossingOpens
import Canon.Lemmas.Skein.Cut.SeamGlueMatched
import Canon.Lemmas.Surface.BandCrossing
import Canon.Lemmas.Surface.ClosedTriangulation
import Canon.Lemmas.Surface.NormalCurve.ClosedStripHomotopy
import Canon.Lemmas.Surface.NormalCurve.ParallelLoop

/-!
# A side of a triangle across a curve

Let a closed oriented surface `S` be triangulated by closed triangles, smoothly off the
vertices, and let `β` be a closed curve off the vertices which crosses the edges transversally
and is the centre line of a band `τ`.  If a closed side of a triangle, run from corner to
corner, meets `β` in one point only, then it passes there from one side of `β` to the other:
just before the point it lies in the part `τ (ℝ × (0, 1])` of the band and just after it in the
part `τ (ℝ × [-1/3, 0))`, or the other way round
(`Surface.IsSmoothClosedTriangulation.eventually_sideAt_mem_band`).
-/

open scoped Manifold ContDiff Topology
open Set TopologicalSpace Filter

namespace Surface

open IdealRealization AnnulusExtension

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {F E : Type*}
  {o : Manifold.Orientation (𝓡∂ 2) S} {V : Set S} {T : PuncturedIdealTriangulation S V F E}
  {U : TopologicalSpace.Opens S} {lam : IdealTriangulation U F E}

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] in
/-- A point of the edge of the side `k` of the face `g` is a point of that side. -/
theorem IdealTriangulation.exists_isSidePoint_of_mem_edgeSet {lam : IdealTriangulation S F E}
    {g : F} {k : Fin 3} {s : S} (hs : s ∈ lam.edgeSet (lam.side g k)) :
    ∃ u, lam.IsSidePoint g k u s := by
  obtain ⟨f', k', u, he, h⟩ := IdealTriangulation.mem_edgeSet_iff_isSidePoint.1 hs
  by_cases heq : (f', k') = (g, k)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ heq
    exact ⟨u, h⟩
  · exact ⟨1 - u, h.opposite heq he⟩

/-- **A side across a curve changes sides.**  Let `T` be a triangulation of the oriented surface
`S` by closed triangles, smooth off the vertices, `β` a closed curve off the vertices which
crosses the edges transversally, and `τ` a band with the centre line `β`.  If the closed side
`k` of the triangle `g`, parametrised by `sideAt k` from the corner `k` to the corner `k + 1`,
meets `β` only at the parameter `u₀`, in the point `β s₀`, then just before `u₀` it runs in the
part of the band above the centre line and just after `u₀` in the part below it, or the other
way round. -/
theorem IsSmoothClosedTriangulation.eventually_sideAt_mem_band
    (hST : IsSmoothClosedTriangulation o T lam) {β : ℝ → U} (hβ : lam.IsEdgeTransverse β)
    {τ : ℝ × ℝ → S} (hτ : Skein.IsBandFamily (𝓡∂ 2) fun _ : Fin 1 => τ)
    (hτβ : ∀ s, τ (s, 0) = (β s : S)) {g : F} {k : Fin 3} {s₀ u₀ : ℝ}
    (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) (x₀ : S)
    (h₀ : (β s₀ : S) = T.faceMapD x₀ g (sideAt k u₀))
    (hone : ∀ s, ∀ u ∈ Icc (0 : ℝ) 1, (β s : S) = T.faceMapD x₀ g (sideAt k u) → u = u₀) :
    ((∀ᶠ u in 𝓝[<] u₀, T.faceMapD x₀ g (sideAt k u) ∈ τ '' (univ ×ˢ Ioc 0 1)) ∧
      ∀ᶠ u in 𝓝[>] u₀, T.faceMapD x₀ g (sideAt k u) ∈ τ '' (univ ×ˢ Ico (-(1 / 3)) 0)) ∨
    ((∀ᶠ u in 𝓝[<] u₀, T.faceMapD x₀ g (sideAt k u) ∈ τ '' (univ ×ˢ Ico (-(1 / 3)) 0)) ∧
      ∀ᶠ u in 𝓝[>] u₀, T.faceMapD x₀ g (sideAt k u) ∈ τ '' (univ ×ˢ Ioc 0 1)) := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  -- the closed side, as a path
  have hwc : ContinuousOn (fun u => T.faceMapD x₀ g (sideAt k u)) (Icc (0 : ℝ) 1) := by
    refine T.continuousOn_faceMapD x₀ g (Continuous.continuousOn ?_)
      fun u hu => sideAt_mem_stdSimplex k hu.1 hu.2
    refine continuous_pi fun i => ?_
    unfold sideAt
    split_ifs <;> fun_prop
  -- the points of the open side
  have hwopen : ∀ u (h0 : 0 < u) (h1 : u < 1), T.faceMapD x₀ g (sideAt k u) =
      (lam.faceMap g ⟨sideAt k u, sideAt_mem k h0 h1⟩ : S) := fun u h0 h1 => by
    rw [hST.faceMap_eq, T.faceMapD_eq x₀ g (sideAt_mem_stdSimplex k h0.le h1.le)]
    rfl
  have hs₀ : β s₀ = lam.faceMap g ⟨sideAt k u₀, sideAt_mem k hu₀.1 hu₀.2⟩ :=
    Subtype.val_injective (h₀.trans (hwopen u₀ hu₀.1 hu₀.2))
  have hs₀e : β s₀ ∈ lam.edgeSet (lam.side g k) := by
    rw [hs₀]
    exact lam.faceMap_mem_edgeSet (sideAt_add_two k u₀)
  -- the edge is covered by the side
  have hc : (Subtype.val '' lam.edgeSet (lam.side g k) : Set S) ⊆
      (fun u => T.faceMapD x₀ g (sideAt k u)) '' Icc (0 : ℝ) 1 := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨u, hu⟩ := IdealTriangulation.exists_isSidePoint_of_mem_edgeSet hs
    obtain ⟨h0, h1⟩ := hu.pos_lt_one
    refine ⟨u, ⟨h0.le, h1.le⟩, ?_⟩
    change T.faceMapD x₀ g (sideAt k u) = (s : S)
    rw [hwopen u h0 h1]
    exact congrArg Subtype.val ((lam.isSidePoint_faceMap_sideAt g k h0 h1).eq hu)
  -- the curve crosses the edge
  have hcr : Skein.IsCrossingAtB (Subtype.val '' lam.edgeSet (lam.side g k) : Set S)
      (fun s => τ (s, 0)) s₀ := by
    rw [funext hτβ]
    exact ((hβ s₀ _ hs₀e).isCrossingAtB hs₀e).image_val
  obtain ⟨δ, hδ, -, q, hqc, hq0, hlift, d, hd, hsign⟩ :=
    exists_lift_of_isCrossingAtB_of_subset_image hE hτ hcr hu₀ hwc
      (by rw [hτβ]; exact h₀.symm) hc
      (fun u hu s hs => hone s u hu (by rw [← hτβ]; exact hs.symm))
  -- near `u₀` the lift is close to the centre line
  have hwin : Icc (u₀ - δ) (u₀ + δ) ∈ 𝓝 u₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hqc0 : ContinuousAt q u₀ := hqc.continuousAt hwin
  have hsmall : ∀ᶠ u in 𝓝 u₀, |(q u).2| < 1 / 3 := by
    have h1 : ContinuousAt (fun u => |(q u).2|) u₀ :=
      continuous_abs.continuousAt.comp (continuous_snd.continuousAt.comp hqc0)
    have h2 : |(q u₀).2| < 1 / 3 := by rw [hq0]; norm_num
    exact h1.eventually_lt continuousAt_const h2
  have hnear : ∀ᶠ u in 𝓝 u₀, u ∈ Icc (u₀ - δ) (u₀ + δ) ∧ |(q u).2| < 1 / 3 :=
    (eventually_of_mem hwin fun u hu => hu).and hsmall
  have hup : ∀ u, u ∈ Icc (u₀ - δ) (u₀ + δ) → |(q u).2| < 1 / 3 → 0 < (q u).2 →
      T.faceMapD x₀ g (sideAt k u) ∈ τ '' (univ ×ˢ Ioc 0 1) := fun u hu hs hpos =>
    ⟨q u, ⟨mem_univ _, hpos, by linarith [(abs_lt.1 hs).2]⟩, (hlift u hu).1.symm⟩
  have hdown : ∀ u, u ∈ Icc (u₀ - δ) (u₀ + δ) → |(q u).2| < 1 / 3 → (q u).2 < 0 →
      T.faceMapD x₀ g (sideAt k u) ∈ τ '' (univ ×ˢ Ico (-(1 / 3)) 0) := fun u hu hs hneg =>
    ⟨q u, ⟨mem_univ _, by linarith [(abs_lt.1 hs).1], hneg⟩, (hlift u hu).1.symm⟩
  have hlt : ∀ᶠ u in 𝓝[<] u₀, u ∈ Icc (u₀ - δ) (u₀ + δ) ∧ |(q u).2| < 1 / 3 ∧ u < u₀ :=
    ((hnear.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).mono
      fun u hu => ⟨hu.1.1, hu.1.2, hu.2⟩
  have hgt : ∀ᶠ u in 𝓝[>] u₀, u ∈ Icc (u₀ - δ) (u₀ + δ) ∧ |(q u).2| < 1 / 3 ∧ u₀ < u :=
    ((hnear.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).mono
      fun u hu => ⟨hu.1.1, hu.1.2, hu.2⟩
  rcases hd with rfl | rfl
  · -- below the centre line before `u₀`, above it after
    refine Or.inr ⟨hlt.mono fun u hu => hdown u hu.1 hu.2.1 ?_,
      hgt.mono fun u hu => hup u hu.1 hu.2.1 ?_⟩
    · have h := hsign u hu.1 hu.2.2.ne
      have h' : u - u₀ < 0 := by linarith [hu.2.2]
      nlinarith
    · have h := hsign u hu.1 hu.2.2.ne'
      have h' : 0 < u - u₀ := by linarith [hu.2.2]
      nlinarith
  · refine Or.inl ⟨hlt.mono fun u hu => hup u hu.1 hu.2.1 ?_,
      hgt.mono fun u hu => hdown u hu.1 hu.2.1 ?_⟩
    · have h := hsign u hu.1 hu.2.2.ne
      have h' : u - u₀ < 0 := by linarith [hu.2.2]
      nlinarith
    · have h := hsign u hu.1 hu.2.2.ne'
      have h' : 0 < u - u₀ := by linarith [hu.2.2]
      nlinarith

end Surface
