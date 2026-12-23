/-
Diffeomorphisms of opened surfaces, read on the surfaces with corners.
-/
import Canon.Lemmas.OpenClosedTFT.Smoothing.Orientation

/-!
# From the opened surfaces back to the surfaces with corners

A diffeomorphism between two opened surfaces which carries each half plane chart to the
corresponding one near the segment `[-1, 1]` of the edge is, on the same spaces, a diffeomorphism
of the surfaces with corners which carries each collar to the corresponding one near its bottom.

## Main results

* `OpenClosedTFT.CornerOpenings.exists_lift`: the diffeomorphism of the surfaces with corners.
-/

open Set Filter Function Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace OpenClosedTFT


/-- The segment `[-1, 1]` of the edge of the half plane. -/
def planeSegment : Set (EuclideanHalfSpace 2) :=
  {y | (planeCoord y).im = 0 ∧ |(planeCoord y).re| ≤ 1}

/-- The opening carries the bottom of the collar onto the segment. -/
theorem stripHomeomorph_mem_planeSegment (s : Icc (0 : ℝ) 1) :
    stripHomeomorph (halfLineMk 0, s) ∈ planeSegment := by
  have h0 : stripCoord (halfLineMk 0, s) = (s.1 : ℂ) :=
    Complex.ext rfl (halfLineCoord_mk_of_nonneg le_rfl)
  have h : planeCoord (stripHomeomorph (halfLineMk 0, s)) =
      openCorners (stripCoord (halfLineMk 0, s)) :=
    planeCoord_planePoint (mapsTo_openCorners (stripCoord_mem _))
  refine ⟨?_, ?_⟩ <;> rw [h, h0]
  · simp [openCorners_im]
  · simpa [openCorners_re] using Real.abs_cos_le_one _

/-- The corners of the collar lie on its bottom. -/
theorem exists_eq_bottom_of_mem_stripCorners {p : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1}
    (hp : p ∈ stripCorners) : p = (halfLineMk 0, p.2) := by
  refine Prod.ext (halfLine_ext ?_) rfl
  rw [halfLineCoord_mk_of_nonneg le_rfl]
  rcases hp with h | h <;> exact congrArg Complex.im h

/-- Every point of the collar is a limit of points which are no corners. -/
theorem mem_closure_compl_stripCorners (p : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1) :
    p ∈ closure stripCornersᶜ := by
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
    (f := fun t => (halfLineMk (halfLineCoord p.1 + t), p.2)) ?_ ?_
  · have h : Continuous fun t : ℝ => (halfLineMk (halfLineCoord p.1 + t), p.2) :=
      (continuous_halfLineMk.comp (continuous_const.add continuous_id)).prodMk continuous_const
    have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [halfLineMk_coord] using this
  · filter_upwards [self_mem_nhdsWithin] with t ht hc
    have h := congrArg (fun q : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1 => halfLineCoord q.1)
      (exists_eq_bottom_of_mem_stripCorners hc)
    simp only at h
    rw [halfLineCoord_mk_of_nonneg le_rfl,
      halfLineCoord_mk_of_nonneg (add_nonneg (halfLineCoord_nonneg _) (le_of_lt ht))] at h
    linarith [halfLineCoord_nonneg p.1, mem_Ioi.1 ht]

namespace CornerOpenings

universe u v

variable {W : Type u} [TopologicalSpace W] [ChartedSpace QuarterSpace W]
  {W' : Type v} [TopologicalSpace W'] [ChartedSpace QuarterSpace W']
  {ι : Type*} [Finite ι] [T1Space W] [T1Space W'] [IsManifold Manifold.quarterPlane ∞ W]
      [IsManifold Manifold.quarterPlane ∞ W']
  (C : CornerOpenings W ι) (C' : CornerOpenings W' ι)

/-- At regular points the identity from the opened surface is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_ofOpened {z : W} (hz : z ∈ C.regular) :
    IsLocalDiffeomorphAt (𝓡∂ 2) Manifold.quarterPlane ∞ C.ofOpened (C.toOpened z) := by
  have h := C.isLocalDiffeomorphAt_toOpened hz
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h.localInverse_isLocalDiffeomorphAt ?_
  filter_upwards [h.localInverse_eventuallyEq_right] with y hy
  exact hy

/-- **The lift of a diffeomorphism of opened surfaces.** -/
theorem exists_lift {o : Manifold.Orientation Manifold.quarterPlane W} {o' :
    Manifold.Orientation Manifold.quarterPlane W'}
    {oC : Manifold.Orientation (𝓡∂ 2) C.Opened} {oC' : Manifold.Orientation (𝓡∂ 2) C'.Opened}
    (hoC : ∀ z, z ∈ C.regular → o.PreservesAt oC C.toOpened z)
    (hoC' : ∀ z, z ∈ C'.regular → o'.PreservesAt oC' C'.toOpened z)
    (Φ : C.Opened ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ C'.Opened) (hΦ : oC.Preserves oC' Φ)
    (he : ∀ i, ∀ᶠ y in 𝓝ˢ planeSegment, Φ (C.opened i y) = C'.opened i y) :
    ∃ ψ : W ≃ₘ^∞⟮Manifold.quarterPlane, Manifold.quarterPlane⟯ W', (∀ z, ψ z = C'.ofOpened (Φ
        (C.toOpened z))) ∧
      o.Preserves o' ψ ∧
      ∀ i (s : Icc (0 : ℝ) 1), ∀ᶠ q in 𝓝 ((halfLineMk 0, s) :
        EuclideanHalfSpace 1 × Icc (0 : ℝ) 1), ψ (C.collar i q) = C'.collar i q := by
  let f : W → W' := fun z => C'.ofOpened (Φ (C.toOpened z))
  have hev : ∀ i (s : Icc (0 : ℝ) 1), ∀ᶠ q in 𝓝 ((halfLineMk 0, s) :
      EuclideanHalfSpace 1 × Icc (0 : ℝ) 1), f (C.collar i q) = C'.collar i q := by
    intro i s
    have h := ((he i).filter_mono (nhds_le_nhdsSet (stripHomeomorph_mem_planeSegment s)))
    filter_upwards [stripHomeomorph.continuous.continuousAt.eventually h] with q hq
    rw [C.opened_stripHomeomorph, C'.opened_stripHomeomorph] at hq
    exact hq
  have hcorner : ∀ i, ∀ p ∈ stripCorners, f (C.collar i p) = C'.collar i p := by
    intro i p hp
    rw [exists_eq_bottom_of_mem_stripCorners hp]
    exact (hev i p.2).self_of_nhds
  have hreg : ∀ z ∈ C.regular, f z ∈ C'.regular := by
    intro z hz hmem
    obtain ⟨i, p, hp, hpz⟩ := mem_iUnion.1 hmem
    rw [← hcorner i p hp] at hpz
    have hinj : C.toOpened (C.collar i p) = C.toOpened z := Φ.injective hpz
    exact hz (mem_iUnion.2 ⟨i, p, hp, hinj⟩)
  have hld : IsLocalDiffeomorph Manifold.quarterPlane Manifold.quarterPlane ∞ f := by
    intro z
    by_cases hz : z ∈ C.regular
    · exact ((C.isLocalDiffeomorphAt_toOpened hz).comp (K := 𝓡∂ 2) (P := C'.Opened)
        (Φ.isLocalDiffeomorph _)).comp (K := Manifold.quarterPlane) (P := W')
        (C'.isLocalDiffeomorphAt_ofOpened (hreg z hz))
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 (not_not.1 hz)
      refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
        (C.isLocalDiffeomorph_collar i p) (C'.isLocalDiffeomorph_collar i p) ?_
      rw [exists_eq_bottom_of_mem_stripCorners hp]
      exact hev i p.2
  have hbij : Bijective f := Φ.bijective
  let ψ := hld.diffeomorphOfBijective hbij
  have hψ : ∀ z, ψ z = f z := fun z => rfl
  refine ⟨ψ, hψ, fun z => ?_, fun i s => (hev i s).mono fun q hq => (hψ _).trans hq⟩
  have hregp : ∀ z ∈ C.regular, o.PreservesAt o' f z := by
    intro z hz
    have h1 := hoC z hz
    have h2 : oC.PreservesAt oC' Φ (C.toOpened z) := hΦ _
    have h3 : oC'.PreservesAt o' C'.ofOpened (Φ (C.toOpened z)) := by
      have hd := C'.isLocalDiffeomorphAt_toOpened (hreg z hz)
      refine Manifold.Orientation.PreservesAt.of_comp_right (j := C'.toOpened)
        (hoC' _ (hreg z hz)) (o'.preservesAt_id _) ?_ (hd.contMDiffAt.mdifferentiableAt (by simp))
      exact (C'.isLocalDiffeomorphAt_ofOpened (hreg z hz)).contMDiffAt.mdifferentiableAt (by simp)
    have d1 := (C.isLocalDiffeomorphAt_toOpened hz).contMDiffAt.mdifferentiableAt (by simp)
    have d2 : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) Φ (C.toOpened z) :=
      Φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have d3 := (C'.isLocalDiffeomorphAt_ofOpened (hreg z hz)).contMDiffAt.mdifferentiableAt
      (n := ∞) (by simp)
    exact Manifold.Orientation.PreservesAt.comp (f := Φ ∘ C.toOpened) h3 (h2.comp h1 d2 d1) d3
      (d2.comp z d1)
  have hclo : z ∈ closure C.regular := by
    by_cases hz : z ∈ C.regular
    · exact subset_closure hz
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 (not_not.1 hz)
      have : (𝓝[stripCornersᶜ] p).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_compl_stripCorners p)
      refine mem_closure_of_tendsto (b := 𝓝[stripCornersᶜ] p)
        ((C.isOpenEmbedding_collar i).continuous.continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with q hq hmem
      obtain ⟨j, r, hr, hrq⟩ := mem_iUnion.1 hmem
      by_cases hji : j = i
      · subst hji
        exact hq (C.injective_collar j hrq ▸ hr)
      · exact Set.disjoint_left.1 (C.disjoint_range hji) ⟨r, hrq⟩ ⟨q, rfl⟩
  exact Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    (hld z) (closure_mono (fun w hw => hregp w hw) hclo)

end CornerOpenings

end OpenClosedTFT
