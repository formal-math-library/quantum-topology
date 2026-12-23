/-
The filling after surgery along bands in a set outside balls.
-/
import Canon.NormalSurfaces.Crushing.Proofs.BandSurgery
import Canon.NormalSurfaces.Crushing.Proofs.CoveringFamily

/-!
# Bands in a set outside balls

A part `X₀` of a space is carried onto the complement of open balls in a closed three-manifold,
its boundary `B₀` onto the spheres.  Bands in `X₀` with their ends on `B₀` give, by surgery along
the spheres through them, a closed three-manifold filled in from `X₀` without the middle halves of
the bands.  It is a union of spheres if the manifold was one, and conversely if the manifold has
potentials of order two, which it then inherits, like those of any other group.

## Main results

* `NormalSurfaces.exists_bandFilling`.
-/

open Set Metric Topology Canon

noncomputable section

namespace NormalSurfaces

variable {Z W J L : Type} [TopologicalSpace Z] [TopologicalSpace W]

/-- Bands in a set carried onto the complement of open balls, as banded balls. -/
theorem exists_bandedBalls {X₀ B₀ : Set Z} {i : Z → W} (hi : ContinuousOn i X₀) (hii : InjOn i X₀)
    {cap : J → EuclideanSpace ℝ (Fin 3) → W} (hcap : ∀ j, IsOpenEmbedding (cap j))
    (hdisj : ∀ j k, j ≠ k → Disjoint (cap j '' closedBall 0 1) (cap k '' closedBall 0 1))
    (hout : i '' X₀ = (⋃ j, cap j '' ball 0 1)ᶜ)
    (hsph : ∀ z ∈ X₀, i z ∈ ⋃ j, cap j '' sphere 0 1 ↔ z ∈ B₀)
    {band : L → EuclideanSpace ℝ (Fin 2) × ℝ × ℝ → Z}
    (hband : ∀ l, ContinuousOn (band l) stripDomain)
    (hmem : ∀ l, MapsTo (band l) stripDomain X₀)
    (hinj : ∀ l l', ∀ p ∈ stripDomain, ∀ p' ∈ stripDomain,
      band l p = band l' p' → l = l' ∧ p = p')
    (hend : ∀ l, ∀ p ∈ stripDomain, band l p ∈ B₀ ↔ |p.2.1| = 1) :
    ∃ D : BandedBalls W J L, D.band = (fun l p => i (band l p)) ∧ D.cap = cap ∧
      D.core = i '' (X₀ \ ⋃ l, band l '' (sphere 0 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1)) ∧
      D.core ∩ D.spheres =
        i '' ((X₀ \ ⋃ l, band l '' (sphere 0 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1)) ∩ B₀) := by
  let D : BandedBalls W J L :=
    { cap := cap
      band := fun l p => i (band l p)
      isOpenEmbedding_cap := hcap
      disjoint_cap := hdisj
      continuousOn_band := fun l => hi.comp (hband l) (hmem l)
      injOn_band := fun l p hp p' hp' h =>
        (hinj l l p hp p' hp' (hii (hmem l hp) (hmem l hp') h)).2
      disjoint_band := fun l m hlm => disjoint_left.2 <| by
        rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', h⟩
        exact hlm (hinj m l p' hp' p hp (hii (hmem m hp') (hmem l hp) h)).1.symm
      band_notMem_ball := fun l p hp j h =>
        hout.subset (mem_image_of_mem i (hmem l hp)) (mem_iUnion.2 ⟨j, h⟩)
      band_mem_sphere_iff := fun l p hp =>
        (mem_iUnion.symm.trans (hsph _ (hmem l hp))).trans (hend l p hp) }
  set M := ⋃ l, band l '' (sphere 0 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) with hMdef
  have hMX : M ⊆ X₀ := iUnion_subset fun l => (image_mono (prod_mono Subset.rfl
    (prod_mono Subset.rfl (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num)
      (by norm_num)))))).trans (hmem l).image_subset
  have hcore : D.core = i '' (X₀ \ M) := by
    rw [hii.image_sdiff_subset hMX, hout]
    simp only [BandedBalls.core, hMdef, image_iUnion, image_image, D]
  refine ⟨D, rfl, rfl, hcore, ?_⟩
  rw [hcore]
  ext y
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hs⟩
    exact ⟨z, ⟨hz, (hsph z hz.1).1 hs⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hzB⟩, rfl⟩
    exact ⟨mem_image_of_mem i hz, (hsph z hz.1).2 hzB⟩

/-- **The filling after surgery along the bands.**  The map `j` carries `X₀` without the middle
halves of the bands onto the core; the strips are the faces of the bands there and the horizontal
part is its boundary. -/
theorem exists_bandFilling [CompactSpace W] [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [Finite J] [Finite L]
    {X₀ B₀ : Set Z} {i : Z → W} (hi : ContinuousOn i X₀) (hii : InjOn i X₀)
    {cap : J → EuclideanSpace ℝ (Fin 3) → W} (hcap : ∀ j, IsOpenEmbedding (cap j))
    (hdisj : ∀ j k, j ≠ k → Disjoint (cap j '' closedBall 0 1) (cap k '' closedBall 0 1))
    (hout : i '' X₀ = (⋃ j, cap j '' ball 0 1)ᶜ)
    (hsph : ∀ z ∈ X₀, i z ∈ ⋃ j, cap j '' sphere 0 1 ↔ z ∈ B₀)
    {band : L → EuclideanSpace ℝ (Fin 2) × ℝ × ℝ → Z}
    (hband : ∀ l, ContinuousOn (band l) stripDomain)
    (hmem : ∀ l, MapsTo (band l) stripDomain X₀)
    (hinj : ∀ l l', ∀ p ∈ stripDomain, ∀ p' ∈ stripDomain,
      band l p = band l' p' → l = l' ∧ p = p')
    (hend : ∀ l, ∀ p ∈ stripDomain, band l p ∈ B₀ ↔ |p.2.1| = 1)
    {C₀ : Set Z} (hC₀ : C₀ = X₀ \ ⋃ l, band l '' (sphere 0 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ
      Ioo (-1 : ℝ) 1)) :
    ∃ (κ : Type) (_ : Finite κ) (V : Type) (_ : TopologicalSpace V) (_ : T2Space V),
      CompactSpace V ∧ TopManifold.IsClosedManifold 3 V ∧
      (IsSphereUnion W → IsSphereUnion V) ∧
      (HasPotentials (Multiplicative (ZMod 2)) W → IsSphereUnion V → IsSphereUnion W) ∧
      (∀ p : ℕ, HasPotentials (Multiplicative (ZMod p)) W →
        HasPotentials (Multiplicative (ZMod p)) V) ∧
      ∃ (F : Filling V (L × Bool) κ) (j : Z → V),
        (∀ k, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (F.region k) (F.rim k)) ∧
        ContinuousOn j C₀ ∧ InjOn j C₀ ∧ F.core = j '' C₀ ∧ F.horizontal = j '' (C₀ ∩ B₀) ∧
        (∀ l b, F.strip (l, b) =
          j '' (band l '' (sphere 0 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ {(faceLevel b : ℝ)}))) ∧
        ∀ l b e, F.circle (l, b) e =
          j '' (band l '' (sphere 0 1 ×ˢ {(faceLevel e : ℝ)} ×ˢ {(faceLevel b : ℝ)})) := by
  obtain ⟨D, hDband, -, hcore, hsp⟩ :=
    exists_bandedBalls hi hii hcap hdisj hout hsph hband hmem hinj hend
  rw [← hC₀] at hcore hsp
  obtain ⟨κ, hκ, S, V, _, hVc, hVT, hV2, hVl, hVM, s, hs⟩ := exists_bandSurgery D
  have : LocallyConnectedSpace W :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) W
  have hC : MapsTo i C₀ s.middlesᶜ := fun z hz =>
    S.core_subset s hs (hcore ▸ mem_image_of_mem i hz)
  have hCX : C₀ ⊆ X₀ := hC₀ ▸ sdiff_subset
  refine ⟨κ, hκ, V, inferInstance, hVT, hVc, hVM, fun h => (s.isSphereUnion_iff.1 h).1,
    fun hp hV => s.isSphereUnion_iff.2
      ⟨hV, fun l => hp.isSeparatingBicollar (s.isOpenEmbedding_c l)⟩,
    fun p hp => s.hasPotentials hp, S.filling s hs, s.map ∘ i,
    S.isBallPair_filling_region s hs,
    s.continuousOn_map.comp (hi.mono hCX) hC,
    s.injOn_map.comp (hii.mono hCX) hC, ?_, ?_, fun l b => ?_, fun l b e => ?_⟩
  · show s.map '' D.core = _
    rw [hcore, image_comp]
  · rw [S.filling_horizontal s hs, hsp, image_comp]
  · show D.strip s (l, b) = _
    simp only [BandedBalls.strip, hDband, image_image, Function.comp_apply]
  · rw [← image_comp]
    ext y
    constructor
    · rintro ⟨⟨z, rfl⟩, hy⟩
      have hz : ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        obtain ⟨w, hw, he⟩ := ((S.handle_inter_core s hs (l, b)).superset hy).2
        obtain rfl := s.injOn_map (S.core_subset s hs hw) (S.slab_face_notMem s hs _ _ _ z) he
        exact (S.slab_mem_spheres_iff (l, e) (z, faceLevel b)).1
          ((D.mem_openBalls_or_spheres (S.slab_mem_balls _ _)).resolve_left hw.1)
      refine ⟨((z : EuclideanSpace ℝ (Fin 2)), (faceLevel e : ℝ), (faceLevel b : ℝ)),
        ⟨mem_sphere_zero_iff_norm.2 hz, rfl, rfl⟩, ?_⟩
      show s.map (i (band l _)) = s.map (S.slab (l, e) (z, faceLevel b))
      rw [S.slab_rim (l, e) (z, faceLevel b) hz, hDband]
    · rintro ⟨⟨z, u, t⟩, ⟨hz, hu, ht⟩, rfl⟩
      obtain rfl : u = (faceLevel e : ℝ) := hu
      obtain rfl : t = (faceLevel b : ℝ) := ht
      have hz' : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
      refine ⟨⟨⟨z, mem_closedBall_zero_iff.2 hz'.le⟩, ?_⟩, ?_⟩
      · show s.map (S.slab (l, e) (_, faceLevel b)) = s.map (i (band l _))
        rw [S.slab_rim (l, e) (⟨z, mem_closedBall_zero_iff.2 hz'.le⟩, faceLevel b) hz', hDband]
      · show s.map (i (band l _)) ∈ D.strip s (l, b)
        refine mem_image_of_mem s.map ⟨(z, (faceLevel e : ℝ), (faceLevel b : ℝ)),
          ⟨hz, (faceLevel e).2, rfl⟩, ?_⟩
        rw [hDband]

end NormalSurfaces
