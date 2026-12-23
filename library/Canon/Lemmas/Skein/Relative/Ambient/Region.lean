/-
Isotopy of relative framed links in a region is ambient isotopy.
-/
import Canon.Lemmas.Skein.Relative.Ambient.Isotopy
import Canon.Lemmas.Skein.Relative.Ambient.RegionLift

/-!
# Isotopy of relative framed links in a region is ambient isotopy

Let `N` be a closed region of a manifold, such as a cylinder over a disc in `ℝ³` or a manifold
whose boundary has edges, and suppose that the framed points lie where the boundary of `N` is
smooth.  Two relative framed links of `N` are isotopic (`Skein.RelIsotopic`) exactly when an ambient
isotopy of `N` which fixes every point of its boundary carries one to the other.

The links lie in the part of `N` with smooth boundary, which is a manifold with boundary, and there
an isotopy of links is induced by an ambient isotopy with compact support.  This extends to `N` by
the identity.

## Main definitions

* `Skein.IsRegionIsotopy I N Φ`: ambient isotopies of a region which fix its boundary.

## Main results

* `Skein.IsRegionIsotopy.relBandIsotopic_image`: ambient isotopies induce isotopies of bands.
* `Skein.relIsotopic_iff_exists_isRegionIsotopy`: isotopy is ambient isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Manifold

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {N : Set W}
  {Φ Ψ : ℝ → W → W}

/-- The maps `Φ u` form an *ambient isotopy* of the region `N` *which fixes its boundary*: they are
diffeomorphisms of `N` which depend smoothly on `u` and the point together, `Φ 0` is the identity,
and all of them fix the boundary points of `N`.  Only the values on `N` matter. -/
structure IsRegionIsotopy (I : ModelWithCorners ℝ E H) (N : Set W) (Φ : ℝ → W → W) : Prop where
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × W => Φ z.1 z.2) (univ ×ˢ N)
  mapsTo : ∀ u, MapsTo (Φ u) N N
  exists_inverse : ∀ u, ∃ g : W → W, ContMDiffOn I I ∞ g N ∧ MapsTo g N N ∧ InvOn g (Φ u) N N
  zero : ∀ x ∈ N, Φ 0 x = x
  fixed : ∀ u, ∀ x ∈ N ∩ regionBoundary I N, Φ u x = x

namespace IsRegionIsotopy

theorem refl : IsRegionIsotopy I N fun _ x => x where
  contMDiffOn := contMDiff_snd.contMDiffOn
  mapsTo _ := mapsTo_id N
  exists_inverse _ := ⟨id, contMDiff_id.contMDiffOn, mapsTo_id N, invOn_id N⟩
  zero _ _ := rfl
  fixed _ _ _ := rfl

/-- Two ambient isotopies one after the other. -/
theorem trans (h : IsRegionIsotopy I N Φ) (h' : IsRegionIsotopy I N Ψ) :
    IsRegionIsotopy I N fun u x => Ψ u (Φ u x) where
  contMDiffOn := h'.contMDiffOn.comp (contMDiff_fst.contMDiffOn.prodMk h.contMDiffOn)
    fun z hz => ⟨mem_univ _, h.mapsTo z.1 hz.2⟩
  mapsTo u := (h'.mapsTo u).comp (h.mapsTo u)
  exists_inverse u := by
    obtain ⟨g, hg, hgN, hgi⟩ := h.exists_inverse u
    obtain ⟨g', hg', hgN', hgi'⟩ := h'.exists_inverse u
    exact ⟨g ∘ g', hg.comp hg' hgN', hgN.comp hgN', hgi.comp hgi' (h.mapsTo u) hgN'⟩
  zero x hx := by rw [h.zero x hx, h'.zero x hx]
  fixed u x hx := by rw [h.fixed u x hx, h'.fixed u x hx]

/-- An ambient isotopy run backwards carries the images of its last map back. -/
theorem exists_symm (h : IsRegionIsotopy I N Φ) :
    ∃ Ψ : ℝ → W → W, IsRegionIsotopy I N Ψ ∧ ∀ x ∈ N, Ψ 1 (Φ 1 x) = x := by
  obtain ⟨g, hg, hgN, hgi⟩ := h.exists_inverse 1
  have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun z : ℝ × W => ((1 : ℝ) - z.1, g z.2)) (univ ×ˢ N) :=
    (contMDiff_const.sub contMDiff_fst).contMDiffOn.prodMk
      (hg.comp contMDiff_snd.contMDiffOn fun z hz => hz.2)
  refine ⟨fun u x => Φ (1 - u) (g x), ⟨h.contMDiffOn.comp hs fun z hz => ⟨mem_univ _, hgN hz.2⟩,
    fun u => (h.mapsTo _).comp hgN, fun u => ?_, fun x hx => ?_, fun u x hx => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨g', hg', hgN', hgi'⟩ := h.exists_inverse (1 - u)
    exact ⟨Φ 1 ∘ g', ((h.contMDiffOn.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      fun x hx => ⟨mem_univ _, hx⟩ : ContMDiffOn I I ∞ (Φ 1) N)).comp hg' hgN',
      (h.mapsTo 1).comp hgN', hgi.symm.comp hgi' hgN hgN'⟩
  · rw [sub_zero, hgi.2 hx]
  · rw [show g x = x by
      have := hgi.1 hx.1
      rwa [h.fixed 1 x hx] at this, h.fixed _ x hx]
  · simp only [sub_self, hgi.1 hx, h.zero x hx]

variable [T2Space W] [IsManifold I ∞ W] {k : ℕ} {ξ : Fin k → ℝ → W}

/-- **Ambient isotopies of a region which fix its boundary induce isotopies of bands.** -/
theorem relBandIsotopic_image (h : IsRegionIsotopy I N Φ) (hN : IsClosed N) {L : Set W}
    (hL : IsRelLink I N ξ L) : RelBandIsotopic I N ξ L (Φ 1 '' L) := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := hL
  obtain ⟨δ, -, hq⟩ := hp.1
  obtain ⟨η, hη, hroom⟩ := exists_room_interior (b := fun _ => b) (a := fun _ => a)
    (fun i => (hq.1.1 i).continuous.comp continuous_snd) fun _ _ => hp
  have hbN : ∀ i (p : ℝ × ℝ), b i (p.1, closedClamp η p.2) ∈ N := fun i p =>
    interior_subset (hroom 0 ⟨le_rfl, zero_le_one⟩ i p).1
  have haN : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j q ∈ N := fun j q hq' =>
    (hq.2.2.2.2.2.2.1 j q hq').1
  have hbs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ =>
      Φ q.1 (b i (q.2.1, closedClamp η q.2.2)) := fun i =>
    h.contMDiffOn.comp_contMDiff ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff.prodMk
      (((hp.clamp hη).1.choose_spec.2.1.1 i).comp
        (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff)) fun q => ⟨mem_univ _, hbN i q.2⟩
  have has : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => Φ q.1 (a j q.2))
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) := fun j =>
    h.contMDiffOn.comp ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff.contMDiffOn.prodMk
      ((hq.2.2.1 j).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff.contMDiffOn
        fun q hq => hq.2)) fun q hq => ⟨mem_univ _, haN j _ hq.2⟩
  have hcl : regionBoundary I N ⊆ N := union_subset hN.frontier_subset inter_subset_left
  have himg : ∀ u, bandSet (fun i (p : ℝ × ℝ) => Φ u (b i (p.1, closedClamp η p.2))) ∪
      arcSet (fun j p => Φ u (a j p)) = Φ u '' (bandSet b ∪ arcSet a) := fun u => by
    rw [image_union, ← bandSet_clamp b hη, ← bandSet_comp, ← arcSet_map]
  refine ⟨n, m, fun u i p => Φ u (b i (p.1, closedClamp η p.2)), fun u j p => Φ u (a j p), hbs, has,
    fun u _ => ?_, ?_, (himg 1).symm⟩
  · obtain ⟨g, hg, -, hgi⟩ := h.exists_inverse u
    have hfix : ∀ x ∈ regionBoundary I N, g x = x := fun x hx => by
      have := hgi.1 (hcl hx)
      rwa [h.fixed u x ⟨hcl hx, hx⟩] at this
    refine (hp.clamp hη).of_comp hg hgi.2.injOn subset_rfl hcl (fun x hx => ⟨fun hb => ?_,
      fun hb => ?_⟩) (fun i t _ x hx e => (hfix x hx).symm.trans e)
      (fun i => (hbs i).comp (contDiff_const.prodMk contDiff_id).contMDiff)
      (fun j => (has j).comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
        fun q hq => ⟨mem_univ _, hq⟩) (fun i p => ⟨h.mapsTo u (hbN i p), hgi.1 (hbN i p)⟩)
      fun j q hq => ⟨h.mapsTo u (haN j q hq), hgi.1 (haN j q hq)⟩
    · rwa [hfix x hb]
    · rwa [← hgi.2 hx, h.fixed u _ ⟨hcl hb, hb⟩]
  · rw [himg 0, image_congr fun x hx => h.zero x (hq.subset hx), image_id']

end IsRegionIsotopy

section Extension

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [T2Space W]
  {ι : M → W}

/-- **Extension by the identity.**  An ambient isotopy with compact support of an open part of a
region, fixing the boundary of this part, is the restriction of one of the region. -/
theorem IsotopyCarriesFixing.exists_isRegionIsotopy [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold I ∞ W] [IsManifold J ∞ M] (hι : IsRegionPart J I N ι)
    (hd : finrank ℝ F = finrank ℝ E) {α : Type*} {A : Set α} {f f' : α → M}
    (h : IsotopyCarriesFixing J (J.boundary M) A f f') :
    ∃ Φ : ℝ → W → W, IsRegionIsotopy I N Φ ∧ ∀ x ∈ A, Φ 1 (ι (f x)) = ι (f' x) := by
  obtain ⟨Φ, h1, h0, ⟨K, hK, hKΦ⟩, hbd, hA⟩ := h
  let X : ((ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod J, 𝓘(ℝ, ℝ).prod J⟯ (ℝ × M)) → ℝ → W → W := fun Θ u =>
    extend ι (fun x => ι (Θ (u, x)).2) id
  have hX : ∀ Θ u x, X Θ u (ι x) = ι (Θ (u, x)).2 := fun Θ u x => hι.injective.extend_apply _ _ x
  have hX' : ∀ Θ u, ∀ y ∉ range ι, X Θ u y = y := fun Θ u y hy => extend_apply' _ _ _ hy
  have hXN : ∀ Θ u, MapsTo (X Θ u) N N := fun Θ u y hy => by
    by_cases hyr : y ∈ range ι
    · obtain ⟨x, rfl⟩ := hyr
      exact hX Θ u x ▸ hι.mem _
    · rwa [hX' Θ u y hyr]
  -- smoothness
  have hXs : ∀ Θ, (∀ t, ∀ x ∉ K, Θ (t, x) = (t, x)) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × W => X Θ z.1 z.2) (univ ×ˢ N) := by
    rintro Θ hΘ ⟨u, y⟩ ⟨-, hy⟩
    by_cases hyr : y ∈ range ι
    · obtain ⟨x, rfl⟩ := hyr
      have : Nonempty M := ⟨x⟩
      have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
          (fun z : ℝ × W => ι (Θ (z.1, invFun ι z.2)).2) (univ ×ˢ range ι) :=
        (hι.contMDiff.comp (contMDiff_snd.comp Θ.contMDiff)).comp_contMDiffOn
          (contMDiff_fst.contMDiffOn.prodMk (hι.contMDiffOn_invFun.comp contMDiff_snd.contMDiffOn
            fun z hz => hz.2))
      refine ((h3.congr ?_) (u, ι x) ⟨mem_univ _, mem_range_self x⟩).mono_of_mem_nhdsWithin
        (nhdsWithin_prod Filter.univ_mem (hι.range_mem x))
      rintro ⟨t, _⟩ ⟨-, x', rfl⟩
      simp only [hX, leftInverse_invFun hι.injective x']
    · refine contMDiffWithinAt_snd.congr_of_eventuallyEq ?_ (hX' Θ u y hyr)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (((hK.image
        hι.contMDiff.continuous).isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
          (show (u, y) ∈ Prod.snd ⁻¹' (ι '' K)ᶜ from fun hy => hyr (image_subset_range _ _ hy)))]
        with z hz
      by_cases hzr : z.2 ∈ range ι
      · obtain ⟨x, hx⟩ := hzr
        rw [← hx, hX, hΘ _ x fun hxK => hz ⟨x, hxK, hx⟩]
      · exact hX' Θ z.1 z.2 hzr
  have hXi : ∀ Θ Θ', (∀ p, (Θ p).1 = p.1) → (∀ p, Θ' (Θ p) = p) → ∀ u y,
      X Θ' u (X Θ u y) = y := fun Θ Θ' hΘ hi u y => by
    by_cases hyr : y ∈ range ι
    · obtain ⟨x, rfl⟩ := hyr
      rw [hX, hX, show (u, (Θ (u, x)).2) = Θ (u, x) from Prod.ext (hΘ (u, x)).symm rfl, hi]
    · rw [hX' Θ u y hyr, hX' Θ' u y hyr]
  have h1' : ∀ p, (Φ.symm p).1 = p.1 := fun p => by
    have := h1 (Φ.symm p)
    rw [Φ.apply_symm_apply] at this
    exact this.symm
  have hKΦ' : ∀ t, ∀ x ∉ K, Φ.symm (t, x) = (t, x) := fun t x hx => by
    rw [← hKΦ t x hx, Φ.symm_apply_apply, hKΦ t x hx]
  refine ⟨X Φ, ⟨hXs Φ hKΦ, hXN Φ, fun u => ⟨X Φ.symm u, (hXs Φ.symm hKΦ').comp
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun x hx => ⟨mem_univ _, hx⟩, hXN _ u,
    fun y _ => hXi Φ Φ.symm h1 Φ.symm_apply_apply u y,
    fun y _ => hXi Φ.symm Φ h1' Φ.apply_symm_apply u y⟩, fun y _ => ?_, fun u y hy => ?_⟩,
    fun x hx => by rw [hX, hA x hx]⟩ <;>
  by_cases hyr : y ∈ range ι
  · obtain ⟨x, rfl⟩ := hyr
    rw [hX, h0]
  · exact hX' Φ 0 y hyr
  · obtain ⟨x, rfl⟩ := hyr
    rw [hX, hbd u x (by simpa [regionBoundary] using (hι.mem_regionBoundary_iff hd).1 hy.2)]
  · exact hX' Φ u y hyr

end Extension

section Iff

variable [T2Space W] [IsManifold I ∞ W] {k n : ℕ} [NeZero n] {ξ : Fin k → ℝ → W}

/-- **An isotopy of bands is induced by an ambient isotopy of the region**, if the framed points lie
where its boundary is smooth. -/
theorem RelBandIsotopic.exists_isRegionIsotopy (hE : finrank ℝ E = n)
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ N ∧ ∃ c : RegionChart (𝓡∂ n) I N, ξ i t ∈ c.source)
    {L L' : Set W} (h : RelBandIsotopic I N ξ L L') :
    ∃ Φ : ℝ → W → W, IsRegionIsotopy I N Φ ∧ Φ 1 '' L = L' := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (hE ▸ NeZero.pos n)
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ E := by simp [hE]
  obtain ⟨n', m, b, a, hb, ha, hp, rfl, rfl⟩ := h
  obtain ⟨M, _, _, _, _, ι, hι, hr⟩ := exists_isRegionPart (𝓡∂ n) I N
  obtain ⟨ξ', b', a', hb', ha', hp', hL⟩ := exists_lift_family hι hd (fun x hx => hr ▸
    ⟨interior_subset hx.1, RegionChart.exists_of_mem_interior _ hd hx.1 hx.2⟩)
    (fun i t ht => hr ▸ hξ i t ht) hb ha hp
  obtain ⟨f, hf, hf1⟩ := RelBandIsotopic.exists_isotopyCarriesFixing (n := n) (ξ := ξ')
    ⟨n', m, b', a', hb', ha', fun u _ => hp' u, rfl, rfl⟩
  obtain ⟨Φ, hΦ, hΦ1⟩ := hf.exists_isRegionIsotopy hι hd
  refine ⟨Φ, hΦ, ?_⟩
  have h0 := hL 0
  have h1 := hL 1
  rw [Real.smoothTransition.zero] at h0
  rw [Real.smoothTransition.one] at h1
  rw [← h0, ← h1, ← hf1, image_image, image_image]
  exact image_congr hΦ1

/-- **Isotopy of relative framed links in a closed region is ambient isotopy which fixes the
boundary**, if the framed points lie where the boundary of the region is smooth. -/
theorem relIsotopic_iff_exists_isRegionIsotopy (hE : finrank ℝ E = n) (hN : IsClosed N)
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ N ∧ ∃ c : RegionChart (𝓡∂ n) I N, ξ i t ∈ c.source)
    {L L' : RelLink I N ξ} :
    RelIsotopic I N ξ L L' ↔ ∃ Φ : ℝ → W → W, IsRegionIsotopy I N Φ ∧ Φ 1 '' L.1 = L'.1 := by
  have hLN : ∀ L : RelLink I N ξ, L.1 ⊆ N := fun L => by
    obtain ⟨_, _, _, _, hp, hL⟩ := L.2
    exact hL ▸ hp.1.choose_spec.2.subset
  refine ⟨fun h => ?_, fun ⟨Φ, hΦ, h1⟩ => .rel _ _ (h1 ▸ hΦ.relBandIsotopic_image hN L.2)⟩
  induction h with
  | rel L L' h => exact h.exists_isRegionIsotopy hE hξ
  | refl L => exact ⟨_, .refl, image_id' _⟩
  | symm L L' _ ih =>
    obtain ⟨Φ, hΦ, h1⟩ := ih
    obtain ⟨Ψ, hΨ, h⟩ := hΦ.exists_symm
    exact ⟨Ψ, hΨ, by rw [← h1, image_image, image_congr fun x hx => h x (hLN L hx), image_id']⟩
  | trans L L' L'' _ _ ih ih' =>
    obtain ⟨Φ, hΦ, h1⟩ := ih
    obtain ⟨Ψ, hΨ, h2⟩ := ih'
    exact ⟨_, hΦ.trans hΨ, by rw [← h2, ← h1, image_image]⟩

end Iff

end Skein
