/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Projections
import Canon.Lemmas.Skein.SphereIsotopy
import Canon.Lemmas.Skein.SphereProjection

/-!
# The Kauffman bracket skein module under projections

Let `j : M' → M` be a smooth injective orientation-preserving map of oriented 3-manifolds such
that `M` has projections to `M'` inverse to `j` (`Skein.HasProjections`) and such that framed
links of `M'` with isotopic images in `M` are isotopic.  Then `j` induces an isomorphism of
Kauffman bracket skein modules.  The example is the inverse of a stereographic projection of the
3-sphere: the skein module of the 3-sphere is that of `ℝ³`.

## Main results

* `Skein.HasProjections.exists_isSkeinTriple`: a skein triple of `M` is, up to isotopy of its
  three links, the image under `j` of a skein triple of `M'`.
* `Skein.HasProjections.bijective_map`: the induced map of skein modules is bijective.
* `Skein.SkeinModule.bijective_map_signedStereoInv`: the inverse stereographic projection induces
  a bijection from the skein module of `ℝ³` onto the skein module of the 3-sphere.
-/

open Set Function Metric
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {j : M' → M}

/-- If `M` has projections to `M'` inverse to `j`, a skein triple of `M` is, up to isotopy of
each of its three links, the image under `j` of a skein triple of `M'`. -/
theorem HasProjections.exists_isSkeinTriple [T2Space M'] [T2Space M] [CompleteSpace E]
    (hp : HasProjections o o' j) (hE : Module.finrank ℝ E = 3) {Lp L0 Li : FramedLink I M}
    (h : IsSkeinTriple o Lp L0 Li) :
    ∃ Kp K0 Ki : FramedLink I' M', IsSkeinTriple o' Kp K0 Ki ∧
      Lp.IsotopicB (Kp.map j) ∧ L0.IsotopicB (K0.map j) ∧ Li.IsotopicB (Ki.map j) := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hLb, hov, hun⟩, e1, e3, e4, d2, d3⟩ := h
  obtain ⟨c, Q, hc, hco, hcid, hQ, hcQ, hQD⟩ := hφ.exists_compress
  obtain ⟨hDc₂, hDi₂⟩ := FramedLink.isClosed_union_interior_union hE L0 Li
  have hDc : IsClosed ((Lp : Set M) ∪ ((L0 : Set M) ∪ Li)) := Lp.isClosed_coe.union hDc₂
  have hDi : interior ((Lp : Set M) ∪ ((L0 : Set M) ∪ Li)) = ∅ := by
    rw [interior_union_isClosed_of_interior_empty Lp.isClosed_coe hDi₂,
      FramedLink.interior_coe hE Lp]
  have hCc : IsCompact (φ '' Q ∪ ((Lp : Set M) ∪ ((L0 : Set M) ∪ Li))) :=
    (hQ.image hφ.1.continuous).union
      (Lp.isCompact_coe.union (L0.isCompact_coe.union Li.isCompact_coe))
  obtain ⟨g, V, hg, hCV, hV, hgo, hiso⟩ := hp _ hCc (hQD _ hDc hDi)
  have hpV : (Lp : Set M) ⊆ V := fun y hy => hCV (Or.inr (Or.inl hy))
  have h0V : (L0 : Set M) ⊆ V := fun y hy => hCV (Or.inr (Or.inr (Or.inl hy)))
  have hiV : (Li : Set M) ⊆ V := fun y hy => hCV (Or.inr (Or.inr (Or.inr hy)))
  have hBQ : standardBall ⊆ Q := fun x hx => hcid x hx ▸ hcQ x
  have hBV : φ '' standardBall ⊆ V := fun y hy => hCV (Or.inl (image_mono hBQ hy))
  have hψ : EqOn (fun x => φ (c x)) φ standardBall := fun x hx => by
    show φ (c x) = φ x
    rw [hcid x hx]
  obtain ⟨Kp, hKp⟩ := Lp.exists_coe_eq_image_of_preservesAt hg hV hgo hpV
  obtain ⟨K0, hK0⟩ := L0.exists_coe_eq_image_of_preservesAt hg hV hgo h0V
  obtain ⟨Ki, hKi⟩ := Li.exists_coe_eq_image_of_preservesAt hg hV hgo hiV
  refine ⟨Kp, K0, Ki, ⟨fun x => g (φ (c x)), hφ.comp_of_preservesAt hc hco hcid hg hV hgo
    (fun x => hCV (Or.inl ⟨c x, hcQ x, rfl⟩)),
    ⟨n, fun i p => g (b i p), hb.comp_of_preservesAt hg hV hgo (hLb ▸ hpV), ?_,
      hov.comp_of_eqOn hψ (fun t ht s hs => overStrip_mem_standardBall ⟨ht, hs⟩) g,
      hun.comp_of_eqOn hψ (fun t ht s hs => underStrip_mem_standardBall ⟨ht, hs⟩) g⟩,
    ?_, ?_, ?_, ?_, ?_⟩,
    hiso Lp Kp hpV hKp, hiso L0 K0 h0V hK0, hiso Li Ki hiV hKi⟩
  · rw [hKp, hLb, bandSet_comp]
  · rw [hKp]
    exact image_inter_image_comp_of_injOn hV hψ hpV hBV e1
  · rw [hK0]
    exact image_inter_image_comp_of_injOn hV hψ h0V hBV e3
  · rw [hKi]
    exact image_inter_image_comp_of_injOn hV hψ hiV hBV e4
  · rw [hKp, hK0]
    exact image_diff_image_comp_of_injOn hV hψ hpV h0V hBV d2
  · rw [hKp, hKi]
    exact image_diff_image_comp_of_injOn hV hψ hpV hiV hBV d3

/-- **A map with projections induces an isomorphism of skein modules.**  Let `j : M' → M` be a
smooth injective orientation-preserving map into a Hausdorff 3-manifold `M` which has projections
to `M'` inverse to `j`, and suppose that framed links of `M'` with isotopic images in `M` are
isotopic.  Then the map of Kauffman bracket skein modules induced by `j` is bijective. -/
theorem HasProjections.bijective_map [T2Space M'] [T2Space M] [CompleteSpace E] (R : Type*)
    [CommRing R]
    (A : Rˣ) (hp : HasProjections o o' j) (hj : ContMDiff I' I ∞ j) (hjinj : Injective j)
    (ho : o'.Preserves o j) (hE : Module.finrank ℝ E = 3)
    (hB : ∀ K₀ K₁ : FramedLink I' M',
      (K₀.map j : FramedLink I M).IsotopicB (K₁.map j) → K₀.IsotopicB K₁) :
    Bijective (SkeinModule.map o' o R A j) := by
  choose κ hκ using fun L : FramedLink I M => hp.exists_isotopic_map hE L
  -- the class of any link of `M'` whose image is isotopic to `L`
  have key : ∀ (L : FramedLink I M) (K : FramedLink I' M'), L.IsotopicB (K.map j) →
      SkeinModule.mk o' R A (κ L) = SkeinModule.mk o' R A K := fun L K h =>
    SkeinModule.mk_eq_of_isotopic _ _ _
      (hB _ _ (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hκ L)) h))
  -- the inverse map
  let g : SkeinModule o R A →ₗ[R] SkeinModule o' R A :=
    SkeinModule.lift o R A (fun L => SkeinModule.mk o' R A (κ L))
      (fun L L' h => key L (κ L') (Relation.EqvGen.trans _ _ _ h (hκ L')))
      (fun Lp L0 Li h => by
        obtain ⟨Kp, K0, Ki, hT, h1, h2, h3⟩ := hp.exists_isSkeinTriple hE h
        rw [key Lp Kp h1, key L0 K0 h2, key Li Ki h3]
        exact SkeinModule.mk_skeinTriple _ _ _ hT)
      (fun L L' h => by
        obtain ⟨K, K₁, hU, h1, h2⟩ := hp.exists_isTrivialUnion hE h
        rw [key L' K₁ h2, key L K h1]
        exact SkeinModule.mk_trivialUnion _ _ _ hU)
  have hg : ∀ L : FramedLink I M, g (SkeinModule.mk o R A L) = SkeinModule.mk o' R A (κ L) :=
    fun L => SkeinModule.lift_mk _ _ _ _ _ _ _ L
  have hleft : g.comp (SkeinModule.map o' o R A j) = LinearMap.id :=
    SkeinModule.hom_ext _ _ _ fun K => by
      rw [LinearMap.comp_apply, SkeinModule.map_mk hj hjinj ho, hg,
        key (K.map j) K (Relation.EqvGen.refl _)]
      rfl
  have hright : (SkeinModule.map o' o R A j).comp g = LinearMap.id :=
    SkeinModule.hom_ext _ _ _ fun L => by
      rw [LinearMap.comp_apply, hg, SkeinModule.map_mk hj hjinj ho,
        ← SkeinModule.mk_eq_of_isotopic _ _ _ (hκ L)]
      rfl
  exact ⟨fun x y hxy => by
      have h1 := congrArg g hxy
      rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, hleft] at h1,
    fun y => ⟨g y, by rw [← LinearMap.comp_apply, hright]; rfl⟩⟩

/-- **The skein module of the 3-sphere is the skein module of `ℝ³`.**  The inverse stereographic
projection, with the sign for which it carries the standard orientation of `ℝ³` to the
orientation `o` of the 3-sphere, induces a bijection from the Kauffman bracket skein module of
`ℝ³` onto that of the 3-sphere. -/
theorem SkeinModule.bijective_map_signedStereoInv
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (R : Type*)
    [CommRing R] (A : Rˣ) {ε : ℝ} (hε : ε * ε = 1)
    (hεo : (Manifold.Orientation.euclidean 3).Preserves o (signedStereoInv ε)) :
    Bijective (SkeinModule.map (Manifold.Orientation.euclidean 3) o R A (signedStereoInv ε)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact (hasProjections_sphere hε hεo).bijective_map R A (contMDiff_signedStereoInv ε)
    (signedStereoInv_injective hε) hεo finrank_euclideanSpace_fin
    (fun _ _ h => FramedLink.isotopic_of_isotopic_map_signedStereoInv hε hεo h)

end Skein
