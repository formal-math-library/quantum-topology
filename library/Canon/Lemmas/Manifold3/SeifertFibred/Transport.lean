/-
Seifert invariants carried along a homeomorphism that keeps orientations and fibres.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.PositiveMap
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred
import Canon.Manifold3.SeifertInvariants
import Canon.Lemmas.Surface.ClosedTypesUnique

/-!
# Transport of Seifert invariants

A homeomorphism `h : M ≃ₜ M'` that carries the fibres of `S` to the fibres of `S'` carries fibred
solid tori, tube systems, sections and the boundary pairs to those of `S'`; if it preserves
orientation it keeps positive tubes positive, so it keeps the Seifert invariants.

## Main results

* `Manifold3.SeifertFibration.HasInvariants.of_homeomorph`
-/

open Set Topology
open scoped Manifold

namespace Manifold3

namespace SeifertFibration

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {S : SeifertFibration M}
  {S' : SeifertFibration M'} (h : M ≃ₜ M') (hfib : ∀ x y, S.fibres x y ↔ S'.fibres (h x) (h y))

include hfib in
/-- The spaces of fibres are homeomorphic. -/
theorem nonempty_homeomorph_quotient :
    Nonempty (Quotient S.fibres ≃ₜ Quotient S'.fibres) :=
  ⟨⟨Quotient.congr h.toEquiv hfib,
    (h.continuous.quotient_map' fun x y hxy => (hfib x y).1 hxy :),
    (h.symm.continuous.quotient_map' fun x y hxy => (hfib (h.symm x) (h.symm y)).2
      (by rwa [h.apply_symm_apply, h.apply_symm_apply]) :)⟩⟩

namespace FibredTube

/-- The image of a fibred solid torus under a homeomorphism that carries fibres to fibres. -/
def map (V : S.FibredTube) : S'.FibredTube where
  toFun := h ∘ V.toFun
  p := V.p
  α := V.α
  isClosedEmbedding := h.isClosedEmbedding.comp V.isClosedEmbedding
  isCoprime := V.isCoprime
  α_pos := V.α_pos
  comap_fibres := by
    refine Eq.trans (Setoid.ext fun a b => ?_) V.comap_fibres
    exact (hfib (V.toFun a) (V.toFun b)).symm
  mem_range_of_rel := fun x y hxy hx => by
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, hb⟩ := V.mem_range_of_rel (V.toFun a) (h.symm y)
      ((hfib _ _).2 (by rwa [h.apply_symm_apply])) (mem_range_self a)
    exact ⟨b, by rw [Function.comp_apply, hb, h.apply_symm_apply]⟩
  range_mem_nhdsSet := by
    obtain ⟨U, hU, hcore, hUV⟩ := mem_nhdsSet_iff_exists.1 V.range_mem_nhdsSet
    refine mem_nhdsSet_iff_exists.2 ⟨h '' U, h.isOpenMap U hU, ?_, ?_⟩
    · rw [image_comp]
      exact image_mono hcore
    · rw [range_comp]
      exact image_mono hUV

variable (V : S.FibredTube)

/-- The range of the image tube. -/
theorem range_map : range (V.map h hfib).toFun = h '' range V.toFun :=
  range_comp h V.toFun

/-- The core of the image tube. -/
theorem core_map : (V.map h hfib).core = h '' V.core :=
  image_comp h V.toFun _

/-- The open part of the image tube. -/
theorem openPart_map : (V.map h hfib).openPart = h '' V.openPart :=
  image_comp h V.toFun _

/-- The image tube is positive when the tube is and the homeomorphism preserves orientation. -/
theorem IsPositive.map [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) 1 M']
    {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) M'}
    (hV : V.IsPositive o) (hh : o.HomeomorphPreserves o' h) :
    (V.map h hfib).IsPositive o' :=
  (V.map h hfib).isPositiveAt_openTube_iff.1 ((V.isPositiveAt_openTube_iff.2 hV).comp_homeomorph
    hh V.isTube_openTube.isOpenEmbedding.continuous.continuousAt)

/-- The boundary pair of the image section on the image tube. -/
theorem HasBoundaryPair.map {σ : Set M} {β : ℤ} (hσ : V.HasBoundaryPair σ β) :
    (V.map h hfib).HasBoundaryPair (h '' σ) β := by
  obtain ⟨c, a, d, hc, hr, hrest⟩ := hσ
  refine ⟨c, a, d, hc, ?_, hrest⟩
  show range (h ∘ fun t => V.boundaryPoint (c t)) = h '' σ ∩ range (h ∘ V.boundaryPoint)
  rw [range_comp, range_comp, hr, image_inter h.injective]

end FibredTube

variable {r : ℕ} {V : Fin (r + 1) → S.FibredTube}

/-- The image of a tube system. -/
theorem IsTubeSystem.map (hV : S.IsTubeSystem V) :
    S'.IsTubeSystem fun i => (V i).map h hfib := by
  obtain ⟨hdisj, h0, h2, hexc⟩ := hV
  refine ⟨fun i j hij => ?_, h0, h2, fun W hW => ?_⟩
  · dsimp only
    rw [FibredTube.range_map, FibredTube.range_map, disjoint_image_iff h.injective]
    exact hdisj hij
  · obtain ⟨i, hi⟩ := hexc (W.map h.symm fun x y => by
      rw [hfib, h.apply_symm_apply, h.apply_symm_apply]) hW
    refine ⟨i, ?_⟩
    rw [FibredTube.core_map, ← hi, FibredTube.core_map, ← image_comp, h.self_comp_symm, image_id]

/-- The image of a section outside the tubes. -/
theorem IsSectionOff.map {σ : Set M} (hσ : S.IsSectionOff V σ) :
    S'.IsSectionOff (fun i => (V i).map h hfib) (h '' σ) := by
  obtain ⟨hc, hsub, huniq⟩ := hσ
  have hU : (⋃ i, ((V i).map h hfib).openPart)ᶜ = h '' (⋃ i, (V i).openPart)ᶜ := by
    rw [image_compl_eq h.bijective, image_iUnion]
    simp only [FibredTube.openPart_map]
  refine ⟨h.isClosedMap σ hc, hU ▸ image_mono hsub, fun x hx => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hU ▸ hx
  obtain ⟨y, ⟨hy, hzy⟩, hu⟩ := huniq z hz
  refine ⟨h y, ⟨mem_image_of_mem h hy, (hfib z y).1 hzy⟩, ?_⟩
  rintro _ ⟨⟨y', hy', rfl⟩, hzy'⟩
  rw [hu y' ⟨hy', (hfib z y').2 hzy'⟩]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) 1 M']
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) M'} {I : SeifertSymbol}

include hfib in
/-- An orientation-preserving homeomorphism that carries fibres to fibres keeps the Seifert
invariants. -/
theorem HasInvariants.of_homeomorph (hI : S.HasInvariants o I)
    (hh : o.HomeomorphPreserves o' h) : S'.HasInvariants o' I := by
  obtain ⟨htype, r, V, σ, β, hV, hpos, hσ, hβ, hb, hpairs⟩ := hI
  obtain ⟨e⟩ := nonempty_homeomorph_quotient h hfib
  exact ⟨Surface.closedType_of_homeomorph htype e, r, fun i => (V i).map h hfib, h '' σ, β,
    hV.map h hfib, fun i => FibredTube.IsPositive.map h hfib (V i) (hpos i) hh,
    hσ.map h hfib, fun i => FibredTube.HasBoundaryPair.map h hfib (V i) (hβ i), hb, hpairs⟩

end SeifertFibration

end Manifold3
