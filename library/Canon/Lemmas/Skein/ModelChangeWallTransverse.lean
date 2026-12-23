/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerEmbedding
import Canon.Lemmas.Skein.Wall.Moves
import Canon.Manifold.ModelChange

/-!
# Transversality to a wall under a diffeomorphism

A diffeomorphism `Φ : S → S'` of surfaces, possibly charted over different models, carries a
stated tangle of `S` that is transverse to the wall over a subset `W`
(`Skein.StatedTangle.IsWallTransverse`) to a stated tangle of `S'` that is transverse to the wall
over `Φ '' W`: the parametrisation is pushed forward, the local defining functions of `W` are
composed with the inverse, and the connected components of `Φ '' W` are the images of those of
`W`.  The case used for the cut of the bigon is the identity from a surface to the same surface
charted over another model (`Manifold.ModelChange`).

## Main statements

* `Skein.IsTransverseAtB.comp_diffeomorph`, `Skein.IsVerticalCrossing.comp_diffeomorph`: the two
  local conditions pass to the image.
* `Skein.StatedTangle.IsWallTransverse.mapEmbedding_diffeomorph`: the image of a stated tangle
  transverse to the wall over `W` is transverse to the wall over the image of `W`.
* `Skein.StatedTangle.IsWallTransverse.mapEmbedding_modelChange`: the same for a change of model.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S']

/-- A diffeomorphism carries a transversal crossing of a curve with a subset to a transversal
crossing of the image curve with the image subset: the defining function is composed with the
inverse diffeomorphism. -/
theorem IsTransverseAtB.comp_diffeomorph (Φ : S ≃ₘ^∞⟮I, I'⟯ S') {c : Set S} {γ : ℝ → S} {t : ℝ}
    (h : IsTransverseAtB I c γ t) : IsTransverseAtB I' (Φ '' c) (Φ ∘ γ) t := by
  obtain ⟨U, hU, φ, hφ, hcU, d, hd, hderiv⟩ := h
  refine ⟨Φ.symm ⁻¹' U, ?_, φ ∘ Φ.symm, ?_, ?_, d, hd, ?_⟩
  · refine Φ.symm.continuous.continuousAt.preimage_mem_nhds ?_
    rwa [Function.comp_apply, Φ.symm_apply_apply]
  · exact hφ.comp Φ.symm.contMDiff.contMDiffOn fun z hz => hz
  · ext z
    have hz : z ∈ Φ '' c ↔ Φ.symm z ∈ c := by
      constructor
      · rintro ⟨w, hw, rfl⟩
        rwa [Φ.symm_apply_apply]
      · intro hz
        exact ⟨Φ.symm z, hz, Φ.apply_symm_apply z⟩
    have key : Φ.symm z ∈ c ∩ U ↔ Φ.symm z ∈ {w ∈ U | φ w = 0} := by rw [hcU]
    exact ⟨fun hzz => key.1 ⟨hz.1 hzz.1, hzz.2⟩,
      fun hzz => ⟨hz.2 (key.2 hzz).1, (key.2 hzz).2⟩⟩
  · have hfun : (φ ∘ Φ.symm) ∘ (Φ ∘ γ) = φ ∘ γ := by
      funext s
      simp only [Function.comp_apply, Φ.symm_apply_apply]
    rw [hfun]
    exact hderiv

/-- A diffeomorphism of surfaces carries a vertical transversal crossing of a band with `c × ℝ`
to a vertical transversal crossing of the image band with the image of `c`. -/
theorem IsVerticalCrossing.comp_diffeomorph (Φ : S ≃ₘ^∞⟮I, I'⟯ S') {c : Set S}
    {b : ℝ × ℝ → S × ℝ} {p : ℝ × ℝ} (h : IsVerticalCrossing I c b p) :
    IsVerticalCrossing I' (Φ '' c) (Prod.map Φ (id : ℝ → ℝ) ∘ b) p := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  exact ⟨fun s hs => congrArg Φ (h₁ s hs), h₂, h₃.comp_diffeomorph Φ⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ S] [IsManifold I' ∞ S']

/-- **Transversality to a wall passes through a diffeomorphism.**  If a diffeomorphism `Φ` of
surfaces is an embedding of marked surfaces for the boundaries, then the image of a stated tangle
that is transverse to the wall over `W` is transverse to the wall over `Φ '' W`. -/
theorem StatedTangle.IsWallTransverse.mapEmbedding_diffeomorph (Φ : S ≃ₘ^∞⟮I, I'⟯ S')
    {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'}
    (he : IsMarkedEmbedding o o' (I.boundary S) (I'.boundary S') Φ) {W : Set S}
    {T : StatedSurfaceTangle I S} (hT : T.IsWallTransverse W) :
    (T.mapEmbedding he).IsWallTransverse (Φ '' W) := by
  obtain ⟨n, m, cl, a, σ, hp, hTeq, h₁, h₂, h₃⟩ := hT
  have hmem : ∀ x : S, Φ x ∈ Φ '' W ↔ x ∈ W := fun x => Φ.injective.mem_set_image
  refine ⟨n, m, fun i => Prod.map Φ (id : ℝ → ℝ) ∘ cl i, fun k => Prod.map Φ (id : ℝ → ℝ) ∘ a k,
    σ, he.isTangleParam hp, StatedTangle.mapEmbedding_eq_of_eq he hTeq, fun i p hp2 hpW => ?_,
    fun k p hp2 hpW => ?_, ?_⟩
  · exact (h₁ i p hp2 ((hmem _).1 hpW)).comp_diffeomorph Φ
  · exact (h₂ k p hp2 ((hmem _).1 hpW)).comp_diffeomorph Φ
  · rw [StatedTangle.mapEmbedding_fst]
    rintro _ ⟨p, hpT, rfl⟩ _ ⟨q, hqT, rfl⟩ hpW hqW hcomp hheight
    have hpW' : p.1 ∈ W := (hmem _).1 hpW
    have hqW' : q.1 ∈ W := (hmem _).1 hqW
    have hcomp' : connectedComponentIn W p.1 = connectedComponentIn W q.1 := by
      have h1 := Φ.toHomeomorph.image_connectedComponentIn hpW'
      have h2 := Φ.toHomeomorph.image_connectedComponentIn hqW'
      refine Φ.toHomeomorph.injective.image_injective ?_
      rw [h1, h2]
      exact hcomp
    rw [h₃ p hpT q hqT hpW' hqW' hcomp' hheight]

section ModelChange

variable {ψ : OpenPartialHomeomorph H H'} {h : ∀ x : S, chartAt H x x ∈ ψ.source}
  [IsManifold I' ∞ (ModelChange ψ S h)]

/-- **Transversality to a wall passes through a change of model.**  The image of a stated tangle
transverse to the wall over `W` under the identity from a surface to the same surface charted
over another model is transverse to the wall over `W`, read in the new surface. -/
theorem StatedTangle.IsWallTransverse.mapEmbedding_modelChange
    (hψ : ContMDiffOn I I' ∞ ψ ψ.source) (hψ' : ContMDiffOn I' I ∞ ψ.symm ψ.target)
    {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' (ModelChange ψ S h)}
    (he : IsMarkedEmbedding o o' (I.boundary S) (I'.boundary (ModelChange ψ S h))
      (ModelChange.equiv ψ S h)) {W : Set S}
    {T : StatedSurfaceTangle I S} (hT : T.IsWallTransverse W) :
    (T.mapEmbedding he).IsWallTransverse (ModelChange.equiv ψ S h '' W) :=
  hT.mapEmbedding_diffeomorph (ModelChange.diffeomorph I I' hψ hψ' S h) he

end ModelChange

end Skein
