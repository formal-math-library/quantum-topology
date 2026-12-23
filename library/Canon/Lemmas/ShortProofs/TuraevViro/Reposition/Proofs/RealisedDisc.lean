/-
A disc with the word of the rim of a triangulated surface, realised on the surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.ClassStep

/-!
# Discs realised on a surface

A triangulated surface is the image of an immersed disc with labelled vertices.  Every immersed
disc of labels with the same word on its rim is carried onto a triangulation of the surface with
the same points on the spine, keeping a property stable under the elementary steps.

## Main results

* `exists_realised_disc`: the triangulation.
-/

open Set Function Manifold BordismB AbstractSimplicialComplex TriangulationB TuraevViro
  TuraevViro.Surfaces
open scoped Topology Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

variable {N : ClosedOrientedManifold 1} {S : BordismB (ClosedOrientedManifold.empty 1) N}
  {reversed : Bool} {ι : Type} {p : ι → N.carrier} {V : Type*} [LinearOrder V]
  {Q : ∀ T : SurfaceTriangulation reversed S p, (Fin T.triangulation.numVertices → V) → Prop}

open Classical in
/-- **A disc of labels realised on the surface.**  The triangulation `T` is the image of the disc
`D` and `D₂` is immersed in the labels with the same word on the rim.  Then some triangulation
`T'` with the property is the image of `D₂`, with the labels of `D₂` and the points of `T` on the
spine. -/
theorem exists_realised_disc [Infinite V] [PreconnectedSpace S.carrier]
    {f : S.carrier → ℂ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 f) (hfi : Injective f)
    (hfd : ∀ z, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f z))
    {T : SurfaceTriangulation reversed S p} {ρ : Fin T.triangulation.numVertices → V}
    (hρ : StrictMono ρ) {U : Type*} [DecidableEq U] {w : List U} {D : Finset (Finset U)}
    (hd : Disc w D) {π : U → Fin T.triangulation.numVertices} (hπ : IsImmersed π w D)
    (hD : ∀ s, s ∈ T.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ D, s ⊆ t.image π)
    {U₂ : Type*} [DecidableEq U₂] {w₂ : List U₂} {D₂ : Finset (Finset U₂)} (hd₂ : Disc w₂ D₂)
    {σ : U₂ → V} (hσ : IsImmersed σ w₂ D₂) (hword : w.map (ρ ∘ π) = w₂.map σ)
    (hflip : IsFlipStable Q (rimImage (ρ ∘ π) w)) (hmerge : IsMergeStable Q (rimImage (ρ ∘ π) w))
    (hQ : Q T ρ) :
    ∃ (T' : SurfaceTriangulation reversed S p) (ρ' : Fin T'.triangulation.numVertices → V)
      (π' : U₂ → Fin T'.triangulation.numVertices), StrictMono ρ' ∧ Q T' ρ' ∧
      IsImmersed π' w₂ D₂ ∧
      (∀ s, s ∈ T'.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ D₂, s ⊆ t.image π') ∧
      (∀ t ∈ D₂, ∀ u ∈ t, ρ' (π' u) = σ u) ∧ (∀ u ∈ w₂, ρ' (π' u) = σ u) ∧
      SamePoints T.triangulation T'.triangulation ρ ρ'
        {e | ∃ q ∈ sides (w.map (ρ ∘ π)), e = {q.1, q.2}} := by
  set E : Set (Finset V) := {e | ∃ q ∈ sides (w.map (ρ ∘ π)), e = {q.1, q.2}}
  have hE : ∀ e ∈ E, (e : Set V) ⊆ rimImage (ρ ∘ π) w ∧ e.card ≤ 2 := fun e he => by
    obtain ⟨q, hq, rfl⟩ := he
    obtain ⟨h1, h2⟩ := mem_of_mem_sides hq
    refine ⟨?_, Finset.card_le_two⟩
    rw [Finset.coe_insert, Finset.coe_singleton]
    exact insert_subset h1 (singleton_subset_iff.2 h2)
  have hl := isLabelled_of_disc hd hπ hρ hD
  have hcov : ∀ e ∈ E, ∃ t ∈ D.image (Finset.image (ρ ∘ π)), e ⊆ t := fun e he => by
    obtain ⟨q, hq, rfl⟩ := he
    rw [sides_map, List.mem_map] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    exact exists_subset_of_side hd (κ := ρ ∘ π) hq'
  obtain ⟨T', ρ', hl', hQ', hsame, -⟩ := exists_labelled_of_reach hf hfi hfd hflip hmerge hE hl
    hcov hQ (reach_of_map_eq hd (hπ.comp hρ.injective) hd₂ hσ hword)
  have hsub : ∀ t ∈ D₂, ∀ u ∈ t, σ u ∈ range ρ' := fun t ht u hu =>
    hl'.mem_range _ (Finset.mem_image_of_mem _ ht) _ (Finset.mem_image_of_mem σ hu)
  have hrim : ∀ u ∈ w₂, σ u ∈ range ρ' := fun u hu => by
    obtain ⟨⟨b, hb⟩, -⟩ := exists_mem_sides hu
    obtain ⟨t, ht, h1, -⟩ := hd₂.exists_mem_side hb
    exact hsub t ht u h1
  obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil w₂
    fun e => by simpa [e] using hd₂.three_le_length
  have : Nonempty (Fin T'.triangulation.numVertices) := ⟨(hrim u₀ hu₀).choose⟩
  let π' : U₂ → Fin T'.triangulation.numVertices := fun u => invFun ρ' (σ u)
  have hin : ∀ t ∈ D₂, ∀ u ∈ t, ρ' (π' u) = σ u := fun t ht u hu => invFun_eq (hsub t ht u hu)
  have hinw : ∀ u ∈ w₂, ρ' (π' u) = σ u := fun u hu => invFun_eq (hrim u hu)
  refine ⟨T', ρ', π', hl'.strictMono, hQ', ⟨fun t ht y hy s hs z hz hyw e => ?_, fun q hq e => ?_,
    hσ.isSide, hσ.exists_inner,
    fun t ht s hs y hyt hys hyw i hi i' hi' hiw hiw' e => ?_⟩, fun s => ?_, hin, hinw, hsame⟩
  · exact hσ.injOn_inner t ht y hy s hs z hz hyw (by rw [← hin t ht y hy, ← hin s hs z hz, e])
  · obtain ⟨h1, h2⟩ := mem_of_mem_sides hq
    exact hσ.side_ne q hq (by rw [← hinw _ h1, ← hinw _ h2, e])
  · exact hσ.corner_inj t ht s hs y hyt hys hyw i hi i' hi' hiw hiw'
      (by rw [← hinw i hiw, ← hinw i' hiw', e])
  · rw [hl'.faces_iff]
    have himg : ∀ t ∈ D₂, (t.image π').image ρ' = t.image σ := fun t ht => by
      rw [Finset.image_image]
      exact Finset.image_congr fun u hu => hin t ht u hu
    refine and_congr_right fun _ => ⟨fun ⟨x, hx, hsx⟩ => ?_, fun ⟨t, ht, hst⟩ => ?_⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
      rw [← himg t ht] at hsx
      exact ⟨t, ht, (Finset.image_subset_image_iff hl'.strictMono.injective).1 hsx⟩
    · exact ⟨_, Finset.mem_image_of_mem _ ht, himg t ht ▸ Finset.image_subset_image hst⟩

end ShortProofs.TuraevViroExtended
