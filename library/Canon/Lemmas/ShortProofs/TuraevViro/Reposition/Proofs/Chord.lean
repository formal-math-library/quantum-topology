/-
A chord of a triangulated surface along a given arc of its cell.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.ChordCell
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.RealisedDisc

/-!
# A chord on a surface

A triangulated surface is the image of an immersed disc of labels, and a second disc of labels
with the same rim has a path of inner edges between two vertices of the rim.  Some triangulation
of the surface is the image of the second disc, with the property and the points on the spine of
the first, and an isotopy fixed on the spine carries the path onto any given crosscut of the cell
of the first with these ends.

## Main results

* `exists_realised_chord`: the statement.
-/

open Set Function Metric Manifold BordismB AbstractSimplicialComplex TriangulationB TuraevViro
  TuraevViro.Surfaces
open scoped Topology Manifold unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

variable {N : ClosedOrientedManifold 1} {S : BordismB (ClosedOrientedManifold.empty 1) N}
  {reversed : Bool} {ι : Type} {p : ι → N.carrier} {V : Type*} [LinearOrder V]
  {Q : ∀ T : SurfaceTriangulation reversed S p, (Fin T.triangulation.numVertices → V) → Prop}

open Classical in
/-- **A chord realised along a crosscut.** -/
theorem exists_realised_chord [Infinite V] [PreconnectedSpace S.carrier] [T2Space S.carrier]
    {F : S.carrier → ℂ} (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 F) (hFi : Injective F)
    (hFd : ∀ z, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) F z))
    {T : SurfaceTriangulation reversed S p} {ρ : Fin T.triangulation.numVertices → V}
    (hρ : StrictMono ρ) {U : Type*} [Fintype U] [DecidableEq U] {w : List U}
    {D : Finset (Finset U)} (hd : Disc w D) {π : U → Fin T.triangulation.numVertices}
    (hπ : IsImmersed π w D)
    (hD : ∀ s, s ∈ T.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ D, s ⊆ t.image π)
    (hturn : ∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c)
    (hone : ∃ s ∈ sides w, ∀ s' ∈ sides w,
      ({π s'.1, π s'.2} : Finset (Fin T.triangulation.numVertices)) = {π s.1, π s.2} → s' = s)
    {q : (U → ℝ) → ℂ} (hq : IsCoordinates q w D) {χ : ℂ → S.carrier} (hcell : IsCell χ)
    (hχ : ∀ y ∈ discBody D, ∃ hy : affineImage π y ∈ T.triangulation.complex.stdRealization,
      χ (q y) = T.triangulation.toHomeomorph ⟨_, hy⟩)
    {c : ℝ → ℂ} (hc : IsCrosscut c) {i j : U} (hi : i ∈ w) (hj : j ∈ w)
    (hc0 : c 0 = q (Pi.single i 1)) (hc1 : c 1 = q (Pi.single j 1))
    {U₂ : Type*} [Fintype U₂] [DecidableEq U₂] {e : U → U₂} {D₂ : Finset (Finset U₂)}
    (he : Injective e) (hd₂ : Disc (w.map e) D₂) {lab₂ : U₂ → V}
    (hlab₂ : IsImmersed lab₂ (w.map e) D₂)
    (hlabe : ∀ u ∈ w, lab₂ (e u) = ρ (π u)) {k : ℕ} (hk : 2 ≤ k) {v₂ : Fin (k + 1) → U₂}
    (hv₂ : Injective v₂) (hv0 : v₂ 0 = e i) (hvk : v₂ (Fin.last k) = e j)
    (hin : ∀ a, a ≠ 0 → a ≠ Fin.last k → v₂ a ∉ w.map e)
    (hedge : ∀ a : Fin k, ∃ t ∈ D₂, v₂ a.castSucc ∈ t ∧ v₂ a.succ ∈ t)
    (hflip : IsFlipStable Q (rimImage (ρ ∘ π) w)) (hmerge : IsMergeStable Q (rimImage (ρ ∘ π) w))
    (hQ : Q T ρ) :
    ∃ (T' : SurfaceTriangulation reversed S p) (ρ' : Fin T'.triangulation.numVertices → V)
      (π' : U₂ → Fin T'.triangulation.numVertices) (G : I → S.carrier → S.carrier)
      (β : ℝ → S.carrier), StrictMono ρ' ∧ Q T' ρ' ∧ IsImmersed π' (w.map e) D₂ ∧
      (∀ s, s ∈ T'.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ D₂, s ⊆ t.image π') ∧
      (∀ t ∈ D₂, ∀ u ∈ t, ρ' (π' u) = lab₂ u) ∧ (∀ u ∈ w, ρ' (π' (e u)) = ρ (π u)) ∧
      SamePoints T.triangulation T'.triangulation ρ ρ'
        {x | ∃ s ∈ sides (w.map (ρ ∘ π)), x = {s.1, s.2}} ∧
      IsIsotopyFixing (χ '' sphere 0 1) G ∧
      IsPathCurve (L := T'.triangulation.complex) T'.triangulation.toHomeomorph (π' ∘ v₂) β ∧
      ∀ s ∈ Icc (0 : ℝ) 1, G 1 (β s) = χ (c s) := by
  have hword : w.map (ρ ∘ π) = (w.map e).map lab₂ := by
    rw [List.map_map]
    exact List.map_congr_left fun u hu => (hlabe u hu).symm
  obtain ⟨T', ρ', π', hρ', hQ', hπ', hD', hin', hinw, hsame⟩ :=
    exists_realised_disc hF hFi hFd hρ hd hπ hD hd₂ hlab₂ hword hflip hmerge hQ
  have hlab : ∀ u ∈ w, ρ' (π' (e u)) = ρ (π u) := fun u hu =>
    (hinw (e u) (List.mem_map_of_mem hu)).trans (hlabe u hu)
  have hword' : w.map (ρ ∘ π) = (w.map e).map (ρ' ∘ π') := by
    rw [List.map_map]
    exact List.map_congr_left fun u hu => (hlab u hu).symm
  have hsides : ∀ {s : U₂ × U₂}, s ∈ sides (w.map e) →
      ∃ r ∈ sides w, s = (e r.1, e r.2) := fun hs => by
    rw [sides_map, List.mem_map] at hs
    obtain ⟨r, hr, rfl⟩ := hs
    exact ⟨r, hr, rfl⟩
  have hturn' : ∀ a b c, (a, b) ∈ sides (w.map e) → (b, c) ∈ sides (w.map e) → π' a ≠ π' c := by
    intro a b c hab hbc heq
    obtain ⟨r, hr, hr'⟩ := hsides hab
    obtain ⟨r', hr₁, hr₁'⟩ := hsides hbc
    simp only [Prod.mk.injEq] at hr' hr₁'
    obtain ⟨rfl, rfl⟩ := hr'
    obtain ⟨hb, rfl⟩ := hr₁'
    refine hturn r.1 r.2 r'.2 hr (by rw [he hb]; exact hr₁) (hρ.injective ?_)
    rw [← hlab _ (mem_of_mem_sides hr).1, ← hlab _ (mem_of_mem_sides hr₁).2, heq]
  have hone' : ∃ s ∈ sides (w.map e), ∀ s' ∈ sides (w.map e),
      ({π' s'.1, π' s'.2} : Finset (Fin T'.triangulation.numVertices)) = {π' s.1, π' s.2} →
        s' = s := by
    obtain ⟨r, hr, huniq⟩ := hone
    refine ⟨(e r.1, e r.2), by rw [sides_map]; exact List.mem_map.2 ⟨r, hr, rfl⟩,
      fun s' hs' heq => ?_⟩
    obtain ⟨r', hr', rfl⟩ := hsides hs'
    have := congrArg (Finset.image ρ') heq
    simp only [Finset.image_insert, Finset.image_singleton, hlab _ (mem_of_mem_sides hr).1,
      hlab _ (mem_of_mem_sides hr).2, hlab _ (mem_of_mem_sides hr').1,
      hlab _ (mem_of_mem_sides hr').2] at this
    rw [huniq r' hr' (Finset.image_injective hρ.injective
      (by simpa only [Finset.image_insert, Finset.image_singleton] using this))]
  obtain ⟨G, β, hG, hβ, hGβ⟩ := exists_isotopy_chord (h := T.triangulation.toHomeomorph)
    (L := T.triangulation.complex) (L₂ := T'.triangulation.complex)
    T'.triangulation.toHomeomorph hd hcell hq hχ hd₂ hπ' hD' hword' hturn' hone'
    (hword' ▸ hsame) hc hc0 hc1 hk hv₂ (hv0 ▸ List.mem_map_of_mem hi)
    (hvk ▸ List.mem_map_of_mem hj) hin hedge fun f hf => by
      rw [List.map_map] at hf
      exact ⟨hv0 ▸ List.map_eq_map_iff.1 (hf.trans (List.map_id w).symm) i hi,
        hvk ▸ List.map_eq_map_iff.1 (hf.trans (List.map_id w).symm) j hj⟩
  exact ⟨T', ρ', π', G, β, hρ', hQ', hπ', hD', hin', hlab, hsame, hG, hβ, hGβ⟩

end ShortProofs.TuraevViroExtended
