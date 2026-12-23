/-
Cut-off functions for the parts of an approximate solution along a surface.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Patches
import Canon.Lemmas.SeibergWitten.VortexEnd.StillPieces

/-!
# The parts of an approximate solution along a surface

The explicit field along a surface is replaced by other fields in parts of the tubes about closed
orbits and where the perturbation does not move.

## Main definition

* `SeibergWitten.VortexEnd.surfacePatch`: these parts.

## Main results

* `SeibergWitten.VortexEnd.exists_surfaceCutoff`: cut-off functions for these parts.
* `SeibergWitten.VortexEnd.exists_surfaceRegion_cutoff`: a cut-off function for the explicit field.
-/

open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} {T : ι → LinearTube e}
  {k m m' : ι → ℕ} {J : Type*} {N : StillSet he u J}

/-- The pieces of the set where nothing moves, and the parts of the tubes. -/
def surfacePatch (N : StillSet he u J) (T : ι → LinearTube e) (k m m' : ι → ℕ) (R S r : ℝ) :
    Option J ⊕ {i // 1 < k i} ⊕ {i // 1 < m i} ⊕ {i // 1 < m' i} → Set (ℝ × Y) :=
  Sum.elim (fun i => univ ×ˢ N.piece i) (patch T k m m' R S r (2 / 3))

/-- **Cut-off functions** for the pieces and for the tubes. -/
theorem exists_surfaceCutoff [Finite J] {S r R : ℝ} (hkm : ∀ i, 1 < k i → 1 < m i ∧ 1 < m' i)
    (hS : 0 ≤ S) (hR : S + 1 ≤ R) (hr : 0 < r) (hrT : ∀ i, 2 * r ≤ (T i).radius) :
    let D₀ := simpleRegion T k m m' S r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
    ∃ χ : Option J ⊕ {i // 1 < k i} ⊕ {i // 1 < m i} ⊕ {i // 1 < m' i} → ℝ → Y → ℝ,
      (∀ j, HasBoundedDerivs e (χ j)) ∧ (∀ j t y, χ j t y ∈ Icc 0 1) ∧
      (∀ j, ∀ p ∉ surfacePatch N T k m m' R (S - 1) (2 * r) j,
        ∀ᶠ q : ℝ × Y in 𝓝 p, χ j q.1 q.2 = 0) ∧
      (∀ p ∉ D₀, ∃ j, ∀ᶠ q : ℝ × Y in 𝓝 p, χ j q.1 q.2 = 1) ∧
      ∀ ς : ℝ, ς = 1 ∨ ς = -1 → ∀ j t t' y, S + 1 ≤ t → S + 1 ≤ t' →
        χ j (ς * t) y = χ j (ς * t') y := by
  obtain ⟨χ, hχ, h01, hχ0, hχ1, hχt⟩ := exists_patchCutoff he hkm hS hR hr hrT
  obtain ⟨χ', hχ', h01', hχ0', hχ1'⟩ := N.exists_cutoff
  refine ⟨Sum.elim (fun i _ => χ' i) χ, ?_, ?_, ?_, fun p hp => ?_, ?_⟩
  · rintro (i | j)
    exacts [hasBoundedDerivs_const he (hχ' i), hχ j]
  · rintro (i | j) t y
    exacts [h01' i y, h01 j t y]
  · rintro (i | j) p hp
    · exact continuousAt_snd.eventually (hχ0' i p.2 fun h => hp ⟨trivial, h⟩)
    · exact hχ0 j p hp
  · by_cases h : p.2 ∈ interior N.carrier
    · obtain ⟨i, hi⟩ := hχ1' p.2 (interior_subset h)
      exact ⟨.inl i, continuousAt_snd.eventually hi⟩
    · obtain ⟨j, hj⟩ := hχ1 p fun h' => hp ⟨h', h⟩
      exact ⟨.inr j, hj⟩
  · rintro ς hς (i | j) t t' y ht ht'
    exacts [rfl, hχt ς hς j t t' y ht ht']

/-- **The explicit field is used** on a smaller part than where it is good. -/
theorem exists_surfaceRegion_cutoff [Finite ι] {S S' r r' : ℝ} (hS : S < S') (hr : r' < r)
    (hrT : ∀ i, r < (T i).radius) {V : Set Y} (hV : closure V ⊆ interior N.carrier) :
    ∃ ξ : ℝ → Y → ℝ, HasBoundedDerivs e ξ ∧
      (∀ p : ℝ × Y, 0 < ξ p.1 p.2 → p ∈ simpleRegion T k m m' S' r' (2 / 5) \ {p | p.2 ∈ V}) ∧
      ∀ p ∈ simpleRegion T k m m' S r (1 / 2) \ {p | p.2 ∈ interior N.carrier}, ξ p.1 p.2 = 1 := by
  obtain ⟨ξ, hξ, hξ01, hξ1, hξ0⟩ := exists_simpleRegion_cutoff he (T := T) k m m' hS hr hrT
    (by norm_num : (2 / 5 : ℝ) < 1 / 2) (by norm_num)
  obtain ⟨η, hη0, hη1, hη01⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤)
    (isClosed_closure (s := V)) (isOpen_interior (s := N.carrier)).isClosed_compl
      (disjoint_compl_right_iff_subset.2 hV)
  refine ⟨fun t y => ξ t y * η y, (hξ.prodMk he (hasBoundedDerivs_const he η.contMDiff)).comp he
    (Φ := fun x : ℝ × ℝ => x.1 * x.2) (by fun_prop), fun p hp => ?_, fun p hp => ?_⟩
  · refine ⟨hξ0 p (pos_of_mul_pos_left hp (hη01 p.2).1), fun h => hp.ne' ?_⟩
    exact mul_eq_zero_of_right _ (hη0 (subset_closure h))
  · exact (congrArg₂ (· * ·) (hξ1 p hp.1) (hη1 hp.2)).trans (one_mul 1)

end SeibergWitten.VortexEnd
