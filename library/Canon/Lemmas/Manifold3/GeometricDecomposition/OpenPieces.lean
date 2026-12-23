/-
The pieces of a cut compact manifold and the components of the complement.
-/
import Canon.Lemmas.Manifold3.GeometricDecomposition.PieceComponent

/-!
# The pieces of a cut compact manifold

A compact manifold cut along the middle `S` of a band has the same pieces as the complement of `S`
has components: every component contains exactly one piece, and it is the piece less its ends.

## Main results

* `Manifold3.OpenPieces.exists_mem_cut_component_eq`: every component contains a piece.
* `Manifold3.OpenPieces.exists_homeomorph_piece`: it is the piece less its ends.
* `Manifold3.OpenPieces.piece_eq_of_component_eq`: it contains one piece only.
-/

noncomputable section

open Set Topology

namespace Manifold3.OpenPieces

variable {M : Type*} [TopologicalSpace M] {S : Set M} {c : ↥S × ℝ → M}

/-- The points of a band at distance at least one from the middle are in the cut manifold. -/
theorem apply_mem_cut_iff (hc : IsOpenEmbedding c) (p : ↥S × ℝ) :
    c p ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ ↔ 1 ≤ |p.2| := by
  rw [mem_compl_iff, hc.injective.mem_set_image, mem_ofPred_eq, mem_Ioo, ← abs_lt, not_lt]

omit [TopologicalSpace M] in
/-- The cut manifold misses the middle. -/
theorem cut_subset_compl (h0 : ∀ x : S, c (x, 0) = x) :
    (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ ⊆ Sᶜ :=
  fun y hy hyS => hy ⟨(⟨y, hyS⟩, 0), by simp, h0 ⟨y, hyS⟩⟩

/-- In a compact manifold every piece has a point off the band. -/
theorem exists_mem_piece_notMem_range [T2Space M] [CompactSpace M] (hc : IsOpenEmbedding c) {y : M}
    (hy : y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) :
    ∃ w ∈ connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y, w ∉ range c := by
  by_cases hr : y ∈ range c
  swap
  · exact ⟨y, mem_connectedComponentIn hy, hr⟩
  obtain ⟨⟨s, t⟩, rfl⟩ := hr
  have ht : 1 ≤ |t| := (apply_mem_cut_iff hc _).1 hy
  -- the ray from the point away from the middle
  let A : Set M := (fun u : ℝ => c (s, u * t)) '' Ici 1
  have hcont : Continuous fun u : ℝ => c (s, u * t) := hc.continuous.comp (by fun_prop)
  have hA : IsPreconnected A := isPreconnected_Ici.image _ hcont.continuousOn
  have hclosed : IsClosed (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ :=
    (hc.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).isClosed_compl
  have hsub : A ⊆ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := by
    rintro _ ⟨u, hu, rfl⟩
    refine (apply_mem_cut_iff hc _).2 ?_
    rw [abs_mul]
    exact one_le_mul_of_one_le_of_one_le ((mem_Ici.1 hu).trans (le_abs_self u)) ht
  have hmem : c (s, t) ∈ A := ⟨1, self_mem_Ici, by simp⟩
  have hcl : closure A ⊆ connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ (c (s, t)) :=
    hA.closure.subset_connectedComponentIn (subset_closure hmem) (hclosed.closure_subset_iff.2 hsub)
  by_contra! h
  have hK : IsCompact (c ⁻¹' closure A) :=
    (hc.isEmbedding.isCompact_preimage_iff fun z hz => h z (hcl hz)).2 isClosed_closure.isCompact
  obtain ⟨R, hR⟩ := (hK.image (continuous_abs.comp continuous_snd)).bddAbove
  have h1 : |(|R| + 1) * t| ≤ R := hR ⟨(s, (|R| + 1) * t), subset_closure
    ⟨|R| + 1, by simp, rfl⟩, rfl⟩
  rw [abs_mul, abs_of_pos (by positivity)] at h1
  nlinarith [abs_nonneg R, le_abs_self R]

/-- Every component of the complement of the middle contains a point of the cut manifold. -/
theorem exists_mem_cut_component_eq (hc : IsOpenEmbedding c)
    (h0 : ∀ x : S, c (x, 0) = x) {x : M} (hx : x ∉ S) :
    ∃ y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ,
      connectedComponentIn Sᶜ x = connectedComponentIn Sᶜ y := by
  by_cases hr : x ∈ range c
  swap
  · exact ⟨x, fun h => hr (image_subset_range _ _ h), rfl⟩
  obtain ⟨⟨s, t⟩, rfl⟩ := hr
  have ht : t ≠ 0 := fun h => hx (by rw [h, h0]; exact s.2)
  have hoff : ∀ u : ℝ, u ≠ 0 → c (s, u) ∉ S := fun u hu h => hu <| by
    simpa using congrArg Prod.snd (hc.injective ((h0 ⟨_, h⟩).symm : c (s, u) = c (⟨_, h⟩, 0)))
  -- the open ray through the point
  let A : Set M := (fun u : ℝ => c (s, u * t)) '' Ioi 0
  have hcont : Continuous fun u : ℝ => c (s, u * t) := hc.continuous.comp (by fun_prop)
  have hA : IsPreconnected A := isPreconnected_Ioi.image _ hcont.continuousOn
  have hsub : A ⊆ Sᶜ := by
    rintro _ ⟨u, hu, rfl⟩
    exact hoff _ (mul_ne_zero (ne_of_gt hu) ht)
  have h1 : c (s, t) ∈ A := ⟨1, mem_Ioi.2 one_pos, by simp⟩
  have h2 : c (s, |t|⁻¹ * t) ∈ A := ⟨|t|⁻¹, mem_Ioi.2 (inv_pos.2 (abs_pos.2 ht)), rfl⟩
  refine ⟨c (s, |t|⁻¹ * t), (apply_mem_cut_iff hc _).2 ?_,
    connectedComponentIn_eq (hA.subset_connectedComponentIn h1 hsub h2)⟩
  rw [abs_mul, abs_inv, abs_abs, inv_mul_cancel₀ (abs_ne_zero.2 ht)]

/-- **Pieces and components.**  In a compact manifold the component of the complement of the middle
that contains a piece is the piece less its ends, by a homeomorphism that moves points of the band
only. -/
theorem exists_homeomorph_piece [T2Space M] [CompactSpace M] (hS : IsCompact S)
    (hc : IsOpenEmbedding c) (h0 : ∀ x : S, c (x, 0) = x) {y : M}
    (hy : y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) :
    ∃ h : ↥(connectedComponentIn Sᶜ y) ≃ₜ
        ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y \
          c '' {p | p.2 = 1 ∨ p.2 = -1}),
      ∀ z, (h z : M) = z ∨ ((z : M) ∈ range c ∧ (h z : M) ∈ range c) := by
  obtain ⟨y', hy', h, hmove⟩ := exists_homeomorph_component hS hc h0 (cut_subset_compl h0 hy)
  obtain ⟨w, hw, hwr⟩ := exists_mem_piece_notMem_range hc hy
  have hwC : w ∈ connectedComponentIn Sᶜ y := connectedComponentIn_mono y (cut_subset_compl h0) hw
  have hw' : w ∈ connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y' := by
    have := (h ⟨w, hwC⟩).2.1
    rwa [(hmove ⟨w, hwC⟩).resolve_right fun h => hwr h.1] at this
  rw [connectedComponentIn_eq hw, ← connectedComponentIn_eq hw']
  exact ⟨h, hmove⟩

/-- In a compact manifold two pieces in one component of the complement of the middle agree. -/
theorem piece_eq_of_component_eq [T2Space M] [CompactSpace M] (hS : IsCompact S)
    (hc : IsOpenEmbedding c) (h0 : ∀ x : S, c (x, 0) = x) {y y' : M}
    (hy : y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) (hy' : y' ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ)
    (h : connectedComponentIn Sᶜ y = connectedComponentIn Sᶜ y') :
    connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y =
      connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y' := by
  obtain ⟨e, he⟩ := exists_homeomorph_piece hS hc h0 hy
  obtain ⟨w, hw, hwr⟩ := exists_mem_piece_notMem_range hc hy'
  have hwC : w ∈ connectedComponentIn Sᶜ y :=
    h ▸ connectedComponentIn_mono y' (cut_subset_compl h0) hw
  have hw' : w ∈ connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y := by
    have := (e ⟨w, hwC⟩).2.1
    rwa [(he ⟨w, hwC⟩).resolve_right fun h => hwr h.1] at this
  rw [connectedComponentIn_eq hw, connectedComponentIn_eq hw']

end Manifold3.OpenPieces

end
