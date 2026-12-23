import Canon.Other.Proofs.Lemmas.Skein.Peripheral.RoundLoop
import Mathlib.Topology.Connected.Basic

/-!
# Motions of a punctured surface extend over the punctures

A continuous family of homeomorphisms of the complement of isolated points that starts at the
identity fixes each of these ends: its members extend to homeomorphisms of the whole surface that
fix the points.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Metric Function TopologicalSpace Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S]
  {U : Opens S}

/-- The last member of a family of homeomorphisms of `U` starting at the identity, extended by
the identity, is continuous at a puncture. -/
private lemma continuousAt_extend {e : ℂ → S} {v : S} (he : IsPunctureChart I U e v)
    {T T' : ℝ → U → U} (hT : Continuous fun p : ℝ × U => T p.1 p.2)
    (hT' : Continuous fun p : ℝ × U => T' p.1 p.2) (hinv : ∀ s x, T' s (T s x) = x)
    (h0 : ∀ x, T 0 x = x) (g : S → S) (hg : ∀ x : U, g x = T 1 x) (hgv : g v = v) :
    ContinuousAt g v := by
  intro N hN
  rw [hgv] at hN
  rw [Filter.mem_map]
  have hN' : e ⁻¹' N ∈ 𝓝 (0 : ℂ) :=
    he.contMDiff.continuous.continuousAt.preimage_mem_nhds (by rwa [he.apply_zero])
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN'
  have hsphere : e '' sphere 0 ρ ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact he.mem_of_ne_zero fun h => hρ.ne' (by simpa [h] using (mem_sphere.1 hz).symm)
  let K : Set U := Subtype.val ⁻¹' (e '' sphere 0 ρ)
  have hK : IsCompact K := Topology.IsInducing.subtypeVal.isCompact_preimage'
    ((isCompact_sphere _ _).image he.contMDiff.continuous) (by simpa using hsphere)
  let K' : Set U := (fun p : ℝ × U => T' p.1 p.2) '' (Icc 0 1 ×ˢ K)
  have hK' : IsClosed (Subtype.val '' K' : Set S) :=
    (((isCompact_Icc.prod hK).image hT').image continuous_subtype_val).isClosed
  have hv : v ∈ e '' ball 0 ρ ∩ (Subtype.val '' K')ᶜ :=
    ⟨⟨0, mem_ball_self hρ, he.apply_zero⟩, fun ⟨x, _, hx⟩ => he.notMem (hx ▸ x.2)⟩
  refine Filter.mem_of_superset (((he.isOpenEmbedding.isOpenMap _ isOpen_ball).inter
    hK'.isOpen_compl).mem_nhds hv) ?_
  rintro y ⟨⟨z, hz, rfl⟩, hy⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [mem_preimage, he.apply_zero, hgv]
    exact mem_of_mem_nhds hN
  let x : U := ⟨e z, he.mem_of_ne_zero hz0⟩
  have hc : Continuous fun s => (T s x : S) :=
    continuous_subtype_val.comp (hT.comp (continuous_id.prodMk continuous_const))
  have hpath : (fun s => (T s x : S)) '' Icc 0 1 ⊆ e '' ball 0 ρ ∪ (e '' closedBall 0 ρ)ᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    by_cases hm : (T s x : S) ∈ e '' closedBall 0 ρ
    · obtain ⟨w, hw, hwx⟩ := hm
      rcases (mem_closedBall.1 hw).lt_or_eq with h | h
      · exact .inl ⟨w, h, hwx⟩
      · exact absurd ⟨x, ⟨(s, T s x), ⟨hs, w, h, hwx⟩, hinv s x⟩, rfl⟩ hy
    · exact .inr hm
  have hsub := (isPreconnected_Icc.image _ hc.continuousOn).subset_or_subset
    (he.isOpenEmbedding.isOpenMap _ isOpen_ball)
    ((isCompact_closedBall _ _).image he.contMDiff.continuous).isClosed.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) hpath
  rcases hsub with h | h
  · obtain ⟨w, hw, hwx⟩ := h ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    show g (e z) ∈ N
    dsimp only at hwx
    rw [show g (e z) = g x from rfl, hg, ← hwx]
    exact hball (ball_subset_closedBall hw)
  · refine absurd ?_ (h ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
    show (T 0 x : S) ∈ _
    rw [h0]
    exact ⟨z, ball_subset_closedBall hz, rfl⟩

/-- The last member of a family of homeomorphisms of `U` starting at the identity extends to a
homeomorphism fixing the punctures. -/
theorem exists_homeomorph_extend (hcharts : ∀ v ∉ U, ∃ e : ℂ → S, IsPunctureChart I U e v)
    {T T' : ℝ → U → U} (hT : Continuous fun p : ℝ × U => T p.1 p.2)
    (hT' : Continuous fun p : ℝ × U => T' p.1 p.2) (hl : ∀ s x, T' s (T s x) = x)
    (hr : ∀ s x, T s (T' s x) = x) (h0 : ∀ x, T 0 x = x) :
    ∃ h : S ≃ₜ S, (∀ x : U, h x = T 1 x) ∧ ∀ v ∉ U, h v = v := by
  classical
  let g : (ℝ → U → U) → S → S := fun T x => if hx : x ∈ U then T 1 ⟨x, hx⟩ else x
  have hgU : ∀ (T : ℝ → U → U) (x : U), g T x = T 1 x := fun T x => dif_pos x.2
  have hgv : ∀ (T : ℝ → U → U), ∀ v ∉ U, g T v = v := fun T v hv => dif_neg hv
  have h0' : ∀ x, T' 0 x = x := fun x => by conv_lhs => rw [← h0 x, hl]
  have hcont : ∀ T T' : ℝ → U → U, (Continuous fun p : ℝ × U => T p.1 p.2) →
      (Continuous fun p : ℝ × U => T' p.1 p.2) → (∀ s x, T' s (T s x) = x) →
      (∀ x, T 0 x = x) → Continuous (g T) := fun T T' hT hT' hl h0 => by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ U
    · refine (U.2.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, hx⟩)).1 ?_
      exact ((continuous_subtype_val.comp (hT.comp (continuous_const.prodMk continuous_id))).congr
        fun x => (hgU T x).symm).continuousAt
    · obtain ⟨e, he⟩ := hcharts x hx
      exact continuousAt_extend he hT hT' hl h0 _ (hgU T) (hgv T x hx)
  have hinv : ∀ T T' : ℝ → U → U, (∀ s x, T' s (T s x) = x) → ∀ x, g T' (g T x) = x :=
    fun T T' hl x => by
    by_cases hx : x ∈ U
    · rw [show g T x = T 1 ⟨x, hx⟩ from dif_pos hx, hgU, hl]
    · rw [hgv T x hx, hgv T' x hx]
  exact ⟨⟨⟨g T, g T', hinv T T' hl, hinv T' T hr⟩, hcont T T' hT hT' hl h0,
    hcont T' T hT' hT hr h0'⟩, hgU T, hgv T⟩

end Canon.Skein

end
