/-
An annulus cut along disjoint spanning arcs is a family of squares.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.AnnulusCut

/-!
# Annuli cut along spanning arcs

Cut along one of the arcs the annulus is a square, with the rims as its left and right sides, in
which the other arcs run across from left to right.

## Main definitions and results

* `Manifold3.Hyperbolisation.IsRimToRim c`: the arc runs from the inner rim to the outer one.
* `Manifold3.Hyperbolisation.exists_spanning_arcs_model`: the model.

This file contains an auxiliary definition and lemmas only.
-/

open Set Metric Function Topology unitInterval
open Jordan (IsArc)

noncomputable section

namespace Manifold3.Hyperbolisation

/-- An arc of the round annulus from the inner rim to the outer one. -/
structure IsRimToRim (c : C(I, roundAnnulus)) : Prop where
  injective : Injective c
  inner_end : ‖(c 0 : ℂ)‖ = 1
  outer_end : ‖(c 1 : ℂ)‖ = 2
  inner : ∀ t, ‖(c t : ℂ)‖ = 1 ∨ ‖(c t : ℂ)‖ = 2 → t = 0 ∨ t = 1

/-- The range of such an arc is an arc of the plane between the rims. -/
private theorem IsRimToRim.isArc {c : C(I, roundAnnulus)} (hc : IsRimToRim c) :
    IsArc (Subtype.val '' range c) (c 0) (c 1) ∧ ∀ z ∈ Subtype.val '' range c,
      z = (c 0 : ℂ) ∨ z = (c 1 : ℂ) ∨ 1 < ‖z‖ ∧ ‖z‖ < 2 := by
  refine ⟨⟨fun s => (c (projIcc 0 1 zero_le_one s) : ℂ),
    (continuous_subtype_val.comp (c.continuous.comp continuous_projIcc)).continuousOn,
    fun s hs t ht h => ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [projIcc_of_mem _ hs, projIcc_of_mem _ ht] using hc.injective (Subtype.ext h)
  · rw [← range_comp]
    exact Subset.antisymm (image_subset_iff.2 fun s _ => ⟨_, rfl⟩)
      (range_subset_iff.2 fun t => ⟨t, t.2, by simp⟩)
  · simp
  · simp
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    by_cases h : ‖(c t : ℂ)‖ = 1 ∨ ‖(c t : ℂ)‖ = 2
    · rcases hc.inner t h with rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
    · push Not at h
      obtain ⟨h1, h2⟩ := mem_roundAnnulus.1 (c t).2
      exact Or.inr (Or.inr ⟨h1.lt_of_ne' h.1, h2.lt_of_ne h.2⟩)

/-- The lift of an arc through a cut map apart from the cut. -/
private theorem exists_lift_spanArc {h : modelSquare → roundAnnulus} {L₀ : Set ℂ}
    (hh : IsCutMap h (Subtype.val ⁻¹' L₀))
    (hb : ∀ z, (‖(h z : ℂ)‖ = 1 ↔ (z.1 : ℝ) = -1) ∧ (‖(h z : ℂ)‖ = 2 ↔ (z.1 : ℝ) = 1) ∧
      ((h z : ℂ) ∈ L₀ ↔ |(z.2 : ℝ)| = 1))
    {c : C(I, roundAnnulus)} (hc : IsRimToRim c) (hd : ∀ t, (c t : ℂ) ∉ L₀) :
    ∃ e : C(I, modelSquare), IsSpanArc e ∧ range e = h ⁻¹' range c := by
  choose e he using fun t => hh.surjective (c t)
  have hoff : ∀ t, e t ∈ h ⁻¹' (Subtype.val ⁻¹' L₀)ᶜ := fun t => by
    simpa [he] using hd t
  have hcon : Continuous e := by
    have hZ : CompactSpace (h ⁻¹' range c) :=
      isCompact_iff_compactSpace.1 (((isCompact_range c.continuous).isClosed.preimage
        hh.continuous).isCompact)
    have hinj : Injective fun z : h ⁻¹' range c => h z := fun z w hzw => by
      obtain ⟨t, ht⟩ := z.2
      obtain ⟨s, hs⟩ := w.2
      exact Subtype.ext (hh.injOn (fun h' => hd t (by rw [ht]; exact h'))
        (fun h' => hd s (by rw [hs]; exact h')) hzw)
    have hemb := ((hh.continuous.comp continuous_subtype_val).isClosedEmbedding
      hinj).isEmbedding.isInducing
    exact continuous_subtype_val.comp (hemb.continuous_iff.2
      (show Continuous ((fun z : h ⁻¹' range c => h z) ∘ fun t =>
        (⟨e t, ⟨t, (he t).symm⟩⟩ : h ⁻¹' range c)) from c.continuous.congr fun t => (he t).symm))
  have hrim : ∀ t, |((e t).1 : ℝ)| = 1 → t = 0 ∨ t = 1 := fun t ht => by
    refine hc.inner t ?_
    rw [← he t, (hb _).1, (hb _).2.1]
    exact ((abs_eq zero_le_one).1 ht).symm
  have hy : ∀ t, |((e t).2 : ℝ)| < 1 := fun t => (abs_le.2 (e t).2.2).lt_of_ne fun h' => hd t (by
    rw [← he t]
    exact (hb _).2.2.2 h')
  refine ⟨⟨e, hcon⟩,
    ⟨fun s t hst => hc.injective (by rw [← he s, ← he t]; exact congrArg h hst),
      (hb _).1.1 (by rw [ContinuousMap.coe_mk, he]; exact hc.inner_end),
      (hb _).2.1.1 (by rw [ContinuousMap.coe_mk, he]; exact hc.outer_end), hy 0, hy 1,
      fun t ht => hrim t (ht.resolve_right (hy t).ne)⟩, ?_⟩
  refine Subset.antisymm (range_subset_iff.2 fun t => ⟨t, (he t).symm⟩) fun z hz => ?_
  obtain ⟨t, ht⟩ := hz
  exact ⟨t, hh.injOn (hoff t) (show h z ∈ (_ : Set roundAnnulus)ᶜ by
    rw [← ht]
    exact hd t) ((he t).trans ht)⟩

/-- **The model of an annulus cut along disjoint spanning arcs.** -/
theorem exists_spanning_arcs_model {ι : Type} [Finite ι] [Nonempty ι] {c : ι → C(I, roundAnnulus)}
    (hc : ∀ i, IsRimToRim (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
    ∃ (n : ℕ) (f : (Σ _ : Fin n, modelSquare) → roundAnnulus),
      IsCutMap f (⋃ i, range (c i)) ∧
      ∀ z, ((‖(f z : ℂ)‖ = 1 ∨ ‖(f z : ℂ)‖ = 2) ↔ |(z.2.1 : ℝ)| = 1) ∧
        ((‖(f z : ℂ)‖ = 1 ∨ ‖(f z : ℂ)‖ = 2 ∨ f z ∈ ⋃ i, range (c i)) ↔ z.2 ∈ squareRim) := by
  classical
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  obtain ⟨h, hh, hb⟩ := exists_spanning_arc_model (hc i₀).isArc.1 (hc i₀).inner_end
    (hc i₀).outer_end (hc i₀).isArc.2
  have hpre : (Subtype.val ⁻¹' (Subtype.val '' range (c i₀)) : Set roundAnnulus) = range (c i₀) :=
    preimage_image_eq _ Subtype.val_injective
  choose e he her using fun i : {i // i ≠ i₀} => exists_lift_spanArc hh hb (hc i) fun t h' =>
    disjoint_left.1 (hd i.2) (mem_range_self t) (hpre.le h')
  have hde : Pairwise fun i j => Disjoint (range (e i)) (range (e j)) := fun i j hij => by
    show Disjoint _ _
    rw [her, her]
    exact (hd fun e => hij (Subtype.ext e)).preimage h
  obtain ⟨n, f, hf, hfb⟩ := exists_rectangle_model he hde
  rw [hpre] at hh
  set R₁ : Set roundAnnulus := ⋃ i : {i // i ≠ i₀}, range (c i)
  have hR₁ : (⋃ i, range (e i)) = h ⁻¹' R₁ := by simp only [her, R₁, preimage_iUnion]
  rw [hR₁] at hf
  have hall : range (c i₀) ∪ R₁ = ⋃ i, range (c i) := by
    ext z
    simp only [R₁, mem_union, mem_iUnion]
    exact ⟨fun hz => hz.elim (fun h' => ⟨i₀, h'⟩) fun ⟨i, h'⟩ => ⟨i, h'⟩, fun ⟨i, h'⟩ =>
      if hi : i = i₀ then Or.inl (hi ▸ h') else Or.inr ⟨⟨i, hi⟩, h'⟩⟩
  refine ⟨n + 1, h ∘ f, hall ▸ hf.comp hh (disjoint_left.2 fun z hz hz' => ?_), fun z => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz'
    exact disjoint_left.1 (hd i.2.symm) hz hi
  · have hrims : (‖(h (f z) : ℂ)‖ = 1 ∨ ‖(h (f z) : ℂ)‖ = 2) ↔ |((f z).1 : ℝ)| = 1 := by
      rw [(hb _).1, (hb _).2.1, abs_eq zero_le_one, or_comm]
    have hL : h (f z) ∈ range (c i₀) ↔ |((f z).2 : ℝ)| = 1 :=
      (Set.ext_iff.1 hpre _).symm.trans (hb _).2.2
    have h3 := Set.ext_iff.1 hall (h (f z))
    have h4 : h (f z) ∈ R₁ ↔ f z ∈ ⋃ i, range (e i) := (Set.ext_iff.1 hR₁ (f z)).symm
    refine ⟨hrims.trans (hfb z).1, ?_⟩
    rw [← (hfb z).2, comp_apply, ← or_assoc, hrims, ← h3, mem_union, hL, h4, ← or_assoc]
    rfl

end Manifold3.Hyperbolisation
