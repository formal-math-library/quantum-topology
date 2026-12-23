import Canon.Lemmas.Manifold3.SeifertFibred.Base
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred

/-!
# Sections outside fibred tubes, as maps

When the open fibred tubes around some fibres of a Seifert fibred 3-manifold are removed, a circle
bundle over the space of the remaining fibres is left.  The sections of this bundle are recorded by
their images.

## Main results

* `Manifold3.SeifertFibration.isSectionOff_iff_existsUnique`: in a closed manifold these are the
  images of the continuous sections, one section for each image.
-/

open Set Topology

namespace Manifold3.SeifertFibration

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- The open part of a fibred solid torus is a union of fibres. -/
theorem FibredTube.mem_openPart_of_fibres (V : S.FibredTube) {x y : M} (h : S.fibres x y)
    (hx : x ∈ V.openPart) : y ∈ V.openPart := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := V.mem_range_of_rel _ y h (mem_range_self _)
  obtain ⟨θ, rfl⟩ := (V.rel_toFun_iff a b).1 h
  exact ⟨_, by simpa [solidTorusAct_fst, Circle.norm_coe] using ha, rfl⟩

/-- **A section outside the tubes is a continuous section of the circle bundle that remains.**  In a
closed 3-manifold a set is a section outside the open tubes exactly when it is the image of a
continuous map from the space of the remaining fibres which chooses a point on each of them, and
then it is the image of only one such map. -/
theorem isSectionOff_iff_existsUnique [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [CompactSpace M]
    {r : ℕ} (V : Fin (r + 1) → S.FibredTube) (σ : Set M) :
    S.IsSectionOff V σ ↔ ∃! s : C(↥(S.fibreMk '' (⋃ i, (V i).openPart)ᶜ), M),
      (∀ q, S.fibreMk (s q) = q) ∧ range s = σ := by
  have := S.isOrientableManifold.1
  have := S.t2Space_fibreSpace
  constructor
  · rintro ⟨hc, hsub, hu⟩
    have : CompactSpace σ := isCompact_iff_compactSpace.1 hc.isCompact
    let f : σ → ↥(S.fibreMk '' (⋃ i, (V i).openPart)ᶜ) := fun y => ⟨_, y, hsub y.2, rfl⟩
    have hf : Function.Bijective f := by
      refine ⟨fun y z h => ?_, ?_⟩
      · have h' : S.fibres (y : M) z := S.fibreMk_eq_iff.1 (congrArg Subtype.val h)
        exact Subtype.ext ((hu y (hsub y.2)).unique ⟨y.2, S.fibres.refl _⟩ ⟨z.2, h'⟩)
      · rintro ⟨_, x, hx, rfl⟩
        obtain ⟨y, ⟨hy, hxy⟩, -⟩ := hu x hx
        exact ⟨⟨y, hy⟩, Subtype.ext (S.fibreMk_eq_iff.2 (S.fibres.symm hxy))⟩
    have hfc : Continuous f := (S.continuous_fibreMk.comp continuous_subtype_val).subtype_mk _
    let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) hfc
    refine ⟨⟨fun q => e.symm q, continuous_subtype_val.comp e.symm.continuous⟩,
      ⟨fun q => congrArg Subtype.val (e.apply_symm_apply q), ?_⟩, ?_⟩
    · ext y
      exact ⟨fun ⟨q, hq⟩ => hq ▸ (e.symm q).2,
        fun hy => ⟨e ⟨y, hy⟩, congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩)⟩⟩
    · rintro s ⟨hs, rfl⟩
      ext q
      have h : f ⟨s q, mem_range_self q⟩ = q := Subtype.ext (hs q)
      exact congrArg Subtype.val ((e.symm_apply_eq).2 h.symm).symm
  · rintro ⟨s, ⟨hs, rfl⟩, -⟩
    have hR : IsClosed (⋃ i, (V i).openPart)ᶜ :=
      (isOpen_iUnion fun i => (V i).isOpen_openPart).isClosed_compl
    have : CompactSpace ↥(S.fibreMk '' (⋃ i, (V i).openPart)ᶜ) :=
      isCompact_iff_compactSpace.1 (hR.isCompact.image S.continuous_fibreMk)
    refine ⟨(isCompact_range s.continuous).isClosed, ?_, fun x hx => ?_⟩
    · rintro _ ⟨⟨_, x, hx, rfl⟩, rfl⟩ hq
      obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      exact hx (mem_iUnion.2 ⟨i, (V i).mem_openPart_of_fibres (S.fibreMk_eq_iff.1 (hs _)) hi⟩)
    · refine ⟨s ⟨_, x, hx, rfl⟩,
        ⟨mem_range_self _, S.fibreMk_eq_iff.1 (hs ⟨_, x, hx, rfl⟩).symm⟩, ?_⟩
      rintro _ ⟨⟨q, rfl⟩, hq⟩
      exact congrArg s (Subtype.ext ((hs q).symm.trans (S.fibreMk_eq_iff.2 hq).symm))

end Manifold3.SeifertFibration
