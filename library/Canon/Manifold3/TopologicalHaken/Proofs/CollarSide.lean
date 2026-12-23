/-
The sides of a band about a collared surface in a closed 3-manifold.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Orientable
import Canon.Other.Proofs.Lemmas.Manifold.FlatSide
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides

/-!
# The sides of a band

A closed set that holds the collar of a surface exactly from some height on, and no other point of
the band, is the closure of a flat side.  So in a closed orientable 3-manifold it is an orientable
manifold whose boundary is the surface at that height.

## Main definitions and results

* `NormalSurfaces.Haken.reverseCut`: the collar run backwards.
* `NormalSurfaces.Haken.isOrientableManifold_side`: the side is an orientable manifold, and its
  boundary is the end of the band.
-/

open Set Topology Filter

namespace NormalSurfaces.Haken

variable {M : Type} [TopologicalSpace M]

/-- The cut with the collar run backwards. -/
@[reducible] def reverseCut (C : Canon.TwoSidedCut M) : Canon.TwoSidedCut M where
  surface := C.surface
  collar q := C.collar (q.1, -q.2)
  isCompact := C.isCompact
  isOpenEmbedding :=
    C.isOpenEmbedding.comp ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding
  collar_zero s := by rw [neg_zero, C.collar_zero]

/-- The band of the reversed collar is the band of the heights negated. -/
theorem image_reverseCut (C : Canon.TwoSidedCut M) (J : Set ℝ) :
    (reverseCut C).collar '' (univ ×ˢ J) = C.collar '' (univ ×ˢ (-J)) := by
  ext x
  constructor
  · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨(s, -t), ⟨trivial, by simpa using ht⟩, rfl⟩
  · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨(s, -t), ⟨trivial, ht⟩, by simp⟩

/-- Charts of the collar with the height over a level as first coordinate. -/
theorem exists_collar_chart (C : Canon.TwoSidedCut M)
    (hSi : Canon.manifoldInterior 2 C.surface = univ) (s : C.surface) (a : ℝ) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      C.collar (s, a) ∈ e.source ∧
        ∀ y ∈ e.source, ∃ q, C.collar q = y ∧ e y 0 = q.2 - a := by
  have : Nonempty (C.surface × ℝ) := ⟨(s, a)⟩
  obtain ⟨φ, hφ⟩ := hSi.symm.subset (mem_univ s)
  let L : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    (Homeomorph.prodComm _ _).trans
      (((Homeomorph.refl ℝ).prodCongr (PiLp.continuousLinearEquiv 2 ℝ _).toHomeomorph).trans
        ((Fin.consEquivL (R := ℝ) (M := fun _ => ℝ)).toHomeomorph.trans
          (PiLp.continuousLinearEquiv 2 ℝ _).symm.toHomeomorph))
  let c := C.isOpenEmbedding.toOpenPartialHomeomorph C.collar
  refine ⟨(c.symm.trans (φ.prod (Homeomorph.addRight (-a)).toOpenPartialHomeomorph)).trans
    L.toOpenPartialHomeomorph, ?_, fun y hy => ?_⟩
  · simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ, OpenPartialHomeomorph.symm_source, c,
      IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff, mem_preimage,
      OpenPartialHomeomorph.prod_source]
    refine ⟨mem_range_self _, ?_, trivial⟩
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    exact hφ
  · simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ, OpenPartialHomeomorph.symm_source, c,
      IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff] at hy
    obtain ⟨⟨q, rfl⟩, -⟩ := hy
    refine ⟨q, rfl, ?_⟩
    simp [L, c, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv, sub_eq_add_neg]

variable [T2Space M]

/-- **A side of a band** is an orientable manifold with the end of the band as its boundary. -/
theorem isOrientableManifold_side (hor : Canon.IsOrientableManifold 3 M)
    (hMi : Canon.manifoldInterior 3 M = univ) (C : Canon.TwoSidedCut M)
    (hSi : Canon.manifoldInterior 2 C.surface = univ) [Nonempty C.surface] {P Q : Set M} {a : ℝ}
    (ha : 0 < a) (hP : IsClosed P) (hQ : IsClosed Q) (hdis : Disjoint P Q)
    (hPQ : P ∪ Q = (C.collar '' (univ ×ˢ Ioo (-a) a))ᶜ)
    (hPm : ∀ s t, C.collar (s, t) ∈ P ↔ a ≤ t) :
    Canon.IsOrientableManifold 3 P ∧
      Canon.manifoldBoundary 3 P = Subtype.val ⁻¹' (C.collar '' (univ ×ˢ {a})) := by
  classical
  have := hor.1.2
  choose χ hχ using fun x : M => (hMi.symm.subset (mem_univ x) : x ∈ Canon.manifoldInterior 3 M)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M :=
    { atlas := range χ, chartAt := χ, mem_chart_source := hχ,
      chart_mem_atlas := fun x => mem_range_self x }
  set K := C.collar '' (univ ×ˢ Icc (-a) a) with hK
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  have hKc : IsClosed K :=
    ((isCompact_univ.prod isCompact_Icc).image C.isOpenEmbedding.continuous).isClosed
  set U := (Q ∪ K)ᶜ with hU
  have hUo : IsOpen U := (hQ.union hKc).isOpen_compl
  have hUP : U ⊆ P := fun x hx => ((Set.ext_iff.1 hPQ x).2 fun h => hx (Or.inr
    (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) h))).resolve_right fun h => hx (Or.inl h)
  have hmem : ∀ s t, C.collar (s, t) ∈ U ↔ a < t := fun s t => by
    constructor
    · intro hx
      refine lt_of_le_of_ne ((hPm s t).1 (hUP hx)) fun h => hx (Or.inr ?_)
      exact ⟨(s, t), ⟨trivial, by rw [← h]; exact ⟨(neg_lt_self ha).le, le_rfl⟩⟩, rfl⟩
    · intro ht hx
      rcases hx with hx | ⟨q, ⟨-, hq⟩, e⟩
      · exact disjoint_left.1 hdis ((hPm s t).2 ht.le) hx
      · rw [C.isOpenEmbedding.injective e] at hq
        exact absurd hq.2 (not_le.2 ht)
  set E := C.collar '' (univ ×ˢ ({a} : Set ℝ)) with hE
  have hPU : P = U ∪ E := by
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · by_cases hxU : x ∈ U
      · exact Or.inl hxU
      · rcases not_not.1 hxU with h | ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
        · exact absurd h (disjoint_left.1 hdis hx)
        · exact Or.inr ⟨(s, t), ⟨trivial, le_antisymm ht.2 ((hPm s t).1 hx)⟩, rfl⟩
    · rintro (hx | ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩)
      · exact hUP hx
      · exact (hPm s t).2 (le_of_eq (show t = a from ht).symm)
  have hclU : closure U = P := by
    refine Subset.antisymm (closure_minimal hUP hP) ?_
    rw [hPU]
    refine union_subset subset_closure ?_
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    obtain rfl : t = a := ht
    have hlim : Tendsto (fun r : ℝ => C.collar (s, r)) (𝓝[>] t) (𝓝 (C.collar (s, t))) :=
      ((C.isOpenEmbedding.continuous.comp (Continuous.prodMk_right s)).tendsto t).mono_left
        nhdsWithin_le_nhds
    exact mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun r hr => (hmem s r).2 hr)
  have hfr : frontier U = E := by
    rw [hUo.frontier_eq, hclU, hPU, union_sdiff_left]
    refine sdiff_eq_left.2 (disjoint_left.2 ?_)
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ hx
    exact ((hmem s t).1 hx).ne' ht
  have hflat : Canon.IsFlatSide U := by
    refine ⟨hUo, fun x hx => ?_⟩
    rw [hfr] at hx
    obtain ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ := hx
    obtain rfl : t = a := ht
    obtain ⟨e, he, hiff⟩ := exists_collar_chart C hSi s t
    refine ⟨e, he, fun y hy => ?_⟩
    obtain ⟨⟨s', t'⟩, rfl, h0⟩ := hiff y hy
    rw [hmem, h0, sub_pos]
  have hne : U.Nonempty :=
    ⟨C.collar (Classical.arbitrary _, a + 1), (hmem _ _).2 (by linarith)⟩
  refine ⟨(hflat.isOrientableManifold hne hor).of_homeomorph (Homeomorph.setCongr hclU), ?_⟩
  rw [← Canon.image_manifoldBoundary (Homeomorph.setCongr hclU), hflat.manifoldBoundary_eq, hfr]
  ext x
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ⟨⟨x, hclU.symm.subset x.2⟩, hx, rfl⟩⟩

end NormalSurfaces.Haken
