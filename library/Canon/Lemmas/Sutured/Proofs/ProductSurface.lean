/-
Product sutured manifolds are the products of compact surfaces with an interval.
-/
import Canon.Lemmas.Sutured.ProductTop
import Canon.Lemmas.Sutured.SideSurface
import Canon.Manifold.ModelChangeEuclidean

/-!
# The surface of a product sutured manifold

The part `R₊` of the boundary of a sutured manifold is a compact surface whose boundary lies on the
annuli.  So a product sutured manifold, which is described by its own part `R₊`, is the product of
a compact surface without closed components with an interval.

## Main results

* `Sutured.SuturedManifold.exists_chartedSpace_rPlus`: the surface `R₊`.
* `Sutured.SuturedManifold.isProduct_iff_exists_compactSurface`: products of surfaces.
-/

open Set Topology Manifold
open scoped Manifold ContDiff

namespace Sutured.SuturedManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o)

/-- Every point of `R₊` has a half-plane chart, which takes it to the edge of the half-plane exactly
if it lies on an annulus. -/
theorem exists_halfPlaneChart_rPlus (x : γ.rPlus) :
    ∃ e : OpenPartialHomeomorph γ.rPlus (EuclideanHalfSpace 2),
      x ∈ e.source ∧ ((e x).val 0 = 0 ↔ (x : M) ∈ γ.annuli) := by
  by_cases hx : (x : M) ∈ γ.annuli
  · have hP := γ.isSide_rPlus
    obtain ⟨c, hc, hc0⟩ := hP.exists_collar
    obtain ⟨i, z, hiz⟩ := hP.exists_eq_collar_of_mem_annuli x.2 hx
    let d : EuclideanHalfSpace 1 × Circle → γ.rPlus := fun p => c (p.1, (i, p.2))
    have hd : IsOpenEmbedding d := hc.comp (((Homeomorph.refl _).isOpenEmbedding).prodMap
      (.of_continuous_injective_isOpenMap (by fun_prop) (fun a b h => (Prod.ext_iff.1 h).2)
        fun V hV => by
          rw [show (fun w : Circle => (i, w)) '' V = {i} ×ˢ V by
            ext ⟨j, w⟩; simp [eq_comm, and_comm]]
          exact (isOpen_discrete _).prod hV))
    have : Nonempty (EuclideanHalfSpace 1 × Circle) := ⟨(halfLineMk 0, 1)⟩
    obtain rfl : x = d (halfLineMk 0, z) := Subtype.ext (hiz.trans (hc0 i _).symm)
    refine ⟨(hd.toOpenPartialHomeomorph d).symm.trans
      (((OpenPartialHomeomorph.refl _).prod (chartAt (EuclideanSpace ℝ (Fin 1)) z)).trans
        (halfSpaceProdHomeomorph 1).toOpenPartialHomeomorph), ?_, iff_of_true ?_ hx⟩
    · rw [OpenPartialHomeomorph.trans_source]
      refine ⟨by simp, ?_⟩
      rw [mem_preimage, hd.toOpenPartialHomeomorph_left_inv]
      simp
    · rw [OpenPartialHomeomorph.trans_apply, hd.toOpenPartialHomeomorph_left_inv]
      exact (halfSpaceProdHomeomorph_apply_zero 1 _).trans (halfLineCoord_mk_of_nonneg le_rfl)
  · obtain ⟨φ, hφ⟩ := γ.exists_chart_rPlus x hx
    refine ⟨φ.trans (EuclideanHalfSpace.expChart 2), by simp [hφ], iff_of_false ?_ hx⟩
    rw [OpenPartialHomeomorph.trans_apply, EuclideanHalfSpace.expChart_apply]
    simp

/-- **`R₊` is a surface** whose boundary consists of its points on the annuli. -/
theorem exists_chartedSpace_rPlus : ∃ _ : ChartedSpace (EuclideanHalfSpace 2) γ.rPlus,
    ∀ x : γ.rPlus, x ∈ (𝓡∂ 2).boundary γ.rPlus ↔ (x : M) ∈ γ.annuli := by
  choose e he hb using γ.exists_halfPlaneChart_rPlus
  let cs : ChartedSpace (EuclideanHalfSpace 2) γ.rPlus :=
    { atlas := range e, chartAt := e, mem_chart_source := he, chart_mem_atlas := mem_range_self }
  refine ⟨cs, fun x => ?_⟩
  change extChartAt (𝓡∂ 2) x x ∈ frontier (range (𝓡∂ 2)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace, ← hb]
  exact eq_comm

/-- **A sutured manifold is a product exactly when it is `R × [-1, 1]` for a compact surface `R`
without closed components**, with `R × 1` as `R₊`, with `R × -1` as `R₋` and with `∂R × [-1, 1]` as
the annuli and tori `γ`. -/
theorem isProduct_iff_exists_compactSurface :
    γ.IsProduct ↔ ∃ (R : Type) (_ : TopologicalSpace R) (_ : T2Space R) (_ : CompactSpace R)
      (_ : ChartedSpace (EuclideanHalfSpace 2) R) (h : R × Icc (-1 : ℝ) 1 ≃ₜ M),
      (∀ x : R, (connectedComponent x ∩ (𝓡∂ 2).boundary R).Nonempty) ∧
        h '' {p | (p.2 : ℝ) = 1} = γ.rPlus ∧ h '' {p | (p.2 : ℝ) = -1} = γ.rMinus ∧
          h '' {p | p.1 ∈ (𝓡∂ 2).boundary R} = γ.annuli ∪ γ.tori := by
  constructor
  · rintro ⟨ht, hc, h, h1, hb, ha⟩
    obtain ⟨_, hR⟩ := γ.exists_chartedSpace_rPlus
    refine ⟨γ.rPlus, inferInstance, inferInstance,
      isCompact_iff_compactSpace.1 γ.isClosed_rPlus.isCompact, inferInstance, h, fun x => ?_,
      Subset.antisymm ?_ fun x hx => ⟨(⟨x, hx⟩, ⟨1, by norm_num⟩), rfl, h1 ⟨x, hx⟩⟩, hb, ?_⟩
    · obtain ⟨_, hy, hya⟩ := hc x x.2
      rw [connectedComponentIn_eq_image x.2] at hy
      obtain ⟨y, hy, rfl⟩ := hy
      exact ⟨y, hy, (hR y).2 hya⟩
    · rintro _ ⟨⟨y, t⟩, ht, rfl⟩
      obtain rfl : t = ⟨1, by norm_num⟩ := Subtype.ext ht
      exact (h1 y).symm ▸ y.2
    · simp only [hR, ht, union_empty, ha]
  · rintro ⟨R, _, _, _, _, h, hc, h1, hb, ha⟩
    have hmem : ∀ x t, h (x, t) ∈ γ.annuli ∪ γ.tori ↔ x ∈ (𝓡∂ 2).boundary R := fun x t => by
      rw [← ha, h.injective.mem_set_image]
      rfl
    have htop : ∀ x t, h (x, t) ∈ γ.rPlus ↔ (t : ℝ) = 1 := fun x t => by
      rw [← h1, h.injective.mem_set_image]
      rfl
    have hdis : Disjoint γ.annuli γ.tori := disjoint_iUnion_left.2 fun i =>
      ((γ.disjoint_tori_collar i).mono_right (image_subset_range _ _)).symm
    -- a torus would run up to `R₊`
    have ht : γ.tori = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      obtain ⟨⟨x, t⟩, rfl⟩ := h.surjective y
      have hx := (hmem x t).1 (.inr hy)
      have hI : PreconnectedSpace (Icc (-1 : ℝ) 1) :=
        isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
      rcases isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range
        (h.continuous.comp (Continuous.prodMk_right x))) _ _ γ.isClosed_annuli γ.isClosed_tori
        (range_subset_iff.2 fun s => (hmem x s).2 hx) (by
          rw [hdis.inter_eq, inter_empty]) with h' | h'
      · exact disjoint_left.1 hdis (h' ⟨t, rfl⟩) hy
      · exact disjoint_left.1 γ.disjoint_tori (h' ⟨⟨1, by norm_num⟩, rfl⟩) (.inl ((htop _ _).2 rfl))
    rw [ht, union_empty] at ha hmem
    let e : R ≃ₜ γ.rPlus :=
      { toFun := fun x => ⟨h (x, ⟨1, by norm_num⟩), (htop _ _).2 rfl⟩
        invFun := fun y => (h.symm y).1
        left_inv := fun x => by simp
        right_inv := fun y => by
          have h2 := (htop (h.symm y).1 (h.symm y).2).1 (by simp)
          have h3 : ((h.symm y).1, (⟨1, by norm_num⟩ : Icc (-1 : ℝ) 1)) = h.symm y :=
            Prod.ext rfl (Subtype.ext h2.symm)
          exact Subtype.ext ((congrArg h h3).trans (h.apply_symm_apply y))
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let k : γ.rPlus × Icc (-1 : ℝ) 1 ≃ₜ R × Icc (-1 : ℝ) 1 := e.symm.prodCongr (.refl _)
    have him : ∀ A, k.trans h '' (k ⁻¹' A) = h '' A := fun A =>
      (image_comp h k _).trans (congrArg (h '' ·) (image_preimage_eq A k.surjective))
    refine ⟨ht, fun x hx => ?_, k.trans h, fun x => congrArg Subtype.val (e.apply_symm_apply x),
      (him {p | (p.2 : ℝ) = -1}).trans hb, ?_⟩
    · obtain ⟨y, hy, hya⟩ := hc (e.symm ⟨x, hx⟩)
      refine ⟨e y, ?_, (hmem _ _).2 hya⟩
      rw [connectedComponentIn_eq_image hx]
      refine mem_image_of_mem _ ?_
      have := e.continuous.image_connectedComponent_subset _ (mem_image_of_mem _ hy)
      rwa [e.apply_symm_apply] at this
    · refine Eq.trans ?_ ha
      rw [← him]
      congr 1
      ext p
      have := hmem (e.symm p.1) ⟨1, by norm_num⟩
      rwa [show h (e.symm p.1, ⟨1, by norm_num⟩) = (p.1 : M) from
        congrArg Subtype.val (e.apply_symm_apply p.1)] at this

end Sutured.SuturedManifold
