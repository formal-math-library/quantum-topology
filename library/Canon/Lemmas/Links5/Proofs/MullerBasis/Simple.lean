/-
Simple tangles lie over simple diagrams.
-/
import Canon.Bridge.Proofs.Export.Skein.VerticalLift
import Canon.Bridge.Proofs.Surface.CurveGraph.HomotopicIsotopic
import Canon.Lemmas.Links5.Proofs.MullerBasis.Innermost

/-!
# The shadow of a simple tangle

A tangle of framed curves is simple when it stands vertically over its shadow, without double
points, and no component of the shadow is trivial. Its shadow is then a simple diagram, a union of
topological curves none of which bounds a disc or cuts off a half-disc.

* `Links5.isSimpleTangleDiagram_of_isSimple`: no component can be moved into the boundary past
  nothing else.
* `Links5.isSimpleDiagram_of_isSimple`: no component cuts off a half-disc.
-/

noncomputable section

open Set Topology Skein
open scoped Manifold ContDiff unitInterval

namespace Links5

open Export (loopShadow arcShadow)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {T : Canon.Skein.Tangle F}

/-- The shadow of a tangle. -/
theorem image_fst_image (T : Canon.Skein.Tangle F) :
    Prod.fst '' T.image = (⋃ i, range (loopShadow T i)) ∪ ⋃ j, arcShadow T j '' Icc 0 1 := by
  rw [Canon.Skein.Tangle.image, Canon.Skein.Tangle.support, image_union, image_union, image_iUnion,
    image_iUnion, image_iUnion, image_iUnion]
  simp only [← range_comp, ← image_comp]
  rfl

variable [T2Space F]

/-- **The shadow of a simple tangle** is a diagram none of whose components is trivial. -/
theorem isSimpleTangleDiagram_of_isSimple (hT : T.IsSimple) :
    IsSimpleTangleDiagram (𝓡∂ 2) (Prod.fst '' T.image) := by
  obtain ⟨hemb, hloop, harc⟩ := hT
  have hsys := Export.isLoopArcSystem_shadow hemb
  have hcoe : ∀ j, range (fun t : I => arcShadow T j t) = arcShadow T j '' Icc 0 1 := fun j => by
    rw [← image_univ, ← Subtype.coe_image_univ (Icc (0 : ℝ) 1), image_image]
  refine ⟨T.numLoops, T.numArcs, fun i => range (loopShadow T i), fun j t => arcShadow T j t,
    fun i => ⟨?_, ?_, ?_⟩, fun j => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact Surface.isSimpleClosedCurve_range_of_periodic
      (hsys.isCurveSystem.contMDiff i).continuous (hsys.isCurveSystem.periodic i)
      fun s t e => (hsys.isCurveSystem.eq_imp i i s t e).2
  · exact disjoint_left.2 fun _ ⟨t, ht⟩ hz =>
      (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (hsys.isCurveSystem.isInteriorPoint i t)
        (ht ▸ hz)
  · exact hloop i
  · exact ((hsys.contMDiffOn j).continuousOn.domRestrict.isClosedEmbedding fun x y e =>
      Subtype.ext (hsys.eq_imp j j x x.2 y y.2 e).2).isEmbedding
  · intro t
    rw [hsys.mem_boundary_iff j t t.2, Subtype.ext_iff, Subtype.ext_iff]
    rfl
  · rintro ⟨h, hc, h0, he, hD, x, hx⟩
    let r : ℝ → I := projIcc 0 1 zero_le_one
    have hr : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), r t = ⟨t, ht⟩ := fun t ht => projIcc_of_mem _ ht
    have hr0 : r 0 = 0 := projIcc_left _
    have hr1 : r 1 = 1 := projIcc_right _
    have hmem : ∀ q : ℝ × ℝ, h (r q.1, r q.2) ∈ Prod.fst '' T.image →
        ∃ t ∈ Icc (0 : ℝ) 1, arcShadow T j t = h (r q.1, r q.2) := fun q hq => by
      obtain ⟨t, ht⟩ := hD _ hq
      exact ⟨t, t.2, ht⟩
    refine harc j ⟨fun q => h (r q.1, r q.2), (hc.comp ((continuous_projIcc.comp
      continuous_fst).prodMk (continuous_projIcc.comp continuous_snd))).continuousOn,
      fun t ht => ?_, fun t ht => ?_, fun s hs => ⟨?_, ?_⟩, fun q _ => ⟨fun i u e => ?_,
        fun k hk u hu e => ?_⟩⟩
    · show h (r 0, r t) = _
      rw [hr0, h0, hr t ht]
      rfl
    · show h (r 1, r t) ∈ (𝓡∂ 2).boundary F
      rw [hr1]
      exact connectedComponentIn_subset _ _ (hx _)
    · show h (r s, r 0) = _
      rw [hr0, (he _).1]
      rfl
    · show h (r s, r 1) = _
      rw [hr1, (he _).2]
      rfl
    · obtain ⟨t, ht, e'⟩ := hmem q (by
        rw [image_fst_image]
        exact .inl (mem_iUnion.2 ⟨i, u, e.symm⟩))
      exact hsys.ne_curve j i u t ht (e'.trans e)
    · obtain ⟨t, ht, e'⟩ := hmem q (by
        rw [image_fst_image]
        exact .inr (mem_iUnion.2 ⟨k, u, hu, e.symm⟩))
      exact hk (hsys.eq_imp k j u hu t ht (e'.trans e).symm).1
  · exact fun i i' hii => disjoint_left.2 fun z ⟨t, ht⟩ ⟨t', ht'⟩ =>
      hii (hsys.isCurveSystem.eq_imp i i' t t' (ht.trans ht'.symm)).1
  · exact fun j j' hjj => disjoint_left.2 fun z ⟨t, ht⟩ ⟨t', ht'⟩ =>
      hjj (hsys.eq_imp j j' t t.2 t' t'.2 (ht.trans ht'.symm)).1
  · exact fun i j => disjoint_left.2 fun z ⟨t, ht⟩ ⟨t', ht'⟩ =>
      hsys.ne_curve j i t t' t'.2 (ht'.trans ht.symm)
  · simp only [image_fst_image, hcoe]

/-- **Simple tangles lie over simple diagrams.** -/
theorem isSimpleDiagram_of_isSimple [SecondCountableTopology F] (hT : T.IsSimple) :
    IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' T.image) :=
  isSimpleDiagram_of_isSimpleTangleDiagram (isSimpleTangleDiagram_of_isSimple hT)

end Links5
