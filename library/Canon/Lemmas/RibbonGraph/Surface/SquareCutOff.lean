/-
Motions of space that carry a diagram over the open square of the plane through such diagrams, cut
off outside the square.
-/
import Canon.Lemmas.RibbonGraph.Surface.FigureEq
import Canon.Lemmas.RibbonGraph.Surface.PlaneStacks
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Motions of space over the open square

A motion of space may carry a diagram over the open square through such diagrams and move points
outside the square. Cut off by a smooth function that is `1` near the diagram and `0` outside the
square, it is fixed outside the interior of the closed cube and does the same to the diagram.

## Main result

* `RibbonGraphB.SurfaceDiagram.isotopicB_of_motion_openSquare`: such a motion gives an isotopy of
  diagrams over the open square.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace Filter
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The closed cube is a 3-ball over the closure of the open square at heights in `[0, 1]`, and
its interior contains everything over the open square at heights in `(0, 1)`. -/
theorem exists_threeBall_openSquare :
    ∃ K : Set ((ℝ × ℝ) × ℝ),
      Nonempty (K ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      K ⊆ closure (openSquareOpens : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1 ∧
      (openSquareOpens : Set (ℝ × ℝ)) ×ˢ Ioo (0 : ℝ) 1 ⊆ interior K := by
  obtain ⟨e⟩ := isThreeBall_of_convex (K := Icc ((0 : ℝ), (0 : ℝ), (0 : ℝ)) (1, 1, 1))
    (convex_Icc _ _) isCompact_Icc ⟨(1 / 2, 1 / 2, 1 / 2), by
      rw [← Icc_prod_Icc, ← Icc_prod_Icc, interior_prod_eq, interior_prod_eq, interior_Icc]
      norm_num⟩
  refine ⟨Icc ((0, 0), 0) ((1, 1), 1), ⟨((Homeomorph.prodAssoc ℝ ℝ ℝ).subtype fun p => ?_).trans
    e⟩, ?_, ?_⟩
  · simp only [mem_Icc, Prod.le_def, Homeomorph.prodAssoc, Homeomorph.homeomorph_mk_coe,
      Equiv.prodAssoc_apply]
    tauto
  · rintro q ⟨⟨hlo, h1⟩, hhi, h2⟩
    refine ⟨?_, h1, h2⟩
    show q.1 ∈ closure openSquare
    rw [openSquare, closure_prod_eq, closure_Ioo zero_ne_one]
    exact ⟨⟨hlo.1, hhi.1⟩, hlo.2, hhi.2⟩
  · rw [← Icc_prod_Icc, ← Icc_prod_Icc, interior_prod_eq, interior_prod_eq, interior_Icc]
    exact Subset.rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Maps of `M × ℝ` that agree near the points of a figure give it the same image. -/
theorem SurfaceFigure.mapSpace_congr_nhds {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℝ × ℝ) M] {T : SurfaceFigure M C} {G G' : M × ℝ → M × ℝ} {P : Set (M × ℝ)}
    (h1 : ∀ z ∈ T.1, z.1 ∈ P) (h2 : ∀ w ∈ T.2, range w.1 ⊆ P)
    (hG : ∀ q ∈ P, G' =ᶠ[𝓝 q] G) : T.mapSpace G' = T.mapSpace G := by
  refine Prod.ext ?_ ?_
  · refine image_congr fun z hz => ?_
    have e := hG _ (h1 z hz)
    have ev : ∀ v, spaceMapDeriv G' z.1 v = spaceMapDeriv G z.1 v := by
      intro v
      unfold spaceMapDeriv
      have e1 : (fun y => (G' y).1) =ᶠ[𝓝 z.1] fun y => (G y).1 :=
        e.mono fun y hy => congrArg Prod.fst hy
      have e2 : (fun y => (G' y).2) =ᶠ[𝓝 z.1] fun y => (G y).2 :=
        e.mono fun y hy => congrArg Prod.snd hy
      rw [e1.mfderiv_eq, e2.mfderiv_eq]
      rfl
    rw [e.self_of_nhds, ev, ev]
  · refine image_congr fun w hw => ?_
    exact Prod.ext (funext fun q => (hG _ (h2 w hw (mem_range_self q))).self_of_nhds) rfl

/-- A motion of space that carries a diagram over the open square through such diagrams gives, cut
off outside the square, an isotopy of diagrams over the square. -/
theorem SurfaceDiagram.isotopicB_of_motion_openSquare
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C} {F F' : SurfaceDiagram openSquareOpens A B}
    {H : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × (ℝ × ℝ) × ℝ => H z.1 z.2))
    (h0 : ∀ q, H 0 q = q) (hfix : ∀ t q, q.2 ∉ Ioo (0 : ℝ) 1 → H t q = q)
    (hst : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (H t) F.support ∧
      ∃ E : SurfaceDiagram openSquareOpens A B, E.figure = F.figure.mapSpace (H t))
    (hend : FurtherNotions.CouponTurn.forgetParameters F'.figure =
      FurtherNotions.CouponTurn.forgetParameters (F.figure.mapSpace (H 1))) : F.IsotopicB F' := by
  obtain ⟨φ, h1, h0', -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := (⊤ : ℕ∞)) 𝓘(ℝ, (ℝ × ℝ) × ℝ) F.isCompact_support.isClosed
    (t := (openSquareOpens : Set (ℝ × ℝ)) ×ˢ (univ : Set ℝ)) (by
      rw [(openSquareOpens.isOpen.prod isOpen_univ).interior_eq]
      exact fun p hp => ⟨F.fst_mem_of_mem_support (p := p) hp, trivial⟩)
  let H' : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun t q => H (φ q * t) q
  have hnear : ∀ t, ∀ q ∈ F.support, H' t =ᶠ[𝓝 q] H t := by
    intro t q hq
    filter_upwards [h1.filter_mono (nhds_le_nhdsSet hq)] with y hy
    show H (φ y * t) y = H t y
    rw [hy, one_mul]
  have hmap : ∀ t, F.figure.mapSpace (H' t) = F.figure.mapSpace (H t) := by
    intro t
    refine SurfaceFigure.mapSpace_congr_nhds (fun z hz => ?_) (fun w hw => ?_) (hnear t)
    · rw [F.support_eq_figure]
      exact Or.inl (mem_image_of_mem _ hz)
    · rw [F.support_eq_figure]
      exact fun x hx => Or.inr (mem_iUnion₂.2 ⟨w, hw, hx⟩)
  obtain ⟨K, hK, hKU, hKi⟩ := exists_threeBall_openSquare
  refine ⟨H', ?_, fun q => ?_, ⟨K, hK, hKU, fun t q hq => ?_⟩, fun t ht => ⟨?_, ?_⟩, ?_⟩
  · refine contMDiff_plane_deformation_iff.2 ?_
    exact (contMDiff_plane_deformation_iff.1 hs).comp
      (((contMDiff_iff_contDiff.1 φ.contMDiff).comp contDiff_snd).mul contDiff_fst |>.prodMk
        contDiff_snd)
  · show H (φ q * 0) q = q
    rw [mul_zero]
    exact h0 q
  · show H (φ q * t) q = q
    by_cases hq' : q ∈ (openSquareOpens : Set (ℝ × ℝ)) ×ˢ (univ : Set ℝ)
    · exact hfix _ _ fun h => hq (hKi ⟨hq'.1, h⟩)
    · rw [h0' q hq', zero_mul]
      exact h0 q
  · intro p hp p' hp' e
    rw [(hnear t p hp).self_of_nhds, (hnear t p' hp').self_of_nhds] at e
    exact (hst t ht).1 hp hp' e
  · obtain ⟨E, hE⟩ := (hst t ht).2
    exact ⟨E, hE.trans (hmap t).symm⟩
  · rw [hend, hmap]

end RibbonGraphB

end
