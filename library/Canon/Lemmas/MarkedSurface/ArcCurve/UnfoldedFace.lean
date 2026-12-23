/-
A triangulation of a bordered surface has an edge off the boundary.
-/
import Canon.Lemmas.MarkedSurface.ArcCurve.FoldedFace
import Canon.Topology.Surface.MarkedSurface.Bordered

/-!
# The surface of one triangle without gluings

A connected surface cut into ideal triangles along boundary segments alone is one triangle.  Its
three corners are three marked points on the boundary of a disc, which is no bordered surface.

## Main results

* `MarkedSurface.IsBordered.exists_not_isBoundaryEdge`: some edge of a triangulation of a
  bordered surface is not a boundary segment.
-/

open Set Metric Topology Surface Surface.TriangleDisc
open scoped Manifold ContDiff

namespace MarkedSurface

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- **Some edge of a triangulation of a bordered surface is not a boundary segment.** -/
theorem IsBordered.exists_not_isBoundaryEdge {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S}
    (h : IsBordered o M) {n : ℕ} {E : Type*}
    (T : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin n) E)
    (hlink : ∀ f g, Relation.ReflTransGen (FaceLinked T.side) f g) :
    ∃ e, ¬ T.IsBoundaryEdge e := by
  by_contra! hb
  have hM := M.finite_toSet
  have huniq : ∀ {p q : Fin n × Fin 3}, T.side p.1 p.2 = T.side q.1 q.2 → p = q := fun {p q} he =>
    (hb (T.side q.1 q.2)).unique he rfl
  have : Subsingleton (Fin n) := ⟨fun f g => by
    induction hlink f g with
    | refl => rfl
    | tail _ hstep ih =>
      obtain ⟨k, l, he⟩ := hstep
      exact ih.trans (congrArg Prod.fst (huniq (p := (_, k)) (q := (_, l)) he))⟩
  obtain ⟨x₀, hx₀⟩ := (dense_compl_of_finite (K := S) hM).nonempty
  obtain ⟨f, -, -, -, -⟩ := exists_discMap_eq (T := T) hx₀
  -- the three corners are different points
  have hcorner : Function.Injective (cornerPoint T f) := fun i j hij => by
    rw [cornerPoint_eq_cornerLimit T hM, cornerPoint_eq_cornerLimit T hM] at hij
    have hq := Quot.eqvGen_exact
      (IdealRealization.quot_eq_of_cornerLimit_eq T.side_le_two hM _ _ hij)
    have key : ∀ {p q : Fin n × Fin 3}, Relation.EqvGen (CornerGlued T.side) p q → p = q := by
      intro p q hpq
      induction hpq with
      | rel p q hr => exact absurd (huniq hr.2) hr.1
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact congrArg Prod.snd (key hq)
  -- the closed triangle is the surface
  let ψ : closedBall (0 : ℂ) 1 → S := fun z => discMap T f z
  have hψc : Continuous ψ := continuousOn_iff_continuous_domRestrict.1 (continuousOn_discMap hM f)
  have hψi : Function.Injective ψ := fun z w hzw => by
    have hzw' : discMap T f z = discMap T f w := hzw
    by_cases hz : (z : ℂ) ∈ range corner
    · obtain ⟨i, hi⟩ := hz
      obtain ⟨j, hj⟩ := (discMap_mem_iff hM w.2).1
        (hzw' ▸ (discMap_mem_iff hM z.2).2 ⟨i, hi⟩)
      rw [← hi, ← hj, discMap_corner, discMap_corner] at hzw'
      exact Subtype.ext (by rw [← hi, ← hj, hcorner hzw'])
    · have hw : (w : ℂ) ∉ range corner := fun hw =>
        hz ((discMap_mem_iff hM z.2).1 (hzw' ▸ (discMap_mem_iff hM w.2).2 hw))
      rw [discMap_eq (coord_mem_idealTriangle z.2 hz),
        discMap_eq (coord_mem_idealTriangle w.2 hw)] at hzw'
      rcases T.faceMap_eq_faceMap_iff.1 (Subtype.ext hzw') with
        ⟨-, hx⟩ | ⟨k, l, hne, hs, -⟩
      · exact Subtype.ext (coord_injective (congrArg Subtype.val hx :))
      · exact absurd (huniq (p := (f, k)) (q := (f, l)) hs) hne
  have hψs : Function.Surjective ψ := exists_discMap_eq_of_subsingleton T hM f
  have hdisc : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) :=
    ⟨((hψc.isClosedEmbedding hψi).isEmbedding.toHomeomorphOfSurjective hψs).symm⟩
  have hMeq : (M : Set S) = range (cornerPoint T f) := by
    refine Subset.antisymm (fun x hx => ?_) (range_subset_iff.2 fun i => cornerPoint_mem T hM f i)
    obtain ⟨z, rfl⟩ := hψs x
    obtain ⟨i, hi⟩ := (discMap_mem_iff hM z.2).1 hx
    exact ⟨i, show _ = discMap T f z by rw [← hi, discMap_corner]⟩
  -- each of them is on the boundary
  have hbd : range (cornerPoint T f) ⊆ (𝓡∂ 2).boundary S := by
    rintro _ ⟨i, rfl⟩
    have hcl : IsClosed ((𝓡∂ 2).boundary S) := (𝓡∂ 2).isClosed_boundary (n := 1) one_ne_zero
    have hmem : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by simp [closure_Ioo zero_ne_one]
    have hsub : closure (Ioo (0 : ℝ) 1) ⊆ Icc 0 1 :=
      closure_minimal Ioo_subset_Icc_self isClosed_Icc
    have hzero : sideArc i 0 = corner i :=
      eq_corner (sphere_subset_closedBall (sideArc_mem_sphere i (left_mem_Icc.2 zero_le_one)))
        (by rw [coord_sideArc, sideAt_self]; norm_num)
    have hc : ContinuousOn (fun t => discMap T f (sideArc i t)) (Icc 0 1) :=
      (continuousOn_discMap hM f).comp (continuous_sideArc i).continuousOn fun t ht =>
        sphere_subset_closedBall (sideArc_mem_sphere i ht)
    have hkey := (hc.mono hsub).image_closure ⟨0, hmem, rfl⟩
    rw [show (fun t => discMap T f (sideArc i t)) 0 = cornerPoint T f i by
      show discMap T f (sideArc i 0) = _; rw [hzero, discMap_corner]] at hkey
    refine closure_minimal ?_ hcl hkey
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact (discMap_sideArc_mem_boundary_iff hM f i ht0 ht1).2 (hb _)
  refine h.ncard_ne_zero_of_triangle hdisc ?_ ?_
  · rw [hMeq, inter_eq_left.2 hbd, ncard_range_of_injective hcorner, Nat.card_fin]
  · rw [hMeq, ← ModelWithCorners.compl_boundary]
    rw [show range (cornerPoint T f) ∩ ((𝓡∂ 2).boundary S)ᶜ = ∅ from
      eq_empty_of_forall_notMem fun x hx => hx.2 (hbd hx.1), ncard_empty]

end MarkedSurface
