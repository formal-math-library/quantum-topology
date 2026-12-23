import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FlipRegion
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SquareArcs

/-!
# The square of an exchanged edge

When two triangulations are matched off an edge that separates two faces, the edge left over in
the second triangulation separates two faces as well, its square is the square of the first edge
turned, and it can be straightened to a diagonal by an isotopy supported in that square.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold

namespace Canon

/-- The open diagonals are in the open square. -/
lemma openSegment_diagonal_subset (k : Fin 4) :
    openSegment ℝ (squareVertex k) (squareVertex (k + 2)) ⊆ openQuadSquare := by
  rintro z ⟨s, t, hs, ht, hst, rfl⟩
  fin_cases k <;> simp [squareVertex, openQuadSquare] <;> (repeat' constructor) <;> linarith

/-- The open segment between two points is the image of the open unit interval. -/
lemma lineMap_image_Ioo (x y : EuclideanPlane) :
    (fun s : ℝ => AffineMap.lineMap x y s) '' Ioo 0 1 = openSegment ℝ x y :=
  (openSegment_eq_image_lineMap ℝ x y).symm

namespace IdealTriangulation

variable {S : MarkedSurface} {T U : IdealTriangulation S} {a : Fin T.numEdges}
  {π : Fin T.numEdges ≃ Fin U.numEdges} {φ : S.carrier ≃ₜ S.carrier}

/-- An edge that separates two faces is an interior edge. -/
lemma isInterior_of_sides {f₁ f₂ : Fin T.numFaces} {n₁ n₂ : Fin 3} (hne : (f₁, n₁) ≠ (f₂, n₂))
    (h₁ : T.side f₁ n₁ = a) (h₂ : T.side f₂ n₂ = a) : (T.edge a).IsInterior := by
  refine (T.edge a).isInterior_or_isBoundary.resolve_right fun hb => ?_
  obtain ⟨q, hq⟩ := ncard_eq_one.1 (T.ncard_boundary a hb)
  exact hne ((hq.subset (show (f₁, n₁) ∈ _ from h₁)).trans
    (hq.subset (show (f₂, n₂) ∈ _ from h₂)).symm)

/-- **Square of an exchanged edge**: it is the old square turned, and the new edge straightens to
the turned diagonal by an isotopy supported in the square. -/
theorem MatchesOff.exists_square_turn (h : T.MatchesOff U a π φ) {f₁ f₂ : Fin T.numFaces}
    {n₁ n₂ : Fin 3} (hne : f₁ ≠ f₂) (h₁ : T.side f₁ n₁ = a) (h₂ : T.side f₂ n₂ = a)
    {H : EuclideanPlane → S.carrier} (hH : T.IsQuadChart f₁ n₁ f₂ n₂ H) :
    ∃ g₁ m₁ g₂ m₂, ∃ d : Fin 4, g₁ ≠ g₂ ∧ U.side g₁ m₁ = π a ∧ U.side g₂ m₂ = π a ∧
      (∀ k, π (T.quadSide f₁ n₁ f₂ n₂ (k + d)) = U.quadSide g₁ m₁ g₂ m₂ k) ∧
      ∃ φ₁ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId φ₁ ∧
        (∀ x ∉ T.edgeRegion a, φ₁ x = x) ∧
        φ₁ '' (φ.symm '' (U.edge (π a)).inner) =
          H '' openSegment ℝ (squareVertex (1 + d)) (squareVertex (1 + d + 2)) := by
  classical
  have h₂₁ : T.side f₂ n₂ = T.side f₁ n₁ := h₂.trans h₁.symm
  rcases U.exists_sides_of_isInterior ((h.isInterior_iff a).2
      (isInterior_of_sides (fun e => hne (congrArg Prod.fst e)) h₁ h₂)) with
    ⟨g, m, k₀, k₁⟩ | ⟨g₁, m₁, g₂, m₂, hg, k₁, k₂⟩
  · exfalso
    obtain ⟨f, n, e₀, e₁⟩ := h.symm.exists_folded k₀ k₁
    rw [π.symm_apply_apply] at e₀ e₁
    have hn : (f, n) ≠ (f, n + 1) := fun e =>
      (show ∀ m : Fin 3, m ≠ m + 1 by decide) n (congrArg Prod.snd e)
    rcases TriangleGluing.incidences_eq_or_eq_or_eq (G := T.gluing) (a := (f₁, n₁))
      (b := (f₂, n₂)) (c := (f, n)) h₁ h₂ e₀ with e | e | e
    · exact hne (congrArg Prod.fst e)
    all_goals
      rcases TriangleGluing.incidences_eq_or_eq_or_eq (G := T.gluing) (a := (f₁, n₁))
        (b := (f₂, n₂)) (c := (f, n + 1)) h₁ h₂ e₁ with e' | e' | e'
      · exact hne (congrArg Prod.fst e')
      all_goals first
        | exact hn (e.symm.trans e')
        | exact hne ((congrArg Prod.fst e).trans (congrArg Prod.fst e').symm)
        | exact hne ((congrArg Prod.fst e').trans (congrArg Prod.fst e).symm)
  have k₂₁ : U.side g₂ m₂ = U.side g₁ m₁ := k₂.trans k₁.symm
  obtain ⟨H', hH'⟩ := U.exists_quadChart k₂₁ hg
  refine ⟨g₁, m₁, g₂, m₂, ?_⟩
  have hsub : openQuadSquare ⊆ quadSquare := interior_quadSquare ▸ interior_subset
  have hO : IsOpen openQuadSquare := interior_quadSquare ▸ isOpen_interior
  have hRT : H '' openQuadSquare = T.edgeRegion a := h₁ ▸ hH.image_eq_edgeRegion h₂₁ hne
  have hRU : H' '' openQuadSquare = U.edgeRegion (π a) := k₁ ▸ hH'.image_eq_edgeRegion k₂₁ hg
  have himg : H '' interior quadSquare = (φ.symm ∘ H') '' interior quadSquare := by
    rw [interior_quadSquare, image_comp, hRT, hRU, ← h.image_edgeRegion]
    exact (φ.symm_image_image _).symm
  obtain ⟨ψ, hψc, hψ, hψi, hψf, hψe⟩ := exists_lift_of_convex isCompact_quadSquare convex_quadSquare
    interior_quadSquare_nonempty isCompact_quadSquare convex_quadSquare
    interior_quadSquare_nonempty hH.continuousOn
    (φ.symm.continuous.comp_continuousOn hH'.continuousOn) hH.finite_fibre
    (fun y => (hH'.finite_fibre (φ y)).subset fun z ⟨hz, hy⟩ => ⟨hz, φ.symm_apply_eq.1 hy⟩)
    (by rw [interior_quadSquare]; exact hH.eq_of_apply_eq)
    (fun x hx z hz e => hH'.eq_of_apply_eq x (interior_quadSquare ▸ hx) z hz (φ.symm.injective e))
    himg
  rw [interior_quadSquare] at hψi
  have hv : ∀ z ∈ frontier quadSquare, ψ z ∈ range squareVertex ↔ z ∈ range squareVertex :=
    fun z hz => by
      have hz' := isCompact_quadSquare.isClosed.frontier_subset hz
      rw [← hH.mem_marked_iff _ (hψ.mapsTo hz'), hψe z hz', ← hH'.mem_marked_iff _ hz']
      exact apply_mem_marked_iff h.isotopic.symm
  obtain ⟨c, hc⟩ := interior_quadSquare_nonempty
  rw [interior_quadSquare] at hc
  have ho : IsOrientationPreservingAt ψ c := by
    refine (hH.positive _ (hψi.mapsTo hc)).isOrientationPreservingAt hO hc (hψc.mono hsub)
      (hψ.injOn.mono hsub) hO (hψi.mapsTo hc) (hH.continuousOn.mono hsub) hH.injOn ?_
    refine ((hH'.positive c hc).comp_isotopicToId h.isotopic.symm hO hc
      (hH'.continuousOn.mono hsub) hH'.injOn).congr ?_
    filter_upwards [hO.mem_nhds hc] with v hv'
    exact (hψe v (hsub hv')).symm
  obtain ⟨d, hd⟩ := exists_rotation_square hψc hψ.injOn hψi.mapsTo hψf.mapsTo hv hc ho
  refine ⟨d, hg, k₁, k₂, fun k => ?_, ?_⟩
  · obtain ⟨z, hz⟩ : (openSegment ℝ (squareVertex k) (squareVertex (k + 1))).Nonempty :=
      ⟨_, 2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
    have hzq : z ∈ quadSquare := convex_quadSquare.segment_subset
      (isCompact_quadSquare.isClosed.frontier_subset (squareVertex_mem_frontier k))
      (isCompact_quadSquare.isClosed.frontier_subset (squareVertex_mem_frontier (k + 1)))
      (openSegment_subset_segment ℝ _ _ hz)
    have hq := quadSide_ne h₂₁ hne (k + d)
    rw [h₁] at hq
    have hin : φ (H (ψ z)) ∈ (U.edge (π (T.quadSide f₁ n₁ f₂ n₂ (k + d)))).inner :=
      h.image_inner _ hq ▸ mem_image_of_mem φ (hH.mapsTo_side (k + d) ((hd k).2 hz))
    rw [hψe z hzq, Function.comp_apply, φ.apply_symm_apply] at hin
    by_contra hne'
    exact (U.edge_disjoint hne').notMem_of_mem_left hin (hH'.mapsTo_side k hz)
  · set x := squareVertex 1
    set y := squareVertex 3
    have hline : MapsTo (fun s : ℝ => AffineMap.lineMap x y s) (Icc 0 1) quadSquare :=
        fun s hs => by
      refine convex_quadSquare.segment_subset (x := x) (y := y) ?_ ?_
        (segment_eq_image_lineMap ℝ x y ▸ mem_image_of_mem _ hs)
      all_goals exact isCompact_quadSquare.isClosed.frontier_subset (squareVertex_mem_frontier _)
    have hxy : x ≠ y := fun e => absurd (injective_squareVertex e) (by decide)
    have hlineo : MapsTo (fun s : ℝ => AffineMap.lineMap x y s) (Ioo 0 1) openQuadSquare :=
      fun s hs => openSegment_diagonal_subset 1 (lineMap_image_Ioo x y ▸ mem_image_of_mem _ hs)
    have e₀ : ψ x = squareVertex (1 + d) := (hd 1).1
    have e₁ : ψ y = squareVertex (1 + d + 2) := (hd 3).1.trans (congrArg squareVertex
      ((show ∀ e : Fin 4, 3 + e = 1 + e + 2 by decide) d))
    have hne₂ : squareVertex (1 + d) ≠ squareVertex (1 + d + 2) := fun e =>
      (show ∀ e : Fin 4, e ≠ e + 2 by decide) _ (injective_squareVertex e)
    have hcl : ∀ p q : EuclideanPlane, Continuous fun s : ℝ => AffineMap.lineMap p q s := fun p q =>
      AffineMap.lineMap_continuous
    obtain ⟨φ₁, hφ₁, hfix, hmove⟩ := hH.exists_isotopy h₂₁ hne
      (u := fun s => ψ (AffineMap.lineMap x y s))
      (v := fun s => AffineMap.lineMap (squareVertex (1 + d)) (squareVertex (1 + d + 2)) s)
      (hψc.comp (hcl x y).continuousOn hline)
      (hψ.injOn.comp (AffineMap.lineMap_injective ℝ hxy).injOn hline)
      (fun s hs => hψi.mapsTo (hlineo hs))
      (by simpa using hψf.mapsTo (squareVertex_mem_frontier 1))
      (by simpa using hψf.mapsTo (squareVertex_mem_frontier 3))
      (hcl _ _).continuousOn (AffineMap.lineMap_injective ℝ hne₂).injOn
      (fun s hs => openSegment_diagonal_subset _ (lineMap_image_Ioo _ _ ▸ mem_image_of_mem _ hs))
      (by simpa using e₀) (by simpa using e₁)
    refine ⟨φ₁, hφ₁, h₁ ▸ hfix, ?_⟩
    have harc : φ.symm '' (U.edge (π a)).inner =
        (H ∘ fun s : ℝ => ψ (AffineMap.lineMap x y s)) '' Ioo 0 1 := by
      rw [← k₁, ← hH'.image_diagonal, ← lineMap_image_Ioo, image_image, image_image]
      exact image_congr fun s hs => (hψe _ (hline (Ioo_subset_Icc_self hs))).symm
    rw [harc, hmove, image_comp, lineMap_image_Ioo]

end IdealTriangulation

end Canon

end
