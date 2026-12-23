/-
The embedding of a cell of a homotopy colimit in a cell of a framed flow category.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Embeddings.CellCollapse
import Canon.Lemmas.StatementNotions.KhovanovFlow.Realization.CellDerivative
import Canon.Lemmas.StatementNotions.KhovanovFlow.Realization.Comparison

/-!
# The collapse of the embedding of a cell

A cell of a homotopy colimit over the cube is embedded in a cell of a framed flow category.  The
collapse of the embedding is a homotopy equivalence of the quotients of the two cells by their
boundaries.

## Main results

* `StatementNotions.KhovanovFlow.exists_basedHomotopyEquiv_cellPoint`: the homotopy equivalence.
-/

universe u

open CategoryTheory Bicategory Burnside Topology ContinuousMap Module Set

namespace StatementNotions.KhovanovFlow

variable {n N b : ℕ} {d e : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}

/-- The dimension of the cell of a vertex is that of the cell of a framed flow category. -/
theorem finrank_coneDirection_eq {u : Cube n} (hN : b + u.weight ≤ N) :
    finrank ℝ (ConeDirection u (sphereDimension b d e)) =
      finrank ℝ (BoxCoordinate (fun i => d i + e i) (b + u.weight) → ℝ) := by
  have h : ∀ m ≤ N, Fintype.card {i : Fin N // (i : ℕ) < m} = m := fun m hm =>
    (Fintype.card_congr (Fin.castLEOrderIso hm).toEquiv.symm).trans (Fintype.card_fin m)
  rw [finrank_coneDirection, finrank_fintype_fun_eq_card]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Finset.sum_add_distrib]
  rw [h _ hN, h b (by omega)]
  omega

variable {J : FlowFraming (CubeFlowCategory n) (FlowCategory.level b) d}
  {κ : Shift (FlowCategory F) (FlowCategory.level b) e}
  (T : ((J.pullback F).extend κ).Thickening) (T' : J.Thickening) (hr : T'.radius = T.radius)
  (hb : T'.bound = T.bound)

/-- The points of the interior of a cell go to the interior. -/
theorem cellPoint_mem_interior (x : FlowCategory F)
    {k : CellData (sphereDimension b d e) x.vertex}
    (hk : k ∉ coneBoundary x.vertex {b | ∃ j, b j = 0 ∨ b j = 1}) :
    (cellPoint T T' hr hb x k).1 ∈ T.interior (x.level b) := by
  have hs : k.1.1 ≠ 1 := fun h => by
    by_cases hu : x.vertex = bottom n
    · rw [k.1.2 hu] at h
      exact zero_ne_one h
    · exact hk (Or.inl ⟨hu, Or.inr h⟩)
  have ht : ∀ j, k.2.2 j ≠ 0 ∧ k.2.2 j ≠ 1 := fun j =>
    not_or.1 fun h => hk (Or.inr (Or.inr ⟨j, h⟩))
  have h1 := embed_mem_interior T' (s := k.1.1) (t := coordinates k.2.2)
    ⟨k.1.1.2.1, unitInterval.lt_one_iff_ne_one.2 hs⟩ (fun h => congrArg Subtype.val (k.1.2 h))
    k.2.1 (fun j => ⟨unitInterval.pos_iff_ne_zero.2 (ht _).1,
      unitInterval.lt_one_iff_ne_one.2 (ht _).2⟩) fun i hi hi' h0 => ?_
  · rwa [hr, hb] at h1
  · rw [hr, hb] at h0
    obtain ⟨v, f, p, q, hv, hc, hs0⟩ := exists_eq_glue T T' hr hb x k hi hi' h0
    by_cases hvb : v = bottom n
    · refine hk (Or.inl ⟨fun hu => ?_, Or.inl (hs0 hvb)⟩)
      rw [hu, weight_bottom] at hi'
      omega
    · have h2 : dropped v (bottom n) ⊆ dropped x.vertex (bottom n) := by
        rw [← dropped_union_dropped f (toBottom v)]
        exact Finset.subset_union_right
      refine hk (Or.inr (Or.inl ⟨dropped v (bottom n), h2.ssubset_of_ne fun h => ?_, ?_, ?_⟩))
      · have h3 := congrArg Finset.card h
        rw [card_dropped_bottom, card_dropped_bottom] at h3
        omega
      · rw [← Finset.card_pos, card_dropped_bottom]
        exact Nat.pos_of_ne_zero fun h => hvb (Cube.eq_zero_of_weight_eq_zero h)
      · rw [hc]
        exact slack_glue (disjoint_dropped _ _ _) q.2

/-- **The embedding of a cell is a homotopy equivalence.**  The collapse of the embedding of a cell
of a homotopy colimit in a cell of a framed flow category is a homotopy equivalence of the quotients
of the cells by their boundaries. -/
theorem exists_basedHomotopyEquiv_cellPoint (hJ : IsTransverseFamily fun _ => J)
    (x : FlowCategory F) {P P' : Type*} [TopologicalSpace P] [T2Space P] [TopologicalSpace P']
    [T2Space P'] {p : P} {p' : P'} {c : T.cell (x.level b) → P}
    {c' : CellData (sphereDimension b d e) x.vertex → P'}
    (hc : IsCellQuotient (cellBoundary T x) p c)
    (hc' : IsCellQuotient (coneBoundary x.vertex {b | ∃ j, b j = 0 ∨ b j = 1}) p' c') :
    ∃ f : BasedHomotopyEquiv p p', (∀ k, f.toFun.1 (c (cellPoint T T' hr hb x k)) = c' k) ∧
      ∀ a, a ∉ range (cellPoint T T' hr hb x) → f.toFun.1 (c a) = p' := by
  have hN : b + x.vertex.weight ≤ N := J.level_le ⟨x.vertex, PUnit.unit⟩
  obtain ⟨L, hL, hLi⟩ := exists_hasFDerivAt_embed (e := e) hJ T.radius_pos T.bound_pos hN
  have hvec : ∀ w (hw : w ∈ coneInterior x.vertex (sphereDimension b d e)),
      embedVector J T.radius T.bound w = unitCoordinates T.bound T.radius (x.level b)
        (cellPoint T T' hr hb x (coneChart x.vertex _ ⟨w, hw⟩)).1 := fun w hw =>
    congrArg _ (dif_pos (add_mem_permutohedron hw))
  have hmem : ∀ w (hw : w ∈ coneInterior x.vertex (sphereDimension b d e)),
      unitCoordinates T.bound T.radius (x.level b)
        (cellPoint T T' hr hb x (coneChart x.vertex _ ⟨w, hw⟩)).1 ∈ openCube _ := fun w hw =>
    (unitCoordinates_mem_openCube_iff T _ _).2 (cellPoint_mem_interior T T' hr hb x
      (IsCellQuotient.notMem_of_range_eq (range_coneChart _ _) _))
  refine hc.exists_basedHomotopyEquiv_collapse hc' (isOpen_openCube _) (convex_openCube _)
    (isOpenEmbedding_boxChart T _) (range_boxChart T x) (isOpen_coneInterior _ _)
    (convex_coneInterior _ _) (isOpenEmbedding_coneChart _ _) (range_coneChart _ _)
    (continuous_cellPoint T T' hr hb x) (injective_cellPoint T T' hr hb x)
    (e := embedVector J T.radius T.bound) (fun w hw => ?_) (fun w => ?_) (coneCenter_mem _ _) hL hLi
    (finrank_coneDirection_eq hN)
  · rw [hvec w hw]
    exact hmem w hw
  · exact injective_unitCoordinates T _
      ((unitCoordinates_boxChart T _ _).trans (hvec w.1 w.2))

end StatementNotions.KhovanovFlow
