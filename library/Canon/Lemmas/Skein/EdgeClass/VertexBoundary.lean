/-
A marked point on the boundary is a boundary vertex.
-/
import Canon.Lemmas.Skein.EdgeClass.SideCurve

/-!
# The vertices of the marked points on the boundary

Near a marked point on the boundary there are other boundary points, and these lie on boundary
edges near their ends.  So the ideal vertex of a corner with that marked point is an end of a
boundary edge.

* `Surface.IdealTriangulation.isBoundaryVertex_of_vertexPoint_mem_boundary`.
-/

open scoped Manifold Topology
open Set Filter

noncomputable section

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S]
  {U : TopologicalSpace.Opens S} {F E : Type*}

/-- **A marked point on the boundary is a boundary vertex.** -/
theorem isBoundaryVertex_of_vertexPoint_mem_boundary (T : IdealTriangulation U F E)
    (hfin : ((U : Set S)ᶜ).Finite) {P : F × Fin 3 → S} (hPU : ∀ e, P e ∉ U)
    (hPeq : ∀ e e', P e = P e' ↔ T.vertex e.1 e.2 = T.vertex e'.1 e'.2)
    (hPlim : ∀ e : F × Fin 3, Tendsto (fun x : idealTriangle => (T.faceMap e.1 x : S))
      (comap (fun x : idealTriangle => (x : Fin 3 → ℝ) e.2) (𝓝 1)) (𝓝 (P e)))
    {c : F × Fin 3} (hc : P c ∈ (𝓡∂ 2).boundary S) :
    T.IsBoundaryVertex (T.vertex c.1 c.2) := by
  have := T.finite_faces
  obtain ⟨η, hη, hη2, hfar⟩ : ∃ η > 0, η < 1 / 2 ∧ ∀ e : F × Fin 3, P e ≠ P c →
      ∀ᶠ y in 𝓝 (P c), ∀ x : idealTriangle, 1 - η < (x : Fin 3 → ℝ) e.2 →
        (T.faceMap e.1 x : S) ≠ y := by
    have : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ e : F × Fin 3, P e ≠ P c →
        ∀ᶠ y in 𝓝 (P c), ∀ x : idealTriangle, 1 - η < (x : Fin 3 → ℝ) e.2 →
          (T.faceMap e.1 x : S) ≠ y := by
      refine eventually_all.2 fun e => eventually_imp_distrib_left.2 fun he => ?_
      obtain ⟨u, v, hu, hv, heu, hcv, huv⟩ := t2_separation he
      obtain ⟨ε, hε, hsub⟩ := ((hasBasis_comap_apply_idealTriangle e.2).tendsto_left_iff.1
        (hPlim e)) u (hu.mem_nhds heu)
      filter_upwards [Ioo_mem_nhdsGT hε] with η hη
      filter_upwards [hv.mem_nhds hcv] with y hy x hx h
      have hu' : (T.faceMap e.1 x : S) ∈ u :=
        hsub (show 1 - ε < (x : Fin 3 → ℝ) e.2 by linarith [hη.2])
      exact disjoint_left.1 huv (h ▸ hu') hy
    obtain ⟨η, h, hη⟩ :=
      (this.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
    exact ⟨η, hη.1, hη.2, h⟩
  set C : Set S := ⋃ g, (fun x => (T.faceMap g x : S)) ''
    {x : idealTriangle | ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - η} with hC
  have hCc : IsClosed C :=
    (isCompact_iUnion fun g => (IdealRealization.isCompact_truncated hη).image
      (continuous_subtype_val.comp (T.continuous_faceMap g))).isClosed
  have hcC : P c ∉ C := fun h => by
    obtain ⟨g, x, -, e⟩ := mem_iUnion.1 h
    exact hPU c (e ▸ (T.faceMap g x).2)
  have hfar' : ∀ᶠ y in 𝓝 (P c), ∀ e : F × Fin 3, P e ≠ P c →
      ∀ x : idealTriangle, 1 - η < (x : Fin 3 → ℝ) e.2 → (T.faceMap e.1 x : S) ≠ y :=
    eventually_all.2 fun e => eventually_imp_distrib_left.2 (hfar e)
  obtain ⟨y, ⟨⟨hyC, hyfar⟩, hyP⟩, hyne, hyb⟩ := exists_mem_ne_and_mem_boundary_iff (P c)
    (inter_mem (inter_mem (hCc.isOpen_compl.mem_nhds hcC) hfar')
      ((hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
        (show P c ∈ ((U : Set S)ᶜ \ {P c})ᶜ from fun h => h.2 rfl)))
  have hyU : y ∈ U := by
    by_contra h
    exact hyP ⟨h, hyne⟩
  obtain ⟨e, he, g', l, x', hl, hx', hxe'⟩ :=
    (T.coe_mem_boundary_iff ⟨y, hyU⟩).1 (hyb.2 hc)
  obtain ⟨z, hz⟩ := T.toHomeomorph.surjective ⟨y, hyU⟩
  obtain ⟨g, x, rfl⟩ := IdealRealization.exists_rep z
  replace hz : T.faceMap g x = ⟨y, hyU⟩ := hz
  obtain ⟨i, hi⟩ : ∃ i, 1 - η < (x : Fin 3 → ℝ) i := by
    by_contra h
    push Not at h
    exact hyC (mem_iUnion.2 ⟨g, x, h, congrArg Subtype.val hz⟩)
  have hv : T.vertex g i = T.vertex c.1 c.2 := by
    rw [← hPeq (g, i) c]
    by_contra h
    exact hyfar (g, i) h x hi (congrArg Subtype.val hz)
  refine ⟨g', l, hl ▸ he, ?_⟩
  have hmk : IdealRealization.mk T.side g' x' = IdealRealization.mk T.side g x :=
    T.toHomeomorph.injective (hxe'.trans hz.symm)
  rcases (IdealRealization.mk_eq_mk_iff T.side_le_two).1 hmk with h | ⟨a, b, hne, hab, ha, -⟩
  · obtain ⟨rfl, rfl⟩ := h
    rw [← hv]
    have hi' : i = l ∨ i = l + 1 := by
      rcases eq_or_eq_add_one_or_eq_add_two l i with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rw [hx'] at hi; linarith
    rcases hi' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · change (x' : Fin 3 → ℝ) (a + 2) = 0 at ha
    obtain rfl : a = l := by
      by_contra hal
      have h3 := idealTriangle_sum_three x'.2
      have hne1 := x'.2.2
      fin_cases a <;> fin_cases l <;> simp at hal ha hx' <;>
        first
          | exact hne1 0 (by linarith)
          | exact hne1 1 (by linarith)
          | exact hne1 2 (by linarith)
    obtain ⟨p, -, huniq⟩ := he
    exact absurd ((huniq (g', a) hl).trans (huniq (g, b) (hab.symm.trans hl)).symm) hne

end Surface.IdealTriangulation
