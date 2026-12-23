/-
The complement of the surface in a closure of a sutured manifold.
-/
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Surface.InteriorModelUnoriented
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Sutured.Gluing

/-!
# The surface in a closure does not separate

The complement of `R̄` in a closure of `(M, γ)` consists of the two pieces without their tops and
bottoms.  If `M` is connected and has a suture, these two parts are connected, and they meet in an
annulus.

## Main results

* `Sutured.SuturedManifold.Gluing.isConnected_compl_surface`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Sutured.SuturedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] {γ : SuturedManifold o}
  {oY : Manifold.Orientation I Y}

/-- The complement of `R₊` and `R₋` in a connected sutured manifold is connected. -/
theorem isConnected_compl_surfaceR [ConnectedSpace M] : IsConnected γ.surfaceRᶜ := by
  have h1 : IsConnected ((𝓡∂ 3).interior M) :=
    isConnected_iff_connectedSpace.2 Manifold.connectedSpace_interior
  refine h1.subset_closure (fun x hx hxR => ?_) fun x _ =>
    ModelWithCorners.dense_interior (I := 𝓡∂ 3) x
  refine (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 3) (M := M)).le_bot ⟨hx, ?_⟩
  rw [γ.boundary_eq]
  exact .inl (.inl hxR)

namespace Gluing

variable (C : γ.Gluing oY)

/-- The complement of `R̄` is made of the two pieces without their tops and bottoms. -/
theorem compl_surface_eq : C.surfaceᶜ =
    C.inclM '' γ.surfaceRᶜ ∪ C.inclT '' {p | (p.1 : ℝ) ∈ Ioo (-1 : ℝ) 1} := by
  refine Subset.antisymm (fun y hy => ?_) (union_subset ?_ ?_)
  · rcases (C.cover ▸ mem_univ y : y ∈ range C.inclM ∪ range C.inclT) with ⟨x, rfl⟩ | ⟨⟨t, s⟩, rfl⟩
    · refine .inl ⟨x, fun hx => hy ?_, rfl⟩
      rcases hx with hx | hx
      · exact .inl ⟨x, hx, rfl⟩
      · exact C.top_eq_bottom.ge (.inl ⟨x, hx, rfl⟩)
    · refine .inr ⟨(t, s), ⟨t.2.1.lt_of_ne fun ht => hy ?_, t.2.2.lt_of_ne fun ht => hy ?_⟩, rfl⟩
      · exact C.top_eq_bottom.ge (.inr ⟨(t, s), ht.symm, rfl⟩)
      · exact .inr ⟨(t, s), ht, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ (⟨x', hx', h⟩ | ⟨⟨t, s⟩, ht : (t : ℝ) = 1, h⟩)
    · have h1 : x' ∉ γ.rMinus := disjoint_left.1 γ.disjoint_rPlus_rMinus hx'
      exact hx (.inl (C.injOn_inclM_plus h1 (fun h2 => hx (.inr h2)) h ▸ hx'))
    · obtain ⟨i, z, -, rfl⟩ := C.meet_plus x (fun h2 => hx (.inr h2)) t (by rw [ht]; norm_num) s
        h.symm
      exact hx (.inl ((γ.mem_rPlus_iff i _).2 ht.ge))
  · rintro _ ⟨⟨t, s⟩, ht, rfl⟩ (⟨x', hx', h⟩ | ⟨⟨t', s'⟩, ht' : (t' : ℝ) = 1, h⟩)
    · obtain ⟨i, z, -, rfl⟩ := C.meet_plus x' (disjoint_left.1 γ.disjoint_rPlus_rMinus hx') t
        ht.1.ne' s h
      exact ((γ.mem_rPlus_iff i _).1 hx').not_gt ht.2
    · have h1 := C.injOn_inclT_plus (show (t' : ℝ) ≠ -1 by rw [ht']; norm_num) ht.1.ne' h
      rw [Prod.mk.injEq] at h1
      exact ht.2.ne (h1.1 ▸ ht')

/-- **The surface `R̄` does not separate** the closure of a connected sutured manifold that has a
suture. -/
theorem isConnected_compl_surface [ConnectedSpace M] (h : γ.numAnnuli ≠ 0) :
    IsConnected C.surfaceᶜ := by
  have : ConnectedSpace C.T := C.isOfType.connectedSpace
  have hT : IsConnected {p : Icc (-1 : ℝ) 1 × C.T | (p.1 : ℝ) ∈ Ioo (-1 : ℝ) 1} := by
    have h1 : IsConnected {t : Icc (-1 : ℝ) 1 | (t : ℝ) ∈ Ioo (-1 : ℝ) 1} := by
      refine ⟨⟨⟨0, by norm_num⟩, by norm_num⟩, ?_⟩
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      convert isPreconnected_Ioo (a := (-1 : ℝ)) (b := 1)
      exact Subtype.image_preimage_val _ _ |>.trans (inter_eq_right.2 Ioo_subset_Icc_self)
    simpa [Set.prod_univ] using h1.prod isConnected_univ
  rw [C.compl_surface_eq]
  refine IsConnected.union ?_ (isConnected_compl_surfaceR.image _ C.inclM.continuous.continuousOn)
    (hT.image _ C.inclT.continuous.continuousOn)
  set i : Fin γ.numAnnuli := ⟨0, Nat.pos_of_ne_zero h⟩
  refine ⟨_, ⟨γ.collar i (1, 0), fun hR => ?_, rfl⟩, (⟨0, by norm_num⟩, C.edge i 1), by norm_num,
    C.glue i 1 ⟨0, by norm_num⟩⟩
  rcases hR with hR | hR
  · exact absurd ((γ.mem_rPlus_iff i _).1 hR) (by norm_num)
  · exact absurd ((γ.mem_rMinus_iff i _).1 hR) (by norm_num)

end Gluing

end Sutured.SuturedManifold

end
