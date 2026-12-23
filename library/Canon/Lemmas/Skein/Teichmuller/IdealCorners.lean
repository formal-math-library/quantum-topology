import Canon.Skein.Triangulation.Realization

/-!
# The corners of an ideal triangle go to infinity

Points inside one triangle of an ideal realization that tend to a corner of that triangle have no
limit point in the realized surface.
-/

noncomputable section

open Set unitInterval CombinatorialTriangulation Filter
open scoped Topology

namespace CombinatorialTriangulation.IdealRealization

variable {Δ : CombinatorialTriangulation} {X : Type*} [TopologicalSpace X]

/-- A point inside a triangle is the only point over its image. -/
theorem eq_of_apply_eq_of_forall_ne (T : Δ.IdealRealization X)
    {x y : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}}
    (hx : ∀ j, x.2.1.1 j ≠ 0) (h : T.toFun x = T.toFun y) : x = y := by
  let P : (Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) → Prop :=
    fun z => ∃ j, z.2.1.1 j = 0
  have hP : ∀ (i : Fin 3) (t : I), ∃ j, (triangleEdge i t).1 j = 0 := fun i t =>
    ⟨i + 2, by fin_cases i <;> simp [triangleEdge]⟩
  have key : ∀ a b, Relation.EqvGen (fun x y : Σ _ : Δ.Face,
      {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} => ∃ f g i j t, (f, i) ≠ (g, j) ∧
        Δ.side f i = Δ.side g j ∧ x.1 = f ∧ x.2.1 = triangleEdge i t ∧
          y.1 = g ∧ y.2.1 = triangleEdge j (σ t)) a b → a = b ∨ P a ∧ P b := by
    intro a b hab
    induction hab with
    | rel a b h =>
      obtain ⟨f, g, i, j, t, -, -, -, ha, -, hb⟩ := h
      exact Or.inr ⟨by simpa only [P, ha] using hP i t, by simpa only [P, hb] using hP j (σ t)⟩
    | refl => exact Or.inl rfl
    | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
    | trans _ _ _ _ _ h₁ h₂ =>
      rcases h₁ with rfl | ⟨h, h'⟩
      · exact h₂
      · rcases h₂ with rfl | ⟨-, h''⟩
        · exact Or.inr ⟨h, h'⟩
        · exact Or.inr ⟨h, h''⟩
  rcases key _ _ ((T.apply_eq_iff x y).1 h) with e | ⟨⟨j, hj⟩, -⟩
  · exact e
  · exact absurd hj (hx j)

/-- If points inside the face `f` tend to its corner `j`, their images have no cluster point in
the realized surface: the corners lie at infinity. -/
theorem not_mapClusterPt_of_tendsto_corner (T : Δ.IdealRealization X) (f : Δ.Face) (j : Fin 3)
    (u : ℕ → {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1})
    (hu : ∀ n k, (u n).1.1 k ≠ 0) (hlim : Tendsto (fun n => (u n).1.1 j) atTop (𝓝 1))
    (z : X) : ¬ MapClusterPt z atTop fun n => T.toFun ⟨f, u n⟩ := by
  intro hz
  let x : ℕ → Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} := fun n => ⟨f, u n⟩
  have hcoord : Continuous fun p : Σ _ : Δ.Face,
      {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} => p.2.1.1 j :=
    continuous_sigma fun _ => ((continuous_apply j).comp continuous_subtype_val).comp
      continuous_subtype_val
  have hfin : LocallyFinite fun n => ({x n} : Set _) := by
    intro p
    have hp : p.2.1.1 j < 1 := lt_of_le_of_ne
      ((Finset.single_le_sum (fun k _ => p.2.1.2.1 k) (Finset.mem_univ j)).trans_eq p.2.1.2.2)
      (p.2.2 j)
    obtain ⟨c, hpc, hc1⟩ := exists_between hp
    refine ⟨{q | q.2.1.1 j < c}, (isOpen_lt hcoord continuous_const).mem_nhds hpc, ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds hc1))
    refine (finite_Iio N).subset fun n ⟨q, hq, hqc⟩ => ?_
    rw [mem_singleton_iff] at hq
    subst hq
    exact not_le.1 fun h => (hN n h).not_gt hqc
  have hclosed : ∀ N, IsClosed (T.toFun '' (x '' Ici N)) := by
    intro N
    refine T.isQuotientMap.isClosed_preimage.1 ?_
    have e : T.toFun ⁻¹' (T.toFun '' (x '' Ici N)) = x '' Ici N := by
      refine Subset.antisymm ?_ (subset_preimage_image _ _)
      rintro p ⟨_, ⟨n, hn, rfl⟩, h⟩
      exact ⟨n, hn, T.eq_of_apply_eq_of_forall_ne (hu n) h⟩
    rw [e, image_eq_range, ← iUnion_singleton_eq_range]
    exact (hfin.comp_injective (g := fun n : Ici N => (n : ℕ))
      Subtype.val_injective).isClosed_iUnion fun _ => isClosed_singleton
  have hmem : ∀ N, z ∈ T.toFun '' (x '' Ici N) := fun N => (hclosed N).closure_subset
    ((ClusterPt.mono hz (le_principal_iff.2 (mem_map.2
      (mem_atTop_sets.2 ⟨N, fun n hn => mem_image_of_mem _ (mem_image_of_mem x hn)⟩)))) |> mem_closure_iff_clusterPt.2)
  obtain ⟨_, ⟨n, -, rfl⟩, hn⟩ := hmem 0
  have hlt : (u n).1.1 j < 1 := lt_of_le_of_ne
    ((Finset.single_le_sum (fun k _ => (u n).1.2.1 k) (Finset.mem_univ j)).trans_eq (u n).1.2.2)
    ((u n).2 j)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds hlt))
  obtain ⟨_, ⟨m, hm, rfl⟩, hm'⟩ := hmem N
  have e : x n = x m := T.eq_of_apply_eq_of_forall_ne (hu n) (hn.trans hm'.symm)
  exact (hN m hm).ne (congrArg (fun p => p.2.1.1 j) e)

end CombinatorialTriangulation.IdealRealization
