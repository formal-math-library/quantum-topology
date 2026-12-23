/-
The classes of arcs of strips.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.ThinStrip
import Canon.Lemmas.StatementNotions.OpenModuli.FillingGlue

/-!
# Arcs of strips

In the half-annulus the class of an arc is determined by the boundary intervals of its ends. So the
classes of the constant paths and of the half-circles are all of them, and the surfaces that consist
of strips have one filling system.

## Main results

* `StatementNotions.OpenModuli.mem_arcs_halfAnnulus`
* `StatementNotions.OpenModuli.isFillingSystem_iff_of_strips`
-/

open Set Topology TopologicalSpace Manifold HalfPlanePolar
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- The direction of a point of the half-annulus, from `0` to `1`. -/
def direction (z : halfAnnulus) : ℝ := (polar z.1.1).1

theorem continuous_direction : Continuous direction := (continuous_polar_halfAnnulus).fst

/-- The point with the given direction and radius. -/
def annulusPoint (p : ℝ × ℝ) (h : p ∈ Icc 0 1 ×ˢ Ioo (1 : ℝ) 8) : halfAnnulus :=
  ⟨⟨point p, point_nonneg h.1 (zero_le_one.trans h.2.1.le)⟩, by
    show 1 < ‖_‖ ∧ ‖_‖ < 8
    rw [norm_point h.1 (one_pos.trans h.2.1)]
    exact h.2⟩

theorem annulusPoint_direction (z : halfAnnulus) (h) : annulusPoint (direction z, ‖z.1.1‖) h = z :=
  Subtype.ext (Subtype.ext (point_polar _))

theorem direction_of_mem_boundary {z : halfAnnulus} (hz : z ∈ (𝓡∂ 2).boundary halfAnnulus) :
    direction z = 0 ∨ direction z = 1 := by
  rw [ModelWithCorners.boundary_open, mem_preimage, euclideanHalfSpace_mem_boundary_iff,
    ← point_polar z.1.1] at hz
  have hd := polar_fst_mem z.1.2
  by_contra! h
  refine (mul_pos (norm_pos_halfAnnulus z) (Real.sin_pos_of_pos_of_lt_pi (x := Real.pi * _)
    (mul_pos Real.pi_pos (hd.1.lt_of_ne' h.1))
    (mul_lt_of_lt_one_right Real.pi_pos (hd.2.lt_of_ne h.2)))).ne' hz

theorem annulusPoint_mem_boundary {p : ℝ × ℝ} (h) (hp : p.1 = 0 ∨ p.1 = 1) :
    annulusPoint p h ∈ (𝓡∂ 2).boundary halfAnnulus := by
  rw [ModelWithCorners.boundary_open, mem_preimage, euclideanHalfSpace_mem_boundary_iff]
  show p.2 * Real.sin (Real.pi * p.1) = 0
  rcases hp with hp | hp <;> simp [hp]

/-- In the half-annulus the class of an arc is determined by the directions of its ends. -/
theorem mk_eq_mk_of_direction {γ γ' : Arcs ((𝓡∂ 2).boundary halfAnnulus)}
    (h0 : direction (γ.1 0) = direction (γ'.1 0)) (h1 : direction (γ.1 1) = direction (γ'.1 1)) :
    (.mk γ : ArcClass ((𝓡∂ 2).boundary halfAnnulus)) = .mk γ' := by
  have hmem : ∀ z, (direction z, ‖z.1.1‖) ∈ Icc 0 1 ×ˢ Ioo (1 : ℝ) 8 := fun z =>
    ⟨polar_fst_mem z.1.2, z.2⟩
  have hconv : ∀ q : I × I, (1 - q.1 : ℝ) • (direction (γ.1 q.2), ‖(γ.1 q.2).1.1‖) +
      (q.1 : ℝ) • (direction (γ'.1 q.2), ‖(γ'.1 q.2).1.1‖) ∈ Icc 0 1 ×ˢ Ioo (1 : ℝ) 8 := fun q =>
    ((convex_Icc 0 1).prod (convex_Ioo (1 : ℝ) 8)) (hmem _) (hmem _)
      (sub_nonneg.2 q.1.2.2) q.1.2.1 (sub_add_cancel _ _)
  have key : ∀ (q : I × I) z, (1 - q.1 : ℝ) • (direction (γ.1 q.2), ‖(γ.1 q.2).1.1‖) +
      (q.1 : ℝ) • (direction (γ'.1 q.2), ‖(γ'.1 q.2).1.1‖) = (direction z, ‖z.1.1‖) →
        annulusPoint _ (hconv q) = z := fun q z h => by
    simp only [h]
    exact annulusPoint_direction z (hmem z)
  refine ArcClass.mk_eq_mk_of_homotopy ⟨fun q => annulusPoint _ (hconv q), ?_⟩
    (fun s => key (0, s) _ (by simp)) (fun s => key (1, s) _ (by simp))
    fun t => ⟨annulusPoint_mem_boundary (hconv (t, 0)) ?_,
      annulusPoint_mem_boundary (hconv (t, 1)) ?_⟩
  · refine Continuous.subtype_mk (Continuous.subtype_mk (contDiff_point.continuous.comp ?_) _) _
    have := continuous_direction
    fun_prop
  · simpa [h0, ← add_mul] using direction_of_mem_boundary γ'.2.1
  · simpa [h1, ← add_mul] using direction_of_mem_boundary γ'.2.2

theorem direction_middlePoint (t : I) : direction (middlePoint t) = t :=
  (Prod.ext_iff.1 (polar_middlePoint t)).1

/-- All arcs of the half-annulus are constant or half-circles, up to homotopy. -/
theorem mem_arcs_halfAnnulus (A : ArcClass ((𝓡∂ 2).boundary halfAnnulus)) :
    A ∈ constantArcs ((𝓡∂ 2).boundary halfAnnulus) ∨ A = .mk middleArc ∨
      A = .reverse (.mk middleArc) := by
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective A
  have h0 : direction (middlePoint 0) = 0 := direction_middlePoint 0
  have h1 : direction (middlePoint 1) = 1 := direction_middlePoint 1
  by_cases h : direction (γ.1 0) = direction (γ.1 1)
  · exact .inl ⟨⟨γ.1 0, γ.2.1⟩, mk_eq_mk_of_direction rfl h⟩
  · rcases direction_of_mem_boundary γ.2.1 with h2 | h2 <;>
      rcases direction_of_mem_boundary γ.2.2 with h3 | h3
    · exact (h (h2.trans h3.symm)).elim
    · exact .inr (.inl (mk_eq_mk_of_direction (h2.trans h0.symm) (h3.trans h1.symm)))
    · refine .inr (.inr (mk_eq_mk_of_direction (γ' := ArcClass.reversePath middleArc) ?_ ?_))
      · exact h2.trans (h1.symm.trans (congrArg (fun t => direction (middlePoint t)) (by simp)))
      · exact h3.trans (h0.symm.trans (congrArg (fun t => direction (middlePoint t)) (by simp)))
    · exact (h (h2.trans h3.symm)).elim

section Strips

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {ι ι' : Type*}
  {c : ι → Strip S} (hc : ∀ i j z w, (c i).toFun z = (c j).toFun w → i = j)
  (hc' : ∀ x, ∃ i, x ∈ range (c i).toFun)

include hc hc'

/-- The image of a strip and the rest of a surface that consists of strips. -/
theorem compl_range_strip (i : ι) :
    (range (c i).toFun)ᶜ = ⋃ j : {j // j ≠ i}, range (c j).toFun := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := hc' x
    exact mem_iUnion.2 ⟨⟨j, fun h => hx (h ▸ hj)⟩, hj⟩
  · rintro hx ⟨z, rfl⟩
    obtain ⟨j, w, hw⟩ := mem_iUnion.1 hx
    exact j.2 (hc _ _ _ _ hw)

theorem isClopen_range_strip (i : ι) : IsClopen (range (c i).toFun) :=
  ⟨isOpen_compl_iff.1 (compl_range_strip hc hc' i ▸ isOpen_iUnion fun j =>
    (c j).isOpenEmbedding.isOpen_range), (c i).isOpenEmbedding.isOpen_range⟩

/-- All arcs of a surface that consists of strips are constant or cut a strip, up to homotopy. -/
theorem constantArcs_union_arcClasses_strips :
    constantArcs ((𝓡∂ 2).boundary S) ∪ arcClasses c = univ := by
  refine eq_univ_of_forall fun A => ?_
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective A
  obtain ⟨i, hi⟩ := hc' (γ.1 0)
  have h : ∀ t, γ.1 t ∈ range (c i).toFun := fun t =>
    ((isClopen_range_strip hc hc' i).preimage γ.1.continuous).eq_univ ⟨0, hi⟩ |>.ge (mem_univ t)
  choose g hg using h
  have hgc : Continuous g := (c i).isOpenEmbedding.isEmbedding.continuous_iff.2
    (γ.1.continuous.congr fun t => (hg t).symm)
  have hb := (c i).isLocalDiffeomorph.preimage_boundary (by simp)
  let δ : Arcs ((𝓡∂ 2).boundary halfAnnulus) :=
    ⟨⟨g, hgc⟩, hb.le ((hg 0).symm ▸ γ.2.1 :), hb.le ((hg 1).symm ▸ γ.2.2 :)⟩
  have e : (.mk γ : ArcClass ((𝓡∂ 2).boundary S)) = mapArcs (c i).isLocalDiffeomorph (.mk δ) :=
    congrArg _ (Subtype.ext (ContinuousMap.ext fun t => (hg t).symm))
  rw [e]
  rcases mem_arcs_halfAnnulus (.mk δ) with h | h | h
  · exact .inl (ArcClass.image_constantArcs_subset _ _ (mem_image_of_mem _ h))
  · exact .inr (mem_iUnion.2 ⟨i, .inl (congrArg _ h)⟩)
  · exact .inr (mem_iUnion.2 ⟨i, .inr ((congrArg _ h).trans (ArcClass.map_reverse _ _ _))⟩)

/-- A surface that consists of strips has one filling system. -/
theorem isFillingSystem_iff_of_strips {d : ι' → Strip S} (hd : arcClasses c ⊆ arcClasses d)
    {A : Set (ArcClass ((𝓡∂ 2).boundary S))} : IsFillingSystem d A ↔ A = univ := by
  have h := constantArcs_union_arcClasses_strips hc hc'
  constructor
  · rintro ⟨m, κ, hκ, rfl⟩
    exact eq_univ_of_univ_subset (h.ge.trans ((union_subset_union_right _ hd).trans
      subset_union_left))
  · rintro rfl
    refine ⟨0, Fin.elim0, ⟨fun i => i.elim0, fun x _ => ?_⟩, ?_⟩
    · obtain ⟨i, z, rfl⟩ := hc' x
      have hW : (⋃ i, range ((Fin.elim0 i : Strip S).arc.1))ᶜ =
          (c i).toFun '' univ ∪ (range (c i).toFun)ᶜ := by
        simp
      have hcl := isClopen_range_strip hc hc' i
      rw [hW, connectedComponentIn_image_union (c i).isOpenEmbedding isOpen_univ
        hcl.isClosed.isOpen_compl (by simpa using disjoint_compl_right) (mem_univ z)]
      have hu : IsSimplyConnected (univ : Set halfAnnulus) := by
        convert! isSimplyConnected_between le_rfl (by norm_num : (1 : ℝ) < 8) le_rfl
        exact (eq_univ_of_forall fun z => z.2).symm
      rw [hu.isPathConnected.isConnected.isPreconnected.connectedComponentIn (mem_univ z)]
      exact (c i).isOpenEmbedding.isEmbedding.isSimplyConnected_image.2 hu
    · exact (eq_univ_of_univ_subset (h.ge.trans ((union_subset_union_right _ hd).trans
        subset_union_left))).symm

end Strips

end StatementNotions.OpenModuli
