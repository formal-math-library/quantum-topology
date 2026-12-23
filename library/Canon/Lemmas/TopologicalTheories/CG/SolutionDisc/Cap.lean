/-
A four-manifold bounded by the zero surgery, capped by the handle to one bounded by the sphere.
-/
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.HandleBall
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.SurgeryTorus
import Canon.Lemmas.Knot.TubeTopology

/-!
# Capping a filling of the zero surgery

Let `i` embed the zero surgery along a tube of a knot onto the boundary of a compact 4-manifold
`W`.  Gluing the handle `D² × D²` to `W` along the new solid torus gives a compact 4-manifold
whose boundary is the 3-sphere: the exterior stays in `W` and the tube goes to `S¹ × D²`, so the
knot bounds the core disc `D² × 0`, whose product tube extends the tube of the knot.

## Main results

* `FarTopology.CG.capPoint`: the point of the handle that a point of the tube goes to.
* `FarTopology.CG.exists_capSphere`: the sphere onto the boundary of the capped manifold.
-/

open Set Metric Topology Function TopManifold TopManifold.SolidTorusGluing
open scoped Manifold

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

/-- The point `(u, v)` of the handle, for `(u, v)` in the solid torus. -/
def capPoint : C(Circle × ℂ, Handle) :=
  ⟨fun q => ⟨((handleTorus q).1.2, (handleTorus q).1.1), mem_closedBall_zero_iff.2 (by
    rw [Prod.norm_mk, max_comm, ← Prod.norm_def]; exact (norm_handleTorus q).le)⟩,
    (continuous_swap.comp (continuous_subtype_val.comp handleTorus.continuous)).subtype_mk _⟩

/-- The point of the handle on the unit part. -/
theorem coe_capPoint {q : Circle × ℂ} (h : ‖q.2‖ ≤ 1) : (capPoint q).1 = ((q.1 : ℂ), q.2) := by
  show ((handleTorus q).1.2, (handleTorus q).1.1) = _
  rw [handleTorus_of_norm_le h]

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {W : Type} [TopologicalSpace W] [CompactSpace W]
  {i : C(T.ZeroSurgerySpace, W)} {z : C(Circle × ℂ, T.ZeroSurgerySpace)}

omit [CompactSpace W] in
/-- On the torus of radius one the exterior and the handle are glued. -/
theorem inlMap_eq_inrMap_of_norm_eq_one (hi : IsEmbedding i) (hz : IsEmbedding z)
    (hzn : ∀ (u : Circle) (w : closedBall (0 : ℂ) 1), z (u, (w : ℂ)) = T.newTorus (w, u))
    {q : Circle × ℂ} (hq : ‖q.2‖ = 1) (x : T.exterior) (hx : (x : Sphere₃) = T.circleTubeMap q) :
    inlMap (i ∘ z) handleTorus (i (T.toSurgery x)) = inrMap (i ∘ z) handleTorus (capPoint q) := by
  obtain ⟨u, v⟩ := q
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = u := ⟨_, Circle.exp_arg u⟩
  have hv : ‖v‖ = 1 := hq
  set v' : Circle := ⟨v, mem_sphere_zero_iff_norm.2 hv⟩
  set w : closedBall (0 : ℂ) 1 :=
    ⟨(Circle.exp t : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩
  refine (inlMap_eq_inrMap_iff (hi.injective.comp hz.injective)
    isEmbedding_handleTorus.injective).2
    ⟨(v', (Circle.exp t : ℂ)), (Circle.norm_coe _).le, ?_, Subtype.ext ?_⟩
  · show i (z (v', (w : ℂ))) = _
    rw [hzn, (T.toSurgery_eq_newTorus_iff (x := x) (p := (w, v'))).2
      ⟨t, hx.trans (T.circleTubeMap_exp t v), Circle.coe_exp t⟩]
  · rw [handleTorus_of_norm_le (Circle.norm_coe _).le, coe_capPoint (q := (Circle.exp t, v)) hv.le]

/-- **The boundary of the capped manifold is the sphere.**  The exterior goes into `W` and the
point `T (u, v)` of the tube to the point `(u, v)` of the handle. -/
theorem exists_capSphere (hW : IsTopologicalManifold 4 W) (hi : IsEmbedding i)
    (hib : range i = boundary 4 W) (hz : IsEmbedding z)
    (hzn : ∀ (u : Circle) (w : closedBall (0 : ℂ) 1), z (u, (w : ℂ)) = T.newTorus (w, u))
    (hze : range T.toSurgery = (z '' {q | ‖q.2‖ < 1})ᶜ) :
    ∃ e : C(Sphere₃, Glued (i ∘ z) handleTorus), IsEmbedding e ∧
      range e = boundary 4 (Glued (i ∘ z) handleTorus) ∧
      (∀ x : T.exterior, e x = inlMap _ _ (i (T.toSurgery x))) ∧
      ∀ q, ‖q.2‖ ≤ 1 → e (T.circleTubeMap q) = inrMap _ _ (capPoint q) := by
  classical
  have hj : IsEmbedding (i ∘ z) := hi.comp hz
  have hs : range (i ∘ z) ⊆ boundary 4 W := (range_comp_subset_range _ _).trans hib.subset
  have hHm := isTopologicalManifold_handle
  set τ := T.isOpenEmbedding_circleTubeMap.toOpenPartialHomeomorph T.circleTubeMap with hτ
  have hleft : ∀ q, τ.symm (T.circleTubeMap q) = q := fun q =>
    T.isOpenEmbedding_circleTubeMap.toOpenPartialHomeomorph_left_inv
  have hmem : ∀ q : Circle × ℂ, T.circleTubeMap q ∈ T.exterior ↔ 1 ≤ ‖q.2‖ := by
    rintro ⟨u, v⟩
    rw [← Circle.exp_arg u, T.circleTubeMap_exp, T.apply_mem_exterior_iff]
  have hcover : ∀ x, x ∉ T.exterior → ∃ q, ‖q.2‖ < 1 ∧ T.circleTubeMap q = x := by
    intro x hx
    rw [Tube.exterior, mem_compl_iff, not_not] at hx
    obtain ⟨i', ⟨t, v⟩, hv, rfl⟩ := mem_iUnion.1 hx
    exact ⟨(Circle.exp t, v), mem_ball_zero_iff.1 hv.2, by rw
        [T.circleTubeMap_exp, Subsingleton.elim i' 0]⟩
  let F : Sphere₃ → Glued (i ∘ z) handleTorus := fun x =>
    if h : x ∈ T.exterior then inlMap _ _ (i (T.toSurgery ⟨x, h⟩))
    else inrMap _ _ (capPoint (τ.symm x))
  have hext : ∀ x : T.exterior, F x = inlMap _ _ (i (T.toSurgery x)) := fun x => dif_pos x.2
  have htube : ∀ q, ‖q.2‖ ≤ 1 → F (T.circleTubeMap q) = inrMap _ _ (capPoint q) := by
    intro q hq
    by_cases h : T.circleTubeMap q ∈ T.exterior
    · rw [show F (T.circleTubeMap q) = _ from hext ⟨_, h⟩]
      exact inlMap_eq_inrMap_of_norm_eq_one hi hz hzn (le_antisymm hq ((hmem q).1 h)) _ rfl
    · simp only [F, dif_neg h, hleft]
  have hC : IsCompact (T.circleTubeMap '' {q | ‖q.2‖ ≤ 1}) := by
    refine (IsCompact.of_isClosed_subset (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1))
      (isClosed_le (by fun_prop) continuous_const) fun q hq => ?_).image
        T.circleTubeMap.continuous
    exact ⟨trivial, mem_closedBall_zero_iff.2 hq⟩
  have hcont : Continuous F := by
    have c₁ : ContinuousOn F T.exterior := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact ((inlMap _ _).continuous.comp (i.continuous.comp T.toSurgery.continuous)).congr
        fun x => (hext x).symm
    have c₂ : ContinuousOn F (T.circleTubeMap '' {q | ‖q.2‖ ≤ 1}) := by
      refine (((inrMap (i ∘ z) handleTorus).continuous.comp capPoint.continuous).comp_continuousOn
        (τ.continuousOn_symm.mono ?_)).congr ?_
      · rintro _ ⟨q, -, rfl⟩
        simp [hτ]
      · rintro _ ⟨q, hq, rfl⟩
        rw [htube q hq, comp_apply, comp_apply, hleft]
    rw [← continuousOn_univ]
    refine (c₁.union_of_isClosed c₂ T.isClosed_exterior hC.isClosed).mono fun x _ => ?_
    by_cases h : x ∈ T.exterior
    · exact Or.inl h
    · obtain ⟨q, hq, rfl⟩ := hcover x h
      exact Or.inr ⟨q, le_of_lt hq, rfl⟩
  have hlinj : Injective (inlMap (i ∘ z) handleTorus) :=
    (isClosedEmbedding_inlMap hW hj hHm isEmbedding_handleTorus).injective
  have hrinj : Injective (inrMap (i ∘ z) handleTorus) :=
    (isClosedEmbedding_inrMap hW hj hHm isEmbedding_handleTorus).injective
  have hmix : ∀ (x : T.exterior) q, ‖q.2‖ < 1 → F x ≠ F (T.circleTubeMap q) := by
    intro x q hq he
    rw [hext, htube q hq.le] at he
    obtain ⟨p, hp, -, hcap⟩ :=
      (inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective).1 he
    have h := congrArg (fun p : Handle => ‖p.1.2‖) hcap
    simp only [handleTorus_of_norm_le hp, coe_capPoint hq.le, Circle.norm_coe] at h
    exact hq.ne h.symm
  have hinj : Injective F := by
    intro x y he
    by_cases hx : x ∈ T.exterior <;> by_cases hy : y ∈ T.exterior
    · rw [show F x = _ from hext ⟨x, hx⟩, show F y = _ from hext ⟨y, hy⟩] at he
      exact congrArg Subtype.val
        (T.isClosedEmbedding_toSurgery.injective (hi.injective (hlinj he)))
    · obtain ⟨q, hq, rfl⟩ := hcover y hy
      exact absurd he (hmix ⟨x, hx⟩ q hq)
    · obtain ⟨q, hq, rfl⟩ := hcover x hx
      exact absurd he.symm (hmix ⟨y, hy⟩ q hq)
    · obtain ⟨q, hq, rfl⟩ := hcover x hx
      obtain ⟨r, hr, rfl⟩ := hcover y hy
      rw [htube q hq.le, htube r hr.le] at he
      have h := congrArg Subtype.val (hrinj he)
      rw [coe_capPoint hq.le, coe_capPoint hr.le] at h
      rw [show q = r from Prod.ext (Circle.ext (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2]
  have := t2Space_glued hW hj hHm isEmbedding_handleTorus
  refine ⟨⟨F, hcont⟩, (hcont.isClosedEmbedding hinj).isEmbedding, ?_, hext, htube⟩
  rw [boundary_glued hW hj hs hHm isEmbedding_handleTorus range_handleTorus_subset,
    boundary_handle_diff]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x ∈ T.exterior
    · refine Or.inl ⟨_, ⟨hib.subset (mem_range_self _), ?_⟩, (hext ⟨x, hx⟩).symm⟩
      rintro ⟨q, hq, he⟩
      exact (hze.subset (mem_range_self _)) ⟨q, hq, hi.injective he⟩
    · obtain ⟨q, hq, rfl⟩ := hcover x hx
      refine Or.inr ⟨capPoint q, ?_, (htube q hq.le).symm⟩
      show ‖(capPoint q).1.1‖ = 1
      rw [coe_capPoint hq.le, Circle.norm_coe]
  · rintro (⟨w, ⟨hw, hn⟩, rfl⟩ | ⟨p, hp, rfl⟩)
    · obtain ⟨y, rfl⟩ := hib.superset hw
      obtain ⟨x, rfl⟩ : y ∈ range T.toSurgery := hze.superset fun ⟨q, hq, he⟩ =>
        hn ⟨q, hq, congrArg i he⟩
      exact ⟨x, hext x⟩
    · set u : Circle := ⟨p.1.1, mem_sphere_zero_iff_norm.2 hp⟩
      refine ⟨T.circleTubeMap (u, p.1.2), (htube _ (norm_snd_handle p)).trans
        (congrArg _ (Subtype.ext ?_))⟩
      exact coe_capPoint (q := (u, p.1.2)) (norm_snd_handle p)

end FarTopology.CG
