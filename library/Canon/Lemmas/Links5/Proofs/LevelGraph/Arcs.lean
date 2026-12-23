/-
The arcs of a drawing of good levels in the common exterior.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Graphs.Drawing
import Canon.Lemmas.Links5.Proofs.LevelGraph.Component
import Canon.Lemmas.Links5.Proofs.LevelGraph.Levels

/-!
# The arcs of a drawing in the exterior

The arcs in which good levels of a gluing meet lie in the common exterior of the knots, and they are
components of the intersection of the two meridional surfaces.

## Main definitions and results

* `Links5.LevelGraph.arc`: an arc in the exterior.
* `Links5.LevelGraph.component_eq`: it is a component of the intersection.
-/

open Set Topology Metric
open Canon (GraphDart)
open Canon.PropertyR (mirror norm_mirror)
open Canon.GordonLuecke (windingPoint)
open Canon.SpherePair (Gluing)
open Published5 (IsTube MeridionalSurface)
open Published5.MeridionalSurface (component)

noncomputable section

namespace Links5.LevelGraph

variable {X : Type*} [TopologicalSpace X] {S : Gluing} {L : S.GoodLevels} (D : L.Drawing)

/-- An arc meets the closed tube of radius one half at its ends only, and never its interior. -/
theorem eq_of_arc_eq_tube {d} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : Circle} {w : ℂ} (hw : ‖w‖ ≤ 1)
    (h : L.level.collar (D.knotDraw.arc d t, 0) = S.tube (z, w / 2)) :
    ‖w‖ = 1 ∧ (t = 0 ∨ t = 1) := by
  have hz : z ∈ L.level.points := by
    refine (L.level.tube_mem_iff z (w / 2) ?_).1 (h ▸ L.level.side_collar _)
    rw [norm_div, Complex.norm_ofNat]
    linarith
  obtain ⟨l, rfl⟩ : ∃ l : ZMod L.level.points.card, Circle.exp (D.knotAngle l.val) = z := by
    obtain ⟨j, rfl⟩ := D.knot_lift.range_exp.symm.subset hz
    exact ⟨j, D.knot_lift.exp_eq_iff.2 (by simp)⟩
  have hw2 : w ∈ ball (0 : ℂ) 2 := by simp; linarith
  have hm2 : mirror (D.knotSide l) w ∈ ball (0 : ℂ) 2 := by simp; linarith
  rw [← D.collar_knotDraw l w hw2] at h
  have h1 : D.knotDraw.arc d t = D.knotDraw.chart l (mirror (D.knotSide l) w) :=
    congrArg Prod.fst (L.level.collar_isOpenEmbedding.injective h)
  obtain ⟨d', r, rfl, hr, hwr⟩ := (D.knotDraw.chart_mem_arcs l _ hm2).1
    (mem_iUnion.2 ⟨d, t, ht, h1⟩)
  have hn := congrArg norm hwr
  rw [norm_mirror, norm_mul, D.knotDraw.norm_point, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans hr.1)] at hn
  obtain rfl : r = 1 := le_antisymm (hn ▸ hw) hr.1
  rw [hwr, Complex.ofReal_one, one_mul, ← D.knotDraw.arc_zero] at h1
  refine ⟨hn, ?_⟩
  rcases D.knotDraw.eq_of_arc_eq ht (left_mem_Icc.2 zero_le_one) h1 with rfl | rfl
  · exact .inl (D.knotDraw.injOn_arc _ ht (left_mem_Icc.2 zero_le_one) h1)
  · rw [D.knotDraw.arc_flip, sub_zero] at h1
    exact .inr (D.knotDraw.injOn_arc _ ht (right_mem_Icc.2 zero_le_one) h1)

variable (d : GraphDart (ZMod L.level.points.card) (S.framing.natAbs * L.dualLevel.points.card))

/-- The arcs avoid the open tube of radius one half. -/
theorem arc_notMem_openTube {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    L.level.collar (D.knotDraw.arc d t, 0) ∈ (IsTube.openTube (halfTube S.tube))ᶜ := by
  rintro ⟨⟨z, w⟩, hw, h⟩
  exact (ne_of_lt hw) (eq_of_arc_eq_tube D ht (le_of_lt hw) h.symm).1

variable (P : MeridionalSurface (halfTube S.tube) X) {Q : MeridionalSurface (halfTube S.dualTube) X}

/-- An arc in the exterior. -/
def arc (t : ℝ) : X :=
  P.exterior.symm ⟨L.level.collar (D.knotDraw.arc d (projIcc 0 1 zero_le_one t), 0),
    arc_notMem_openTube D d (projIcc 0 1 zero_le_one t).2⟩

/-- An arc is continuous. -/
theorem continuous_arc : Continuous (arc D d P) := by
  refine P.exterior.symm.continuous.comp (Continuous.subtype_mk ?_ _)
  refine L.level.collar_isOpenEmbedding.continuous.comp (Continuous.prodMk ?_ continuous_const)
  exact (D.knotDraw.continuousOn_arc d).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun t => (projIcc 0 1 zero_le_one t).2

variable {P} {e : X → S.source.carrier} (hP : IsPunctured e L.level P)
  (hQ : IsPunctured (fun x => S.map (e x)) L.dualLevel Q)

include hP in
/-- The place of an arc in the manifold. -/
theorem apply_arc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    e (arc D d P t) = L.level.collar (D.knotDraw.arc d t, 0) := by
  rw [← hP.coe_exterior, arc, P.exterior.apply_symm_apply]
  exact congrArg (fun t : Icc (0 : ℝ) 1 => L.level.collar (D.knotDraw.arc d t, 0))
    (projIcc_of_mem _ ht)

include hP in
/-- An arc has no double points. -/
theorem injOn_arc : InjOn (arc D d P) (Icc 0 1) := fun s hs t ht h => by
  have h1 := congrArg e h
  rw [apply_arc D d hP hs, apply_arc D d hP ht] at h1
  exact D.knotDraw.injOn_arc d hs ht
    (congrArg Prod.fst (L.level.collar_isOpenEmbedding.injective h1))

include hP in
/-- An arc lies on the first surface. -/
theorem arc_mem_surface {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : arc D d P t ∈ P.surface := by
  rw [hP.mem_surface_iff, apply_arc D d hP ht, L.level.side_collar]

include hP hQ in
/-- An arc lies on the second surface. -/
theorem arc_mem_surface' {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : arc D d P t ∈ Q.surface := by
  obtain ⟨d, rfl⟩ := D.pair.surjective d
  rw [hQ.mem_surface_iff, apply_arc D _ hP ht]
  exact (congrArg L.dualLevel.side (D.map_arc d t ht)).trans (L.dualLevel.side_collar _)

include hP in
/-- The beginning of an arc. -/
theorem arc_zero : arc D d P 0 = P.torus (Circle.exp (D.knotAngle d.1.val),
    windingPoint D.dualAngle (-S.framing) (D.knotAngle d.1.val) d.2.val) := by
  refine hP.isEmbedding.injective ?_
  rw [apply_arc D d hP (left_mem_Icc.2 zero_le_one), hP.torus_eq, D.knotDraw.arc_zero,
    D.point_knotDraw, D.base_knotDraw, D.collar_knotDraw]
  rw [mem_ball_zero_iff, Circle.norm_coe]
  exact one_lt_two

include hP in
/-- The end of an arc is the beginning of the arc in the other direction. -/
theorem arc_one : arc D d P 1 = arc D (D.knotDraw.flip d) P 0 := by
  refine hP.isEmbedding.injective ?_
  rw [apply_arc D d hP (right_mem_Icc.2 zero_le_one), apply_arc D _ hP (left_mem_Icc.2 zero_le_one),
    D.knotDraw.arc_flip, sub_zero]

include hP in
/-- Only the ends of an arc lie on the boundary. -/
theorem arc_mem_boundary_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arc D d P t ∈ TopManifold.boundary 3 X ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    obtain ⟨⟨z, u⟩, hzu⟩ := P.exists_torus_eq h
    have h1 := hP.torus_eq z u
    rw [hzu, apply_arc D d hP ht] at h1
    exact (eq_of_arc_eq_tube D ht (Circle.norm_coe u).le h1).2
  · rintro (rfl | rfl)
    · rw [arc_zero D d hP]
      exact P.torus_mem_boundary _
    · rw [arc_one D d hP, arc_zero D _ hP]
      exact P.torus_mem_boundary _

include hP hQ in
/-- **An arc of a drawing is a component of the intersection of the two surfaces.** -/
theorem component_eq : component P Q (arc D d P 0) = arc D d P '' Icc 0 1 :=
  component_eq_image (isTransverse S L.level L.dualLevel L.transverse hP hQ) (continuous_arc D d P)
    zero_lt_one (injOn_arc D d hP)
    (fun _ ht => ⟨arc_mem_surface D d hP ht, arc_mem_surface' D d hP hQ ht⟩)
    ((arc_mem_boundary_iff D d hP (left_mem_Icc.2 zero_le_one)).2 (.inl rfl))
    ((arc_mem_boundary_iff D d hP (right_mem_Icc.2 zero_le_one)).2 (.inr rfl))

include hP hQ in
/-- The two ends of an arc are the points of its component on the boundary. -/
theorem component_inter : component P Q (arc D d P 0) ∩ TopManifold.boundary 3 X =
    {arc D d P 0, arc D (D.knotDraw.flip d) P 0} := by
  rw [component_eq D d hP hQ]
  ext x
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, h⟩
    rcases (arc_mem_boundary_iff D d hP ht).1 h with rfl | rfl
    exacts [.inl rfl, .inr (arc_one D d hP)]
  · rintro (rfl | rfl)
    · exact ⟨⟨0, left_mem_Icc.2 zero_le_one, rfl⟩,
        (arc_mem_boundary_iff D d hP (left_mem_Icc.2 zero_le_one)).2 (.inl rfl)⟩
    · exact ⟨⟨1, right_mem_Icc.2 zero_le_one, arc_one D d hP⟩,
        (arc_mem_boundary_iff D _ hP (left_mem_Icc.2 zero_le_one)).2 (.inl rfl)⟩

end Links5.LevelGraph

end
