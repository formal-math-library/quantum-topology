/-
The figure of a ribbon diagram without coupons and the oriented image and framing of its tangle.
-/
import Canon.Lemmas.RibbonGraph.TangleBridge.Tangle

/-!
# Diagrams without coupons as framed tangles: figures

The figure of a ribbon diagram records, over every point of a ribbon, the positive multiples of
the directed velocity and the framing vectors up to positive multiples and multiples of the
velocity. A framed tangle `T` is a tangle of the diagram `D` (`RibbonGraphB.Diagram.IsTangle`)
when it lies in the box of width and height `1`, its oriented image is the rotated figure of
`D` with the opposite tangent vectors (the ribbons are run against their directions), and its
framing vectors are rotated framing vectors of the figure.

* `RibbonGraphB.Diagram.isTangle_tangleVia`: the tangles of a diagram, for all numberings of
  its ribbons, are tangles of it.
* `RibbonGraphB.Diagram.IsTangle.components_eq`: two tangles of a diagram have the same numbers
  of arcs and of closed curves.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- Two parameters of ribbons over one point belong to the same ribbon and have the same
velocity and the same framing vector. -/
theorem eq_of_strand_eq (D : Diagram A B) {r r' : Fin D.graph.ribbons} {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (h : D.strand r s = D.strand r' s') :
    r = r' ∧ deriv (D.strand r) s = deriv (D.strand r') s' ∧ D.framing r s = D.framing r' s' := by
  obtain ⟨rfl, h2⟩ := D.strand_injective r r' s s' hs hs' h
  refine ⟨rfl, ?_⟩
  rcases h2 with rfl | ⟨hr, h3⟩
  · exact ⟨rfl, rfl⟩
  · rcases abs_eq (zero_le_one (α := ℝ)) |>.1 h3 with h4 | h4
    · have e : s = s' + (1 : ℤ) := by push_cast; linarith
      rw [e, D.deriv_strand_add_intCast hr, D.framing_add_intCast hr]
      exact ⟨rfl, rfl⟩
    · have e : s = s' + (-1 : ℤ) := by push_cast; linarith
      rw [e, D.deriv_strand_add_intCast hr, D.framing_add_intCast hr]
      exact ⟨rfl, rfl⟩

/-- The tangent vectors of the figure over one point are positive multiples of each other, and
the framing vectors are positive multiples of each other up to multiples of a tangent vector. -/
theorem exists_smul_of_mem_figure (D : Diagram A B)
    {z z' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.figure.1)
    (hz' : z' ∈ D.figure.1) (h : z.1 = z'.1) :
    (∃ k : ℝ, 0 < k ∧ z'.2.1 = k • z.2.1) ∧
      ∃ l r : ℝ, 0 < l ∧ z'.2.2.1 = l • z.2.2.1 + r • z.2.1 := by
  obtain ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ := hz
  obtain ⟨r', s', hs', a', ha', b', hb', c', rfl⟩ := hz'
  obtain ⟨rfl, hv, hf⟩ := D.eq_of_strand_eq hs hs' h
  have hσ := outward_mul_self (D.graph.dir r)
  have hσ0 := outward_ne_zero (D.graph.dir r)
  simp only
  rw [← hv, ← hf]
  refine ⟨⟨a' / a, div_pos ha' ha, ?_⟩, b' / b, (c' - b' / b * c) / (a * outward (D.graph.dir r)),
    div_pos hb' hb, ?_⟩
  · rw [smul_smul]
    congr 1
    field_simp
  · rw [smul_add, smul_smul, smul_smul, smul_smul, add_assoc, ← add_smul]
    congr 2
    · field_simp
    · field_simp
      ring

/-- The tangent vector of a point of the figure and the framing vector of a point of the figure
over the same point of space belong to one point of the figure. -/
theorem mem_figure_of_mem_of_mem (D : Diagram A B)
    {z z' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.figure.1)
    (hz' : z' ∈ D.figure.1) (h : z.1 = z'.1) :
    (z.1, z.2.1, z'.2.2.1, z.2.2.2) ∈ D.figure.1 := by
  obtain ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ := hz
  obtain ⟨r', s', hs', a', ha', b', hb', c', rfl⟩ := hz'
  obtain ⟨rfl, hv, hf⟩ := D.eq_of_strand_eq hs hs' h
  simp only
  rw [← hv, ← hf]
  exact ⟨r, s, hs, a, ha, b', hb', c', rfl⟩

/-- The point of the figure over a parameter of a ribbon run against its direction: its tangent
vectors are the negative multiples of the velocity of the run. -/
theorem course_mem_figure (D : Diagram A B) (r : Fin D.graph.ribbons) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {k : ℝ} (hk : 0 < k) :
    (ofBox (D.course r t), ofBoxL (-(k • deriv (D.course r) t)), ofBoxL (D.courseFrame r t),
      D.colouring.ribbon r) ∈ D.figure.1 := by
  refine ⟨r, dirParam (!D.graph.dir r) t, dirParam_mem_Icc ht, k, hk, 1, one_pos, 0, ?_⟩
  simp only [course, courseFrame, ofBox_toBox, ofBoxL_toBoxL, deriv_course, map_smul, one_smul,
    zero_smul, add_zero, outward_not, neg_smul, smul_neg, neg_neg, smul_smul]

/-- Every point of the figure lies over a parameter of a ribbon run against its direction, and
the opposite of its tangent vector is a positive multiple of the velocity of the run. -/
theorem exists_course_of_mem_figure (D : Diagram A B)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.figure.1) :
    ∃ r, ∃ t ∈ Icc (0 : ℝ) 1, ∃ k : ℝ, 0 < k ∧ toBox z.1 = D.course r t ∧
      -toBoxL z.2.1 = k • deriv (D.course r) t := by
  obtain ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ := hz
  refine ⟨r, dirParam (!D.graph.dir r) s, dirParam_mem_Icc hs, a, ha, ?_, ?_⟩
  · simp only [course, dirParam_dirParam]
  · simp only [deriv_course, dirParam_dirParam, map_smul, outward_not, neg_smul, smul_neg,
      smul_smul]

/-- `D.IsTangle T`: the framed tangle `T` is the ribbon diagram `D` read as a framed tangle,
with every ribbon run against its direction. The box of `T` has width and height `1`, the
oriented image of `T` is the set of the points of the figure of `D` with the opposites of their
tangent vectors, rotated by `RibbonGraphB.toBox`, and every framing vector of `T` is a rotated
framing vector of the figure of `D` at the same point. The ribbons are reversed because a tangle
is directed downwards at a point of the sign `true`, whereas a ribbon is directed upwards at a
point of the direction `+`. The figure keeps a framing vector only up to positive multiples and
multiples of the velocity, so a diagram has many tangles; they are all fixed-end isotopic. -/
def IsTangle (D : Diagram A B) {a c : ℕ} (T : FramedTangleB a c) : Prop :=
  T.width = 1 ∧ T.height = 1 ∧
    T.toTangleB.orientedCarrier = (fun z => (toBox z.1, -toBoxL z.2.1)) '' D.figure.1 ∧
    ∀ q ∈ T.framing, ∃ z ∈ D.figure.1, q = (toBox z.1, toBoxL z.2.2.1)

/-- The oriented image of a tangle of a diagram is the rotated figure of the diagram, with the
opposite tangent vectors. -/
theorem orientedCarrier_tangleVia (D : Diagram A B) (h0 : D.graph.coupons = 0)
    (hA : A.IsCentred) (hB : B.IsCentred) {n c : ℕ}
    (ea : Fin n ≃ {r : Fin D.graph.ribbons // D.graph.annular r = false})
    (ec : Fin c ≃ {r : Fin D.graph.ribbons // D.graph.annular r = true}) :
    (D.tangleVia h0 hA hB ea ec).toTangleB.orientedCarrier =
      (fun z => (toBox z.1, -toBoxL z.2.1)) '' D.figure.1 := by
  ext q
  constructor
  · rintro (⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩)
    · refine ⟨_, D.course_mem_figure (ea i).1 ht hk, ?_⟩
      simp only [toBox_ofBox, toBoxL_ofBoxL, neg_neg]
      rfl
    · obtain ⟨m, hm⟩ := exists_fract_eq t
      refine ⟨_, D.course_mem_figure (ec j).1 (Ico_subset_Icc_self hm) hk, ?_⟩
      simp only [toBox_ofBox, toBoxL_ofBoxL, neg_neg]
      rw [D.course_add_intCast (ec j).2,
        TangleB.deriv_add_intCast_of_periodic (D.course_periodic (ec j).2)]
      rfl
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨r, t, ht, k, hk, e1, e2⟩ := D.exists_course_of_mem_figure hz
    simp only [e1, e2]
    cases hr : D.graph.annular r
    · refine Or.inl ⟨ea.symm ⟨r, hr⟩, t, ht, k, hk, ?_⟩
      show _ = (D.course (ea (ea.symm ⟨r, hr⟩)).1 t,
        k • deriv (D.course (ea (ea.symm ⟨r, hr⟩)).1) t)
      rw [Equiv.apply_symm_apply]
    · refine Or.inr ⟨ec.symm ⟨r, hr⟩, t, k, hk, ?_⟩
      show _ = (D.course (ec (ec.symm ⟨r, hr⟩)).1 t,
        k • deriv (D.course (ec (ec.symm ⟨r, hr⟩)).1) t)
      rw [Equiv.apply_symm_apply]

/-- A tangle of a diagram without coupons between centred boundaries, for any numbering of its
ribbons, is a tangle of it. -/
theorem isTangle_tangleVia (D : Diagram A B) (h0 : D.graph.coupons = 0) (hA : A.IsCentred)
    (hB : B.IsCentred) {n c : ℕ}
    (ea : Fin n ≃ {r : Fin D.graph.ribbons // D.graph.annular r = false})
    (ec : Fin c ≃ {r : Fin D.graph.ribbons // D.graph.annular r = true}) :
    D.IsTangle (D.tangleVia h0 hA hB ea ec) := by
  refine ⟨rfl, rfl, D.orientedCarrier_tangleVia h0 hA hB ea ec, ?_⟩
  rintro q (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
  · refine ⟨_, D.course_mem_figure (ea i).1 ht one_pos, ?_⟩
    simp only [toBox_ofBox, toBoxL_ofBoxL]
    rfl
  · obtain ⟨m, hm⟩ := exists_fract_eq t
    refine ⟨_, D.course_mem_figure (ec j).1 (Ico_subset_Icc_self hm) one_pos, ?_⟩
    simp only [toBox_ofBox, toBoxL_ofBoxL]
    rw [D.course_add_intCast (ec j).2, D.courseFrame_add_intCast (ec j).2]
    rfl

/-- The tangle of a diagram without coupons between centred boundaries is a tangle of it. -/
theorem isTangle_tangle (D : Diagram A B) (h0 : D.graph.coupons = 0) (hA : A.IsCentred)
    (hB : B.IsCentred) : D.IsTangle (D.tangle h0 hA hB) :=
  D.isTangle_tangleVia h0 hA hB _ _

namespace IsTangle

variable {D : Diagram A B} {a c a' c' : ℕ}

/-- Two tangles of one diagram have the same numbers of arcs and of closed curves. -/
theorem components_eq {T : FramedTangleB a c} {T' : FramedTangleB a' c'} (h : D.IsTangle T)
    (h' : D.IsTangle T') : a = a' ∧ c = c' := by
  refine TangleB.eq_and_eq_of_carrier_eq (h.1.trans h'.1.symm) (h.2.1.trans h'.2.1.symm) ?_
  rw [← TangleB.image_fst_orientedCarrier, ← TangleB.image_fst_orientedCarrier, h.2.2.1,
    h'.2.2.1]

end IsTangle

end Diagram

end RibbonGraphB

end
