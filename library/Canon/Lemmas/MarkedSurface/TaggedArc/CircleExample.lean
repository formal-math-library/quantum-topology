/-
The circle with one marked point, and its two tagged arcs.
-/
import Canon.MarkedSurface.TaggedArc.Tagged
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The circle with one puncture

The manifold is the circle with the one marked point `1`. It is closed, and it is the
one-dimensional analogue of a closed surface with one puncture: the whole circle is its only arc,
the plain and the notched arc are its only tagged arcs, and they are incompatible.

## Main results

* `MarkedSurface.CircleExample.eq_plain_or_eq_notched`: there are two tagged arcs.
* `MarkedSurface.CircleExample.isTaggedTriangulation_singleton`: each is a tagged triangulation.
-/

open Set Metric
open scoped Manifold

noncomputable section

namespace MarkedSurface.CircleExample

/-- The marked point. -/
def M : Finset Circle := {1}

/-- Only the point `1` is marked. -/
theorem mem_M {x : Circle} : x ∈ M ↔ x = 1 := Finset.mem_singleton

/-- The circle has no boundary. -/
theorem boundary_eq_empty : (𝓡 1).boundary Circle = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-- No loop in the real line takes no value twice except at its ends. -/
theorem not_loop_real {g : unitInterval → ℝ} (hg : Continuous g) (hloop : g 0 = g 1)
    (hinj : ∀ s t, g s = g t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) : False := by
  set f : ℝ → ℝ := IccExtend zero_le_one g with hf
  have hfc : Continuous f := hg.Icc_extend'
  have hfI : ∀ a (ha : a ∈ Icc (0 : ℝ) 1), f a = g ⟨a, ha⟩ := fun a ha => IccExtend_of_mem _ _ ha
  have h01 : f 0 = f 1 := by
    rw [hfI 0 (by norm_num), hfI 1 (by norm_num)]
    exact hloop
  have hmid : f (1 / 2) ≠ f 0 := by
    rw [hfI (1 / 2) (by norm_num), hfI 0 (by norm_num)]
    intro h
    rcases hinj _ _ h with h | ⟨h, -⟩ | ⟨h, -⟩ <;>
      norm_num [Subtype.ext_iff] at h
  have key : ∀ m, (f 0 < m ∧ m < f (1 / 2)) ∨ (f (1 / 2) < m ∧ m < f 0) → False := by
    intro m hm
    obtain ⟨a, ha, ham⟩ : ∃ a ∈ Ioo (0 : ℝ) (1 / 2), f a = m := by
      rcases hm with hm | hm
      · exact intermediate_value_Ioo (by norm_num) hfc.continuousOn hm
      · exact intermediate_value_Ioo' (by norm_num) hfc.continuousOn hm
    obtain ⟨b, hb, hbm⟩ : ∃ b ∈ Ioo (1 / 2 : ℝ) 1, f b = m := by
      rcases hm with hm | hm
      · exact intermediate_value_Ioo' (by norm_num) hfc.continuousOn (h01 ▸ hm)
      · exact intermediate_value_Ioo (by norm_num) hfc.continuousOn (h01 ▸ hm)
    have hab := ham.trans hbm.symm
    rw [hfI a ⟨ha.1.le, by linarith [ha.2]⟩, hfI b ⟨by linarith [hb.1], hb.2.le⟩] at hab
    rcases hinj _ _ hab with h | ⟨h, -⟩ | ⟨h, -⟩ <;>
      rw [Subtype.ext_iff] at h <;> norm_num at h <;> linarith [ha.1, ha.2, hb.1]
  rcases lt_or_gt_of_ne hmid with h | h
  · exact key ((f 0 + f (1 / 2)) / 2) (Or.inr ⟨by linarith, by linarith⟩)
  · exact key ((f 0 + f (1 / 2)) / 2) (Or.inl ⟨by linarith, by linarith⟩)

/-- A loop that takes no value twice except at its ends fills the circle. -/
theorem range_eq_univ {γ : unitInterval → Circle} (hγ : Continuous γ) (hloop : γ 0 = γ 1)
    (hinj : ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    range γ = univ := by
  refine eq_univ_of_forall fun q => ?_
  by_contra hq
  have hne : ∀ t, γ t ≠ q := fun t h => hq ⟨t, h⟩
  let w : unitInterval → ℂ := fun t => -((γ t : ℂ) / (q : ℂ))
  have hn : ∀ t, ‖w t‖ = 1 := fun t => by
    simp [w, Circle.norm_coe]
  have hw : ∀ t, w t ≠ -1 := fun t h => by
    have h' : (γ t : ℂ) / (q : ℂ) = 1 := neg_inj.1 h
    exact hne t (Circle.ext ((div_eq_one_iff_eq (Circle.coe_ne_zero q)).1 h'))
  have hslit : ∀ t, w t ∈ Complex.slitPlane := fun t => by
    rw [Complex.mem_slitPlane_iff]
    by_contra! h
    apply hw t
    have hsq : (w t).re * (w t).re = 1 := by
      have := Complex.sq_norm (w t)
      rw [hn, Complex.normSq_apply, h.2] at this
      linarith
    refine Complex.ext ?_ (by simp [h.2])
    rcases mul_self_eq_one_iff.1 hsq with h1 | h1
    · linarith [h.1]
    · simp [h1]
  have hwc : Continuous w := by fun_prop
  have harg : Continuous fun t => Complex.arg (w t) := continuous_iff_continuousAt.2 fun t =>
    (Complex.continuousAt_arg (hslit t)).comp hwc.continuousAt
  have hargInj : ∀ s t, Complex.arg (w s) = Complex.arg (w t) → γ s = γ t := fun s t h => by
    have := Complex.ext_norm_arg ((hn s).trans (hn t).symm) h
    simp only [w, neg_inj, div_left_inj' (Circle.coe_ne_zero q)] at this
    exact Circle.ext this
  exact not_loop_real harg
    (congrArg (fun x : Circle => Complex.arg (-((x : ℂ) / (q : ℂ)))) hloop)
    fun s t h => hinj s t (hargInj s t h)

/-- The whole circle represents an arc. -/
theorem isSimpleArcCurve_univ : IsSimpleArcCurve (𝓡 1) M (univ : Set Circle) := by
  let γ : unitInterval → Circle := fun t => Circle.exp (2 * Real.pi * (t : ℝ))
  have hγ : Continuous γ := by fun_prop
  have h0 : γ 0 = 1 := by simp [γ]
  have h1 : γ 1 = 1 := by simp [γ]
  have hinj : ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := fun s t h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have hpi := Real.two_pi_pos
    have hd : (s : ℝ) = t + m := by
      apply mul_left_cancel₀ hpi.ne'
      rw [hm]; ring
    have hlo : (-1 : ℤ) ≤ m := by
      exact_mod_cast (show (-1 : ℝ) ≤ m by linarith [s.2.1, t.2.2])
    have hhi : m ≤ (1 : ℤ) := by
      exact_mod_cast (show (m : ℝ) ≤ 1 by linarith [t.2.1, s.2.2])
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    · push_cast at hd
      exact Or.inr (Or.inl ⟨Subtype.ext (show (s : ℝ) = 0 by linarith [s.2.1, t.2.2]),
        Subtype.ext (show (t : ℝ) = 1 by linarith [s.2.1, t.2.2])⟩)
    · exact Or.inl (Subtype.ext (by simpa using hd))
    · push_cast at hd
      exact Or.inr (Or.inr ⟨Subtype.ext (show (s : ℝ) = 1 by linarith [t.2.1, s.2.2]),
        Subtype.ext (show (t : ℝ) = 0 by linarith [t.2.1, s.2.2])⟩)
  refine ⟨⟨γ, hγ, range_eq_univ hγ (h0.trans h1.symm) hinj, mem_M.2 h0, mem_M.2 h1, hinj,
    fun t ht0 ht1 => ⟨fun h => ?_, by simp [boundary_eq_empty]⟩⟩, ?_⟩
  · rcases hinj t 0 ((mem_M.1 h).trans h0.symm) with e | ⟨e, -⟩ | ⟨e, -⟩
    exacts [ht0 e, ht0 e, ht1 e]
  · rintro ⟨e, -, hinje, hC, -, -⟩
    obtain ⟨w, hw, hw'⟩ := hC (mem_univ (e ⟨0, by simp⟩))
    rcases hinje _ _ hw' with h | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
    · rw [h] at hw
      simp at hw
    · norm_num at h
    · norm_num at h

/-- The whole circle. -/
def arc : Arc (𝓡 1) M :=
  Arc.mk univ isSimpleArcCurve_univ

/-- A curve that represents an arc fills the circle. -/
theorem curve_eq_univ {C : Set Circle} (hC : IsSimpleArcCurve (𝓡 1) M C) : C = univ := by
  obtain ⟨γ, hγ, hrange, h0, h1, hinj, -⟩ := hC.1
  exact hrange.symm.trans (range_eq_univ hγ ((mem_M.1 h0).trans (mem_M.1 h1).symm) hinj)

/-- The whole circle is the only arc. -/
theorem arc_eq (a : Arc (𝓡 1) M) : a = arc := by
  obtain ⟨⟨C, hC⟩, rfl⟩ := Quot.exists_rep a
  obtain rfl := curve_eq_univ hC
  rfl

/-- The end point of the arc is the marked point. -/
theorem ends_arc : arc.ends = {1} := by
  simp [arc, Arc.ends, Arc.mk, M]

/-- The whole circle cuts out no monogon. -/
theorem not_monogon : ¬ arc.CutsOutOncePuncturedMonogon := by
  rintro ⟨C, ⟨hC, -⟩, e, -, -, hn⟩
  rw [curve_eq_univ hC] at hn
  simp at hn

/-- The marked point is a puncture. -/
theorem isPuncture_one : IsPuncture (𝓡 1) M 1 :=
  ⟨mem_M.2 rfl, BoundarylessManifold.isInteriorPoint⟩

/-- The plain arc. -/
def plain : TaggedArc (𝓡 1) M :=
  ⟨arc, ∅, empty_subset _, not_monogon⟩

/-- The notched arc. -/
def notched : TaggedArc (𝓡 1) M :=
  ⟨arc, {1}, by rintro p rfl; exact ⟨by simp [ends_arc], isPuncture_one⟩, not_monogon⟩

/-- The plain and the notched arc are different. -/
theorem plain_ne_notched : plain ≠ notched := fun h =>
  (singleton_ne_empty (1 : Circle)) (congrArg TaggedArc.notched h).symm

/-- There are only the plain and the notched arc. -/
theorem eq_plain_or_eq_notched (α : TaggedArc (𝓡 1) M) : α = plain ∨ α = notched := by
  have h : α.notched ⊆ {1} := fun p hp => by
    have := (α.notched_subset hp).1
    rwa [arc_eq α.arc, ends_arc] at this
  rcases subset_singleton_iff_eq.1 h with h | h
  · exact Or.inl (TaggedArc.ext (arc_eq _) h)
  · exact Or.inr (TaggedArc.ext (arc_eq _) h)

/-- The plain and the notched arc are incompatible, and each is compatible with itself only. -/
theorem compatible_iff (α β : TaggedArc (𝓡 1) M) : α.Compatible β ↔ α = β := by
  have key : α.Compatible β ↔ ((1 : Circle) ∈ α.notched ↔ (1 : Circle) ∈ β.notched) := by
    have e : α.arc = β.arc := (arc_eq _).trans (arc_eq _).symm
    constructor
    · rintro ⟨-, -, h⟩
      obtain ⟨p, hp, hp'⟩ := h e
      rw [arc_eq α.arc, ends_arc] at hp
      rwa [show p = 1 from hp] at hp'
    · exact fun h => ⟨Or.inl e, fun hne => absurd e hne,
        fun _ => ⟨1, by simp [arc_eq α.arc, ends_arc], h⟩⟩
  rw [key]
  rcases eq_plain_or_eq_notched α with rfl | rfl <;>
    rcases eq_plain_or_eq_notched β with rfl | rfl <;>
    simp [plain, notched, TaggedArc.ext_iff]

/-- Each of the two tagged arcs is a tagged triangulation by itself. -/
theorem isTaggedTriangulation_singleton (α : TaggedArc (𝓡 1) M) :
    IsTaggedTriangulation ({α} : Set (TaggedArc (𝓡 1) M)) :=
  ⟨pairwise_singleton _ _, fun β h => (compatible_iff β α).1 (h α rfl)⟩

end MarkedSurface.CircleExample
