/-
The half-line with a boundary mark and a puncture, and its only arc.
-/
import Canon.MarkedSurface.TaggedArc.Arc
import Canon.Lemmas.MarkedSurface.TaggedArc.HalfPlaneExample
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The half-line with two marked points

The manifold is the closed half-line with the marked points `o = 0`, on the boundary, and `u = 1`,
a puncture. It is the one-dimensional analogue of a once-punctured monogon: the segment between
the marked points is its only arc.

## Main results

* `MarkedSurface.HalfLineExample.arc_eq`: the segment is the only arc.
* `MarkedSurface.HalfLineExample.not_isPuncture_o`, `MarkedSurface.HalfLineExample.isPuncture_u`.
-/

namespace MarkedSurface.HalfLineExample

noncomputable section

open Set Metric
open scoped Manifold

/-- The closed half-line. -/
abbrev Line := EuclideanHalfSpace 1

/-- The point with coordinate `max a 0`. -/
def pt (a : ℝ) : Line := ⟨!₂[max a 0], by simp⟩

/-- The coordinate of a point. -/
def coord (x : Line) : ℝ := x.1 0

/-- The coordinate of the point at `a` is the larger of `a` and `0`. -/
@[simp]
theorem coord_pt (a : ℝ) : coord (pt a) = max a 0 := by simp [coord, pt]

/-- Coordinates on the half-line are nonnegative. -/
theorem coord_nonneg (x : Line) : 0 ≤ coord x := x.2

/-- A point of the half-line is determined by its coordinate. -/
theorem coord_injective : Function.Injective coord := fun x y h => by
  apply Subtype.ext
  ext i
  rwa [Fin.fin_one_eq_zero i]

/-- The coordinate is continuous. -/
theorem continuous_coord : Continuous coord :=
  ((EuclideanSpace.proj 0).continuous).comp continuous_subtype_val

/-- The point at `a` depends continuously on `a`. -/
theorem continuous_pt : Continuous pt := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- The marked point on the boundary. -/
def o : Line := pt 0

/-- The puncture. -/
def u : Line := pt 1

/-- The marked point `o` has coordinate `0`. -/
@[simp]
theorem coord_o : coord o = 0 := by simp [o]

/-- The marked point `u` has coordinate `1`. -/
@[simp]
theorem coord_u : coord u = 1 := by simp [u]

open Classical in
/-- The marked points. -/
def M : Finset Line := {o, u}

/-- The marked points are exactly `o` and `u`. -/
theorem mem_M {x : Line} : x ∈ M ↔ x = o ∨ x = u := by simp [M]

/-- The boundary of the half-line consists of the points of coordinate `0`. -/
theorem isBoundaryPoint_iff (x : Line) : (𝓡∂ 1).IsBoundaryPoint x ↔ coord x = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp only [mfld_simps]
  exact eq_comm

/-- The marked point `o` is not a puncture. -/
theorem not_isPuncture_o : ¬ IsPuncture (𝓡∂ 1) M o := fun h =>
  (𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint o |>.1 h.2 ((isBoundaryPoint_iff o).2 coord_o)

/-- The marked point `u` is a puncture. -/
theorem isPuncture_u : IsPuncture (𝓡∂ 1) M u :=
  ⟨mem_M.2 (Or.inr rfl), (𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint u |>.2 fun h => by
    simpa using (isBoundaryPoint_iff u).1 h⟩

/-- The segment between the marked points. -/
def segment : Set Line := {x | coord x ≤ 1}

/-- A curve from a marked point to another one is the segment. -/
theorem range_eq_segment {γ : unitInterval → Line} (hγ : Continuous γ) (h0 : γ 0 ∈ M)
    (h1 : γ 1 ∈ M) (hinj : ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    γ 0 ≠ γ 1 ∧ range γ = segment := by
  set f : ℝ → ℝ := IccExtend zero_le_one fun t => coord (γ t) with hf
  have hfc : Continuous f := (continuous_coord.comp hγ).Icc_extend'
  have hfv : ∀ t : unitInterval, f t = coord (γ t) := fun t =>
    IccExtend_val zero_le_one (fun t => coord (γ t)) t
  have hfI : ∀ a (ha : a ∈ Icc (0 : ℝ) 1), f a = coord (γ ⟨a, ha⟩) := fun a ha => hfv ⟨a, ha⟩
  have hloop : γ 0 ≠ γ 1 := by
    intro he
    have h01 : f 0 = f 1 := by
      rw [hfI 0 (by norm_num), hfI 1 (by norm_num)]
      exact congrArg coord he
    have hne : f (1 / 2) ≠ f 0 := by
      rw [hfI (1 / 2) (by norm_num), hfI 0 (by norm_num)]
      intro h
      rcases hinj _ _ (coord_injective h) with h | ⟨h, -⟩ | ⟨h, -⟩ <;>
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
      rcases hinj _ _ (coord_injective hab) with h | ⟨h, -⟩ | ⟨h, -⟩ <;>
        rw [Subtype.ext_iff] at h <;> norm_num at h <;> linarith [ha.1, ha.2, hb.1]
    rcases lt_or_gt_of_ne hne with h | h
    · exact key ((f 0 + f (1 / 2)) / 2) (Or.inr ⟨by linarith, by linarith⟩)
    · exact key ((f 0 + f (1 / 2)) / 2) (Or.inl ⟨by linarith, by linarith⟩)
  refine ⟨hloop, ?_⟩
  have hinj' : InjOn f (Icc 0 1) := fun a ha b hb h => by
    rw [hfI a ha, hfI b hb] at h
    rcases hinj _ _ (coord_injective h) with e | ⟨e, e'⟩ | ⟨e, e'⟩
    · exact congrArg Subtype.val e
    · exact absurd (coord_injective (e ▸ e' ▸ h)) hloop
    · exact absurd (coord_injective (e ▸ e' ▸ h)).symm hloop
  have hends : uIcc (f 0) (f 1) = Icc 0 1 := by
    rw [hfI 0 (by norm_num), hfI 1 (by norm_num)]
    rcases mem_M.1 h0 with e | e <;> rcases mem_M.1 h1 with e' | e'
    · exact absurd (e.trans e'.symm) hloop
    · simp [show (⟨0, _⟩ : unitInterval) = 0 from rfl, show (⟨1, _⟩ : unitInterval) = 1 from rfl,
        e, e']
    · simp [show (⟨0, _⟩ : unitInterval) = 0 from rfl, show (⟨1, _⟩ : unitInterval) = 1 from rfl,
        e, e']
    · exact absurd (e.trans e'.symm) hloop
  have himage : f '' Icc 0 1 = Icc 0 1 := by
    refine Subset.antisymm ?_ ?_
    rotate_left
    · have h := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) hfc.continuousOn
      rwa [hends, uIcc_of_le (zero_le_one' ℝ)] at h
    rintro _ ⟨a, ha, rfl⟩
    have hab : ∀ g : ℝ → ℝ, StrictMonoOn g (Icc 0 1) → g a ∈ uIcc (g 0) (g 1) := fun g hg =>
      Icc_subset_uIcc ⟨hg.monotoneOn (by norm_num) ha ha.1, hg.monotoneOn ha (by norm_num) ha.2⟩
    rw [← hends]
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' zero_le_one hfc.continuousOn hinj' with h | h
    · exact hab f h
    · have := hab (fun x => -f x) h.neg
      rw [mem_uIcc] at this ⊢
      rcases this with h | h
      · exact Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩
      · exact Or.inl ⟨by linarith [h.2], by linarith [h.1]⟩
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact (himage.subset ⟨t, t.2, hfv t⟩).2
  · intro hx
    obtain ⟨a, ha, hax⟩ := himage.superset ⟨coord_nonneg x, hx⟩
    exact ⟨⟨a, ha⟩, coord_injective ((hfI a ha).symm.trans hax)⟩

/-- The segment represents an arc. -/
theorem isSimpleArcCurve_segment : IsSimpleArcCurve (𝓡∂ 1) M segment := by
  have hrange : range (fun t : unitInterval => pt t) = segment := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      show coord (pt t) ≤ 1
      simp [t.2.2]
    · intro hx
      exact ⟨⟨coord x, coord_nonneg x, hx⟩, coord_injective (by simp [coord_nonneg x])⟩
  refine ⟨⟨fun t => pt t, continuous_pt.comp continuous_subtype_val, hrange,
    mem_M.2 (Or.inl rfl), mem_M.2 (Or.inr rfl), fun s t h => Or.inl ?_, fun t n0 n1 => ?_⟩, ?_⟩
  · have := congrArg coord h
    simpa [s.2.1, t.2.1, Subtype.ext_iff] using this
  · have h0 : (t : ℝ) ≠ 0 := fun h => n0 (Subtype.ext h)
    have h1 : (t : ℝ) ≠ 1 := fun h => n1 (Subtype.ext h)
    have hc : coord (pt t) = t := by simp [t.2.1]
    refine ⟨fun h => ?_, fun h => h0 (hc ▸ (isBoundaryPoint_iff _).1 h)⟩
    rcases mem_M.1 (show pt t ∈ M from h) with e | e <;> rw [e] at hc <;> simp at hc
    · exact h0 hc.symm
    · exact h1 hc.symm
  · rintro ⟨e, he, hinj, -⟩
    classical
    refine HalfPlaneExample.false_of_injective_on_circle
      (f := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then coord (e ⟨z, hz⟩) else 0) ?_
      fun z hz w hw h => ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      exact ((continuous_coord.comp he).comp (continuous_subtype_val.subtype_mk fun z =>
        sphere_subset_closedBall z.2)).congr fun z => by simp
    · simp only [sphere_subset_closedBall hz, sphere_subset_closedBall hw, dif_pos] at h
      rcases hinj _ _ (coord_injective h) with e | ⟨-, e⟩
      · exact Or.inl (congrArg Subtype.val e)
      · exact Or.inr e

/-- The segment as an arc. -/
def segmentArc : Arc (𝓡∂ 1) M := Arc.mk segment isSimpleArcCurve_segment

/-- The segment is the only arc. -/
theorem arc_eq (a : Arc (𝓡∂ 1) M) : a = segmentArc := by
  induction a using Quot.ind with
  | mk C =>
    obtain ⟨C, hC⟩ := C
    obtain ⟨γ, hγ, hr, h0, h1, hinj, -⟩ := hC.1
    obtain rfl : C = segment := hr ▸ (range_eq_segment hγ h0 h1 hinj).2
    rfl

/-- The ends of the segment are the two marked points. -/
theorem ends_segmentArc : segmentArc.ends = {o, u} := by
  show segment ∩ ↑M = _
  ext x
  simp only [mem_inter_iff, Finset.mem_coe, mem_M, mem_insert_iff, mem_singleton_iff]
  exact ⟨And.right, fun h => ⟨by rcases h with rfl | rfl <;> simp [segment], h⟩⟩

end

end MarkedSurface.HalfLineExample
