/-
Tests of arcs, their compatibility and ideal triangulations.
-/
import Canon.MarkedSurface.TaggedArc.Arc
import Canon.MarkedSurface.TaggedArc.Witnesses.Square
import Canon.MarkedSurface.TaggedArc.Witnesses.SquareCurves
import Canon.MarkedSurface.TaggedArc.Witnesses.Pentagon
import Canon.Lemmas.MarkedSurface.TaggedArc.PlanarCurves
import Canon.Lemmas.MarkedSurface.TaggedArc.RealisationUnique
import Canon.Lemmas.MarkedSurface.TaggedArc.DetourArcs
import Canon.Lemmas.Topology.DiscChords
import Canon.Manifold.Models.ClosedBallArcs
import Canon.Skein.GeneralizedMarkedSurfaceEssentialArc
import Mathlib.Tactic

/-!
# Tests of arcs

In the square, the closed disc with four marked points, the diameters are the only arcs and are
not compatible, so the square has two ideal triangulations, each one diagonal.  A diameter has two
ends, a loop has one.  A loop bounding an unpunctured monogon and a chord between neighbouring
marked points, which bounds an unpunctured digon, are simple curves and no arcs.  A curve through a
marked point, or in the boundary, or a cross, is no arc either.  A loop parallel to the boundary
circle bounds a digon with coincident vertices and is no arc, and two arcs exchanged by a
homeomorphism fixing the marked points can differ.  The ideal triangulations are the sets of inner
edges of the decompositions of the surface into ideal triangles.
-/

namespace MarkedSurface.ArcSanity

noncomputable section

open Set Metric Manifold Module
open scoped Manifold Topology ContDiff

open SquareModel
open PlanarCurves

/-- A curve inside the boundary represents no arc. -/
theorem not_isSimpleArcCurve_of_subset_boundary {M : Finset Disc} {C : Set Disc}
    (hC : C ⊆ (𝓡∂ 2).boundary Disc) : ¬ IsSimpleArcCurve (𝓡∂ 2) M C := by
  rintro ⟨⟨γ, -, rfl, -, -, -, hin⟩, -⟩
  have h := hin ⟨1 / 2, by norm_num, by norm_num⟩ (fun h => by simpa using congrArg Subtype.val h)
    (fun h => by norm_num [Subtype.ext_iff] at h)
  exact h.2 (hC (mem_range_self _))

/-- A single point represents no arc. -/
theorem not_isSimpleArcCurve_singleton (M : Finset Disc) (p : Disc) :
    ¬ IsSimpleArcCurve (𝓡∂ 2) M {p} := by
  rintro ⟨⟨γ, -, hr, -, -, hinj, -⟩, -⟩
  have hp : ∀ t, γ t = p := fun t => by
    have := mem_range_self (f := γ) t
    rwa [hr, mem_singleton_iff] at this
  rcases hinj 0 ⟨1 / 2, by norm_num, by norm_num⟩ ((hp _).trans (hp _).symm) with
    h | ⟨-, h⟩ | ⟨h, -⟩ <;> norm_num [Subtype.ext_iff] at h

/-- A curve with three marked points represents no arc. -/
theorem not_isSimpleArcCurve_of_three {M : Finset Disc} {C : Set Disc} {p q r : Disc}
    (hp : p ∈ C ∩ ↑M) (hq : q ∈ C ∩ ↑M) (hr : r ∈ C ∩ ↑M) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) :
    ¬ IsSimpleArcCurve (𝓡∂ 2) M C := by
  rintro ⟨⟨γ, -, hC, -, -, -, hin⟩, -⟩
  have key : ∀ x ∈ C ∩ (M : Set Disc), x = γ 0 ∨ x = γ 1 := by
    rintro x ⟨hx, hxM⟩
    obtain ⟨t, rfl⟩ := hC ▸ hx
    by_contra h
    push Not at h
    exact (hin t (fun e => h.1 (e ▸ rfl)) (fun e => h.2 (e ▸ rfl))).1 hxM
  rcases key p hp with rfl | rfl <;> rcases key q hq with rfl | rfl <;>
    rcases key r hr with rfl | rfl <;> simp_all

open Classical in
/-- The vertical diameter represents no arc once the centre is marked as well. -/
theorem not_isSimpleArcCurve_diameter_centre :
    ¬ IsSimpleArcCurve (𝓡∂ 2) (insert (point 0 0 (by norm_num)) marked) (diameter 1) := by
  have mem : ∀ x : Disc, x.val 0 = 0 → x ∈ diameter 1 := fun x h => h
  refine not_isSimpleArcCurve_of_three (p := south) (q := point 0 0 (by norm_num)) (r := north)
    ⟨mem _ rfl, by simp [marked]⟩ ⟨mem _ rfl, by simp⟩ ⟨mem _ rfl, by simp [marked]⟩ ?_ ?_ ?_ <;>
    intro h <;> have := congrArg (fun y : Disc => y.val 1) h <;>
    simp [south, north] at this <;> norm_num at this

/-- The loop takes no value twice except at its ends and meets the circle only there. -/
theorem loopPath_simple :
    (∀ s t, loopPath s = loopPath t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧
      ∀ t, t ≠ 0 → t ≠ 1 → loopPath t ∉ (𝓡∂ 2).boundary Disc := by
  refine ⟨fun s t h => ?_, fun t n0 n1 => ?_⟩
  · have hs := congrArg (fun y : Disc => y.val 0) h
    have hc := congrArg (fun y : Disc => y.val 1) h
    simp [loopPath] at hs hc
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj (show Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * t) by
        linarith) (show Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * t) by linarith))
    have hm' : (s : ℝ) - t = m := by
      have hpi := Real.pi_pos
      field_simp at hm
      nlinarith
    obtain ⟨s0, s1⟩ := s.2
    obtain ⟨t0, t1⟩ := t.2
    have hlo : (-1 : ℤ) ≤ m := by exact_mod_cast (show (-1 : ℝ) ≤ m by linarith)
    have hhi : m ≤ 1 := by exact_mod_cast (show (m : ℝ) ≤ 1 by linarith)
    interval_cases m
    · norm_num at hm'
      exact Or.inr (Or.inl ⟨Subtype.ext (show (s : ℝ) = 0 by linarith),
        Subtype.ext (show (t : ℝ) = 1 by linarith)⟩)
    · exact Or.inl (Subtype.ext (by norm_num at hm'; linarith))
    · norm_num at hm'
      exact Or.inr (Or.inr ⟨Subtype.ext (show (s : ℝ) = 1 by linarith),
        Subtype.ext (show (t : ℝ) = 0 by linarith)⟩)
  · have hb : loopPath t ∉ (𝓡∂ 2).boundary Disc := by
      rw [mem_boundary_iff]
      simp only [loopPath, point_val_zero, point_val_one]
      intro h
      have hc : Real.cos (2 * Real.pi * t) = 1 := by
        nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * (t : ℝ))]
      rw [Real.cos_eq_one_iff_of_lt_of_lt] at hc
      · exact n0 (Subtype.ext (by simpa [Real.pi_ne_zero] using hc))
      · nlinarith [Real.pi_pos, t.2.1]
      · have : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => n1 (Subtype.ext h)
        nlinarith [Real.pi_pos]
    exact hb

/-- The squares of the real and imaginary part of a point of the unit disc. -/
theorem re_sq_add_im_sq (z : closedBall (0 : ℂ) 1) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≤ 1 := by
  have h1 := mem_closedBall_zero_iff.1 z.2
  have h2 := Complex.normSq_eq_norm_sq (z : ℂ)
  rw [Complex.normSq_apply] at h2
  nlinarith [norm_nonneg (z : ℂ)]

/-- The monogon bounded by the loop. -/
def monogon (z : closedBall (0 : ℂ) 1) : Disc :=
  point ((z : ℂ).im / 2) (-(1 + (z : ℂ).re) / 2) (by nlinarith [re_sq_add_im_sq z])

/-- The loop cuts out an unpunctured monogon, so it is no arc. -/
theorem cutsOut_loop : CutsOutUnpuncturedPolygon (𝓡∂ 2) marked (range loopPath) := by
  have hc : Continuous monogon := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop
  have hsouth : south ∈ range loopPath := ⟨0, loopPath_ends.1⟩
  refine ⟨monogon, hc, fun z w h => Or.inl ?_, ?_, ?_, fun z hz => ?_⟩
  · have h0 := congrArg (fun y : Disc => y.val 0) h
    have h1 := congrArg (fun y : Disc => y.val 1) h
    simp [monogon] at h0 h1
    exact Subtype.ext (Complex.ext (by linarith) (by linarith))
  · rintro _ ⟨t, rfl⟩
    refine ⟨⟨⟨Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)⟩, ?_⟩, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_eq_sqrt_sq_add_sq]
      simp [Real.cos_sq_add_sin_sq]
    · simp [Complex.norm_eq_sqrt_sq_add_sq, Real.cos_sq_add_sin_sq]
    · exact Surface.MarkedDisc.disc_ext (by simp [monogon, loopPath]) (by simp [monogon, loopPath])
  · rintro _ ⟨z, hz, rfl⟩
    left
    have hz1 : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have hne : (z : ℂ) ≠ 0 := fun h => by simp [h] at hz1
    have hc' : Real.cos (Complex.arg z) = (z : ℂ).re := by
      rw [Complex.cos_arg hne, hz1, div_one]
    have hs' : Real.sin (Complex.arg z) = (z : ℂ).im := by rw [Complex.sin_arg, hz1, div_one]
    have hpi := Real.pi_pos
    obtain ⟨hlo, hhi⟩ := Complex.arg_mem_Ioc (z : ℂ)
    rcases le_or_gt 0 (Complex.arg z) with h | h
    · refine ⟨⟨Complex.arg z / (2 * Real.pi), by positivity, ?_⟩, ?_⟩
      · rw [div_le_one (by positivity)]; linarith
      · refine Surface.MarkedDisc.disc_ext ?_ ?_ <;> simp [monogon, loopPath] <;>
          rw [show 2 * Real.pi * (Complex.arg z / (2 * Real.pi)) = Complex.arg z by field_simp] <;>
          simp [hc', hs']
    · refine ⟨⟨(Complex.arg z + 2 * Real.pi) / (2 * Real.pi), ?_, ?_⟩, ?_⟩
      · exact div_nonneg (by linarith) (by positivity)
      · rw [div_le_one (by positivity)]; linarith
      · refine Surface.MarkedDisc.disc_ext ?_ ?_ <;> simp [monogon, loopPath] <;>
          rw [show 2 * Real.pi * ((Complex.arg z + 2 * Real.pi) / (2 * Real.pi)) =
            Complex.arg z + 2 * Real.pi by field_simp] <;>
          simp [Real.sin_add_two_pi, Real.cos_add_two_pi, hc', hs']
  · have hb := (mem_boundary_iff _).1
      (Surface.MarkedSquare.marks_subset_boundary (coe_marked ▸ (Finset.mem_coe.2 hz)))
    simp [monogon] at hb
    have h := re_sq_add_im_sq z
    have hre : (z : ℂ).re = 1 := by nlinarith
    refine ⟨Or.inl (Complex.ext (by simp [hre]) (by simp; nlinarith)), ?_⟩
    convert hsouth
    refine Surface.MarkedDisc.disc_ext ?_ ?_ <;> simp [monogon, south, hre] <;>
      nlinarith

/-- The chord represents an arc exactly if it cuts out no unpunctured monogon or digon. -/
theorem isSimpleArcCurve_chord_iff :
    IsSimpleArcCurve (𝓡∂ 2) marked chord ↔ ¬ CutsOutUnpuncturedPolygon (𝓡∂ 2) marked chord := by
  have hc : Continuous chordPath := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop
  refine and_iff_right ⟨chordPath, hc, range_chordPath, ?_, ?_, fun s t h => Or.inl ?_,
    fun t n0 n1 => ?_⟩
  · rw [mem_marked_iff]; simp [chordPath]
  · rw [mem_marked_iff]; simp [chordPath]
  · exact Subtype.ext (by simpa [chordPath] using congrArg (fun y : Disc => y.val 0) h)
  · have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => n0 (Subtype.ext h.symm)
    have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => n1 (Subtype.ext h)
    have hb : chordPath t ∉ (𝓡∂ 2).boundary Disc := by
      rw [mem_boundary_iff]
      simp only [chordPath, point_val_zero, point_val_one]
      intro h
      nlinarith
    exact ⟨fun hm => hb (Surface.MarkedSquare.marks_subset_boundary (coe_marked ▸ hm)), hb⟩

/-- The distance of the point of the chord over `x` from the centre. -/
def chordDist (x : ℝ) : ℝ := √((x ^ 2 + 1) / 2)

/-- The height of the digon over `x`. -/
def height (x : ℝ) : ℝ := √(1 - x ^ 2)

/-- The factor pushing the chord out to the circle. -/
def stretch (x y : ℝ) : ℝ :=
  1 + (y + height x) / 2 * (height x / (2 * (chordDist x * (1 + chordDist x))))

/-- Bounds for the factor pushing the chord out. -/
theorem stretch_facts {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) :
    0 < stretch x y ∧ (x ^ 2 + 1) / 2 * stretch x y ^ 2 ≤ 1 ∧
      ((x ^ 2 + 1) / 2 * stretch x y ^ 2 = 1 → y = height x) ∧
      ((x ^ 2 + 1) / 2 * stretch x (height x) ^ 2 = 1) ∧ stretch x (-height x) = 1 := by
  set N := chordDist x with hN
  set s := height x with hs
  have hN2 : N ^ 2 = (x ^ 2 + 1) / 2 := Real.sq_sqrt (by positivity)
  have hN0 : 0 < N := Real.sqrt_pos.2 (by positivity)
  have hx : x ^ 2 ≤ 1 := by nlinarith
  have hs2 : s ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hys : y ≤ s ∧ -s ≤ y := by constructor <;> nlinarith
  have hNs : (1 - N) * (4 * (1 + N)) = 2 * s ^ 2 := by nlinarith
  have hst : ∀ u, N * stretch x u = N + (u + s) * s / (4 * (1 + N)) := fun u => by
    simp only [stretch, ← hN, ← hs]
    field_simp
    ring
  have hq : 0 ≤ (y + s) * s / (4 * (1 + N)) := by
    have : 0 ≤ (y + s) * s := mul_nonneg (by linarith) hs0
    positivity
  have hpos : 0 < stretch x y := by
    by_contra hc
    nlinarith [hst y, mul_nonneg hN0.le (le_of_lt (show (0 : ℝ) < 1 by norm_num))]
  have hle : N * stretch x y ≤ 1 := by
    rw [hst, ← sub_nonneg, show 1 - (N + (y + s) * s / (4 * (1 + N))) =
      ((1 - N) * (4 * (1 + N)) - (y + s) * s) / (4 * (1 + N)) by field_simp; ring, hNs]
    have : 0 ≤ 2 * s ^ 2 - (y + s) * s := by nlinarith
    positivity
  have hge : 0 ≤ N * stretch x y := mul_nonneg hN0.le hpos.le
  refine ⟨hpos, ?_, fun he => ?_, ?_, by simp [stretch, ← hs]⟩
  · rw [← hN2, ← mul_pow]
    exact pow_le_one₀ hge hle
  · rw [← hN2, ← mul_pow] at he
    have h1 : N * stretch x y = 1 := by nlinarith
    rw [hst] at h1
    field_simp at h1
    rcases hs0.eq_or_lt with h0 | h0
    · linarith [hys.1, hys.2]
    · nlinarith
  · rw [← hN2, ← mul_pow]
    have h1 : N * stretch x s = 1 := by
      rw [hst]; field_simp; linarith
    rw [h1, one_pow]

/-- The digon between the chord from `south` to `east` and the boundary. -/
def digon (z : closedBall (0 : ℂ) 1) : Disc :=
  point (((z : ℂ).re + 1) / 2 * stretch (z : ℂ).re (z : ℂ).im)
    (((z : ℂ).re - 1) / 2 * stretch (z : ℂ).re (z : ℂ).im)
    (by nlinarith [(stretch_facts (re_sq_add_im_sq z)).2.1])

/-- The chord between two neighbouring marked points cuts out an unpunctured digon, so it is no
arc. -/
theorem cutsOut_chord : CutsOutUnpuncturedPolygon (𝓡∂ 2) marked chord := by
  have hst : Continuous fun z : closedBall (0 : ℂ) 1 => stretch (z : ℂ).re (z : ℂ).im := by
    have hN : ∀ x : ℝ, chordDist x * (1 + chordDist x) ≠ 0 := fun x =>
      mul_ne_zero (Real.sqrt_ne_zero'.2 (by positivity))
        (by have := Real.sqrt_nonneg ((x ^ 2 + 1) / 2); unfold chordDist; positivity)
    have hcd : Continuous chordDist := by unfold chordDist; fun_prop
    have hh : Continuous height := by unfold height; fun_prop
    have hd : Continuous fun x => height x / (2 * (chordDist x * (1 + chordDist x))) :=
      hh.div (by fun_prop) fun x => mul_ne_zero two_ne_zero (hN x)
    have hre : Continuous fun z : closedBall (0 : ℂ) 1 => (z : ℂ).re := by fun_prop
    have him : Continuous fun z : closedBall (0 : ℂ) 1 => (z : ℂ).im := by fun_prop
    exact continuous_const.add (((him.add (hh.comp hre)).div_const 2).mul (hd.comp hre))
  have hc : Continuous digon := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop
  refine ⟨digon, hc, fun z w h => Or.inl ?_, ?_, ?_, fun z hz => ?_⟩
  · have h0 := congrArg (fun y : Disc => y.val 0) h
    have h1 := congrArg (fun y : Disc => y.val 1) h
    simp [digon] at h0 h1
    obtain ⟨hz0, -⟩ := stretch_facts (re_sq_add_im_sq z)
    have hl : stretch (z : ℂ).re (z : ℂ).im = stretch (w : ℂ).re (w : ℂ).im := by linarith
    rw [← hl] at h0
    have hre : (z : ℂ).re = (w : ℂ).re := by
      have := mul_right_cancel₀ hz0.ne' h0
      linarith
    refine Subtype.ext (Complex.ext hre ?_)
    rcases (Real.sqrt_nonneg (1 - (z : ℂ).re ^ 2)).eq_or_lt with h0' | h0'
    · have := re_sq_add_im_sq z
      have := re_sq_add_im_sq w
      have h2 : 1 - (z : ℂ).re ^ 2 ≤ 0 := Real.sqrt_eq_zero'.1 h0'.symm
      have hwi : (w : ℂ).im = 0 := by rw [hre] at h2; nlinarith
      have hzi : (z : ℂ).im = 0 := by nlinarith
      rw [hzi, hwi]
    · simp only [stretch, hre] at hl
      rw [hre] at h0'
      have hN : 0 < chordDist (w : ℂ).re := Real.sqrt_pos.2 (by positivity)
      have hk : height (w : ℂ).re / (2 * (chordDist (w : ℂ).re * (1 + chordDist (w : ℂ).re))) ≠ 0 :=
        div_ne_zero h0'.ne' (by positivity)
      have := mul_right_cancel₀ hk (add_left_cancel hl)
      linarith
  · rw [← range_chordPath]
    rintro _ ⟨t, rfl⟩
    obtain ⟨t0, t1⟩ := t.2
    refine ⟨⟨⟨2 * t - 1, -height (2 * t - 1)⟩, ?_⟩, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_eq_sqrt_sq_add_sq]
      simp [height, Real.sq_sqrt (show (0 : ℝ) ≤ 1 - (2 * t - 1) ^ 2 by nlinarith)]
    · simp [height, Complex.norm_eq_sqrt_sq_add_sq,
        Real.sq_sqrt (show (0 : ℝ) ≤ 1 - (2 * t - 1) ^ 2 by nlinarith)]
    · have h1 := (stretch_facts (x := 2 * (t : ℝ) - 1) (y := 0) (by nlinarith)).2.2.2.2
      refine Surface.MarkedDisc.disc_ext ?_ ?_ <;> simp [digon, chordPath, h1] <;> ring
  · rintro _ ⟨z, hz, rfl⟩
    have hz1 : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have h2 := Complex.normSq_eq_norm_sq (z : ℂ)
      rw [Complex.normSq_apply, hz1] at h2
      linarith
    have hh : height (z : ℂ).re ^ 2 = (z : ℂ).im ^ 2 := by
      rw [height, Real.sq_sqrt (by nlinarith)]; linarith
    obtain ⟨-, -, -, htop, hbot⟩ := stretch_facts (re_sq_add_im_sq z)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hh.symm with h | h
    · right
      rw [mem_boundary_iff]
      simp only [digon, point_val_zero, point_val_one, h]
      linarith
    · left
      simp [chord, digon, h, hbot]
      ring
  · have hb := (mem_boundary_iff _).1
      (Surface.MarkedSquare.marks_subset_boundary (coe_marked ▸ (Finset.mem_coe.2 hz)))
    simp [digon] at hb
    obtain ⟨hpos, -, htop, -⟩ := stretch_facts (re_sq_add_im_sq z)
    have him : (z : ℂ).im = height (z : ℂ).re := htop (by linarith)
    have hr := re_sq_add_im_sq z
    have hre : (z : ℂ).re = 1 ∨ (z : ℂ).re = -1 := by
      rw [mem_marked_iff] at hz
      simp [digon] at hz
      rcases hz with ⟨h | h, -⟩ | ⟨-, h | h⟩ | ⟨h | h, h'⟩ | ⟨h, h' | h'⟩ <;>
        first
        | exact Or.inl (by linarith)
        | exact Or.inr (by linarith)
    have him0 : (z : ℂ).im = 0 := by rcases hre with h | h <;> rw [h] at hr <;> nlinarith
    refine ⟨?_, ?_⟩
    · rcases hre with h | h
      · exact Or.inl (Complex.ext (by simp [h]) (by simp [him0]))
      · exact Or.inr (Complex.ext (by simp [h]) (by simp [him0]))
    · have hh : height (z : ℂ).re = 0 := him ▸ him0
      simp [chord, digon, stretch, him0, hh]
      ring

/-- A homeomorphism that fixes the marked points and keeps the boundary carries curves
representing arcs to curves representing arcs. -/
theorem isSimpleArcCurve_image {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S]
    {M : Finset S} (h : S ≃ₜ S) (hM : ∀ x ∈ M, h x = x)
    (hb : ∀ x, h x ∈ I.boundary S ↔ x ∈ I.boundary S) {C : Set S}
    (hC : IsSimpleArcCurve I M C) : IsSimpleArcCurve I M (h '' C) := by
  have hM' : ∀ x, h x ∈ M ↔ x ∈ M := fun x =>
    ⟨fun hx => (h.injective (hM _ hx)).symm ▸ hx, fun hx => (hM x hx).symm ▸ hx⟩
  obtain ⟨⟨γ, hc, rfl, h0, h1, hinj, hin⟩, hno⟩ := hC
  refine ⟨⟨h ∘ γ, h.continuous.comp hc, range_comp h γ, (hM' _).2 h0, (hM' _).2 h1,
    fun s t e => hinj s t (h.injective e), fun t n0 n1 => ?_⟩, ?_⟩
  · obtain ⟨a, b⟩ := hin t n0 n1
    exact ⟨fun e => a ((hM' _).1 e), fun e => b ((hb _).1 e)⟩
  rintro ⟨e, hec, hei, hsub, hsup, hem⟩
  have hs : ∀ x, h.symm x ∈ M → h.symm x = x := fun x hx => by
    simpa using (hM _ hx).symm
  refine hno ⟨h.symm ∘ e, h.symm.continuous.comp hec, fun z w hzw => ?_, ?_, ?_, fun z hz => ?_⟩
  · rcases hei z w (h.symm.injective hzw) with h' | ⟨hz, h'⟩
    · exact Or.inl h'
    · exact Or.inr ⟨(hM' _).1 (by simpa using hz), h'⟩
  · intro x hx
    obtain ⟨z, hz, hzx⟩ := hsub (mem_image_of_mem h hx)
    exact ⟨z, hz, by simp [hzx]⟩
  · rintro _ ⟨z, hz, rfl⟩
    rcases hsup ⟨z, hz, rfl⟩ with ⟨x, hx, hxe⟩ | hbz
    · exact Or.inl (by rwa [Function.comp_apply, ← hxe, h.symm_apply_apply])
    · exact Or.inr ((hb _).1 (by simpa using hbz))
  · obtain ⟨hz1, x, hx, hxe⟩ := hem z (by simpa using (hM' _).2 hz)
    exact ⟨hz1, by rwa [Function.comp_apply, ← hxe, h.symm_apply_apply]⟩

/-- The twisted vertical diameter represents an arc. -/
theorem isSimpleArcCurve_twisted :
    IsSimpleArcCurve (𝓡∂ 2) marked (SquareModel.twist 1 '' diameter 1) :=
  isSimpleArcCurve_image (SquareModel.twist 1) (twist_marked 1)
    (fun x => by
      rw [ClosedBall.boundary_eq, mem_ofPred_eq, mem_ofPred_eq]
      exact Iff.of_eq (congrArg (· = 1) (norm_twistMap 1 x)))
    (isSimpleArcCurve_diameter 1)

/-- The twisted diameter and the diameter are isotopic curves, so they give the same arc. -/
theorem mk_twisted : Arc.mk _ isSimpleArcCurve_twisted = diameterArc 1 := by
  refine (Quot.sound ?_).symm
  refine ⟨fun t => SquareModel.twist (t : ℝ), continuous_twistMap.comp
    (f := fun x : unitInterval × Disc => ((x.1 : ℝ), x.2)) (by fun_prop), ?_,
    fun t v hv => twist_marked _ v hv, rfl⟩
  ext v : 1
  exact Surface.MarkedDisc.disc_ext (by simp [SquareModel.twist, twistMap, twistAngle])
    (by simp [SquareModel.twist, twistMap, twistAngle])

/-- The vertical diameter has the ends `south` and `north`. -/
theorem ends_vertical : (diameterArc 1).ends = {south, north} := by
  show diameter 1 ∩ ↑marked = _
  ext v
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, Finset.mem_coe, mem_marked_iff,
    diameter, mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h⟩
    change v.val 0 = 0 at h0
    rcases h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl (Surface.MarkedDisc.disc_ext (by simpa [south] using h0) (by simpa [south]))
    · simp [h0] at h
    · exact Or.inr (Surface.MarkedDisc.disc_ext (by simpa [north] using h0) (by simpa [north]))
    · simp [h0] at h
  · rintro (rfl | rfl) <;> simp [south, north]

/-- The horizontal diameter has the ends `west` and `east`. -/
theorem ends_horizontal : (diameterArc 0).ends = {west, east} := by
  show diameter 0 ∩ ↑marked = _
  ext v
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, Finset.mem_coe, mem_marked_iff,
    diameter, mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h⟩
    change v.val 1 = 0 at h0
    rcases h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · simp [h0] at h
    · exact Or.inr (Surface.MarkedDisc.disc_ext (by simpa [east]) (by simpa [east] using h0))
    · simp [h0] at h
    · exact Or.inl (Surface.MarkedDisc.disc_ext (by simpa [west]) (by simpa [west] using h0))
  · rintro (rfl | rfl) <;> simp [west, east]

/-- The two diameters are different arcs. -/
theorem diameterArc_ne : diameterArc 0 ≠ diameterArc 1 := by
  intro h
  have h' : west ∈ (diameterArc 1).ends := h ▸ ends_horizontal ▸ Or.inl rfl
  rw [ends_vertical] at h'
  rcases h' with h' | h' <;> have := congrArg (fun y : Disc => y.val 0) h' <;>
    simp [west, south, north] at this

/-- A curve representing an arc with two ends contains a path between them. -/
theorem exists_path {M : Finset Disc} {C : Set Disc} {p q : Disc} (hC : IsSimpleArcCurve (𝓡∂ 2) M C)
    (hpq : p ≠ q) (he : C ∩ ↑M = {p, q}) :
    ∃ δ : unitInterval → Disc, Continuous δ ∧ (∀ t, δ t ∈ C) ∧ δ 0 = p ∧ δ 1 = q := by
  obtain ⟨γ, hc, rfl, h0, h1, -, hin⟩ := hC.1
  have key : ∀ x ∈ range γ ∩ (M : Set Disc), x = γ 0 ∨ x = γ 1 := by
    rintro _ ⟨⟨t, rfl⟩, hxM⟩
    by_contra h
    push Not at h
    exact (hin t (fun e => h.1 (e ▸ rfl)) (fun e => h.2 (e ▸ rfl))).1 hxM
  rcases key p (he ▸ Or.inl rfl) with hp | hp <;> rcases key q (he ▸ Or.inr rfl) with hq | hq
  · exact absurd (hp.trans hq.symm) hpq
  · exact ⟨γ, hc, mem_range_self, hp.symm, hq.symm⟩
  · exact ⟨γ ∘ unitInterval.symm, hc.comp unitInterval.continuous_symm,
      fun t => mem_range_self _, by simp [hp], by simp [hq]⟩
  · exact absurd (hp.trans hq.symm) hpq

/-- The point of `ℂ` with the coordinates of a point of the disc. -/
def toPlane (v : Disc) : ℂ := ⟨v.val 0, v.val 1⟩

/-- The two diameters are not compatible: any curves in their classes cross. -/
theorem not_compatible_diameters : ¬ (diameterArc 0).Compatible (diameterArc 1) := by
  rintro (h | ⟨C, C', ⟨hC, hCe⟩, ⟨hC', hC'e⟩, hdis⟩)
  · exact diameterArc_ne h
  have he : C ∩ ↑marked = {west, east} := (congrArg Arc.ends hCe).trans ends_horizontal
  have he' : C' ∩ ↑marked = {south, north} := (congrArg Arc.ends hC'e).trans ends_vertical
  obtain ⟨γ, hγ, hγC, hγ0, hγ1⟩ := exists_path hC
    (fun h => by have := congrArg (fun y : Disc => y.val 0) h; simp [west, east] at this
                 norm_num at this) he
  obtain ⟨δ, hδ, hδC, hδ0, hδ1⟩ := exists_path hC'
    (fun h => by have := congrArg (fun y : Disc => y.val 1) h; simp [south, north] at this
                 norm_num at this) he'
  have hcp : Continuous toPlane := by
    have hi : ∀ i : Fin 2, Continuous fun x : Disc => x.val i := fun i =>
      (PiLp.continuous_apply 2 _ i).comp ClosedBall.continuous_val
    exact (Complex.equivRealProdCLM.symm.continuous.comp ((hi 0).prodMk (hi 1))).congr fun x => by
      simp [toPlane, Complex.ext_iff]
  have hle : ∀ v : Disc, ‖toPlane v‖ ≤ 1 := fun v => by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_one]
    exact sq_add_sq_le v
  obtain ⟨s, t, hst⟩ := Complex.exists_eq_of_crossing_closedBall
    (γ := toPlane ∘ γ) (δ := toPlane ∘ δ) (hcp.comp hγ) (hcp.comp hδ)
    (Complex.ext (by simp [toPlane, hγ0, west]) (by simp [toPlane, hγ0, west]))
    (Complex.ext (by simp [toPlane, hγ1, east]) (by simp [toPlane, hγ1, east]))
    (Complex.ext (by simp [toPlane, hδ0, south]) (by simp [toPlane, hδ0, south]))
    (Complex.ext (by simp [toPlane, hδ1, north]) (by simp [toPlane, hδ1, north]))
    (fun t => hle _) (fun t => hle _)
  have heq : γ s = δ t := Surface.MarkedDisc.disc_ext (congrArg Complex.re hst)
    (congrArg Complex.im hst)
  have hM := hdis ⟨hγC s, heq ▸ hδC t⟩
  have h1 : γ s ∈ ({west, east} : Set Disc) := he ▸ ⟨hγC s, hM⟩
  have h2 : γ s ∈ ({south, north} : Set Disc) := he' ▸ ⟨heq ▸ hδC t, hM⟩
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    have := congrArg (fun y : Disc => y.val 0) (h1.symm.trans h2) <;>
    simp [west, east, south, north] at this

/-- Compatibility of arcs is reflexive. -/
theorem compatible_self (a : Arc (𝓡∂ 2) SquareModel.marked) : a.Compatible a := Or.inl rfl

/-- The chords of the cut pentagon are different arcs. -/
theorem pentagon_arcs_ne : PentagonModel.arcs 0 ≠ PentagonModel.arcs 1 := by
  intro h
  have he : PentagonModel.chord 0 ∩ ↑PentagonModel.marked =
      PentagonModel.chord 1 ∩ ↑PentagonModel.marked := congrArg Arc.ends h
  have h1 : Surface.MarkedSquare.toDisc (PentagonModel.segmentPath 0 1) ∈
      PentagonModel.chord 0 ∩ ↑PentagonModel.marked := by
    refine ⟨⟨1, rfl⟩, ?_⟩
    rw [Finset.mem_coe, PentagonModel.toDisc_mem_marked_iff, PentagonModel.mem_vertices_iff]
    simp [PentagonModel.segmentPath, PentagonModel.slope]
    norm_num
  obtain ⟨⟨t, ht⟩, -⟩ := he ▸ h1
  have := congrArg (fun q : PentagonModel.Sq => ((q.1 : ℝ), (q.2 : ℝ)))
    (Surface.MarkedSquare.squareHomeomorph.injective ht)
  simp [PentagonModel.segmentPath, PentagonModel.slope] at this
  obtain ⟨e1, e2⟩ := this
  rw [e2] at e1
  norm_num at e1

/-- The chords of the cut pentagon are compatible: they meet at their common end only. -/
theorem pentagon_arcs_compatible :
    (PentagonModel.arcs 0).Compatible (PentagonModel.arcs 1) := by
  refine Or.inr ⟨_, _, ⟨PentagonModel.isSimpleArcCurve_chord 0, rfl⟩,
    ⟨PentagonModel.isSimpleArcCurve_chord 1, rfl⟩, ?_⟩
  rintro _ ⟨⟨t, rfl⟩, ⟨t', ht⟩⟩
  have := congrArg (fun q : PentagonModel.Sq => ((q.1 : ℝ), (q.2 : ℝ)))
    (Surface.MarkedSquare.squareHomeomorph.injective ht)
  simp [PentagonModel.segmentPath, PentagonModel.slope] at this
  rw [Finset.mem_coe, PentagonModel.toDisc_mem_marked_iff, PentagonModel.mem_vertices_iff]
  obtain ⟨h1, h2⟩ := this
  right
  constructor <;> simp [PentagonModel.segmentPath, PentagonModel.slope] <;>
    first | linarith | exact Subtype.ext (show (t : ℝ) = 0 by linarith)

/-- The reflection of the disc changing the signs of the chosen coordinates. -/
def flipCoords (a b : Bool) : Disc ≃ₜ Disc :=
  let f : Disc → Disc := fun x => point (cond a (-1) 1 * x.val 0) (cond b (-1) 1 * x.val 1) (by
    cases a <;> cases b <;> simpa using sq_add_sq_le x)
  have hf : ∀ x, f (f x) = x := fun x => by
    refine ext_coords ?_ ?_ <;> cases a <;> cases b <;> simp [f]
  have hc : Continuous f := by
    have hi : ∀ i : Fin 2, Continuous fun x : Disc => x.val i := fun i =>
      (PiLp.continuous_apply 2 _ i).comp ClosedBall.continuous_val
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop
  { toFun := f, invFun := f, left_inv := hf, right_inv := hf
    continuous_toFun := hc, continuous_invFun := hc }

/-- The coordinates of a reflected point. -/
theorem flipCoords_val (a b : Bool) (x : Disc) :
    (flipCoords a b x).val 0 = cond a (-1) 1 * x.val 0 ∧
      (flipCoords a b x).val 1 = cond b (-1) 1 * x.val 1 :=
  ⟨rfl, rfl⟩

/-- A reflection keeps the marked points and the boundary. -/
theorem flipCoords_iff (a b : Bool) (x : Disc) : (flipCoords a b x ∈ marked ↔ x ∈ marked) ∧
    (flipCoords a b x ∈ (𝓡∂ 2).boundary Disc ↔ x ∈ (𝓡∂ 2).boundary Disc) := by
  obtain ⟨h0, h1⟩ := flipCoords_val a b x
  constructor
  · rw [mem_marked_iff, mem_marked_iff, h0, h1]
    cases a <;> cases b <;> simp [neg_eq_iff_eq_neg] <;> tauto
  · rw [mem_boundary_iff, mem_boundary_iff, h0, h1]
    cases a <;> cases b <;> simp

/-- A homeomorphism that keeps the marked points and the boundary carries a curve cutting out an
unpunctured monogon or digon to such a curve. -/
theorem cutsOut_image (h : Disc ≃ₜ Disc) (hM : ∀ x, h x ∈ marked ↔ x ∈ marked)
    (hb : ∀ x, h x ∈ (𝓡∂ 2).boundary Disc ↔ x ∈ (𝓡∂ 2).boundary Disc) {C : Set Disc}
    (hC : CutsOutUnpuncturedPolygon (𝓡∂ 2) marked C) :
    CutsOutUnpuncturedPolygon (𝓡∂ 2) marked (h '' C) := by
  obtain ⟨e, hc, hinj, hsub, hsup, hm⟩ := hC
  refine ⟨h ∘ e, h.continuous.comp hc, fun z w he => ?_, ?_, ?_, fun z hz => ?_⟩
  · exact (hinj z w (h.injective he)).imp_right fun hh => ⟨(hM _).2 hh.1, hh.2⟩
  · rw [image_comp]; exact image_mono hsub
  · rintro _ ⟨z, hz, rfl⟩
    exact (hsup ⟨z, hz, rfl⟩).imp (mem_image_of_mem h) (hb _).2
  · exact ⟨(hm z ((hM _).1 hz)).1, mem_image_of_mem h (hm z ((hM _).1 hz)).2⟩

/-- A path along a segment runs through the segment between its ends. -/
theorem range_eq_segmentSet {δ : unitInterval → Disc} {p q : Disc}
    (h : ∀ t i, (δ t).val i = (1 - (t : ℝ)) * p.val i + t * q.val i) :
    range δ = segmentSet p q := by
  have key : ∀ t : unitInterval, planePoint (δ t) =
      (1 - (t : ℝ)) • planePoint p + (t : ℝ) • planePoint q := fun t => by
    simp [planePoint_eq, Complex.ext_iff, h t 0, h t 1]
  ext x
  simp only [segmentSet, mem_ofPred_eq, segment_eq_image]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, t.2, (key t).symm⟩
  · rintro ⟨s, hs, hx⟩
    exact ⟨⟨s, hs⟩, injective_planePoint ((key ⟨s, hs⟩).trans hx)⟩

/-- A segment between two marked points is a diameter or, up to a reflection, the chord from
`south` to `east`. -/
theorem segmentSet_cases {p q : Disc} (hp : p ∈ marked) (hq : q ∈ marked) (hpq : p ≠ q) :
    (∃ k, segmentSet p q = diameter k) ∨
      ∃ a b, segmentSet p q = flipCoords a b '' chord := by
  have h0 : diameter 0 = segmentSet west east := by
    rw [← range_diameterPath]
    refine range_eq_segmentSet fun t i => ?_
    fin_cases i <;> simp [diameterPath, west, east]; ring
  have h1 : diameter 1 = segmentSet south north := by
    rw [← range_diameterPath]
    refine range_eq_segmentSet fun t i => ?_
    fin_cases i <;> simp [diameterPath, south, north]; ring
  have hc : ∀ a b, flipCoords a b '' chord =
      segmentSet (flipCoords a b south) (flipCoords a b east) := fun a b => by
    rw [← range_chordPath, ← range_comp]
    refine range_eq_segmentSet fun t i => ?_
    fin_cases i <;> simp [flipCoords_val, chordPath, south, east] <;> ring
  have hsymm : ∀ u v, segmentSet u v = segmentSet v u := fun u v => by
    simp only [segmentSet, segment_symm ℝ (planePoint u)]
  have hf : ∀ a b, flipCoords a b south = cond b north south ∧
      flipCoords a b east = cond a west east := fun a b => by
    constructor <;> cases a <;> cases b <;>
      refine ext_coords ?_ ?_ <;> simp [flipCoords_val, south, east, north, west]
  have hc' : ∀ a b, segmentSet (cond b north south) (cond a west east) =
      flipCoords a b '' chord := fun a b => by rw [hc, (hf a b).1, (hf a b).2]
  simp only [marked, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hpq
    | exact Or.inl ⟨0, h0.symm⟩
    | exact Or.inl ⟨1, h1.symm⟩
    | exact Or.inl ⟨0, (hsymm _ _).trans h0.symm⟩
    | exact Or.inl ⟨1, (hsymm _ _).trans h1.symm⟩
    | exact Or.inr ⟨false, false, hc' false false⟩
    | exact Or.inr ⟨false, true, hc' false true⟩
    | exact Or.inr ⟨true, false, hc' true false⟩
    | exact Or.inr ⟨true, true, hc' true true⟩
    | exact Or.inr ⟨false, false, (hsymm _ _).trans (hc' false false)⟩
    | exact Or.inr ⟨false, true, (hsymm _ _).trans (hc' false true)⟩
    | exact Or.inr ⟨true, false, (hsymm _ _).trans (hc' true false)⟩
    | exact Or.inr ⟨true, true, (hsymm _ _).trans (hc' true true)⟩

/-- The arcs of the square are its two diagonals. -/
theorem arc_eq_diameter (a : Arc (𝓡∂ 2) SquareModel.marked) :
    a = diameterArc 0 ∨ a = diameterArc 1 := by
  induction a using Quot.ind with
  | mk C =>
    obtain ⟨C, hC⟩ := C
    obtain ⟨⟨γ, hγ, rfl, h0, h1, hinj, hin⟩, hno⟩ := hC
    by_cases he : γ 0 = γ 1
    · exact absurd (cutsOut_of_loop γ hγ he hinj hin) hno
    obtain ⟨h, hfix, him, hiso⟩ := exists_straightening γ hγ h0 h1 he hinj hin
    rw [him] at hiso
    rcases segmentSet_cases h0 h1 he with ⟨k, hk⟩ | ⟨a, b, hab⟩
    · rw [hk] at hiso
      have : Arc.mk (range γ) ⟨⟨γ, hγ, rfl, h0, h1, hinj, hin⟩, hno⟩ = diameterArc k :=
        Quot.sound hiso
      fin_cases k
      · exact Or.inl this
      · exact Or.inr this
    · refine absurd ?_ hno
      have hback : range γ = h.symm '' (flipCoords a b '' chord) := by
        rw [← hab, ← him, Homeomorph.image_symm, Homeomorph.preimage_image]
      rw [hback]
      have hs : ∀ x ∈ (𝓡∂ 2).boundary Disc, h.symm x = x := fun x hx =>
        h.injective (by simp [hfix x hx])
      refine cutsOut_image h.symm (fun x => ?_) (fun x => ?_)
        (cutsOut_image _ (fun x => (flipCoords_iff a b x).1) (fun x => (flipCoords_iff a b x).2)
          cutsOut_chord)
      · constructor <;> intro hx
        · rwa [← h.apply_symm_apply x, hfix _ (marked_subset_boundary hx)]
        · rwa [hs x (marked_subset_boundary hx)]
      · constructor <;> intro hx
        · rwa [← h.apply_symm_apply x, hfix _ hx]
        · rwa [hs x hx]

/-- Each diagonal of the square alone is an ideal triangulation. -/
theorem isIdealTriangulation_diagonal (k : Fin 2) :
    IsIdealTriangulation ({diameterArc k} : Set (Arc (𝓡∂ 2) SquareModel.marked)) := by
  refine ⟨pairwise_singleton _ _, fun a ha => ?_⟩
  have hk := ha _ (mem_singleton _)
  rw [mem_singleton_iff]
  rcases arc_eq_diameter a with rfl | rfl <;> fin_cases k
  · rfl
  · exact absurd hk not_compatible_diameters
  · exact absurd hk fun hk => not_compatible_diameters
      (hk.imp Eq.symm fun ⟨C, C', h, h', hd⟩ => ⟨C', C, h', h, by rwa [inter_comm]⟩)
  · rfl

/-- The empty set of arcs of the square is no ideal triangulation: it is not maximal. -/
theorem not_isIdealTriangulation_empty :
    ¬ IsIdealTriangulation (∅ : Set (Arc (𝓡∂ 2) SquareModel.marked)) :=
  fun h => h.2 (diameterArc 0) fun _ hb => hb.elim

/-- A family containing both diameters is no ideal triangulation: they are not compatible. -/
theorem not_isIdealTriangulation_crossing (T : Set (Arc (𝓡∂ 2) SquareModel.marked))
    (h0 : diameterArc 0 ∈ T) (h1 : diameterArc 1 ∈ T) : ¬ IsIdealTriangulation T :=
  fun h => not_compatible_diameters (h.1 h0 h1 diameterArc_ne)

/-- An ideal triangulation of the square with the horizontal diameter does not have the
vertical one, and has every arc compatible with all its members. -/
theorem isIdealTriangulation_facts {T : Set (Arc (𝓡∂ 2) SquareModel.marked)}
    (hT : IsIdealTriangulation T) :
    T.Nonempty ∧ (diameterArc 0 ∈ T → diameterArc 1 ∉ T) :=
  ⟨T.eq_empty_or_nonempty.resolve_left fun e => not_isIdealTriangulation_empty (e ▸ hT),
    fun h0 h1 => not_isIdealTriangulation_crossing T h0 h1 hT⟩

/-- The square has exactly two ideal triangulations, one for each diagonal. -/
theorem isIdealTriangulation_iff (T : Set (Arc (𝓡∂ 2) SquareModel.marked)) :
    IsIdealTriangulation T ↔ T = {diameterArc 0} ∨ T = {diameterArc 1} := by
  refine ⟨fun hT => ?_, fun h => ?_⟩
  · obtain ⟨a, ha⟩ := (isIdealTriangulation_facts hT).1
    have hnot := (isIdealTriangulation_facts hT).2
    rcases arc_eq_diameter a with rfl | rfl
    · refine Or.inl (eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => ?_⟩)
      exact (arc_eq_diameter b).resolve_right fun e => hnot ha (e ▸ hb)
    · refine Or.inr (eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => ?_⟩)
      exact (arc_eq_diameter b).resolve_left fun e => hnot (e ▸ hb) ha
  · rcases h with rfl | rfl <;> exact isIdealTriangulation_diagonal _

/-- The image of an arc in the smooth sense of `Skein.PointedSurface.IsEssentialArc`
represents an arc exactly if it cuts out no unpunctured monogon or digon. -/
theorem isSimpleArcCurve_iff_of_isEssentialArc {F : Type*} [TopologicalSpace F] [T2Space F]
    [SecondCountableTopology F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] (S : Skein.PointedSurface F) {γ : Icc (0 : ℝ) 1 → F}
    (h : S.IsEssentialArc γ) : IsSimpleArcCurve (𝓡∂ 2) S.marked (range γ) ↔
      ¬ CutsOutUnpuncturedPolygon (𝓡∂ 2) S.marked (range γ) := by
  obtain ⟨⟨⟨-, hsm, -, hemb, hM, hend⟩, -⟩, hb, -⟩ := h
  have hint : ∀ t : Icc (0 : ℝ) 1, t ≠ 0 → t ≠ 1 → t ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1) :=
    fun t n0 n1 => by
      rw [← (𝓡∂ 1).compl_boundary, mem_compl_iff, boundary_Icc, mem_insert_iff, mem_singleton_iff]
      exact fun h => h.elim (fun e => n0 e) (fun e => n1 e)
  have hcase : ∀ t : Icc (0 : ℝ) 1, (t = 0 ∨ t = 1) ∨ t ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1) :=
    fun t => by
      by_cases h0 : t = 0
      · exact Or.inl (Or.inl h0)
      by_cases h1 : t = 1
      · exact Or.inl (Or.inr h1)
      exact Or.inr (hint t h0 h1)
  have h0M : γ 0 ∈ S.marked := hend 0 (by rw [boundary_Icc]; exact Or.inl rfl)
  have h1M : γ 1 ∈ S.marked := hend 1 (by rw [boundary_Icc]; exact Or.inr rfl)
  have hnot : ∀ s t : Icc (0 : ℝ) 1, (s = 0 ∨ s = 1) → t ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1) →
      γ s ≠ γ t := by
    rintro s t (rfl | rfl) ht e
    · exact hM t ht (e ▸ h0M)
    · exact hM t ht (e ▸ h1M)
  refine and_iff_right ⟨γ, hsm.continuous, rfl, h0M, h1M, fun s t e => ?_,
    fun t n0 n1 => ⟨hM t (hint t n0 n1), hb t (hint t n0 n1)⟩⟩
  rcases hcase s with hs | hs <;> rcases hcase t with ht | ht
  · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
  · exact absurd e (hnot s t hs ht)
  · exact absurd e.symm (hnot t s ht hs)
  · exact Or.inl (congrArg Subtype.val (hemb.injective (a₁ := ⟨s, hs⟩) (a₂ := ⟨t, ht⟩) e))

/-- The smooth diameter of the disc from `west` to `east`, an arc of the square in the smooth
sense, has the horizontal diameter as image. -/
theorem range_smooth_diameter :
    range Manifold.ClosedBall.diameter = diameter 0 := by
  rw [← range_diameterPath]
  refine congrArg range (funext fun t => Surface.MarkedDisc.disc_ext ?_ ?_)
  · show Manifold.ClosedBall.diameterPath t 0 = _
    simp [Manifold.ClosedBall.diameterPath, diameterPath]
  · show Manifold.ClosedBall.diameterPath t 1 = _
    simp [Manifold.ClosedBall.diameterPath, diameterPath]

/-- A curve of the plane with empty interior cuts out no unpunctured monogon if its complement is
covered by preconnected sets missing it, each unbounded or with a marked point off the curve in
its closure. -/
theorem not_cutsOut_of_cover_plane {M : Finset ℂ} {C : Set ℂ} {κ : Type*} (U : κ → Set ℂ)
    (hC : interior C = ∅) (hU : ∀ i, Disjoint (U i) C) (hUc : ∀ i, IsPreconnected (U i))
    (hcover : Cᶜ ⊆ ⋃ i, U i)
    (hmark : ∀ i, ¬ Bornology.IsBounded (U i) ∨ ∃ m ∈ M, m ∉ C ∧ m ∈ closure (U i)) :
    ¬ CutsOutUnpuncturedPolygon 𝓘(ℝ, ℂ) M C := by
  classical
  rintro ⟨e, hc, hinj, -, hsub, hM⟩
  let f : ℂ → ℂ := fun z => if h : z ∈ closedBall (0 : ℂ) 1 then e ⟨z, h⟩ else 0
  have hf : ∀ z : closedBall (0 : ℂ) 1, f z = e z := fun z => dif_pos z.2
  have hfc : ContinuousOn f (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hc.congr fun z => (hf z).symm
  have hinj' : InjOn f (ball 0 1) := by
    intro a ha b hb h
    lift a to closedBall (0 : ℂ) 1 using ball_subset_closedBall ha
    lift b to closedBall (0 : ℂ) 1 using ball_subset_closedBall hb
    rw [hf, hf] at h
    exact congrArg Subtype.val (DiscModel.injOn_ball hinj ha hb h)
  have hopen : IsOpen (f '' ball 0 1) := isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two
    Complex.finrank_real_complex Complex.finrank_real_complex isOpen_ball
    (hfc.mono ball_subset_closedBall) hinj'
  have hfR : f '' ball 0 1 ⊆ range e := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨w, ball_subset_closedBall hw⟩, (hf ⟨w, ball_subset_closedBall hw⟩).symm⟩
  obtain ⟨v, hv, hvC⟩ : ∃ v ∈ f '' ball 0 1, v ∉ C := by
    by_contra h
    push Not at h
    have h1 := interior_maximal h hopen
    rw [hC] at h1
    exact h1 (mem_image_of_mem f (mem_ball_self one_pos))
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover hvC)
  have hin : ∀ u ∈ U i, u ∈ range e → u ∈ f '' ball 0 1 := by
    rintro _ hu ⟨z, rfl⟩
    refine ⟨z, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h => ?_),
      hf z⟩
    rcases hsub ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩ with hd | hb
    · exact Set.disjoint_left.1 (hU i) hu hd
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
      exact hb.elim
  have hK : IsClosed (range e) := (isCompact_range hc).isClosed
  have hside : U i ⊆ range e := by
    intro w hw
    by_contra hwK
    obtain ⟨u, -, hu1, hu2⟩ := hUc i _ (range e)ᶜ hopen hK.isOpen_compl
      (fun u hu => (em _).imp (hin u hu) id) ⟨v, hi, hv⟩ ⟨w, hw, hwK⟩
    exact hu2 (hfR hu1)
  rcases hmark i with hb | ⟨m, hm, hmC, hmcl⟩
  · exact hb ((isCompact_range hc).isBounded.subset hside)
  · obtain ⟨z, rfl⟩ := hK.closure_subset_iff.2 hside hmcl
    exact hmC (hM z hm).2

/-- A segment of the real axis whose ends are its only marked points represents an arc exactly if
it cuts out no unpunctured monogon or digon. -/
theorem isSimpleArcCurve_realSegment_iff {M : Finset ℂ} {a b : ℝ} (hab : a < b) (ha : (a : ℂ) ∈ M)
    (hb : (b : ℂ) ∈ M) (hin : ∀ z ∈ M, z ∈ realSegment a b → z = a ∨ z = b) :
    IsSimpleArcCurve 𝓘(ℝ, ℂ) M (realSegment a b) ↔
      ¬ CutsOutUnpuncturedPolygon 𝓘(ℝ, ℂ) M (realSegment a b) := by
  refine and_iff_right ⟨segmentPath a b, continuous_segmentPath a b, rfl,
    by simpa [segmentPath] using ha,
    by simpa [segmentPath] using hb, fun s t h => Or.inl ?_, fun t n0 n1 => ⟨fun hm => ?_, ?_⟩⟩
  · exact Subtype.ext (mul_right_cancel₀ (sub_pos.2 hab).ne'
      (add_left_cancel (Complex.ofReal_inj.1 h)))
  · rcases hin _ hm (mem_range_self t) with h | h <;>
      have h' := Complex.ofReal_inj.1 h
    · refine n0 (Subtype.ext (?_ : (t : ℝ) = 0))
      nlinarith
    · refine n1 (Subtype.ext (?_ : (t : ℝ) = 1))
      nlinarith
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty]; exact notMem_empty _

/-- A half plane given by a linear form is not bounded. -/
theorem not_isBounded_halfPlane {U : Set ℂ} (c w : ℂ) (hw : w ≠ 0)
    (h : ∀ n : ℕ, c + (n : ℝ) • w ∈ U) : ¬ Bornology.IsBounded U := by
  intro hb
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt ((R + ‖c‖) / ‖w‖)
  have h1 := hR _ (h n)
  have h2 : ‖(n : ℝ) • w‖ ≤ ‖c + (n : ℝ) • w‖ + ‖c‖ := by
    simpa using norm_sub_le (c + (n : ℝ) • w) c
  rw [norm_smul, Real.norm_natCast] at h2
  rw [div_lt_iff₀ (norm_pos_iff.2 hw)] at hn
  linarith

/-- A segment of the real axis cuts out no monogon. -/
theorem not_cutsOut_realSegment (M : Finset ℂ) {a b : ℝ} (hab : a < b) :
    ¬ CutsOutUnpuncturedPolygon 𝓘(ℝ, ℂ) M (realSegment a b) := by
  refine not_cutsOut_of_cover_plane (fun i : Fin 4 =>
    ![{z : ℂ | 0 < z.im}, {z | z.im < 0}, {z | b < z.re}, {z | z.re < a}] i) ?_ (fun i => ?_)
    (fun i => ?_) ?_ fun i => Or.inl ?_
  · refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
    have h1 := ((mem_realSegment_iff hab _).1 (interior_subset hz)).1
    have h2 := ((mem_realSegment_iff hab _).1 (interior_subset (hball (show
      z + ((r / 2 : ℝ) : ℂ) * Complex.I ∈ ball z r by
        simp [mem_ball, dist_eq_norm, abs_of_pos hr]; linarith)))).1
    simp [h1] at h2
    linarith
  · rw [Set.disjoint_left]
    intro z hz hz'
    obtain ⟨h0, h1, h2⟩ := (mem_realSegment_iff hab z).1 hz'
    fin_cases i <;> simp at hz <;> linarith
  · refine Convex.isPreconnected ?_
    fin_cases i
    · exact convex_halfSpace_im_gt 0
    · exact convex_halfSpace_im_lt 0
    · exact convex_halfSpace_re_gt b
    · exact convex_halfSpace_re_lt a
  · intro z hz
    rw [mem_compl_iff, mem_realSegment_iff hab] at hz
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact mem_iUnion.2 ⟨1, h⟩
    · by_cases h1 : a ≤ z.re
      · exact mem_iUnion.2 ⟨2, not_le.1 fun h2 => hz ⟨h, h1, h2⟩⟩
      · exact mem_iUnion.2 ⟨3, not_le.1 h1⟩
    · exact mem_iUnion.2 ⟨0, h⟩
  · fin_cases i
    · exact not_isBounded_halfPlane Complex.I Complex.I Complex.I_ne_zero fun n => by
        simp
        positivity
    · exact not_isBounded_halfPlane (-Complex.I) (-Complex.I) (by simp) fun n => by
        simp
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith
    · exact not_isBounded_halfPlane ((b : ℂ) + 1) 1 one_ne_zero fun n => by
        simp
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith
    · exact not_isBounded_halfPlane ((a : ℂ) - 1) (-1) (by simp) fun n => by
        simp
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith

/-- The unit circle, a loop at `1` when no other marked point is on it, then represents an arc
exactly if it cuts out no unpunctured monogon or digon. -/
theorem isSimpleArcCurve_circle_iff {M : Finset ℂ} (h1 : (1 : ℂ) ∈ M)
    (hM : ∀ z ∈ M, ‖z‖ = 1 → z = 1) : IsSimpleArcCurve 𝓘(ℝ, ℂ) M (sphere (0 : ℂ) 1) ↔
      ¬ CutsOutUnpuncturedPolygon 𝓘(ℝ, ℂ) M (sphere (0 : ℂ) 1) := by
  obtain ⟨e0, e1⟩ := circlePath_ends
  refine and_iff_right ⟨circlePath, continuous_circlePath, range_circlePath, e0 ▸ h1, e1 ▸ h1,
    fun s t h => circlePath_inj h, fun t n0 n1 => ⟨fun hm => ?_, ?_⟩⟩
  · have hs : circlePath t ∈ sphere (0 : ℂ) 1 := range_circlePath ▸ mem_range_self t
    rcases circlePath_inj ((hM _ hm (mem_sphere_zero_iff_norm.1 hs)).trans e0.symm) with
      h | ⟨-, h⟩ | ⟨h, -⟩
    · exact n0 h
    · exact zero_ne_one h
    · exact n1 h
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty]; exact notMem_empty _

/-- The unit circle around the marked centre is no monogon without punctures. -/
theorem not_cutsOut_circle {M : Finset ℂ} (h0 : (0 : ℂ) ∈ M) :
    ¬ CutsOutUnpuncturedPolygon 𝓘(ℝ, ℂ) M (sphere (0 : ℂ) 1) := by
  refine not_cutsOut_of_cover_plane (fun i : Bool => cond i (ball (0 : ℂ) 1) (closedBall 0 1)ᶜ)
    (interior_sphere _ one_ne_zero) (fun i => ?_) (fun i => ?_) ?_ fun i => ?_
  · rw [Set.disjoint_left]
    intro z hz hz'
    rw [mem_sphere_zero_iff_norm] at hz'
    cases i <;> simp [hz'] at hz
  · cases i
    · have himg : (closedBall (0 : ℂ) 1)ᶜ =
          (fun p : ℝ × ℂ => p.1 • p.2) '' (Ioi (1 : ℝ) ×ˢ sphere (0 : ℂ) 1) := by
        ext z
        simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_image, mem_prod, mem_Ioi,
          mem_sphere_zero_iff_norm]
        constructor
        · intro hz
          have hne : ‖z‖ ≠ 0 := by linarith
          exact ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨hz, by simp [hne]⟩, by simp [hne]⟩
        · rintro ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩
          dsimp at hr hu ⊢
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hr), hu,
            mul_one]
          exact hr
      show IsPreconnected (closedBall (0 : ℂ) 1)ᶜ
      rw [himg]
      exact (isPreconnected_Ioi.prod (isPreconnected_sphere
        (by rw [Complex.rank_real_complex]; norm_num) 0 1)).image _ (by fun_prop)
    · exact (convex_ball (0 : ℂ) 1).isPreconnected
  · intro z hz
    rw [mem_compl_iff, mem_sphere_zero_iff_norm] at hz
    rcases lt_or_gt_of_ne hz with h | h
    · exact mem_iUnion.2 ⟨true, mem_ball_zero_iff.2 h⟩
    · exact mem_iUnion.2 ⟨false, fun hc => h.not_ge (mem_closedBall_zero_iff.1 hc)⟩
  · cases i
    · exact Or.inl (not_isBounded_halfPlane 2 1 one_ne_zero fun n => fun hc => by
        have h := Complex.abs_re_le_norm ((2 : ℂ) + (n : ℝ) • (1 : ℂ))
        rw [mem_closedBall_zero_iff] at hc
        simp at h hc
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith [abs_of_nonneg (show (0 : ℝ) ≤ 2 + n by linarith)])
    · exact Or.inr ⟨0, h0, by simp, subset_closure (mem_ball_self one_pos)⟩

/-- The loop around the puncture and the segments between the punctures represent arcs. -/
theorem planar_arcs : IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (sphere (0 : ℂ) 1) ∧
    IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (realSegment (-2) 0) ∧
    IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (realSegment 1 2) := by
  refine ⟨(isSimpleArcCurve_circle_iff (by simp [marks]) ?_).2
      (not_cutsOut_circle (by simp [marks])),
    (isSimpleArcCurve_realSegment_iff (by norm_num) (by simp [marks]) (by simp [marks]) ?_).2
      (not_cutsOut_realSegment _ (by norm_num)),
    (isSimpleArcCurve_realSegment_iff (by norm_num) (by simp [marks]) (by simp [marks]) ?_).2
      (not_cutsOut_realSegment _ (by norm_num))⟩
  · intro z hz h
    simp [marks] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp_all
  · intro z hz h
    simp [marks] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp_all [mem_realSegment_iff] <;>
      norm_num [Complex.ext_iff] at *
  · intro z hz h
    simp [marks] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp_all [mem_realSegment_iff] <;>
      norm_num [Complex.ext_iff] at *

/-- The unit circle is an arc when a puncture lies inside it, and no arc when it bounds an
unpunctured monogon. -/
theorem monogon_is_no_arc : IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (sphere (0 : ℂ) 1) ∧
    ¬ IsSimpleArcCurve 𝓘(ℝ, ℂ) oneMark (sphere (0 : ℂ) 1) := by
  refine ⟨planar_arcs.1, fun h => h.2 ?_⟩
  refine ⟨fun z => (z : ℂ), continuous_subtype_val, fun z w h => Or.inl (Subtype.ext h), ?_, ?_,
    fun z hz => ?_⟩
  · exact fun z hz => ⟨⟨z, sphere_subset_closedBall hz⟩, hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact Or.inl hz
  · have h1 : (z : ℂ) = 1 := by simpa [oneMark] using hz
    exact ⟨Or.inl h1, by simp [h1]⟩

/-- A segment through a third marked point represents no arc. -/
theorem segment_through_mark :
    ¬ IsSimpleArcCurve 𝓘(ℝ, ℂ) threeMarks (realSegment (-2) 1) := by
  rintro ⟨⟨γ, -, hC, -, -, -, hin⟩, -⟩
  have key : ∀ x ∈ realSegment (-2) 1, x ∈ threeMarks → x = γ 0 ∨ x = γ 1 := by
    intro x hx hxM
    obtain ⟨t, rfl⟩ := hC.symm ▸ hx
    by_contra h
    push Not at h
    exact (hin t (fun e => h.1 (e ▸ rfl)) (fun e => h.2 (e ▸ rfl))).1 hxM
  have hmem : ∀ x : ℝ, -2 ≤ x → x ≤ 1 → (x : ℂ) ∈ realSegment (-2) 1 := fun x h h' =>
    (mem_realSegment_iff (by norm_num) _).2 ⟨by simp, by simpa using h, by simpa using h'⟩
  rcases key _ (hmem (-2) le_rfl (by norm_num)) (by simp [threeMarks]) with e | e <;>
    rcases key _ (hmem 0 (by norm_num) zero_le_one) (by simp [threeMarks]) with e' | e' <;>
      rcases key _ (hmem 1 (by norm_num) le_rfl) (by simp [threeMarks]) with e'' | e'' <;>
        first | (norm_num [← e] at e'; done) | (norm_num [← e] at e''; done) |
          (norm_num [← e'] at e''; done)

/-- A segment of the boundary line represents no arc. -/
theorem edge_not_isSimpleArcCurve :
    ¬ IsSimpleArcCurve (𝓡∂ 2) edgeMarks (range edgePath) := by
  rintro ⟨⟨γ, -, hr, -, -, -, hin⟩, -⟩
  obtain ⟨t, ht⟩ := hr ▸ mem_range_self (f := γ) ⟨1 / 2, by norm_num, by norm_num⟩
  exact (hin ⟨1 / 2, by norm_num, by norm_num⟩ (fun h => by norm_num [Subtype.ext_iff] at h)
    (fun h => by norm_num [Subtype.ext_iff] at h)).2 (by rw [← ht]; exact edgePoint_mem_boundary _)

/-- The ends of the segment from `-2` to `0` are these two points. -/
theorem ends_segment : IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (realSegment (-2) 0) ∧
    ∀ h : IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (realSegment (-2) 0),
      (Arc.mk _ h).ends = {-2, 0} := by
  refine ⟨planar_arcs.2.1, fun h => ?_⟩
  show realSegment (-2) 0 ∩ ↑marks = _
  ext z
  simp [marks]
  constructor
  · rintro ⟨hz, rfl | rfl | rfl | rfl⟩ <;> simp_all [mem_realSegment_iff] <;>
      norm_num [Complex.ext_iff] at *
  · rintro (rfl | rfl) <;> simp [mem_realSegment_iff]

/-- The only end of the loop around `0` is its base point. -/
theorem ends_loop : IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (sphere (0 : ℂ) 1) ∧
    ∀ h : IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (sphere (0 : ℂ) 1), (Arc.mk _ h).ends = {1} := by
  refine ⟨planar_arcs.1, fun h => subset_antisymm ?_ (singleton_subset_iff.2
    (show (1 : ℂ) ∈ sphere (0 : ℂ) 1 ∩ ↑marks by simp [marks]))⟩
  rintro z ⟨hz, hm⟩
  simp only [marks, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
    mem_singleton_iff] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> simp_all

/-- The ends of an arc are the two end points of any path along a curve that represents it and
meets no marked point in between. -/
theorem ends_eq_endpoints {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S]
    {M : Finset S} (a : Arc I M) (γ : unitInterval → S) (ha : a.IsRepresentative (range γ))
    (h0 : γ 0 ∈ M) (h1 : γ 1 ∈ M) (hγ : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M) :
    a.ends = {γ 0, γ 1} := by
  obtain ⟨h, rfl⟩ := ha
  refine subset_antisymm ?_ (pair_subset ⟨mem_range_self _, h0⟩ ⟨mem_range_self _, h1⟩)
  rintro _ ⟨⟨t, rfl⟩, ht⟩
  by_contra h'
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at h'
  exact hγ t (fun e => h'.1 (by rw [e])) (fun e => h'.2 (by rw [e])) ht

/-- The ends of an arc are one or two marked points. -/
theorem exists_ends_eq {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S]
    {M : Finset S} (a : Arc I M) : ∃ p ∈ M, ∃ q ∈ M, a.ends = {p, q} := by
  induction a using Quot.ind with | _ C
  obtain ⟨C, hC⟩ := C
  obtain ⟨⟨γ, -, rfl, h0, h1, -, hγ⟩, -⟩ := id hC
  exact ⟨_, h0, _, h1, ends_eq_endpoints _ γ ⟨hC, rfl⟩ h0 h1 fun t ht ht' => (hγ t ht ht').1⟩

/-- The loop around `0` and the segment from `-2` to `0` are not compatible. -/
theorem loop_and_segment_cross : IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (sphere (0 : ℂ) 1) ∧
    IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (realSegment (-2) 0) ∧
    ∀ (h : IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (sphere (0 : ℂ) 1))
      (h' : IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (realSegment (-2) 0)),
      ¬ (Arc.mk _ h).Compatible (Arc.mk _ h') := by
  refine ⟨planar_arcs.1, planar_arcs.2.1, fun h h' => ?_⟩
  have hends : (Arc.mk _ h').ends = {-2, 0} := ends_segment.2 h'
  rintro (e | ⟨C, C', ⟨hC, hCe⟩, ⟨hC', hC'e⟩, hdis⟩)
  · have h1 : (1 : ℂ) ∈ (Arc.mk _ h).ends := by
      show (1 : ℂ) ∈ sphere (0 : ℂ) 1 ∩ ↑marks
      simp [marks]
    rw [e, hends] at h1
    simp [Complex.ext_iff] at h1
    norm_num at h1
  have hsep : ∀ γ : unitInterval → ℂ, Continuous γ → ‖γ 0‖ < 1 → 1 < ‖γ 1‖ →
      ∃ t, γ t ∈ sphere (0 : ℂ) 1 := fun γ hγ h0 h1 => by
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 (continuous_norm.comp hγ) ⟨h0.le, h1.le⟩
    exact ⟨t, mem_sphere_zero_iff_norm.2 ht⟩
  let inv : Arc 𝓘(ℝ, ℂ) marks → Prop :=
    Quot.lift (fun C => ∀ γ : unitInterval → ℂ, Continuous γ → γ 0 = 0 → γ 1 = -2 →
      ∃ t, γ t ∈ C.1) fun C C' hiso => by
    obtain ⟨φ, -, -, hfix, hCC⟩ := hiso
    have h0 : φ 1 0 = 0 := hfix 1 0 (by simp [marks])
    have h2 : φ 1 (-2) = -2 := hfix 1 (-2) (by simp [marks])
    refine propext ⟨fun hs γ hγ g0 g1 => ?_, fun hs γ hγ g0 g1 => ?_⟩
    · obtain ⟨t, ht⟩ := hs ((φ 1).symm ∘ γ) ((φ 1).symm.continuous.comp hγ)
        (by rw [Function.comp_apply, g0, Homeomorph.symm_apply_eq, h0])
        (by rw [Function.comp_apply, g1, Homeomorph.symm_apply_eq, h2])
      exact ⟨t, hCC ▸ ⟨_, ht, by simp⟩⟩
    · obtain ⟨t, ht⟩ := hs (φ 1 ∘ γ) ((φ 1).continuous.comp hγ)
        (by rw [Function.comp_apply, g0, h0]) (by rw [Function.comp_apply, g1, h2])
      obtain ⟨x, hx, hxt⟩ := hCC.symm ▸ ht
      exact ⟨t, (φ 1).injective hxt ▸ hx⟩
  have hinv : inv (Arc.mk C hC) := by
    rw [hCe]
    intro γ hγ g0 g1
    exact hsep γ hγ (by simp [g0]) (by simp [g1])
  have he : C ∩ ↑marks = sphere (0 : ℂ) 1 ∩ ↑marks := congrArg Arc.ends hCe
  have he' : C' ∩ ↑marks = {-2, 0} := (congrArg Arc.ends hC'e).trans hends
  obtain ⟨δ, hδ, hr, -, -, -, hin⟩ := hC'.1
  have key : ∀ x ∈ C' ∩ (marks : Set ℂ), x = δ 0 ∨ x = δ 1 := by
    rintro x ⟨hx, hxM⟩
    obtain ⟨t, rfl⟩ := hr.symm ▸ hx
    by_contra hne
    push Not at hne
    exact (hin t (fun e => hne.1 (e ▸ rfl)) (fun e => hne.2 (e ▸ rfl))).1 hxM
  have hmeet : ∃ t, δ t ∈ C := by
    rcases key 0 (he' ▸ Or.inr rfl) with a | a <;> rcases key (-2) (he' ▸ Or.inl rfl) with b | b
    · have := a.trans b.symm; simp at this
    · exact hinv δ hδ a.symm b.symm
    · obtain ⟨t, ht⟩ := hinv (δ ∘ unitInterval.symm) (hδ.comp unitInterval.continuous_symm)
        (by simp [a]) (by simp [b])
      exact ⟨_, ht⟩
    · have := a.trans b.symm; simp at this
  obtain ⟨t, ht⟩ := hmeet
  have htC : δ t ∈ C' := hr ▸ mem_range_self t
  have hM : δ t ∈ (marks : Set ℂ) := hdis ⟨ht, htC⟩
  have h1 : δ t ∈ sphere (0 : ℂ) 1 ∩ ↑marks := he ▸ ⟨ht, hM⟩
  have h2 : δ t ∈ ({-2, 0} : Set ℂ) := he' ▸ ⟨htC, hM⟩
  rcases h2 with h2 | h2 <;> simp [mem_singleton_iff.1 h2] at h1

/-- The loop and the segment at its base point are two different compatible arcs. -/
theorem loop_and_segment_compatible : IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (sphere (0 : ℂ) 1) ∧
    IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (realSegment 1 2) ∧
    ∀ (h : IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (sphere (0 : ℂ) 1))
      (h' : IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (realSegment 1 2)),
      Arc.mk _ h ≠ Arc.mk _ h' ∧ (Arc.mk _ h).Compatible (Arc.mk _ h') := by
  refine ⟨planar_arcs.1, planar_arcs.2.2, fun h h' => ⟨fun e => ?_, Or.inr ⟨_, _, ⟨h, rfl⟩,
    ⟨h', rfl⟩, ?_⟩⟩⟩
  · have h2 : (2 : ℂ) ∈ (Arc.mk _ h).ends := by
      rw [e]
      show (2 : ℂ) ∈ realSegment 1 2 ∩ ↑marks
      simp [marks, mem_realSegment_iff]
    exact absurd h2.1 (by simp)
  · rintro z ⟨hz, hz'⟩
    obtain ⟨h0, h1, h2⟩ := (mem_realSegment_iff (by norm_num) z).1 hz'
    have hn := Complex.abs_re_le_norm z
    rw [mem_sphere_zero_iff_norm] at hz
    rw [hz, abs_of_nonneg (by linarith)] at hn
    have : z = 1 := Complex.ext (by simp; linarith) (by simpa using h0)
    simp [this, marks]

/-- Isotopic curves give one arc. -/
theorem sheared_same_arc : IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (realSegment (-2) 0) ∧
    IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (PlanarCurves.shear 1 '' realSegment (-2) 0) ∧
    ∀ (h : IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (PlanarCurves.shear 1 '' realSegment (-2) 0))
      (h' : IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (realSegment (-2) 0)), Arc.mk _ h = Arc.mk _ h' := by
  refine ⟨planar_arcs.2.1, isSimpleArcCurve_image (PlanarCurves.shear 1)
    (fun z hz => shear_marks 1 hz) (fun z => ?_)
    planar_arcs.2.1, fun h h' => (Quot.sound ?_).symm⟩
  · simp only [ModelWithCorners.Boundaryless.boundary_eq_empty, mem_empty_iff_false]
  · refine ⟨fun t => PlanarCurves.shear (t : ℝ), continuous_shear, ?_,
      fun t z hz => shear_marks _ hz, rfl⟩
    ext z : 1
    simp [PlanarCurves.shear]

/-- Arcs with the same ends can differ: the loops at `1` around `0` and around `2`. A path from
`0` to `-2` can miss the second loop, and this survives isotopies fixing the marked points. -/
theorem loops_same_ends_differ : IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (sphere (0 : ℂ) 1) ∧
    IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (sphere (2 : ℂ) 1) ∧
    ∀ (h : IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (sphere (0 : ℂ) 1))
      (h' : IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (sphere (2 : ℂ) 1)),
      Arc.mk _ h ≠ Arc.mk _ h' ∧ (Arc.mk _ h).ends = (Arc.mk _ h').ends := by
  classical
  have hmir : ∀ z : ℂ, 2 - z ∈ sphere (2 : ℂ) 1 ↔ z ∈ sphere (0 : ℂ) 1 := fun z => by
    simp [mem_sphere_iff_norm]
  refine ⟨planar_arcs.1, ⟨?_, ?_⟩, fun h h' => ⟨fun e => ?_, ?_⟩⟩
  · obtain ⟨e0, e1⟩ := circlePath_ends
    refine ⟨fun t => 2 - circlePath t, continuous_const.sub continuous_circlePath, ?_, ?_, ?_,
      fun s t e => circlePath_inj (sub_right_injective e), fun t n0 n1 => ⟨fun hm => ?_, ?_⟩⟩
    · ext z
      rw [← sub_sub_cancel 2 z, hmir, ← range_circlePath]
      simp [sub_eq_iff_eq_add, eq_sub_iff_add_eq, add_comm, eq_comm]
    · norm_num [e0, marks]
    · norm_num [e1, marks]
    · have hs := mem_sphere_zero_iff_norm.1 (range_circlePath ▸ mem_range_self t :
        circlePath t ∈ sphere (0 : ℂ) 1)
      simp [marks] at hm
      rcases hm with hm | hm | hm | hm
      · rw [show circlePath t = 4 by linear_combination -hm] at hs; norm_num at hs
      · rw [show circlePath t = 2 by linear_combination -hm] at hs; norm_num at hs
      · rcases circlePath_inj ((show circlePath t = 1 by linear_combination -hm).trans e0.symm) with
          a | ⟨-, a⟩ | ⟨a, -⟩
        · exact n0 a
        · exact zero_ne_one a
        · exact n1 a
      · rw [hm] at hs; norm_num at hs
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty]; exact notMem_empty _
  · rintro ⟨e, hc, hi, hsub, hsup, hM⟩
    refine not_cutsOut_circle (M := marks.image (fun z => 2 - z))
      (Finset.mem_image.2 ⟨2, by simp [marks], sub_self 2⟩)
      ⟨fun z => 2 - e z, continuous_const.sub hc, fun z w q => ?_, ?_, ?_, fun z hz => ?_⟩
    · rcases hi z w (sub_right_injective q) with a | ⟨a, b⟩
      · exact Or.inl a
      · exact Or.inr ⟨Finset.mem_image_of_mem _ a, b⟩
    · intro x hx
      obtain ⟨z, hz, hzx⟩ := hsub ((hmir x).2 hx)
      exact ⟨z, hz, by simp [hzx]⟩
    · rintro _ ⟨z, hz, rfl⟩
      left
      have := (hsup ⟨z, hz, rfl⟩).resolve_right
        (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])
      exact (hmir _).1 (by simpa using this)
    · obtain ⟨a, b⟩ := hM z (by simpa [Finset.mem_image] using hz)
      exact ⟨a, (hmir _).1 (by simpa using b)⟩
  · let inv : Arc 𝓘(ℝ, ℂ) marks → Prop :=
      Quot.lift (fun C => ∀ γ : unitInterval → ℂ, Continuous γ → γ 0 = 0 → γ 1 = -2 →
        ∃ t, γ t ∈ C.1) fun C C' hiso => by
      obtain ⟨φ, -, -, hfix, hCC⟩ := hiso
      have h0 : φ 1 0 = 0 := hfix 1 0 (by simp [marks])
      have h2 : φ 1 (-2) = -2 := hfix 1 (-2) (by simp [marks])
      refine propext ⟨fun hs γ hγ g0 g1 => ?_, fun hs γ hγ g0 g1 => ?_⟩
      · obtain ⟨t, ht⟩ := hs ((φ 1).symm ∘ γ) ((φ 1).symm.continuous.comp hγ)
          (by rw [Function.comp_apply, g0, Homeomorph.symm_apply_eq, h0])
          (by rw [Function.comp_apply, g1, Homeomorph.symm_apply_eq, h2])
        exact ⟨t, hCC ▸ ⟨_, ht, by simp⟩⟩
      · obtain ⟨t, ht⟩ := hs (φ 1 ∘ γ) ((φ 1).continuous.comp hγ)
          (by rw [Function.comp_apply, g0, h0]) (by rw [Function.comp_apply, g1, h2])
        obtain ⟨x, hx, hxt⟩ := hCC.symm ▸ ht
        exact ⟨t, (φ 1).injective hxt ▸ hx⟩
    have h0 : inv (Arc.mk _ h) := fun γ hγ g0 g1 => by
      obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 (continuous_norm.comp hγ)
        (show (1 : ℝ) ∈ Icc ‖γ 0‖ ‖γ 1‖ by simp [g0, g1])
      exact ⟨t, mem_sphere_zero_iff_norm.2 ht⟩
    obtain ⟨t, ht⟩ := (e ▸ h0 : inv (Arc.mk _ h')) (fun t => ((-2 * (t : ℝ) : ℝ) : ℂ))
      (by fun_prop) (by simp) (by simp)
    have hn := mem_sphere_iff_norm.1 ht
    rw [show (((-2 * (t : ℝ) : ℝ) : ℂ) - 2) = ((-2 * (t : ℝ) - 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [t.2.1])] at hn
    linarith [t.2.1]
  · show sphere (0 : ℂ) 1 ∩ ↑marks = sphere (2 : ℂ) 1 ∩ ↑marks
    ext z
    simp [marks, mem_sphere_iff_norm]
    intro hz
    rcases hz with rfl | rfl | rfl | rfl <;> norm_num

/-- A path which crosses itself represents no arc: its image, a cross, is the image of no path
without self-intersection. -/
theorem cross_not_isSimpleArcCurve : ¬ IsSimpleArcCurve 𝓘(ℝ, ℂ) crossMarks (range crossPath) := by
  rintro ⟨⟨γ, hc, hr, h0, h1, hinj, -⟩, -⟩
  have hcr : ∀ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (z : ℂ),
      min 0 (6 * x - 2) + max 0 (6 * x - 4) = z.re →
      Real.sin (Real.pi * min (max (6 * x - 2) 0) 2) = z.im → ∃ s, γ s = z := fun x hx z hre him =>
    have hz : z ∈ range crossPath := ⟨⟨x, hx⟩, Complex.ext ((crossPath_coords _).1.trans hre)
      ((crossPath_coords _).2.trans him)⟩
    (hr.symm ▸ hz : z ∈ range γ)
  have hpi : Real.sin (Real.pi * (1 / 2)) = 1 := by
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  obtain ⟨t0, ht0⟩ := hcr (1 / 2) ⟨by norm_num, by norm_num⟩ 0 (by norm_num) (by norm_num)
  obtain ⟨a, ha⟩ := hcr (5 / 6) ⟨by norm_num, by norm_num⟩ 1 (by norm_num)
    (by norm_num [mul_comm Real.pi])
  obtain ⟨b, hb⟩ := hcr (5 / 12) ⟨by norm_num, by norm_num⟩ Complex.I (by norm_num)
    (by norm_num; convert hpi using 2)
  obtain ⟨c, hc'⟩ := hcr (1 / 6) ⟨by norm_num, by norm_num⟩ (-1) (by norm_num) (by norm_num)
  have hzero : ∀ s, γ s = 0 → s = t0 := fun s hs => by
    rcases hinj s t0 (hs.trans ht0.symm) with e | ⟨e, -⟩ | ⟨e, -⟩
    · exact e
    · rw [← e] at h0; simp [crossMarks, hs] at h0
    · rw [← e] at h1; simp [crossMarks, hs] at h1
  -- away from `0` the sign of a form which vanishes nowhere else on the axes is constant
  have key : ∀ f : ℂ → ℝ, Continuous f → (∀ z : ℂ, z.re = 0 ∨ z.im = 0 → f z = 0 → z = 0) →
      ∀ s t, s ≠ t0 → t ≠ t0 → (s < t0 ↔ t < t0) → ¬ (0 < f (γ s) ∧ f (γ t) < 0) := by
    rintro f hf hz s t hs ht hiff ⟨p, q⟩
    obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc (a := s) (b := t) (hf.comp hc).continuousOn
      (show (0 : ℝ) ∈ uIcc (f (γ s)) (f (γ t)) from Set.mem_uIcc.2 (Or.inr ⟨q.le, p.le⟩))
    have hax : (γ u).re = 0 ∨ (γ u).im = 0 := by
      obtain ⟨w, hw⟩ := hr ▸ mem_range_self (f := γ) u
      exact hw ▸ crossPath_axes w
    have hut := hzero u (hz _ hax hu0)
    rcases Set.mem_uIcc.1 hu with ⟨l, r⟩ | ⟨l, r⟩ <;> rw [hut] at l r
    · exact (not_lt.2 r) (hiff.1 (lt_of_le_of_ne l hs))
    · exact (not_lt.2 r) (hiff.2 (lt_of_le_of_ne l ht))
  have ne : ∀ {s : unitInterval} {z : ℂ}, γ s = z → z ≠ 0 → s ≠ t0 := fun hs hz e =>
    hz (hs.symm.trans (e ▸ ht0))
  have hp : ∀ z : ℂ, z.re = 0 ∨ z.im = 0 → z.re + z.im = 0 → z = 0 := by
    rintro z (h | h) e <;> exact Complex.ext (by simp; linarith) (by simp; linarith)
  have hm : ∀ z : ℂ, z.re = 0 ∨ z.im = 0 → z.re - z.im = 0 → z = 0 := by
    rintro z (h | h) e <;> exact Complex.ext (by simp; linarith) (by simp; linarith)
  have na := ne ha one_ne_zero
  have nb := ne hb Complex.I_ne_zero
  have nc := ne hc' (by norm_num)
  have kab : ¬ (a < t0 ↔ b < t0) := fun e =>
    key (fun z => z.re - z.im) (by fun_prop) hm a b na nb e (by simp [ha, hb])
  have kac : ¬ (a < t0 ↔ c < t0) := fun e =>
    key (fun z => z.re + z.im) (by fun_prop) hp a c na nc e (by simp [ha, hc'])
  have kbc : ¬ (b < t0 ↔ c < t0) := fun e =>
    key (fun z => z.re + z.im) (by fun_prop) hp b c nb nc e (by simp [hb, hc'])
  tauto

/-- A path that crosses itself, a segment through a third marked point and a segment of the
boundary represent no arc. -/
theorem not_isSimpleArcCurve_examples : ¬ IsSimpleArcCurve 𝓘(ℝ, ℂ) crossMarks (range crossPath) ∧
    ¬ IsSimpleArcCurve 𝓘(ℝ, ℂ) threeMarks (realSegment (-2) 1) ∧
    ¬ IsSimpleArcCurve (𝓡∂ 2) edgeMarks (range edgePath) :=
  ⟨cross_not_isSimpleArcCurve, segment_through_mark, edge_not_isSimpleArcCurve⟩

/-- The detours from `0` to `1` on either side of `1/2` are arcs. -/
theorem isSimpleArcCurve_detour (c : ℝ) (hc : c ≠ 0) :
    IsSimpleArcCurve 𝓘(ℝ, ℂ) detourMarks (detour c) :=
  PlanarCurves.isSimpleArcCurve_detour c hc

/-- Arcs that a homeomorphism fixing the marked points carries into each other can differ: the
detours from `0` to `1` on either side of `1/2`, exchanged by complex conjugation. -/
theorem homeomorphic_arcs_differ : IsSimpleArcCurve 𝓘(ℝ, ℂ) detourMarks (detour 1) ∧
    IsSimpleArcCurve 𝓘(ℝ, ℂ) detourMarks (detour (-1)) ∧
    (∃ φ : ℂ ≃ₜ ℂ, (∀ z ∈ detourMarks, φ z = z) ∧ φ '' detour 1 = detour (-1)) ∧
    ∀ (h : IsSimpleArcCurve 𝓘(ℝ, ℂ) detourMarks (detour 1))
      (h' : IsSimpleArcCurve 𝓘(ℝ, ℂ) detourMarks (detour (-1))), Arc.mk _ h ≠ Arc.mk _ h' := by
  refine ⟨isSimpleArcCurve_detour 1 one_ne_zero, isSimpleArcCurve_detour (-1) (by norm_num),
    ⟨Complex.conjCLE.toHomeomorph, fun z hz => ?_, conj_image_detour 1⟩, mk_detour_ne⟩
  simp [detourMarks] at hz
  rcases hz with rfl | rfl | rfl <;> simp [map_ofNat]

/-- In the disc with one marked point on the circle and one inside, the loop around the inner
point is no arc: with the circle it bounds a digon whose two vertices coincide. -/
theorem boundaryParallel_loop_is_no_arc :
    ∃ (M' : Finset Disc) (C : Set Disc),
      ↑M' = ({south, point 0 (-1 / 2) (by norm_num)} : Set Disc) ∧
      C = {v | v.val 0 ^ 2 + (v.val 1 + 1 / 2) ^ 2 = 1 / 4} ∧
      range loopPath = C ∧ loopPath 0 = south ∧ InjOn loopPath {t | t ≠ 1} ∧
      ¬ IsSimpleArcCurve (𝓡∂ 2) M' C := by
  classical
  let M' : Finset Disc := {south, point 0 (-1 / 2) (by norm_num)}
  let C : Set Disc := {v | v.val 0 ^ 2 + (v.val 1 + 1 / 2) ^ 2 = 1 / 4}
  have hmem : ∀ y : Disc, y ∈ M' ↔
      (y.val 0 = 0 ∧ y.val 1 = -1) ∨ (y.val 0 = 0 ∧ y.val 1 = -1 / 2) := fun y => by
    simp only [M', Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl) <;> simp [south]
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      · exact Or.inl (SquareModel.ext_coords (by simpa [south] using a) (by simpa [south] using b))
      · exact Or.inr (SquareModel.ext_coords (by simpa using a) (by simpa using b))
  have hs : (south : Disc) ∈ M' := (hmem _).2 (Or.inl (by simp [south]))
  have hC : range loopPath = C := by
    ext v
    constructor
    · rintro ⟨t, rfl⟩
      show (loopPath t).val 0 ^ 2 + ((loopPath t).val 1 + 1 / 2) ^ 2 = 1 / 4
      simp [loopPath]
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * (t : ℝ))]
    · intro hv
      change v.val 0 ^ 2 + (v.val 1 + 1 / 2) ^ 2 = 1 / 4 at hv
      have hz : (⟨-(2 * v.val 1 + 1), 2 * v.val 0⟩ : ℂ) ∈ range circlePath := by
        rw [range_circlePath, mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq,
          Real.sqrt_eq_one]
        dsimp only
        linear_combination (4 : ℝ) * hv
      obtain ⟨t, ht⟩ := hz
      have hr := congrArg Complex.re ht
      have hi := congrArg Complex.im ht
      simp [circlePath] at hr hi
      exact ⟨t, SquareModel.ext_coords (by simp [loopPath]; linarith)
        (by simp [loopPath]; linarith)⟩
  refine ⟨M', C, by simp [M'], rfl, hC, loopPath_ends.1, fun s hs t ht hst => ?_,
    fun h => h.2 ?_⟩
  · exact (loopPath_simple.1 s t hst).elim id
      (fun h => h.elim (fun h => absurd h.2 ht) fun h => absurd h.1 hs)
  let h : ℂ → ℝ := fun z => height z.re
  let k : ℂ → ℝ := fun z => (3 * height z.re + z.im) / 2
  have hk : ∀ z : closedBall (0 : ℂ) 1, (h z ≤ k z ∧ k z ≤ 2 * h z) ∧
      (z : ℂ).re ^ 2 + h z ^ 2 = 1 ∧ 0 ≤ h z := fun z => by
    have h1 := re_sq_add_im_sq z
    have h2 : height (z : ℂ).re ^ 2 = 1 - (z : ℂ).re ^ 2 :=
      Real.sq_sqrt (by nlinarith [sq_nonneg (z : ℂ).im])
    have h0 : 0 ≤ height (z : ℂ).re := Real.sqrt_nonneg _
    refine ⟨⟨?_, ?_⟩, by simp only [h]; linarith, h0⟩ <;> simp only [h, k] <;> nlinarith
  let e : closedBall (0 : ℂ) 1 → Disc := fun z =>
    point (k z * (z : ℂ).re) (-1 + k z * h z) (by
      obtain ⟨⟨a, b⟩, c, d⟩ := hk z
      linear_combination (mul_nonneg (le_trans d a) (sub_nonneg.2 b)) + (k z ^ 2) * c)
  have he : ∀ z, (e z).val 0 = k z * (z : ℂ).re ∧ (e z).val 1 = -1 + k z * h z := fun z => by
    simp [e]
  have hvert : ∀ z : closedBall (0 : ℂ) 1, k z = 0 → (z : ℂ) = 1 ∨ (z : ℂ) = -1 := fun z hz => by
    obtain ⟨⟨a, -⟩, c, d⟩ := hk z
    have h0 : h z = 0 := le_antisymm (hz ▸ a) d
    have hy : (z : ℂ).im = 0 := by simp only [h, k] at hz h0; linarith
    rw [h0] at c
    rcases (sq_eq_one_iff.1 (by linarith : (z : ℂ).re ^ 2 = 1)) with hx | hx
    · exact Or.inl (Complex.ext (by simp [hx]) (by simp [hy]))
    · exact Or.inr (Complex.ext (by simp [hx]) (by simp [hy]))
  have hsouth : south ∈ C := hC ▸ ⟨0, loopPath_ends.1⟩
  refine ⟨e, ?_, fun z w hzw => ?_, ?_, ?_, fun z hz => ?_⟩
  · refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp [h, k, height] <;> fun_prop
  · have e0 := congrArg (fun y : Disc => y.val 0) hzw
    have e1 := congrArg (fun y : Disc => y.val 1) hzw
    simp only [(he _).1, (he _).2] at e0 e1
    obtain ⟨⟨za, -⟩, zc, zd⟩ := hk z
    obtain ⟨⟨wa, -⟩, wc, wd⟩ := hk w
    have hkk : k z = k w := by
      have hsq : k z ^ 2 = k w ^ 2 := by
        linear_combination (k z * (z : ℂ).re + k w * (w : ℂ).re) * e0 +
          (k z * h z + k w * h w) * e1 - k z ^ 2 * zc + k w ^ 2 * wc
      exact (pow_left_inj₀ (zd.trans za) (wd.trans wa) two_ne_zero).1 hsq
    rcases eq_or_ne (k z) 0 with h0 | h0
    · rcases hvert z h0 with a | a <;> rcases hvert w (hkk ▸ h0) with b | b
      all_goals first
        | exact Or.inl (Subtype.ext (a.trans b.symm))
        | exact Or.inr ⟨(hmem _).2 (Or.inl (by simp [(he z).1, (he z).2, h0])), by simp [a, b]⟩
    · rw [← hkk] at e0 e1
      have hre := mul_left_cancel₀ h0 e0
      refine Or.inl (Subtype.ext (Complex.ext hre ?_))
      simp only [k, ← hre] at hkk
      linarith
  · intro v hv
    change v.val 0 ^ 2 + (v.val 1 + 1 / 2) ^ 2 = 1 / 4 at hv
    set Y := v.val 1 with hY
    have hY0 : 0 ≤ Y + 1 := by nlinarith
    have hY1 : Y ≤ 0 := by nlinarith
    set r := √(Y + 1) with hr
    have hr2 : r ^ 2 = Y + 1 := Real.sq_sqrt hY0
    obtain ⟨x, hx, hx1⟩ : ∃ x : ℝ, r * x = v.val 0 ∧ x ^ 2 + r ^ 2 = 1 := by
      rcases eq_or_ne r 0 with h0 | h0
      · exact ⟨1, by rw [h0] at hr2 ⊢; nlinarith, by simp [h0]⟩
      · refine ⟨v.val 0 / r, by field_simp, ?_⟩
        field_simp
        nlinarith
    have hh : height x = r := by
      rw [height, show 1 - x ^ 2 = r ^ 2 by linarith, Real.sqrt_sq (Real.sqrt_nonneg _)]
    have hn : ‖(⟨x, -r⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
      simpa using hx1
    refine ⟨⟨⟨x, -r⟩, mem_closedBall_zero_iff.2 hn.le⟩, mem_sphere_zero_iff_norm.2 hn,
      SquareModel.ext_coords ?_ ?_⟩ <;> simp [e, h, k, hh] <;> nlinarith
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨-, c, d⟩ := hk z
    have hn : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      rw [← Real.sqrt_eq_one, ← Complex.norm_eq_sqrt_sq_add_sq]
      exact mem_sphere_zero_iff_norm.1 hz
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show (z : ℂ).im ^ 2 = h z ^ 2 by linarith) with hy | hy
    · refine Or.inr ((mem_boundary_iff _).2 ?_)
      rw [(he z).1, (he z).2, show k z = 2 * h z by simp only [k]; linarith]
      linear_combination (4 * h z ^ 2) * c
    · left
      show (e z).val 0 ^ 2 + ((e z).val 1 + 1 / 2) ^ 2 = 1 / 4
      rw [(he z).1, (he z).2, show k z = h z by simp only [k]; linarith]
      linear_combination (h z ^ 2) * c
  · obtain ⟨⟨a, b⟩, c, d⟩ := hk z
    rcases (hmem _).1 hz with ⟨p, q⟩ | ⟨p, q⟩ <;> rw [(he z).1] at p <;> rw [(he z).2] at q
    · have h0 : k z = 0 := by nlinarith
      exact ⟨hvert z h0, by
        convert hsouth
        exact SquareModel.ext_coords (by simp [(he z).1, h0, south])
          (by simp [(he z).2, h0, south])⟩
    · exfalso
      rcases mul_eq_zero.1 p with h0 | h0
      · rw [h0] at q; norm_num at q
      · rw [h0] at c
        nlinarith

/-- An empty family is no ideal triangulation where there is an arc. -/
theorem empty_not_triangulation : IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (sphere (0 : ℂ) 1) ∧
    ¬ IsIdealTriangulation (∅ : Set (Arc 𝓘(ℝ, ℂ) marks)) :=
  ⟨planar_arcs.1, fun h => h.2 (Arc.mk _ planar_arcs.1) fun _ hb => hb.elim⟩

/-- All arcs together are no ideal triangulation where two of them cross. -/
theorem univ_not_triangulation :
    IsSimpleArcCurve 𝓘(ℝ, ℂ) marks (sphere (0 : ℂ) 1) ∧
    ¬ IsIdealTriangulation (univ : Set (Arc 𝓘(ℝ, ℂ) marks)) := by
  refine ⟨planar_arcs.1, fun h => ?_⟩
  have hne : Arc.mk _ planar_arcs.1 ≠ Arc.mk _ planar_arcs.2.1 := fun e =>
    loop_and_segment_cross.2.2 _ _ (Or.inl e)
  exact loop_and_segment_cross.2.2 _ _ (h.1 (mem_univ _) (mem_univ _) hne)

/-- Without marked points there is no arc, and the empty family is the only ideal triangulation. -/
theorem isIdealTriangulation_of_no_marked_point
    {E H S : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S]
    (T : Set (Arc I (∅ : Finset S))) : IsIdealTriangulation T ↔ T = ∅ := by
  have : IsEmpty (Arc I (∅ : Finset S)) := ⟨fun a => by
    obtain ⟨p, hp, -⟩ := exists_ends_eq a
    exact absurd hp (Finset.notMem_empty p)⟩
  exact ⟨fun _ => eq_empty_of_isEmpty T, fun _ => ⟨fun a => isEmptyElim a, fun a => isEmptyElim a⟩⟩

/-! ### Decompositions into ideal triangles -/

/-- An arc belongs to a triangulation on the Farey set exactly when it is an inner edge of the
triangulation of the surface under it. -/
theorem arcOrbit_mem_arcs_iff {S G C E κ : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S] [CompactSpace S] {M : Finset S} [Group G]
    [CircularOrder C] [MulAction G C] [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
    {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}
    (T U : FareySet.IdealTriangulation G p cusp κ) {n : ℕ}
    {T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin n) κ}
    {π : C × C × C → Fin n × Fin 3}
    (hπ : FareySet.IdealTriangulation.IsCornerMap G U.label T₀.side π)
    (hL : FareySet.HasFaceLifts p cusp U.label T₀ π) (a : Arc (𝓡∂ 2) M) :
    arcOrbit T a ∈ U.arcs ↔ ∃ e, ¬ T₀.IsBoundaryEdge e ∧
      a.IsRepresentative (closure (Subtype.val '' T₀.edgeSet e)) := by
  constructor
  · intro h
    obtain ⟨s, hi, hs, ha⟩ := (arcOrbit T a).exists_mk
    obtain ⟨e, he⟩ := U.isEdge_iff_exists.1 (U.mk_mem_arcs_iff.1 (ha.symm ▸ h))
    refine ⟨e, fun hb => ?_, isRepresentative_closure_edgeSet_of_arcOrbit T U hπ hL ha.symm he⟩
    exact (isBoundaryEdge_iff_not_isInnerEdge U hπ e).1 hb ((U.isInnerPair_iff he).1 hi)
  · rintro ⟨e, hb, ha⟩
    obtain ⟨s, hs⟩ := U.exists_label_eq e
    have hi : U.IsInnerEdge e := by
      by_contra h
      exact hb ((isBoundaryEdge_iff_not_isInnerEdge U hπ e).2 h)
    obtain ⟨_, _, h⟩ := arcOrbit_eq_mk T ha (hasCuspPair_closure_edgeSet U hπ hL hi hs)
    rw [h, U.mk_mem_arcs_iff]
    exact U.isEdge_of_label_eq_some hs

/-- **Triangulations by ideal triangles.**  On a connected compact surface that can be cut into
ideal triangles, a set of arcs is an ideal triangulation exactly when it consists of the inner
edges of a decomposition into ideal triangles. -/
theorem isIdealTriangulation_iff_exists_surface {S κ : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {M : Finset S} {m : ℕ}
    (T₁ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin m) κ)
    (X : Set (Arc (𝓡∂ 2) M)) :
    IsIdealTriangulation X ↔
      ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin n) κ),
        X = {a | ∃ e, ¬ T₀.IsBoundaryEdge e ∧
          a.IsRepresentative (closure (Subtype.val '' T₀.edgeSet e))} := by
  have : ConnectedSpace {x : S // x ∉ (↑M : Set S)} := connectedSpace_notMem M
  constructor
  · intro hX
    obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, T, -⟩ :=
      FareySet.IdealTriangulation.exists_lift_of_surface T₁
    obtain ⟨U, -, hU⟩ := exists_arcs_eq_image_arcOrbit T hX
    obtain ⟨n, T₀, π, hπ, hL⟩ := exists_surface_hasFaceLifts U
    refine ⟨n, T₀, ext fun a => ?_⟩
    rw [← (arcOrbit_injective T).mem_set_image, ← hU]
    exact arcOrbit_mem_arcs_iff T U hπ hL a
  · rintro ⟨n, T₀, rfl⟩
    obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, T, π, hπ, hL⟩ :=
      FareySet.IdealTriangulation.exists_lift_of_surface T₀
    have := T.isFareyAction
    have h : {a | ∃ e, ¬ T₀.IsBoundaryEdge e ∧
        a.IsRepresentative (closure (Subtype.val '' T₀.edgeSet e))} = arcOrbit T ⁻¹' T.arcs :=
      ext fun a => (arcOrbit_mem_arcs_iff T T hπ hL a).symm
    rw [h, isIdealTriangulation_iff_image_arcOrbit T, image_preimage_eq _ (arcOrbit_surjective T)]
    exact T.maximal_arcs

end

end MarkedSurface.ArcSanity
