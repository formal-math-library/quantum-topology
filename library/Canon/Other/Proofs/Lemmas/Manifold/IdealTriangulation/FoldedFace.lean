import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.QuadChart
import Canon.Other.Proofs.Lemmas.Manifold.EdgeOrientation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The disc of a self-folded face

A face with two sides on one edge is the image of the closed disc, turned about the corner between
those sides: the centre goes to a marked point, the open disc less the centre covers the open face
and the edge, injectively, the radius at angle zero runs along the edge, and only the point `1` of
the circle goes to a marked point.
-/

noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace Canon

/-- The polar coordinates given by the standard triangle: the sum of the coordinates is the radius
and the share of the first one the angle, in turns. -/
def triangleDisc (w : EuclideanPlane) : ℂ :=
  ((w 0 + w 1 : ℝ) : ℂ) * (Circle.exp (2 * π * (w 0 / (w 0 + w 1))) : ℂ)

/-- The radius of a point of the triangle. -/
lemma norm_triangleDisc {w : EuclideanPlane} (hw : w ∈ stdTriangle) :
    ‖triangleDisc w‖ = w 0 + w 1 := by
  rw [triangleDisc, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [hw.1, hw.2.1])]

/-- Polar coordinates are continuous on the triangle. -/
lemma continuousOn_triangleDisc : ContinuousOn triangleDisc stdTriangle := by
  intro z hz
  have htc : Continuous fun w : EuclideanPlane => w 0 + w 1 := by fun_prop
  rcases eq_or_ne (z 0 + z 1) 0 with h | h
  · have h0 : Tendsto triangleDisc (𝓝[stdTriangle] z) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun w : EuclideanPlane => w 0 + w 1)
        (eventually_nhdsWithin_of_forall fun w hw => (norm_triangleDisc hw).le) ?_
      have := (htc.tendsto z).mono_left (nhdsWithin_le_nhds (s := stdTriangle))
      rwa [h] at this
    show Tendsto _ _ (𝓝 _)
    rwa [show triangleDisc z = 0 by simp [triangleDisc, h]]
  · refine (Complex.continuous_ofReal.comp htc).continuousWithinAt.mul ?_
    refine (continuous_subtype_val.comp Circle.exp.continuous).continuousAt.comp_continuousWithinAt
      (continuousWithinAt_const.mul ?_)
    exact (PiLp.continuous_apply 2 _ 0).continuousWithinAt.div htc.continuousWithinAt h

/-- Every point of the disc has polar coordinates in the triangle. -/
lemma surjOn_triangleDisc : SurjOn triangleDisc stdTriangle (closedBall 0 1) := by
  intro z hz
  rw [mem_closedBall_zero_iff] at hz
  rcases eq_or_ne z 0 with rfl | hz0
  · exact ⟨0, by simp [stdTriangle], by simp [triangleDisc]⟩
  set t := z.arg / (2 * π)
  obtain ⟨s, hs, hexp⟩ : ∃ s ∈ Icc (0 : ℝ) 1, Circle.exp (2 * π * s) = Circle.exp z.arg := by
    have e : 2 * π * t = z.arg := by rw [mul_div_cancel₀]; positivity
    rcases le_or_gt 0 t with h | h
    · exact ⟨t, ⟨h, by nlinarith [Complex.arg_le_pi z, Real.pi_pos]⟩, by rw [e]⟩
    · refine ⟨t + 1, ⟨by nlinarith [Complex.neg_pi_lt_arg z, Real.pi_pos], by linarith⟩, ?_⟩
      rw [show 2 * π * (t + 1) = z.arg + 2 * π by rw [← e]; ring, Circle.exp_add,
        Circle.exp_two_pi, mul_one]
  set w : EuclideanPlane := (‖z‖ * s) • EuclideanSpace.single 0 1 +
    (‖z‖ * (1 - s)) • EuclideanSpace.single 1 1
  have w₀ : w 0 = ‖z‖ * s := by simp [w]
  have w₁ : w 1 = ‖z‖ * (1 - s) := by simp [w]
  have hsum : w 0 + w 1 = ‖z‖ := by rw [w₀, w₁]; ring
  refine ⟨w, ⟨w₀ ▸ mul_nonneg (norm_nonneg z) hs.1,
    w₁ ▸ mul_nonneg (norm_nonneg z) (by linarith [hs.2]), hsum.le.trans hz⟩, ?_⟩
  rw [triangleDisc, hsum, w₀, mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hz0), hexp,
    Circle.coe_exp]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- Two points of the triangle with the same polar coordinates are equal or are the two points of
one radius on the sides through the origin. -/
lemma triangleDisc_eq_iff {v w : EuclideanPlane} (hv : v ∈ stdTriangle) (hw : w ∈ stdTriangle) :
    triangleDisc v = triangleDisc w ↔ v = w ∨
      (v 0 = w 1 ∧ v 1 = w 0 ∧ (v 0 = 0 ∨ v 1 = 0)) := by
  constructor
  · intro e
    have hr : v 0 + v 1 = w 0 + w 1 := by rw [← norm_triangleDisc hv, e, norm_triangleDisc hw]
    rcases (show 0 ≤ v 0 + v 1 by linarith [hv.1, hv.2.1]).eq_or_lt with h | h
    · exact .inl (euclideanPlane_ext (by linarith [hv.1, hv.2.1, hw.1, hw.2.1])
        (by linarith [hv.1, hv.2.1, hw.1, hw.2.1]))
    have e' : Circle.exp (2 * π * (v 0 / (v 0 + v 1))) =
        Circle.exp (2 * π * (w 0 / (w 0 + w 1))) := by
      refine Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h.ne') ?_)
      exact e.trans (by rw [triangleDisc, hr])
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e'
    rw [← hr] at hm
    have hm' : v 0 / (v 0 + v 1) = w 0 / (v 0 + v 1) + m := by
      refine mul_left_cancel₀ (Real.two_pi_pos.ne') ?_
      linarith
    have hm'' : v 0 = w 0 + m * (v 0 + v 1) := by
      field_simp at hm'
      linarith
    rcases (show m = 0 ∨ m = 1 ∨ m = -1 by
      have h₁ : (m : ℝ) ≤ 1 := by nlinarith [hv.2.1, hw.1]
      have h₂ : (-1 : ℝ) ≤ m := by nlinarith [hv.1, hw.2.1]
      have : m ≤ 1 ∧ -1 ≤ m := ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
      omega) with rfl | rfl | rfl <;> push_cast at hm''
    · exact .inl (euclideanPlane_ext (by linarith) (by linarith))
    · exact .inr ⟨by linarith [hw.1, hv.2.1], by linarith [hw.1, hv.2.1],
        .inr (by linarith [hw.1, hv.2.1])⟩
    · exact .inr ⟨by linarith [hv.1, hw.2.1], by linarith [hv.1, hw.2.1],
        .inl (by linarith [hv.1, hw.2.1])⟩
  · rintro (rfl | ⟨e₀, e₁, h | h⟩)
    · rfl
    all_goals
      rw [triangleDisc, triangleDisc, ← e₀, ← e₁, h]
    · rcases eq_or_ne (v 1) 0 with h' | h' <;> simp [h', Circle.exp_two_pi]
    · rcases eq_or_ne (v 0) 0 with h' | h' <;> simp [h', Circle.exp_two_pi]

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- The properties of the disc of a face `f` with the sides `n`, `n + 1` on one edge. -/
structure IsFoldedChart (f : Fin T.numFaces) (n : Fin 3) (C : ℂ → S.carrier) : Prop where
  continuousOn : ContinuousOn C (closedBall 0 1)
  injOn : InjOn C (ball 0 1)
  image_punctured : C '' (ball 0 1 \ {0}) = T.openFace f ∪ (T.edge (T.side f n)).inner
  eq_of_apply_eq : ∀ a ∈ ball (0 : ℂ) 1 \ {0}, ∀ z ∈ closedBall (0 : ℂ) 1, C z = C a → z = a
  mem_marked_iff : ∀ z ∈ closedBall (0 : ℂ) 1, C z ∈ S.marked ↔ z = 0 ∨ z = 1
  finite_fibre : ∀ y, (closedBall (0 : ℂ) 1 ∩ C ⁻¹' {y}).Finite
  image_radius : C '' ((fun s : ℝ => (s : ℂ)) '' Ioo 0 1) = (T.edge (T.side f n)).inner

/-- Two consecutive sides of a face on one edge are glued by folding at their common corner. -/
lemma exists_folded_seam {f : Fin T.numFaces} {n : Fin 3} (h : T.side f (n + 1) = T.side f n) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 1) ∧ StrictMonoOn θ (Icc 0 1) ∧ θ 0 = 0 ∧ θ 1 = 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, T.face f (sidePath n s) = T.face f (sidePath (n + 1) (θ (1 - s))) := by
  obtain ⟨b, θ, hθc, hθm, hθ₀, hθ₁, hseam⟩ := T.exists_seam h
  cases b
  · exact ⟨θ, hθc, hθm, hθ₀, hθ₁, fun s hs => by simpa using hseam s hs⟩
  exfalso
  obtain ⟨φ, hφc, hφm, hφe, hφs, hφd⟩ := T.exists_side_parameter_monotone f n
  obtain ⟨χ, hχc, hχm, hχe, hχs, hχd⟩ := T.exists_side_parameter_monotone f (n + 1)
  have key := T.parameter_eq_of_side_eq (p := (f, n)) (q := (f, n + 1))
    (fun e => (show ∀ m : Fin 3, m ≠ m + 1 by decide) n (congrArg Prod.snd e)) h.symm
    hφc hφm hφe hφs hφd hχc hχm hχe hχs hχd
  have hθi : MapsTo θ (Ioo 0 1) (Ioo 0 1) := fun s hs =>
    ⟨hθ₀ ▸ hθm (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hs) hs.1,
      hθ₁ ▸ hθm (Ioo_subset_Icc_self hs) (right_mem_Icc.2 zero_le_one) hs.2⟩
  have hθI : MapsTo θ (Icc 0 1) (Icc 0 1) := fun s hs => seam_value_mem hθm hθ₀ hθ₁ hs
  have heq : EqOn φ (χ ∘ θ) (Icc 0 1) := by
    refine EqOn.of_subset_closure (s := Ioo 0 1) (fun s hs => ?_) hφc (hχc.comp hθc hθI)
      Ioo_subset_Icc_self (closure_Ioo (zero_ne_one' ℝ)).ge
    refine (T.edge (T.side f n)).injOn (hφm hs) (hχm (hθi hs)) ?_
    have e := hχe (θ s) (Ioo_subset_Icc_self (hθi hs))
    rw [h] at e
    rw [hφe s (Ioo_subset_Icc_self hs), Function.comp_apply, e]
    simpa using hseam s (Ioo_subset_Icc_self hs)
  have h₀ := heq (left_mem_Icc.2 zero_le_one)
  rw [Function.comp_apply, hθ₀, key] at h₀
  rcases hχd with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> rw [a, b] at h₀ <;> norm_num at h₀

/-- A face with two sides on one edge has a disc. -/
theorem exists_foldedChart {f : Fin T.numFaces} {n : Fin 3} (h : T.side f (n + 1) = T.side f n) :
    ∃ C, T.IsFoldedChart f n C := by
  classical
  obtain ⟨θ, hθc, hθm, hθ₀, hθ₁, hseam⟩ := T.exists_folded_seam h
  set σ : EuclideanPlane → EuclideanPlane :=
    fun w => triangleTurn n (seamCone θ (triangleTurn 1 w)) with hσ
  set F : EuclideanPlane → S.carrier := fun w => T.face f (σ w)
  have hσm : MapsTo σ stdTriangle stdTriangle := fun w hw =>
    triangleTurn_mem n (seamCone_mem hθm hθ₀ hθ₁ (triangleTurn_mem 1 hw))
  have hσc : ContinuousOn σ stdTriangle := (continuous_triangleTurn n).comp_continuousOn
    ((continuousOn_seamCone hθc hθm hθ₀ hθ₁).comp (continuous_triangleTurn 1).continuousOn
      fun w hw => triangleTurn_mem 1 hw)
  have hturn : ∀ d, Function.Injective (triangleTurn d) := fun d z w e => by
    have e' := congrArg (triangleTurn (-d)) e
    rwa [triangleTurn_add, triangleTurn_add, neg_add_cancel, triangleTurn_zero,
      triangleTurn_zero] at e'
  have hσi : InjOn σ stdTriangle := fun v hv w hw e => hturn 1
    (injOn_seamCone hθm (triangleTurn_mem 1 hv) (triangleTurn_mem 1 hw) (hturn n e))
  have hσint : ∀ w ∈ stdTriangleInterior, σ w ∈ stdTriangleInterior := fun w hw =>
    triangleTurn_mem_interior n ((seamCone_mem_interior_iff hθm hθ₀ hθ₁ (triangleTurn_mem 1
      (stdTriangleInterior_subset hw))).2 (triangleTurn_mem_interior 1 hw))
  have hFc : ContinuousOn F stdTriangle := (T.face_continuousOn f).comp hσc hσm
  -- the three sides
  have h0 : ∀ s, σ (sidePath 0 s) = sidePath (n + 1) (θ s) := fun s => by
    simp only [hσ, triangleTurn_sidePath, zero_add, seamCone_sidePath, add_comm 1 n]
  have h2 : ∀ s, σ (sidePath 2 s) = sidePath n s := fun s => by
    simp only [hσ, triangleTurn_sidePath, show (2 : Fin 3) + 1 = 0 from rfl]
    rw [seamCone_of_snd_eq_zero hθ₀ (by simp [sidePath, stdTriangleVertex]), triangleTurn_sidePath,
      zero_add]
  have h1 : ∀ s, σ (sidePath 1 s) = sidePath (n + 2) s := fun s => by
    simp only [hσ, triangleTurn_sidePath, show (1 : Fin 3) + 1 = 2 from rfl]
    have hfix : seamCone θ (sidePath 2 s) = sidePath 2 s := by
      rcases eq_or_ne s 1 with rfl | hs
      · exact seamCone_of_snd_eq_zero hθ₀ (by simp [sidePath, stdTriangleVertex])
      · exact seamCone_of_fst_eq_zero hθ₁ (by simp [sidePath, stdTriangleVertex, Fin.add_def])
          (by simp [sidePath, stdTriangleVertex, Fin.add_def, sub_ne_zero, Ne.symm hs])
    rw [hfix, triangleTurn_sidePath, add_comm]
  have hθi : MapsTo θ (Ioo 0 1) (Ioo 0 1) := fun s hs =>
    ⟨hθ₀ ▸ hθm (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hs) hs.1,
      hθ₁ ▸ hθm (Ioo_subset_Icc_self hs) (right_mem_Icc.2 zero_le_one) hs.2⟩
  have hin : ∀ w, w ∈ stdTriangleSide 0 ∨ w ∈ stdTriangleSide 2 →
      F w ∈ (T.edge (T.side f n)).inner := by
    intro w hw
    simp only [← sidePath_image] at hw
    rcases hw with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · show T.face f (σ (sidePath 0 s)) ∈ _
      rw [h0]
      exact h ▸ (T.face_side f (n + 1)).mapsTo (sidePath_image _ ▸ mem_image_of_mem _ (hθi hs))
    · show T.face f (σ (sidePath 2 s)) ∈ _
      rw [h2]
      exact (T.face_side f n).mapsTo (sidePath_image _ ▸ mem_image_of_mem _ hs)
  have hout : ∀ w ∈ stdTriangleSide 1, F w ∈ (T.edge (T.side f (n + 2))).inner := by
    intro w hw
    rw [← sidePath_image] at hw
    obtain ⟨s, hs, rfl⟩ := hw
    show T.face f (σ (sidePath 1 s)) ∈ _
    rw [h1]
    exact (T.face_side f _).mapsTo (sidePath_image _ ▸ mem_image_of_mem _ hs)
  have hne : T.side f (n + 2) ≠ T.side f n := fun e => by
    rcases TriangleGluing.incidences_eq_or_eq_or_eq (G := T.gluing) (a := (f, n))
      (b := (f, n + 1)) (c := (f, n + 2)) rfl h e with e | e | e <;>
      revert e <;>
      simp [(show ∀ m : Fin 3, m ≠ m + 1 ∧ m ≠ m + 2 ∧ m + 1 ≠ m + 2 by decide) n]
  have hvert : ∀ k, F (stdTriangleVertex k) ∈ S.marked := by
    intro k
    have hv : ∀ m, stdTriangleVertex m = sidePath m 0 := fun m => by simp [sidePath]
    show T.face f (σ _) ∈ _
    rw [hv k]
    rcases (show ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 by decide) k with rfl | rfl | rfl
    · rw [h0, hθ₀, ← hv]; exact T.face_vertex_mem_marked _ _
    · rw [h1, ← hv]; exact T.face_vertex_mem_marked _ _
    · rw [h2, ← hv]; exact T.face_vertex_mem_marked _ _
  -- the gluing is equality of polar coordinates
  have hglue : ∀ r ∈ Icc (0 : ℝ) 1, F (sidePath 0 r) = F (sidePath 2 (1 - r)) := fun r hr => by
    show T.face f (σ _) = T.face f (σ _)
    rw [h0, h2, hseam (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩, sub_sub_cancel]
  have hax : ∀ w ∈ stdTriangle, w 1 = 0 →
      w = sidePath 0 (w 0) ∧ ∀ v : EuclideanPlane, v 0 = 0 → v 1 = w 0 →
        v = sidePath 2 (1 - w 0) := fun w _ e => by
    refine ⟨euclideanPlane_ext (by simp [sidePath, stdTriangleVertex])
      (by simp [sidePath, stdTriangleVertex, e]), fun v a b => euclideanPlane_ext
      (by simp [sidePath, stdTriangleVertex, Fin.add_def, a])
      (by simp [sidePath, stdTriangleVertex, Fin.add_def, b])⟩
  have hfac : ∀ v ∈ stdTriangle, ∀ w ∈ stdTriangle,
      triangleDisc v = triangleDisc w → F v = F w := by
    intro v hv w hw e
    rcases (triangleDisc_eq_iff hv hw).1 e with rfl | ⟨e₀, e₁, hz | hz⟩
    · rfl
    · obtain ⟨ew, hv'⟩ := hax w hw (e₀.symm.trans hz)
      exact (congrArg F (hv' v hz e₁)).trans
        ((hglue _ ⟨hw.1, by linarith [hw.2.1, hw.2.2]⟩).symm.trans (congrArg F ew.symm))
    · obtain ⟨ev, hw'⟩ := hax v hv hz
      rw [hw' w (e₁.symm.trans hz) e₀.symm]
      exact (congrArg F ev).trans (hglue _ ⟨hv.1, by linarith [hv.2.1, hv.2.2]⟩)
  -- the disc
  set C : ℂ → S.carrier := fun z => F (Function.invFunOn triangleDisc stdTriangle z)
  have hC : ∀ w ∈ stdTriangle, C (triangleDisc w) = F w := fun w hw =>
    hfac _ (Function.invFunOn_mem ⟨w, hw, rfl⟩) w hw (Function.invFunOn_eq ⟨w, hw, rfl⟩)
  have hrep : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ w ∈ stdTriangle, triangleDisc w = z := fun z hz =>
    surjOn_triangleDisc hz
  have hCc : ContinuousOn C (closedBall 0 1) := by
    refine continuousOn_iff_isClosed.2 fun K hK => ?_
    obtain ⟨K', hK', hKK⟩ := continuousOn_iff_isClosed.1 hFc K hK
    refine ⟨triangleDisc '' (stdTriangle ∩ K'), ((isCompact_stdTriangle.inter_right
      hK').image_of_continuousOn (continuousOn_triangleDisc.mono inter_subset_left)).isClosed, ?_⟩
    ext z
    constructor
    · rintro ⟨hzK, hz⟩
      obtain ⟨w, hw, rfl⟩ := hrep z hz
      rw [mem_preimage, hC w hw] at hzK
      exact ⟨⟨w, ⟨hw, (hKK.subset ⟨hzK, hw⟩).1⟩, rfl⟩, hz⟩
    · rintro ⟨⟨w, ⟨hw, hwK⟩, rfl⟩, hz⟩
      refine ⟨?_, hz⟩
      rw [mem_preimage, hC w hw]
      exact (hKK.symm.subset ⟨hwK, hw⟩).1
  -- kinds of points
  have hkind : ∀ w ∈ stdTriangle, w ∈ stdTriangleInterior ∧ F w ∈ T.openFace f ∨
      ((w ∈ stdTriangleSide 0 ∨ w ∈ stdTriangleSide 2) ∧ F w ∈ (T.edge (T.side f n)).inner) ∨
      (w ∈ stdTriangleSide 1 ∧ F w ∈ (T.edge (T.side f (n + 2))).inner) ∨
      ∃ k, w = stdTriangleVertex k := by
    intro w hw
    rcases mem_stdTriangle_cases hw with hi | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact .inl ⟨hi, ⟨σ w, hσint w hi, rfl⟩⟩
    · rcases (show ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 by decide) k with rfl | rfl | rfl
      exacts [.inr (.inl ⟨.inl hk, hin w (.inl hk)⟩), .inr (.inr (.inl ⟨hk, hout w hk⟩)),
        .inr (.inl ⟨.inr hk, hin w (.inr hk)⟩)]
    · exact .inr (.inr (.inr ⟨k, hk⟩))
  have hR : ∀ w ∈ stdTriangle, triangleDisc w ∈ ball (0 : ℂ) 1 \ {0} ↔
      (w ∈ stdTriangleInterior ∨ w ∈ stdTriangleSide 0 ∨ w ∈ stdTriangleSide 2) := by
    intro w hw
    rw [Set.mem_sdiff, mem_singleton_iff, mem_ball_zero_iff, ← norm_eq_zero, norm_triangleDisc hw]
    constructor
    · rintro ⟨hlt, hne0⟩
      rcases hkind w hw with h' | ⟨h', -⟩ | ⟨h', -⟩ | ⟨k, rfl⟩
      · exact .inl h'.1
      · exact .inr h'
      · rcases stdTriangleSide_coord h' with ⟨e, -⟩ | ⟨-, -, -, e⟩ | ⟨e, -⟩
        exacts [absurd e (by decide), absurd e hlt.ne, absurd e (by decide)]
      · exfalso
        fin_cases k <;> simp [stdTriangleVertex] at hlt hne0
    · rintro (h' | h' | h')
      · exact ⟨h'.2.2, by linarith [h'.1, h'.2.1]⟩
      all_goals
        rcases stdTriangleSide_coord h' with ⟨e, a, b, c⟩ | ⟨e, -⟩ | ⟨e, a, b, c⟩
      all_goals first | exact absurd e (by decide) | exact ⟨by linarith, by linarith⟩
  have hR' : ∀ w, w ∈ stdTriangleInterior ∨ w ∈ stdTriangleSide 0 ∨ w ∈ stdTriangleSide 2 →
      F w ∈ T.openFace f ∪ (T.edge (T.side f n)).inner ∧ w ∈ stdTriangle := by
    rintro w (h' | h' | h')
    exacts [⟨.inl ⟨σ w, hσint w h', rfl⟩, stdTriangleInterior_subset h'⟩,
      ⟨.inr (hin w (.inl h')), stdTriangleSide_subset _ h'⟩,
      ⟨.inr (hin w (.inr h')), stdTriangleSide_subset _ h'⟩]
  have heq : ∀ v ∈ stdTriangle, ∀ w ∈ stdTriangle,
      triangleDisc w ∈ ball (0 : ℂ) 1 \ {0} → F v = F w → triangleDisc v = triangleDisc w := by
    intro v hv w hw hwR e
    have hvw := (hR' w ((hR w hw).1 hwR)).1
    rcases hkind v hv with ⟨hvi, -⟩ | ⟨hv', hve⟩ | ⟨-, hve⟩ | ⟨k, rfl⟩
    · exact congrArg triangleDisc
        (hσi hv hw (T.eq_of_face_eq_interior (hσm hw) (hσint v hvi) e.symm).2.symm)
    · rcases (hR w hw).1 hwR with hwi | hw'
      · exact congrArg triangleDisc
          (hσi hv hw (T.eq_of_face_eq_interior (hσm hv) (hσint w hwi) e).2)
      -- two points on the folded sides
      simp only [← sidePath_image] at hv' hw'
      have hG : ∀ r ∈ Ioo (0 : ℝ) 1, F (sidePath 2 (1 - r)) = T.face f (sidePath n (1 - r)) :=
        fun r _ => by show T.face f (σ _) = _; rw [h2]
      have norm2 : ∀ u, (u ∈ sidePath 0 '' Ioo 0 1 ∨ u ∈ sidePath 2 '' Ioo 0 1) →
          ∃ r ∈ Ioo (0 : ℝ) 1, F u = T.face f (sidePath n (1 - r)) ∧
            triangleDisc u = triangleDisc (sidePath 2 (1 - r)) := by
        rintro u (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
        · refine ⟨s, hs, (hglue s (Ioo_subset_Icc_self hs)).trans (hG s hs),
            (triangleDisc_eq_iff (sidePath_mem_stdTriangle _ (Ioo_subset_Icc_self hs))
              (sidePath_mem_stdTriangle _ ⟨by linarith [hs.2], by linarith [hs.1]⟩)).2 (.inr ?_)⟩
          simp [sidePath, stdTriangleVertex, Fin.add_def]
        · refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_, by rw [sub_sub_cancel]⟩
          rw [sub_sub_cancel]
          show T.face f (σ _) = _
          rw [h2]
      obtain ⟨r, hr, er, dr⟩ := norm2 v hv'
      obtain ⟨r', hr', er', dr'⟩ := norm2 w hw'
      rw [er, er'] at e
      have hmem : ∀ r ∈ Ioo (0 : ℝ) 1, sidePath n (1 - r) ∈ stdTriangleSide n := fun r hr =>
        sidePath_image n ▸ mem_image_of_mem _ ⟨by linarith [hr.2], by linarith [hr.1]⟩
      rw [dr, dr', sidePath_injective n ((T.face_side f n).injOn (hmem r hr) (hmem r' hr') e)]
    · exfalso
      rcases hvw with hm | hm
      · exact (T.edge_face_disjoint _ f).notMem_of_mem_left hve (e ▸ hm)
      · exact (T.edge_disjoint hne).notMem_of_mem_left hve (e ▸ hm)
    · exfalso
      rcases hvw with ⟨u, hu, hue⟩ | ⟨t, ht, hte⟩
      · exact T.notMem_marked f u hu (hue.trans e.symm ▸ hvert k)
      · exact (T.edge _).notMem_marked t ht (hte.trans e.symm ▸ hvert k)
  have hnm : ∀ x ∈ T.openFace f ∪ (T.edge (T.side f n)).inner, x ∉ S.marked := by
    rintro x (⟨u, hu, rfl⟩ | ⟨t, ht, rfl⟩)
    exacts [T.notMem_marked f u hu, (T.edge _).notMem_marked t ht]
  have hC0 : C 0 ∈ S.marked := by
    have e : triangleDisc (stdTriangleVertex 0) = 0 := by simp [triangleDisc, stdTriangleVertex]
    rw [← e, hC _ (stdTriangleVertex_mem 0)]
    exact hvert 0
  have hC1 : C 1 ∈ S.marked := by
    have e : triangleDisc (stdTriangleVertex 2) = 1 := by simp [triangleDisc, stdTriangleVertex]
    rw [← e, hC _ (stdTriangleVertex_mem 2)]
    exact hvert 2
  have heqC : ∀ a ∈ ball (0 : ℂ) 1 \ {0}, ∀ z ∈ closedBall (0 : ℂ) 1, C z = C a → z = a := by
    intro a ha z hz e
    obtain ⟨v, hv, rfl⟩ := hrep z hz
    obtain ⟨w, hw, rfl⟩ := hrep a (ball_subset_closedBall ha.1)
    rw [hC v hv, hC w hw] at e
    exact heq v hv w hw ha e
  have himg : C '' (ball 0 1 \ {0}) = T.openFace f ∪ (T.edge (T.side f n)).inner := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hrep z (ball_subset_closedBall hz.1)
      rw [hC w hw]
      exact (hR' w ((hR w hw).1 hz)).1
    · intro x hx
      obtain ⟨v, hv, rfl⟩ : ∃ v ∈ stdTriangle, T.face f v = x := by
        rcases hx with ⟨u, hu, rfl⟩ | hx
        · exact ⟨u, stdTriangleInterior_subset hu, rfl⟩
        · obtain ⟨u, hu, rfl⟩ := (T.face_side f n).surjOn hx
          exact ⟨u, stdTriangleSide_subset n hu, rfl⟩
      obtain ⟨u, hu, hue⟩ := surjOn_seamCone hθc hθ₀ hθ₁ (triangleTurn_mem (-n) hv)
      set w := triangleTurn (-1) u
      have hw : w ∈ stdTriangle := triangleTurn_mem _ hu
      have hwv : F w = T.face f v := by
        show T.face f (σ w) = _
        simp only [hσ, w]
        rw [triangleTurn_add, add_neg_cancel, triangleTurn_zero, hue, triangleTurn_add,
          add_neg_cancel, triangleTurn_zero]
      refine ⟨triangleDisc w, (hR w hw).2 ?_, (hC w hw).trans hwv⟩
      rcases hkind w hw with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h'⟩ | ⟨k, hk⟩
      · exact .inl h'
      · exact .inr h'
      · rw [hwv] at h'
        rcases hx with hm | hm
        · exact absurd hm ((T.edge_face_disjoint _ f).notMem_of_mem_left h')
        · exact absurd hm ((T.edge_disjoint hne).notMem_of_mem_left h')
      · exact absurd (hwv ▸ hk ▸ hvert k) (hnm _ hx)
  refine ⟨C, hCc, fun a ha b hb e => ?_, himg, heqC, fun z hz => ⟨fun hm => ?_, ?_⟩, fun y => ?_,
    ?_⟩
  · rcases eq_or_ne b 0 with rfl | hb0
    · by_contra ha0
      exact hnm _ (himg.subset (mem_image_of_mem C ⟨ha, ha0⟩)) (e ▸ hC0)
    · exact heqC b ⟨hb, hb0⟩ a (ball_subset_closedBall ha) e
  · obtain ⟨w, hw, rfl⟩ := hrep z hz
    rw [hC w hw] at hm
    rcases hkind w hw with ⟨h', hx⟩ | ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨k, rfl⟩
    · exact absurd hm (hnm _ (.inl hx))
    · exact absurd hm (hnm _ (.inr hx))
    · obtain ⟨t, ht, hte⟩ := hx
      exact absurd (hte ▸ hm) ((T.edge _).notMem_marked t ht)
    · fin_cases k <;> simp [triangleDisc, stdTriangleVertex, Circle.exp_two_pi]
  · rintro (rfl | rfl)
    exacts [hC0, hC1]
  · have hW : {w | w ∈ stdTriangle ∧ F w = y}.Finite := by
      refine ((T.finite_face_fibre f y).subset ?_).of_finite_image (hσi.mono fun w hw => hw.1)
      rintro _ ⟨w, ⟨hw, he⟩, rfl⟩
      exact ⟨hσm hw, he⟩
    refine (hW.image triangleDisc).subset ?_
    rintro z ⟨hz, hy⟩
    obtain ⟨w, hw, rfl⟩ := hrep z hz
    rw [mem_preimage, hC w hw] at hy
    exact ⟨w, ⟨hw, hy⟩, rfl⟩
  · rw [image_image, ← (T.face_side f n).image_eq, ← sidePath_image, image_image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨r, hr, rfl⟩
      refine ⟨1 - r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, ?_⟩
      have hw := sidePath_mem_stdTriangle 2 (s := 1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have e : triangleDisc (sidePath 2 (1 - r)) = (r : ℂ) := by
        simp [triangleDisc, sidePath, stdTriangleVertex, Fin.add_def]
      show T.face f (sidePath n (1 - r)) = C r
      rw [← e, hC _ hw]
      show _ = T.face f (σ _)
      rw [h2]
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      have hw := sidePath_mem_stdTriangle 2 (Ioo_subset_Icc_self hs)
      have e : triangleDisc (sidePath 2 s) = ((1 - s : ℝ) : ℂ) := by
        simp [triangleDisc, sidePath, stdTriangleVertex, Fin.add_def]
      show C _ = T.face f (sidePath n s)
      rw [← e, hC _ hw]
      show T.face f (σ _) = _
      rw [h2]

end IdealTriangulation

end Canon

end
