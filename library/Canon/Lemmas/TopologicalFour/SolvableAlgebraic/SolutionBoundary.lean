/-
The boundary of the four-manifold of a derivative is the zero surgery.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.Solvable.CapSurgery
import Canon.Lemmas.TopologicalFour.SolvableAlgebraic.SideCircle
import Canon.Lemmas.TopologicalFour.SolvableAlgebraic.SlitPush

/-!
# The boundary is the surgery along the framing of the surface

Let the bicollar `β` be linear in a tube `T` of the knot: the disc coordinate `u + v i` is the
depth `1 + u / 4` and the height `v`.  The boundary of the four-manifold consists of the sphere
less the core of the thickened surface, a second copy of the thickened surface laid over the left
half of the circle, and the capping disc times the circle.  Pushing the slit onto the two halves
of the unit circle of the disc coordinate identifies this with the exterior of the knot and the
new solid torus.

## Main definitions and results

* `TopologicalFour.SolvableAlgebraic.collarPuncture`: the collar of the boundary curve in the
  punctured surface.
* `TopologicalFour.SolvableAlgebraic.IsAdaptedTube`: the linearity of the bicollar in the tube.
* `TopologicalFour.SolvableAlgebraic.exists_boundaryMap`: the embedding of the surgery onto the
  boundary, with its values on the three parts.
-/

open Set Function Topology Metric TopManifold Manifold3
open scoped Manifold ContDiff
open Knot (stereoInv)
open Knot.CappedTube (Sphere₃)

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

variable {g : ℕ} {δ : ℂ → Surface.standard g} (hδ : IsOpenEmbedding δ)

/-- The point of the plane at angle `t` over the tube coordinate `u`. -/
def collarPoint (t u : ℝ) : ℂ := (8 / (max u (-2) + 8)) • (Circle.exp t : ℂ)

/-- The norm of a collar point. -/
theorem norm_collarPoint (t u : ℝ) : ‖collarPoint t u‖ = 8 / (max u (-2) + 8) := by
  have h : (0 : ℝ) < max u (-2) + 8 := by linarith [le_max_right u (-2)]
  rw [collarPoint, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by positivity)]

/-- A collar point is not the centre. -/
theorem collarPoint_ne_zero (t u : ℝ) : collarPoint t u ≠ 0 := by
  rw [← norm_pos_iff, norm_collarPoint]
  have h : (0 : ℝ) < max u (-2) + 8 := by linarith [le_max_right u (-2)]
  positivity

/-- The depth at a collar point. -/
theorem planeDepth_collarPoint (t : ℝ) {u : ℝ} (hu : |u| ≤ 2) :
    planeDepth (collarPoint t u) = 1 + u / 4 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  rw [planeDepth, norm_collarPoint, max_eq_left h1, div_div_eq_mul_div, max_eq_right (by linarith)]
  ring

/-- The collar point over zero is the point of the unit circle. -/
theorem collarPoint_zero (t : ℝ) : collarPoint t 0 = (Circle.exp t : ℂ) := by
  simp [collarPoint]

/-- The collar of the boundary curve in the punctured surface. -/
def collarPuncture (t u : ℝ) : Puncture δ :=
  ⟨δ (collarPoint t u), hδ.injective.ne (collarPoint_ne_zero t u)⟩

/-- The depth along the collar. -/
theorem puncturedDepth_collarPuncture (t : ℝ) {u : ℝ} (hu : |u| ≤ 2) :
    puncturedDepth δ (collarPuncture hδ t u : Puncture δ).1 = 1 + u / 4 := by
  rw [collarPuncture, puncturedDepth_apply hδ.injective, planeDepth_collarPoint t hu]

/-- The points of depth one lie on the collar over zero. -/
theorem exists_eq_collarPuncture_zero {q : Puncture δ} (hq : puncturedDepth δ q.1 = 1) :
    ∃ t, q = collarPuncture hδ t 0 := by
  by_cases h : q.1 ∈ range δ
  swap
  · rw [show puncturedDepth δ q.1 = 0 from extend_apply' _ _ _ h] at hq
    exact absurd hq zero_ne_one
  obtain ⟨w, hw⟩ := h
  rw [← hw, puncturedDepth_apply hδ.injective, planeDepth] at hq
  have hn : ‖w‖ = 1 := by
    rcases max_choice (0 : ℝ) (2 / ‖w‖ - 1) with e | e
    · exact absurd (e.symm.trans hq) zero_ne_one
    · have h2 : 2 / ‖w‖ = 2 := by linarith [e.symm.trans hq]
      have hw0 : ‖w‖ ≠ 0 := fun h0 => by simp [h0] at h2
      rw [div_eq_iff hw0] at h2
      linarith
  obtain ⟨t, ht⟩ : ∃ t, Circle.exp t = ⟨w, mem_sphere_zero_iff_norm.2 hn⟩ :=
    ⟨_, Circle.exp_arg _⟩
  refine ⟨t, Subtype.ext ?_⟩
  show q.1 = δ (collarPoint t 0)
  rw [← hw, collarPoint_zero, ht]

variable {β : Puncture δ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T : Knot.Tube k.toSphere)

/-- The bicollar is linear in the tube on the box `|Re w| ≤ 2`, `|Im w| ≤ 1`. -/
def IsAdaptedTube (hδ : IsOpenEmbedding δ) (β : Puncture δ × ℝ → EuclideanSpace ℝ (Fin 3))
    (T : Knot.Tube k.toSphere) : Prop :=
  ∀ (t : ℝ) (w : ℂ), w ∈ slitBoxClosed →
    T 0 (t, w) = stereoInv (β (collarPuncture hδ t w.re, w.im))

variable {T} (hβ : IsOpenEmbedding β) (hT : IsAdaptedTube hδ β T)

include hβ hT

/-- A point of the bicollar in the closed box of the tube has the coordinates of the box. -/
theorem eq_of_stereoInv_eq_tube {p : Puncture δ × ℝ} {t : ℝ} {w : ℂ} (hw : w ∈ slitBoxClosed)
    (h : stereoInv (β p) = T 0 (t, w)) : p = (collarPuncture hδ t w.re, w.im) :=
  hβ.injective (Knot.stereoInv_injective (h.trans (hT t w hw)))

/-- The gauge at a point of the bicollar in the closed box of the tube. -/
theorem gauge_of_stereoInv_eq_tube {p : Puncture δ × ℝ} {t : ℝ} {w : ℂ} (hw : w ∈ slitBoxClosed)
    (h : stereoInv (β p) = T 0 (t, w)) :
    (puncturedGauge hδ).gauge p = max (1 + w.re / 4) |w.im| := by
  rw [eq_of_stereoInv_eq_tube hδ hβ hT hw h, puncturedGauge_apply,
    puncturedDepth_collarPuncture hδ t hw.1]

omit hβ in
/-- Off the open core the box is met only in its right half and its sides. -/
theorem re_nonneg_of_notMem_core {x : Sphere₃} {t : ℝ} {w : ℂ} (hw : w ∈ slitBox)
    (hx : x ∉ stereoInv ∘ β '' (puncturedGauge hδ).core) (h : x = T 0 (t, w)) : 0 ≤ w.re := by
  by_contra hr
  refine hx ⟨(collarPuncture hδ t w.re, w.im), ?_, (hT t w (slitBox_subset hw)).symm.trans h.symm⟩
  show max (puncturedDepth δ _) |w.im| < 1
  rw [puncturedDepth_collarPuncture hδ t hw.1.le]
  exact max_lt (by linarith [not_le.1 hr]) hw.2

/-- The thickened surface meets the box only in its left half and its sides. -/
theorem re_nonpos_of_mem_region {p : Puncture δ × ℝ} {t : ℝ} {w : ℂ} (hw : w ∈ slitBox)
    (hp : p ∈ (puncturedGauge hδ).region) (h : stereoInv (β p) = T 0 (t, w)) : w.re ≤ 0 := by
  have := (gauge_of_stereoInv_eq_tube hδ hβ hT (slitBox_subset hw) h).symm.trans_le hp
  linarith [le_max_left (1 + w.re / 4) |w.im|]

omit hβ in
/-- The sphere less the core is pushed to the right into the exterior. -/
theorem tubePush_mem_exterior_of_notMem_core {x : Sphere₃}
    (hx : x ∉ stereoInv ∘ β '' (puncturedGauge hδ).core) :
    tubePush T 1 x ∈ T.exterior := by
  by_cases hb : x ∈ T 0 '' (univ ×ˢ slitBox)
  · obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hb
    rw [tubePush_apply, T.apply_mem_exterior_iff]
    exact one_le_norm_slitPush (Or.inl rfl)
      (fun _ => by simpa using re_nonneg_of_notMem_core hδ hT hw hx rfl) (absurd hw)
  · rw [tubePush_of_notMem T 1 hb]
    intro hmem
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hmem
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    exact hb ⟨(t, w), ⟨mem_univ _, ((Complex.abs_re_le_norm w).trans_lt hw').trans one_lt_two,
      (Complex.abs_im_le_norm w).trans_lt hw'⟩, rfl⟩

/-- The thickened surface is pushed to the left into the exterior. -/
theorem tubePush_mem_exterior_of_mem_region {p : Puncture δ × ℝ}
    (hp : p ∈ (puncturedGauge hδ).region) :
    tubePush T (-1) (stereoInv (β p)) ∈ T.exterior := by
  by_cases hb : stereoInv (β p) ∈ T 0 '' (univ ×ˢ slitBox)
  · obtain ⟨⟨t, w⟩, ⟨-, hw⟩, e⟩ := hb
    rw [← e, tubePush_apply, T.apply_mem_exterior_iff]
    refine one_le_norm_slitPush (Or.inr rfl) (fun _ => ?_) (absurd hw)
    linarith [re_nonpos_of_mem_region hδ hβ hT hw hp e.symm]
  · rw [tubePush_of_notMem T (-1) hb]
    intro hmem
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, e⟩ := mem_iUnion.1 hmem
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    exact hb ⟨(t, w), ⟨mem_univ _, ((Complex.abs_re_le_norm w).trans_lt hw').trans one_lt_two,
      (Complex.abs_im_le_norm w).trans_lt hw'⟩, e⟩

/-- Every point of the exterior comes from one of the two pushes. -/
theorem exists_tubePush_eq {x : Sphere₃} (hx : x ∈ T.exterior) :
    (∃ y, y ∉ stereoInv ∘ β '' (puncturedGauge hδ).core ∧ tubePush T 1 y = x) ∨
      ∃ p ∈ (puncturedGauge hδ).region, tubePush T (-1) (stereoInv (β p)) = x := by
  by_cases hb : x ∈ T 0 '' (univ ×ˢ slitBox)
  swap
  · by_cases hc : x ∈ stereoInv ∘ β '' (puncturedGauge hδ).core
    · obtain ⟨p, hp, rfl⟩ := hc
      exact Or.inr ⟨p, (puncturedGauge hδ).core_subset_region hp, tubePush_of_notMem T (-1) hb⟩
    · exact Or.inl ⟨x, hc, tubePush_of_notMem T 1 hb⟩
  obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hb
  have hn := T.apply_mem_exterior_iff.1 hx
  rcases le_total 0 w.re with hr | hr
  · obtain ⟨z, hz, hzr, hze⟩ := exists_slitPush_eq (Or.inl rfl) hw hn (by simpa using hr)
    refine Or.inl ⟨T 0 (t, z), ?_, by rw [tubePush_apply, hze]⟩
    rintro ⟨p, hp, e⟩
    have hg : max (1 + z.re / 4) |z.im| < 1 :=
      (gauge_of_stereoInv_eq_tube hδ hβ hT (slitBox_subset hz) e).symm.trans_lt hp
    linarith [le_max_left (1 + z.re / 4) |z.im|]
  · obtain ⟨z, hz, hzr, hze⟩ := exists_slitPush_eq (Or.inr rfl) hw hn (by linarith)
    refine Or.inr ⟨(collarPuncture hδ t z.re, z.im), ?_, ?_⟩
    · show max (puncturedDepth δ _) |z.im| ≤ 1
      rw [puncturedDepth_collarPuncture hδ t hz.1.le]
      exact max_le (by linarith) hz.2.le
    · rw [← hT t z (slitBox_subset hz), tubePush_apply, hze]

/-- The two pushes agree exactly on the tops and bottoms of the thickened surface. -/
theorem tubePush_eq_tubePush_iff {x : Sphere₃}
    (hx : x ∉ stereoInv ∘ β '' (puncturedGauge hδ).core) {p : Puncture δ × ℝ}
    (hp : p ∈ (puncturedGauge hδ).region) :
    tubePush T 1 x = tubePush T (-1) (stereoInv (β p)) ↔ x = stereoInv (β p) ∧ |p.2| = 1 := by
  constructor
  · intro h
    by_cases hxb : x ∈ T 0 '' (univ ×ˢ slitBox) <;>
      by_cases hyb : stereoInv (β p) ∈ T 0 '' (univ ×ˢ slitBox)
    · exfalso
      obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hxb
      obtain ⟨⟨t', w'⟩, ⟨-, hw'⟩, e⟩ := hyb
      rw [← e, tubePush_apply, tubePush_apply] at h
      have e' := (T.injective h).2.1
      have hi : w.im = w'.im := (congrArg Complex.im e' :)
      have hr := congrArg Complex.re e'
      rw [re_slitPush, re_slitPush, hi] at hr
      have h1 := re_nonneg_of_notMem_core hδ hT hw hx rfl
      have h2 := re_nonpos_of_mem_region hδ hβ hT hw' hp e.symm
      have hs := slitWidth_pos hw'.2
      have m0 : (0 : ℝ) ≤ max 0 (1 - |w.re| / 2) := le_max_left _ _
      have m1 : (0 : ℝ) < max 0 (1 - |w'.re| / 2) := lt_max_of_lt_right (by linarith [hw'.1])
      nlinarith [mul_pos hs m1, mul_nonneg hs.le m0]
    · exfalso
      obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hxb
      rw [tubePush_apply, tubePush_of_notMem T (-1) hyb] at h
      exact hyb ⟨_, ⟨mem_univ _, slitPush_mem_slitBox abs_one hw⟩, h⟩
    · exfalso
      obtain ⟨⟨t', w'⟩, ⟨-, hw'⟩, e⟩ := hyb
      rw [← e, tubePush_apply, tubePush_of_notMem T 1 hxb] at h
      exact hxb ⟨_, ⟨mem_univ _, slitPush_mem_slitBox (by norm_num) hw'⟩, h.symm⟩
    · rw [tubePush_of_notMem T 1 hxb, tubePush_of_notMem T (-1) hyb] at h
      refine ⟨h, le_antisymm ((le_max_right _ _).trans hp) (not_lt.1 fun hv => ?_)⟩
      have hg : (puncturedGauge hδ).gauge p = 1 :=
        le_antisymm hp (not_lt.1 fun hlt => hx ⟨p, hlt, h.symm⟩)
      have hd : puncturedDepth δ p.1.1 = 1 := by
        rw [puncturedGauge_apply] at hg
        rcases max_choice (puncturedDepth δ p.1.1) |p.2| with e | e
        · exact e.symm.trans hg
        · exact absurd (e.symm.trans hg) hv.ne
      obtain ⟨t, ht⟩ := exists_eq_collarPuncture_zero hδ hd
      refine hyb ⟨(t, ⟨0, p.2⟩), ⟨mem_univ _, by simp, hv⟩, ?_⟩
      rw [hT t ⟨0, p.2⟩ ⟨by simp, hv.le⟩]
      congr 2
      exact Prod.ext ht.symm rfl
  · rintro ⟨rfl, hv⟩
    have hnb : stereoInv (β p) ∉ T 0 '' (univ ×ˢ slitBox) := by
      rintro ⟨⟨t, w⟩, ⟨-, hw⟩, e⟩
      rw [eq_of_stereoInv_eq_tube hδ hβ hT (slitBox_subset hw) e.symm] at hv
      exact hw.2.ne hv
    rw [tubePush_of_notMem T 1 hnb, tubePush_of_notMem T (-1) hnb]

omit hβ in
/-- A point of the pushed right part on the boundary torus. -/
theorem tubePush_one_eq_tube_iff {x : Sphere₃}
    (hx : x ∉ stereoInv ∘ β '' (puncturedGauge hδ).core) (t : ℝ) (b : Circle) :
    tubePush T 1 x = T 0 (t, (b : ℂ)) ↔
      0 ≤ (b : ℂ).re ∧ x = stereoInv (β (collarPuncture hδ t 0, (b : ℂ).im)) := by
  have hpush : 0 ≤ (b : ℂ).re →
      tubePush T 1 (stereoInv (β (collarPuncture hδ t 0, (b : ℂ).im))) = T 0 (t, (b : ℂ)) := by
    intro hb
    rw [← hT t ⟨0, (b : ℂ).im⟩ ⟨by simp, abs_im_le_one b⟩, tubePush_apply]
    congr 2
    refine Complex.ext ?_ rfl
    rw [re_slitPush]
    have h := re_sq_add_im_sq b
    have hs := slitWidth_sq (abs_im_le_one b)
    have : slitWidth (b : ℂ).im = (b : ℂ).re :=
      (pow_left_inj₀ (slitWidth_mem_Icc _).1 hb two_ne_zero).1 (by linarith)
    simp [this]
  constructor
  · intro h
    suffices hb : 0 ≤ (b : ℂ).re by
      exact ⟨hb, tubePush_injective T abs_one (h.trans (hpush hb).symm)⟩
    by_contra hb
    have hbox : (b : ℂ) ∈ slitBox := by
      refine ⟨((Complex.abs_re_le_norm _).trans (Circle.norm_coe b).le).trans_lt one_lt_two, ?_⟩
      nlinarith [re_sq_add_im_sq b, sq_abs (b : ℂ).im, abs_nonneg (b : ℂ).im]
    by_cases hxb : x ∈ T 0 '' (univ ×ˢ slitBox)
    · obtain ⟨⟨t', w⟩, ⟨-, hw⟩, rfl⟩ := hxb
      rw [tubePush_apply] at h
      have hr := congrArg Complex.re (T.injective h).2.1
      rw [re_slitPush] at hr
      have h1 := re_nonneg_of_notMem_core hδ hT hw hx rfl
      nlinarith [mul_nonneg (slitWidth_mem_Icc w.im).1 (le_max_left (0 : ℝ) (1 - |w.re| / 2))]
    · rw [tubePush_of_notMem T 1 hxb] at h
      exact hxb ⟨(t, (b : ℂ)), ⟨mem_univ _, hbox⟩, h.symm⟩
  · rintro ⟨hb, rfl⟩
    exact hpush hb

/-- A point of the pushed left part on the boundary torus. -/
theorem tubePush_neg_one_eq_tube_iff {p : Puncture δ × ℝ}
    (hp : p ∈ (puncturedGauge hδ).region) (t : ℝ) (b : Circle) :
    tubePush T (-1) (stereoInv (β p)) = T 0 (t, (b : ℂ)) ↔
      (b : ℂ).re ≤ 0 ∧ p = (collarPuncture hδ t 0, (b : ℂ).im) := by
  have hpush : (b : ℂ).re ≤ 0 →
      tubePush T (-1) (stereoInv (β (collarPuncture hδ t 0, (b : ℂ).im))) = T 0 (t, (b : ℂ)) := by
    intro hb
    rw [← hT t ⟨0, (b : ℂ).im⟩ ⟨by simp, abs_im_le_one b⟩, tubePush_apply]
    congr 2
    refine Complex.ext ?_ rfl
    rw [re_slitPush]
    have h := re_sq_add_im_sq b
    have hs := slitWidth_sq (abs_im_le_one b)
    have : slitWidth (b : ℂ).im = -(b : ℂ).re :=
      (pow_left_inj₀ (slitWidth_mem_Icc _).1 (neg_nonneg.2 hb) two_ne_zero).1
        (by rw [neg_sq]; linarith)
    simp [this]
  constructor
  · intro h
    suffices hb : (b : ℂ).re ≤ 0 by
      exact ⟨hb, hβ.injective (Knot.stereoInv_injective
        (tubePush_injective T (by norm_num) (h.trans (hpush hb).symm)))⟩
    by_contra hb
    have hbox : (b : ℂ) ∈ slitBox := by
      refine ⟨((Complex.abs_re_le_norm _).trans (Circle.norm_coe b).le).trans_lt one_lt_two, ?_⟩
      nlinarith [re_sq_add_im_sq b, sq_abs (b : ℂ).im, abs_nonneg (b : ℂ).im]
    by_cases hxb : stereoInv (β p) ∈ T 0 '' (univ ×ˢ slitBox)
    · obtain ⟨⟨t', w⟩, ⟨-, hw⟩, e⟩ := hxb
      rw [← e, tubePush_apply] at h
      have hr := congrArg Complex.re (T.injective h).2.1
      rw [re_slitPush] at hr
      have h1 := re_nonpos_of_mem_region hδ hβ hT hw hp e.symm
      nlinarith [mul_nonneg (slitWidth_mem_Icc w.im).1 (le_max_left (0 : ℝ) (1 - |w.re| / 2))]
    · rw [tubePush_of_notMem T (-1) hxb] at h
      exact hxb ⟨(t, (b : ℂ)), ⟨mem_univ _, hbox⟩, h.symm⟩
  · rintro ⟨hb, rfl⟩
    exact hpush hb

omit hT in
/-- The seam of the four-manifold matches the points of the thickened surface. -/
theorem solutionBall_eq_solutionHandle_iff {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {y : smoothHandlebody g × Circle} :
    solutionBall hδ β x = solutionHandle hδ β y ↔
      ∃ z, (puncturedGauge hδ).gauge z ≤ 1 ∧ ballSeam β z = x ∧ handleSeam δ z = y :=
  RegionGluing.inl_eq_inr_iff _ (isEmbedding_ballSeam hβ).injective
    (isEmbedding_handleSeam (δ := δ)).injective

omit hβ hT in
/-- A disc point on a point of depth at most one is on the unit circle. -/
theorem norm_eq_one_of_depth_le_one (hδ : IsOpenEmbedding δ) {c : closedBall (0 : ℂ) 1} {q : Puncture δ}
    (hq : puncturedDepth δ q.1 ≤ 1) (e : δ c = q.1) : ‖(c : ℂ)‖ = 1 := by
  refine le_antisymm (mem_closedBall_zero_iff.1 c.2) (not_lt.1 fun hlt => ?_)
  exact (puncturedDepth_le_one_iff hδ.injective q.2).1 hq ⟨c, mem_ball_zero_iff.2 hlt, e⟩

omit hβ hT in
/-- The collar over zero is the unit circle of the plane. -/
theorem coe_collarPuncture_zero (t : ℝ) :
    (collarPuncture hδ t 0 : Puncture δ).1 = δ (Complex.exp (t * Complex.I)) :=
  show δ (collarPoint t 0) = _ by rw [collarPoint_zero, Circle.coe_exp]

omit hβ hT in
/-- The height of a point of the region is at most one. -/
theorem abs_snd_le_one {z : Puncture δ × ℝ} (hz : (puncturedGauge hδ).gauge z ≤ 1) : |z.2| ≤ 1 :=
  (le_max_right _ _).trans hz

/-- The point of the four-manifold over the left copy of the thickened surface. -/
def leftPart (hδ : IsOpenEmbedding δ) (β : Puncture δ × ℝ → EuclideanSpace ℝ (Fin 3))
    (p : (puncturedGauge hδ).region) : Solution hδ β :=
  solutionHandle hδ β (surfaceIncl g p.1.1.1, flipCircle (heightCircle p.1.2))

/-- The point of the four-manifold over the capping disc times the circle. -/
def capPart (hδ : IsOpenEmbedding δ) (β : Puncture δ × ℝ → EuclideanSpace ℝ (Fin 3))
    (q : closedBall (0 : ℂ) 1 × Circle) : Solution hδ β :=
  solutionHandle hδ β (surfaceIncl g (δ q.1), sideCircle q.2)

/-- The right and left parts meet alike in the surgery and in the four-manifold. -/
theorem toSurgery_eq_toSurgery_iff {x : Sphere₃}
    (hx : x ∉ stereoInv ∘ β '' (puncturedGauge hδ).core) (p : (puncturedGauge hδ).region) :
    T.toSurgery ⟨_, tubePush_mem_exterior_of_notMem_core hδ hT hx⟩ =
        T.toSurgery ⟨_, tubePush_mem_exterior_of_mem_region hδ hβ hT p.2⟩ ↔
      solutionBall hδ β ⟨x, sphere_subset_closedBall x.2⟩ = leftPart hδ β p := by
  rw [leftPart, T.isClosedEmbedding_toSurgery.injective.eq_iff, Subtype.mk.injEq,
    tubePush_eq_tubePush_iff hδ hβ hT hx p.2, solutionBall_eq_solutionHandle_iff hδ hβ]
  constructor
  · rintro ⟨hxp, hv⟩
    refine ⟨p.1, p.2, Subtype.ext (congrArg Subtype.val hxp.symm :), Prod.ext rfl ?_⟩
    exact (heightCircle_eq_flip_heightCircle_iff hv.le hv.le).2 ⟨rfl, hv⟩
  · rintro ⟨z, hz, hzx, hzp⟩
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hzp
    obtain ⟨e3, e4⟩ := (heightCircle_eq_flip_heightCircle_iff (abs_snd_le_one hδ hz)
      (abs_snd_le_one hδ p.2)).1 e2
    obtain rfl : z = p.1 := Prod.ext (Subtype.ext ((isEmbedding_surfaceIncl g).injective e1)) e3
    exact ⟨Subtype.ext (congrArg Subtype.val hzx).symm, e4⟩

/-- The right part meets the new solid torus alike in both. -/
theorem toSurgery_eq_newTorus_iff_right {x : Sphere₃}
    (hx : x ∉ stereoInv ∘ β '' (puncturedGauge hδ).core) (q : closedBall (0 : ℂ) 1 × Circle) :
    T.toSurgery ⟨_, tubePush_mem_exterior_of_notMem_core hδ hT hx⟩ = T.newTorus q ↔
      solutionBall hδ β ⟨x, sphere_subset_closedBall x.2⟩ = capPart hδ β q := by
  rw [capPart, T.toSurgery_eq_newTorus_iff, solutionBall_eq_solutionHandle_iff hδ hβ]
  constructor
  · rintro ⟨t, e, ec⟩
    obtain ⟨hb, hx⟩ := (tubePush_one_eq_tube_iff hδ hT hx t q.2).1 e
    refine ⟨(collarPuncture hδ t 0, (q.2 : ℂ).im), ?_, Subtype.ext (congrArg Subtype.val hx.symm :),
      Prod.ext ?_ ((sideCircle_eq_heightCircle_iff (abs_im_le_one _)).2 ⟨rfl, hb⟩).symm⟩
    · show max (puncturedDepth δ _) _ ≤ 1
      rw [puncturedDepth_collarPuncture hδ t (by simp)]
      simp [abs_im_le_one]
    · show surfaceIncl g (collarPuncture hδ t 0).1 = _
      rw [coe_collarPuncture_zero hδ, ← ec]
  · rintro ⟨z, hz, hzx, hzq⟩
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hzq
    obtain ⟨e3, hb⟩ := (sideCircle_eq_heightCircle_iff (abs_snd_le_one hδ hz)).1 e2.symm
    have e1' : δ q.1 = z.1.1 := ((isEmbedding_surfaceIncl g).injective e1).symm
    obtain ⟨t, ht⟩ := Knot.CappedTube.exists_eq_exp_of_norm_eq_one
      (norm_eq_one_of_depth_le_one hδ (c := q.1) (q := z.1) ((le_max_left _ _).trans hz) e1')
    obtain rfl : z = (collarPuncture hδ t 0, (q.2 : ℂ).im) :=
      Prod.ext (Subtype.ext (by rw [← e1', coe_collarPuncture_zero hδ, ht])) e3
    exact ⟨t, (tubePush_one_eq_tube_iff hδ hT hx t q.2).2
      ⟨hb, Subtype.ext (congrArg Subtype.val hzx).symm⟩, ht⟩

/-- The left part meets the new solid torus alike in both. -/
theorem toSurgery_eq_newTorus_iff_left (p : (puncturedGauge hδ).region)
    (q : closedBall (0 : ℂ) 1 × Circle) :
    T.toSurgery ⟨_, tubePush_mem_exterior_of_mem_region hδ hβ hT p.2⟩ = T.newTorus q ↔
      leftPart hδ β p = capPart hδ β q := by
  rw [T.toSurgery_eq_newTorus_iff, leftPart, capPart, (GluedSpace.inr_injective
    (RegionGluing.seam_injective _ (isEmbedding_ballSeam hβ).injective)
    (RegionGluing.seam_injective _ (isEmbedding_handleSeam (δ := δ)).injective)).eq_iff]
  constructor
  · rintro ⟨t, e, ec⟩
    obtain ⟨hb, hp⟩ := (tubePush_neg_one_eq_tube_iff hδ hβ hT p.2 t q.2).1 e
    refine Prod.ext ?_ ?_
    · show surfaceIncl g p.1.1.1 = _
      rw [hp, coe_collarPuncture_zero hδ, ← ec]
    · show flipCircle (heightCircle p.1.2) = _
      rw [hp]
      exact ((sideCircle_eq_flip_iff (abs_im_le_one _)).2 ⟨rfl, hb⟩).symm
  · intro h
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
    obtain ⟨e3, hb⟩ := (sideCircle_eq_flip_iff (abs_snd_le_one hδ p.2)).1 e2.symm
    have e1' : δ q.1 = p.1.1.1 := ((isEmbedding_surfaceIncl g).injective e1).symm
    obtain ⟨t, ht⟩ := Knot.CappedTube.exists_eq_exp_of_norm_eq_one
      (norm_eq_one_of_depth_le_one hδ (c := q.1) (q := p.1.1) ((le_max_left _ _).trans p.2) e1')
    have hp : p.1 = (collarPuncture hδ t 0, (q.2 : ℂ).im) :=
      Prod.ext (Subtype.ext (by rw [← e1', coe_collarPuncture_zero hδ, ht])) e3
    exact ⟨t, (tubePush_neg_one_eq_tube_iff hδ hβ hT p.2 t q.2).2 ⟨hb, hp⟩, ht⟩

omit hT in
/-- The boundary of the four-manifold consists of the three parts. -/
theorem boundary_solution_eq_parts :
    boundary 4 (Solution hδ β) =
      range (fun x : {x : Sphere₃ // x ∉ stereoInv ∘ β '' (puncturedGauge hδ).core} =>
        solutionBall hδ β ⟨x.1, sphere_subset_closedBall x.1.2⟩) ∪
      (range (leftPart hδ β) ∪ range (capPart hδ β)) := by
  rw [boundary_solution hδ hβ]
  symm
  refine Subset.antisymm ?_ ?_
  · rintro _ (⟨x, rfl⟩ | ⟨p, rfl⟩ | ⟨q, rfl⟩)
    · refine Or.inl ⟨(⟨x.1, sphere_subset_closedBall x.1.2⟩ :
        closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1), ⟨mem_sphere_zero_iff_norm.1 x.1.2, ?_⟩, rfl⟩
      rintro ⟨z, hz, e⟩
      exact x.2 ⟨z, hz, Subtype.ext (congrArg Subtype.val e :)⟩
    · refine Or.inr ⟨(surfaceIncl g p.1.1.1, flipCircle (heightCircle p.1.2)),
        ⟨⟨(p.1.1.1, flipCircle (heightCircle p.1.2)), rfl⟩, ?_⟩, rfl⟩
      rintro ⟨z, hz, e⟩
      have hz' := abs_snd_le_one hδ ((puncturedGauge hδ).core_subset_region hz)
      obtain ⟨-, e4⟩ := (heightCircle_eq_flip_heightCircle_iff hz' (abs_snd_le_one hδ p.2)).1
        (congrArg Prod.snd e)
      exact ((le_max_right _ _).trans_lt (show max _ |z.2| < 1 from hz)).ne e4
    · refine Or.inr ⟨(surfaceIncl g (δ q.1), sideCircle q.2), ⟨⟨(δ q.1, sideCircle q.2), rfl⟩, ?_⟩,
        rfl⟩
      rintro ⟨z, hz, e⟩
      have e1 : z.1.1 = δ q.1 := (isEmbedding_surfaceIncl g).injective (congrArg Prod.fst e)
      exact (puncturedDepth_lt_one_iff hδ.injective z.1.2).1
        ((le_max_left _ _).trans_lt (show max (puncturedDepth δ z.1.1) |z.2| < 1 from hz))
        ⟨q.1, q.1.2, e1.symm⟩
  · rintro _ (⟨x, ⟨hx, hxc⟩, rfl⟩ | ⟨_, ⟨⟨⟨s, u⟩, rfl⟩, hsu⟩, rfl⟩)
    · refine Or.inl ⟨⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, ?_⟩, rfl⟩
      rintro ⟨z, hz, e⟩
      exact hxc ⟨z, hz, Subtype.ext (congrArg Subtype.val e :)⟩
    · obtain ⟨v, hv, hu⟩ := exists_eq_heightCircle_or_flip u
      by_cases hs : s ∈ δ '' closedBall 0 1
      · obtain ⟨c, hc, rfl⟩ := hs
        have hsq : v ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one v).2 hv
        have hnorm : ∀ σ : ℝ, σ ^ 2 = 1 → ‖(⟨σ * √(1 - v ^ 2), v⟩ : ℂ)‖ = 1 := by
          intro σ hσ
          rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
          nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - v ^ 2)]
        rcases hu with rfl | rfl
        · refine Or.inr (Or.inr ⟨(⟨c, hc⟩,
            ⟨_, mem_sphere_zero_iff_norm.2 (hnorm 1 (by norm_num))⟩), ?_⟩)
          refine congrArg (solutionHandle hδ β) (Prod.ext rfl ?_)
          exact (sideCircle_eq_heightCircle_iff hv).2 ⟨rfl,
            mul_nonneg zero_le_one (Real.sqrt_nonneg _)⟩
        · refine Or.inr (Or.inr ⟨(⟨c, hc⟩,
            ⟨_, mem_sphere_zero_iff_norm.2 (hnorm (-1) (by norm_num))⟩), ?_⟩)
          refine congrArg (solutionHandle hδ β) (Prod.ext rfl ?_)
          exact (sideCircle_eq_flip_iff hv).2 ⟨rfl, by
            show -1 * √(1 - v ^ 2) ≤ 0
            linarith [Real.sqrt_nonneg (1 - v ^ 2)]⟩
      · have hs0 : s ≠ δ 0 := fun e => hs ⟨0, mem_closedBall_self zero_le_one, e.symm⟩
        have hd := (puncturedDepth_lt_one_iff hδ.injective hs0).2 hs
        have hreg : ((⟨s, hs0⟩, v) : Puncture δ × ℝ) ∈ (puncturedGauge hδ).region := max_le hd.le hv
        rcases hu with rfl | rfl
        · rcases hv.eq_or_lt with h1 | h1
          · exact Or.inr (Or.inl ⟨⟨_, hreg⟩, congrArg (solutionHandle hδ β) (Prod.ext rfl
              ((heightCircle_eq_flip_heightCircle_iff hv hv).2 ⟨rfl, h1⟩).symm)⟩)
          · exact absurd ⟨(⟨s, hs0⟩, v), max_lt hd h1, rfl⟩ hsu
        · exact Or.inr (Or.inl ⟨⟨_, hreg⟩, rfl⟩)

/-- **The boundary is the zero surgery.**  The surgery along the framing of the tube embeds onto
the boundary of the four-manifold, by the three maps of the parts. -/
theorem exists_boundaryMap :
    ∃ i : C(T.ZeroSurgerySpace, Solution hδ β), IsEmbedding i ∧
      range i = boundary 4 (Solution hδ β) ∧
      (∀ (x : Sphere₃) (h : tubePush T 1 x ∈ T.exterior),
        x ∉ stereoInv ∘ β '' (puncturedGauge hδ).core → i (T.toSurgery ⟨_, h⟩) =
          solutionBall hδ β ⟨x, sphere_subset_closedBall x.2⟩) ∧
      ∀ (c : closedBall (0 : ℂ) 1) (b : Circle), i (T.newTorus (c, b)) =
        solutionHandle hδ β (surfaceIncl g (δ c), sideCircle b) := by
  have := compactSpace_standard g
  have : CompactSpace (Solution hδ β) := compactSpace_solution hδ
  have hW := isTopologicalManifold_solution hδ hβ
  have := hW.t2Space
  set Γ := puncturedGauge hδ
  have hseam := RegionGluing.seam_injective Γ (isEmbedding_ballSeam hβ).injective
  have hseam' := RegionGluing.seam_injective Γ (isEmbedding_handleSeam (δ := δ)).injective
  set P₁ := {x : Sphere₃ // x ∉ stereoInv ∘ β '' Γ.core}
  have hopen : IsOpen (stereoInv ∘ β '' Γ.core) :=
    (Knot.isOpenEmbedding_stereoInv.comp hβ).isOpenMap _ Γ.isOpen_core
  have : CompactSpace P₁ := isCompact_iff_compactSpace.1 hopen.isClosed_compl.isCompact
  have : CompactSpace Γ.region :=
    isCompact_iff_compactSpace.1 (isCompact_region_puncturedGauge hδ)
  -- the parts in the surgery
  let a₁ : P₁ → T.ZeroSurgerySpace := fun x =>
    T.toSurgery ⟨_, tubePush_mem_exterior_of_notMem_core hδ hT x.2⟩
  let a₂ : Γ.region → T.ZeroSurgerySpace := fun p =>
    T.toSurgery ⟨_, tubePush_mem_exterior_of_mem_region hδ hβ hT p.2⟩
  let φ : P₁ ⊕ (Γ.region ⊕ closedBall (0 : ℂ) 1 × Circle) → T.ZeroSurgerySpace :=
    Sum.elim a₁ (Sum.elim a₂ T.newTorus)
  have hφc : Continuous φ := by
    refine Continuous.sumElim ?_ (Continuous.sumElim ?_ T.newTorus.continuous)
    · exact T.toSurgery.continuous.comp
        (((continuous_tubePush T 1).comp continuous_subtype_val).subtype_mk _)
    · exact T.toSurgery.continuous.comp (((continuous_tubePush T (-1)).comp
        ((Knot.isOpenEmbedding_stereoInv.comp hβ).continuous.comp
          continuous_subtype_val)).subtype_mk _)
  have hφs : Surjective φ := by
    intro m
    rcases T.surgery_cases m with ⟨x, rfl⟩ | ⟨q, rfl⟩
    · rcases exists_tubePush_eq hδ hβ hT x.2 with ⟨y, hy, e⟩ | ⟨p, hp, e⟩
      · exact ⟨.inl ⟨y, hy⟩, congrArg T.toSurgery (Subtype.ext e)⟩
      · exact ⟨.inr (.inl ⟨p, hp⟩), congrArg T.toSurgery (Subtype.ext e)⟩
    · exact ⟨.inr (.inr q), rfl⟩
  -- the parts in the four-manifold
  let b₁ : P₁ → Solution hδ β := fun x =>
    solutionBall hδ β ⟨x.1, sphere_subset_closedBall x.1.2⟩
  let b₂ : Γ.region → Solution hδ β := fun p =>
    leftPart hδ β p
  let b₃ : closedBall (0 : ℂ) 1 × Circle → Solution hδ β := capPart hδ β
  let ψ : P₁ ⊕ (Γ.region ⊕ closedBall (0 : ℂ) 1 × Circle) → Solution hδ β :=
    Sum.elim b₁ (Sum.elim b₂ b₃)
  have hψc : Continuous ψ := by
    refine Continuous.sumElim ?_ (Continuous.sumElim ?_ ?_)
    · exact GluedSpace.continuous_inl.comp ((continuous_subtype_val.comp
        continuous_subtype_val).subtype_mk _)
    · exact GluedSpace.continuous_inr.comp (((isEmbedding_surfaceIncl g).continuous.comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).prodMk
          (continuous_flipCircle.comp (continuous_heightCircle.comp
            (continuous_snd.comp continuous_subtype_val))))
    · exact GluedSpace.continuous_inr.comp (((isEmbedding_surfaceIncl g).continuous.comp
        (hδ.continuous.comp (continuous_subtype_val.comp continuous_fst))).prodMk
          (continuous_sideCircle.comp continuous_snd))
  have h12 : ∀ x p, a₁ x = a₂ p ↔ b₁ x = b₂ p := fun x =>
    toSurgery_eq_toSurgery_iff hδ hβ hT x.2
  have h13 : ∀ x q, a₁ x = T.newTorus q ↔ b₁ x = b₃ q := fun x =>
    toSurgery_eq_newTorus_iff_right hδ hβ hT x.2
  have h23 : ∀ p q, a₂ p = T.newTorus q ↔ b₂ p = b₃ q := toSurgery_eq_newTorus_iff_left hδ hβ hT
  have hflip : ∀ v v' : ℝ, flipCircle (heightCircle v) = flipCircle (heightCircle v') → v = v' :=
    fun v v' h => isOpenEmbedding_heightCircle.injective
      (by simpa only [flipCircle_flipCircle] using congrArg flipCircle h)
  have hker : ∀ u v, φ u = φ v ↔ ψ u = ψ v := by
    have ha₁ : Injective a₁ := fun x y h => Subtype.ext (tubePush_injective T abs_one
      (congrArg Subtype.val (T.isClosedEmbedding_toSurgery.injective h)))
    have ha₂ : Injective a₂ := fun p q h => Subtype.ext (hβ.injective (Knot.stereoInv_injective
      (tubePush_injective T (by norm_num)
        (congrArg Subtype.val (T.isClosedEmbedding_toSurgery.injective h)))))
    have hb₁ : Injective b₁ := fun x y h => Subtype.ext (Subtype.ext
      (congrArg Subtype.val (GluedSpace.inl_injective hseam hseam' h) :))
    have hb₂ : Injective b₂ := fun p q h => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (GluedSpace.inr_injective hseam hseam' h)
      exact Subtype.ext (Prod.ext (Subtype.ext ((isEmbedding_surfaceIncl g).injective e1))
        (hflip _ _ e2))
    have hb₃ : Injective b₃ := fun p q h => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (GluedSpace.inr_injective hseam hseam' h)
      exact Prod.ext (Subtype.ext (hδ.injective ((isEmbedding_surfaceIncl g).injective e1)))
        (sideCircle_injective e2)
    rintro (x | p | q) (x' | p' | q')
    · exact ha₁.eq_iff.trans hb₁.eq_iff.symm
    · exact h12 x p'
    · exact h13 x q'
    · exact eq_comm.trans ((h12 x' p).trans eq_comm)
    · exact ha₂.eq_iff.trans hb₂.eq_iff.symm
    · exact h23 p q'
    · exact eq_comm.trans ((h13 x' q).trans eq_comm)
    · exact eq_comm.trans ((h23 p' q).trans eq_comm)
    · exact T.isClosedEmbedding_newTorus.injective.eq_iff.trans hb₃.eq_iff.symm
  have hrange : range ψ = boundary 4 (Solution hδ β) := by
    rw [boundary_solution_eq_parts hδ hβ, Sum.elim_range, Sum.elim_range]
  have : CompactSpace T.ZeroSurgerySpace := inferInstance
  have hq : IsQuotientMap φ := hφc.isClosedMap.isQuotientMap hφc hφs
  let i : C(T.ZeroSurgerySpace, Solution hδ β) :=
    IsQuotientMap.lift (f := (⟨φ, hφc⟩ : C(_, _))) hq ⟨ψ, hψc⟩ fun u v h => (hker u v).1 h
  have hi : ∀ u, i (φ u) = ψ u := fun u =>
    DFunLike.congr_fun (IsQuotientMap.lift_comp (f := (⟨φ, hφc⟩ : C(_, _))) hq ⟨ψ, hψc⟩
      fun u v h => (hker u v).1 h) u
  have hinj : Injective i := by
    intro m m' h
    obtain ⟨u, rfl⟩ := hφs m
    obtain ⟨v, rfl⟩ := hφs m'
    rw [hi, hi] at h
    exact (hker u v).2 h
  refine ⟨i, (i.continuous.isClosedEmbedding hinj).isEmbedding, ?_, fun x h hx => ?_,
    fun c b => hi (.inr (.inr (c, b)))⟩
  · rw [← hrange, ← hφs.range_comp]
    exact congrArg range (funext hi)
  · exact hi (.inl ⟨x, hx⟩)

end TopologicalFour.SolvableAlgebraic
