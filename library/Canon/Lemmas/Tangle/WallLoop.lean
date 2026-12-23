/-
The loop around the walls of the box of a tangle, at every height.
-/
import Canon.Lemmas.Tangle.MeridianWinding
import Canon.Lemmas.Topology.SquarePath

/-!
# The loop around the walls of the box

The four vertical walls `x = 0`, `x = width`, `y = -1`, `y = 1` of the box of a tangle do not
meet the tangle.  At every height `z` of the box there is therefore a loop in the complement
that runs once around the walls: from the midpoint of the front edge at that height along the
front wall to the left wall, along the left wall to the back, along the back wall to the right
wall and back along the right and the front wall; seen from above it turns clockwise, as the
meridian loops of a string link do.  The loops at different heights are carried into one another
along the front wall, so the loop at the top is the loop at the bottom conjugated by the front
edge; and the horizontal position relative to any point of the plane `y = 0` inside the box
turns once in the negative sense along each of them.

## Main definitions and results

* `TangleB.mem_complement_of_wall`: the walls of the box lie in the complement.
* `TangleB.frontPoint`, `TangleB.frontEdge`: the midpoint of the front edge at a height, and the
  path down the front wall from the base point to the midpoint of the front edge of the bottom
  face.
* `TangleB.wallLoop`: the loop around the walls at a height.
* `TangleB.wallLoop_height_homotopic`: the loop around the walls at the top is homotopic to the
  front edge followed by the loop at the bottom and the front edge back.
* `TangleB.pathLogChange_wallLoop_of_level`,
  `TangleB.IsStringLink.pathLogChange_planePhase_wallLoop`: the change of the logarithm of the
  horizontal position along the loop around the walls is `-2 π i`.
* `TangleB.IsStringLink.pathLogChange_rectLoop_of_face`: the change of the logarithm of the
  horizontal position relative to an end point along the rectangle loop around an end point, in
  the bottom face as well as in the top face of the box of a string link.
-/

open Set unitInterval
open scoped Real

noncomputable section

namespace TangleB

variable {a c : ℕ}

/-- A point of one of the four vertical walls `x = 0`, `x = width`, `y = -1`, `y = 1` of the box
of a tangle does not lie on the tangle. -/
theorem mem_complement_of_wall (T : TangleB a c) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) T.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) T.height))
    (hb : q.1 = 0 ∨ q.1 = T.width ∨ q.2.1 = -1 ∨ q.2.1 = 1) : q ∈ T.complement := by
  have hbox : ∀ {r : ℝ × ℝ × ℝ}, r ∈ openBox T.width T.height →
      ¬ (r.1 = 0 ∨ r.1 = T.width ∨ r.2.1 = -1 ∨ r.2.1 = 1) := by
    rintro r ⟨h1, h2, h3, h4, -, -⟩ (h | h | h | h) <;> linarith
  have hend : ∀ {r : ℝ × ℝ × ℝ}, r ∈ endLines T.width T.height →
      ¬ (r.1 = 0 ∨ r.1 = T.width ∨ r.2.1 = -1 ∨ r.2.1 = 1) := by
    rintro r ⟨h1, h2, h3, -⟩ (h | h | h | h) <;> linarith
  refine ⟨hq, ?_⟩
  rintro (hm | hm)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    obtain ⟨t, ht, rfl⟩ := hi
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0] at hb
      exact hend (T.arc_zero_mem i) hb
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1] at hb
      exact hend (T.arc_one_mem i) hb
    · exact hbox (T.arc_mem_openBox i t ⟨h0, h1⟩) hb
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    obtain ⟨t, rfl⟩ := hj
    exact hbox (T.circle_mem_openBox j t) hb

/-- A segment between two points of the box of a tangle which lies in one of the four vertical
walls lies in the complement. -/
theorem segPoint_mem_complement_of_wall (T : TangleB a c) {x y : ℝ × ℝ × ℝ}
    (hx : x ∈ Icc (0 : ℝ) T.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) T.height))
    (hy : y ∈ Icc (0 : ℝ) T.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) T.height))
    (hb : (x.1 = 0 ∧ y.1 = 0) ∨ (x.1 = T.width ∧ y.1 = T.width) ∨
      (x.2.1 = -1 ∧ y.2.1 = -1) ∨ (x.2.1 = 1 ∧ y.2.1 = 1)) (t : I) :
    segPoint x y t ∈ T.complement := by
  refine T.mem_complement_of_wall (segPoint_mem_box hx hy t.2) ?_
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    change (1 - (t : ℝ)) * x.1 + t * y.1 = 0
    rw [h1, h2]
    ring
  · right; left
    change (1 - (t : ℝ)) * x.1 + t * y.1 = T.width
    rw [h1, h2]
    ring
  · right; right; left
    change (1 - (t : ℝ)) * x.2.1 + t * y.2.1 = -1
    rw [h1, h2]
    ring
  · right; right; right
    change (1 - (t : ℝ)) * x.2.1 + t * y.2.1 = 1
    rw [h1, h2]
    ring

/-- The corners of the rectangle of the walls at a height of the box, and the midpoint of its
front side, are points of the box. -/
theorem wall_mem_box (T : TangleB a c) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) T.height) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) T.width) (hy : y ∈ Icc (-1 : ℝ) 1) :
    ((x, y, z) : ℝ × ℝ × ℝ) ∈ Icc (0 : ℝ) T.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) T.height) :=
  ⟨hx, hy, hz⟩

/-- The midpoint of the front edge of the box of a tangle at the height `z`, a point of the
complement.  At the height of the box it is the base point. -/
def frontPoint (T : TangleB a c) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) T.height) : T.complement :=
  ⟨(T.width / 2, -1, z), T.mem_complement_of_wall
    (T.wall_mem_box hz ⟨by have := T.width_pos; positivity, by have := T.width_pos; linarith⟩
      ⟨le_refl _, by norm_num⟩) (Or.inr (Or.inr (Or.inl rfl)))⟩

/-- The front edge: the straight path down the front wall from the base point of the complement
of a tangle to the midpoint of the front edge of the bottom face. -/
def frontEdge (T : TangleB a c) :
    Path T.basePoint (T.frontPoint 0 ⟨le_refl _, T.height_pos.le⟩) :=
  have hw := T.width_pos
  segPath (T.width / 2, -1, T.height) (T.width / 2, -1, 0)
    (T.segPoint_mem_complement_of_wall
      (T.wall_mem_box ⟨T.height_pos.le, le_refl _⟩ ⟨by positivity, by linarith⟩
        ⟨le_refl _, by norm_num⟩)
      (T.wall_mem_box ⟨le_refl _, T.height_pos.le⟩ ⟨by positivity, by linarith⟩
        ⟨le_refl _, by norm_num⟩)
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

/-- The loop around the walls of the box of a tangle at the height `z`: from the midpoint of the
front edge at that height along the front wall to the left wall `x = 0`, along it to the back
wall `y = 1`, along the back wall to the right wall `x = width`, along it to the front wall, and
back along the front wall.  Seen from above, the loop turns clockwise. -/
def wallLoop (T : TangleB a c) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) T.height) :
    Path (T.frontPoint z hz) (T.frontPoint z hz) :=
  have hw := T.width_pos
  have hO : ((T.width / 2, -1, z) : ℝ × ℝ × ℝ) ∈
      Icc (0 : ℝ) T.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) T.height) :=
    T.wall_mem_box hz ⟨by positivity, by linarith⟩ ⟨le_refl _, by norm_num⟩
  have hA : ((0, -1, z) : ℝ × ℝ × ℝ) ∈
      Icc (0 : ℝ) T.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) T.height) :=
    T.wall_mem_box hz ⟨le_refl _, hw.le⟩ ⟨le_refl _, by norm_num⟩
  have hB : ((0, 1, z) : ℝ × ℝ × ℝ) ∈
      Icc (0 : ℝ) T.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) T.height) :=
    T.wall_mem_box hz ⟨le_refl _, hw.le⟩ ⟨by norm_num, le_refl _⟩
  have hC : ((T.width, 1, z) : ℝ × ℝ × ℝ) ∈
      Icc (0 : ℝ) T.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) T.height) :=
    T.wall_mem_box hz ⟨hw.le, le_refl _⟩ ⟨by norm_num, le_refl _⟩
  have hD : ((T.width, -1, z) : ℝ × ℝ × ℝ) ∈
      Icc (0 : ℝ) T.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) T.height) :=
    T.wall_mem_box hz ⟨hw.le, le_refl _⟩ ⟨le_refl _, by norm_num⟩
  (segPath (T.width / 2, -1, z) (0, -1, z)
      (T.segPoint_mem_complement_of_wall hO hA (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))).trans <|
    (segPath (0, -1, z) (0, 1, z)
      (T.segPoint_mem_complement_of_wall hA hB (Or.inl ⟨rfl, rfl⟩))).trans <|
    (segPath (0, 1, z) (T.width, 1, z)
      (T.segPoint_mem_complement_of_wall hB hC (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))).trans <|
    (segPath (T.width, 1, z) (T.width, -1, z)
      (T.segPoint_mem_complement_of_wall hC hD (Or.inr (Or.inl ⟨rfl, rfl⟩)))).trans
    (segPath (T.width, -1, z) (T.width / 2, -1, z)
      (T.segPoint_mem_complement_of_wall hD hO (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))

/-- The loop around the walls depends only on the height. -/
theorem wallLoop_congr (T : TangleB a c) {z z' : ℝ} (h : z = z') (hz : z ∈ Icc (0 : ℝ) T.height)
    (hz' : z' ∈ Icc (0 : ℝ) T.height) (u : I) :
    (T.wallLoop z hz u : T.complement) = T.wallLoop z' hz' u := by
  subst h
  rfl

/-- The straight paths between two points that move continuously form a jointly continuous
family. -/
theorem continuous_segPath_family {S : Set (ℝ × ℝ × ℝ)} {ι : Type*} [TopologicalSpace ι]
    {x y : ι → ℝ × ℝ × ℝ} (hx : Continuous x) (hy : Continuous y)
    (h : ∀ s, ∀ t : I, segPoint (x s) (y s) t ∈ S) :
    Continuous ↿(fun s => segPath (x s) (y s) (h s)) := by
  refine Continuous.subtype_mk (f := fun q : ι × I => segPoint (x q.1) (y q.1) q.2) ?_ _
  unfold segPoint
  fun_prop

/-- The loops around the walls at heights that vary continuously form a jointly continuous
family. -/
theorem continuous_wallLoop (T : TangleB a c) {ι : Type*} [TopologicalSpace ι] {z : ι → ℝ}
    (hz : Continuous z) (hmem : ∀ s, z s ∈ Icc (0 : ℝ) T.height) :
    Continuous ↿(fun s => T.wallLoop (z s) (hmem s)) := by
  unfold wallLoop
  refine Path.trans_continuous_family _ (continuous_segPath_family (by fun_prop) (by fun_prop) _)
    _ (Path.trans_continuous_family _
      (continuous_segPath_family (by fun_prop) (by fun_prop) _) _
      (Path.trans_continuous_family _
        (continuous_segPath_family (by fun_prop) (by fun_prop) _) _
        (Path.trans_continuous_family _
          (continuous_segPath_family (by fun_prop) (by fun_prop) _) _
          (continuous_segPath_family (by fun_prop) (by fun_prop) _))))

/-- **The loop around the walls slides down the front wall.**  The loop around the walls of the
box at the top is homotopic, in the complement of the tangle, to the path that runs down the
front edge, around the walls at the bottom, and back up the front edge. -/
theorem wallLoop_height_homotopic (T : TangleB a c) :
    (T.wallLoop T.height ⟨T.height_pos.le, le_refl _⟩).Homotopic
      (T.frontEdge.trans ((T.wallLoop 0 ⟨le_refl _, T.height_pos.le⟩).trans T.frontEdge.symm)) := by
  have hmem : ∀ s : I, (1 - (s : ℝ)) * T.height ∈ Icc (0 : ℝ) T.height := fun s =>
    ⟨mul_nonneg (by linarith [s.2.2]) T.height_pos.le,
      mul_le_of_le_one_left T.height_pos.le (by linarith [s.2.1])⟩
  let K : C(I × I, T.complement) :=
    ⟨↿(fun s : I => T.wallLoop ((1 - (s : ℝ)) * T.height) (hmem s)),
      T.continuous_wallLoop (by fun_prop) hmem⟩
  have hbase : ∀ s : I, T.frontPoint ((1 - (s : ℝ)) * T.height) (hmem s) = T.frontEdge s := by
    intro s
    apply Subtype.ext
    change ((T.width / 2, -1, (1 - (s : ℝ)) * T.height) : ℝ × ℝ × ℝ) =
      segPoint (T.width / 2, -1, T.height) (T.width / 2, -1, 0) s
    unfold segPoint
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change T.width / 2 = (1 - (s : ℝ)) * (T.width / 2) + s * (T.width / 2)
      ring
    · change (-1 : ℝ) = (1 - (s : ℝ)) * (-1) + s * (-1)
      ring
    · change (1 - (s : ℝ)) * T.height = (1 - (s : ℝ)) * T.height + s * 0
      ring
  have key := Path.Homotopic.conj_of_continuous_family K (c := T.frontEdge)
    (L₀ := T.wallLoop T.height ⟨T.height_pos.le, le_refl _⟩)
    (L₁ := T.wallLoop 0 ⟨le_refl _, T.height_pos.le⟩)
    (fun u => T.wallLoop_congr (by simp) _ _ u) (fun u => T.wallLoop_congr (by simp) _ _ u)
    (fun s => ((T.wallLoop _ (hmem s)).source).trans (hbase s))
    (fun s => ((T.wallLoop _ (hmem s)).target).trans (hbase s))
  exact key.trans (Path.Homotopic.trans_assoc _ _ _)

/-- **Winding of the loop around the walls.**  Along the loop around the walls of the box at the
height `z`, a continuous logarithm of a function which at that height is the horizontal position
relative to a point `(b, 0)` of the plane `y = 0` inside the box changes by `-2 π i`: the loop
turns once around the point, clockwise. -/
theorem pathLogChange_wallLoop_of_level (T : TangleB a c) {φ : ℝ × ℝ × ℝ → ℂ} (hφ : Continuous φ)
    {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) T.width) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) T.height)
    (hlev : ∀ q : ℝ × ℝ × ℝ, q.2.2 = z → φ q = planePhase b q) :
    Complex.pathLogChange (fun q : T.complement => φ q) (T.wallLoop z hz) =
      -(2 * π * Complex.I) := by
  have hw := T.width_pos
  have hφ' : Continuous fun q : T.complement => φ q := hφ.comp continuous_subtype_val
  -- the function has no zero on the walls at the height `z`
  have key : ∀ (x y : ℝ × ℝ × ℝ) (h : ∀ t : I, segPoint x y t ∈ T.complement),
      x.2.2 = z → y.2.2 = z → ∀ {u : ℂ}, 0 < (u * planePhase b x).re →
      0 < (u * planePhase b y).re → ∀ t : I, φ (segPath x y h t) ≠ 0 := by
    intro x y h hx hy u hux huy t
    change φ (segPoint x y t) ≠ 0
    rw [hlev _ (segPoint_height hx hy t), planePhase_segPoint]
    intro h0
    have h1 : (u * ((1 - (t : ℂ)) * planePhase b x + t * planePhase b y)).re = 0 := by
      rw [h0, mul_zero, Complex.zero_re]
    have h2 : (u * ((1 - (t : ℂ)) * planePhase b x + t * planePhase b y)).re =
        (1 - (t : ℝ)) * (u * planePhase b x).re + t * (u * planePhase b y).re := by
      have e : u * ((1 - (t : ℂ)) * planePhase b x + t * planePhase b y) =
          ((1 - (t : ℝ) : ℝ) : ℂ) * (u * planePhase b x) +
            ((t : ℝ) : ℂ) * (u * planePhase b y) := by
        push_cast
        ring
      rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rw [h2] at h1
    have ht0 := t.2.1
    have ht1 := t.2.2
    rcases eq_or_lt_of_le ht0 with h | h
    · rw [← h] at h1
      linarith
    · nlinarith [mul_pos h huy, mul_nonneg (sub_nonneg.2 ht1) hux.le]
  have hOA : (0 : ℝ) < (Complex.I * planePhase b (T.width / 2, -1, z)).re := by
    simp only [Complex.I_mul_re, planePhase_im]; norm_num
  have hA : (0 : ℝ) < (Complex.I * planePhase b (0, -1, z)).re := by
    simp only [Complex.I_mul_re, planePhase_im]; norm_num
  have hA' : (0 : ℝ) < (-1 * planePhase b (0, -1, z)).re := by
    simp only [neg_mul, one_mul, Complex.neg_re, planePhase_re]; linarith [hb.1]
  have hB : (0 : ℝ) < (-1 * planePhase b (0, 1, z)).re := by
    simp only [neg_mul, one_mul, Complex.neg_re, planePhase_re]; linarith [hb.1]
  have hB' : (0 : ℝ) < (-Complex.I * planePhase b (0, 1, z)).re := by
    simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, planePhase_im]; norm_num
  have hC : (0 : ℝ) < (-Complex.I * planePhase b (T.width, 1, z)).re := by
    simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, planePhase_im]; norm_num
  have hC' : (0 : ℝ) < (1 * planePhase b (T.width, 1, z)).re := by
    simp only [one_mul, planePhase_re]; linarith [hb.2]
  have hD : (0 : ℝ) < (1 * planePhase b (T.width, -1, z)).re := by
    simp only [one_mul, planePhase_re]; linarith [hb.2]
  have hD' : (0 : ℝ) < (Complex.I * planePhase b (T.width, -1, z)).re := by
    simp only [Complex.I_mul_re, planePhase_im]; norm_num
  unfold wallLoop
  refine (Complex.pathLogChange_trans₅_of_ne hφ' _ _ _ _ _ (key _ _ _ rfl rfl hOA hA)
    (key _ _ _ rfl rfl hA' hB) (key _ _ _ rfl rfl hB' hC) (key _ _ _ rfl rfl hC' hD)
    (key _ _ _ rfl rfl hD' hOA)).trans ?_
  change Complex.logChange (fun s : I => φ (segPoint (T.width / 2, -1, z) (0, -1, z) s)) +
    (Complex.logChange (fun s : I => φ (segPoint (0, -1, z) (0, 1, z) s)) +
    (Complex.logChange (fun s : I => φ (segPoint (0, 1, z) (T.width, 1, z) s)) +
    (Complex.logChange (fun s : I => φ (segPoint (T.width, 1, z) (T.width, -1, z) s)) +
    Complex.logChange (fun s : I => φ (segPoint (T.width, -1, z) (T.width / 2, -1, z) s))))) =
      -(2 * π * Complex.I)
  rw [logChange_segPoint_level hlev (x := (T.width / 2, -1, z)) (y := (0, -1, z)) rfl rfl hOA hA,
    logChange_segPoint_level hlev (x := (0, -1, z)) (y := (0, 1, z)) rfl rfl hA' hB,
    logChange_segPoint_level hlev (x := (0, 1, z)) (y := (T.width, 1, z)) rfl rfl hB' hC,
    logChange_segPoint_level hlev (x := (T.width, 1, z)) (y := (T.width, -1, z)) rfl rfl hC' hD,
    logChange_segPoint_level hlev (x := (T.width, -1, z)) (y := (T.width / 2, -1, z)) rfl rfl
      hD' hOA]
  exact Complex.log_sum_around _ _ _ _ _ hA hB hC hD

namespace IsStringLink

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0}

/-- Along the loop around the walls of the box of a string link, at any height, a continuous
logarithm of the horizontal position `x + i y` relative to the end point of the `l`-th string
changes by `-2 π i`, for every string `l`. -/
theorem pathLogChange_planePhase_wallLoop (hL : L.IsStringLink p) (l : Fin n) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) L.height) :
    Complex.pathLogChange (fun q : L.complement => planePhase (p l) q) (L.wallLoop z hz) =
      -(2 * π * Complex.I) :=
  L.pathLogChange_wallLoop_of_level (by unfold planePhase; fun_prop)
    (by rw [hL.1]; exact hL.point_mem l) hz fun _ _ => rfl

/-- The horizontal position relative to the end point of a string does not vanish on the part
of the bottom face or of the top face that lies in the complement of a string link. -/
theorem planePhase_ne_zero_of_mem_complement_face (hL : L.IsStringLink p) (i : Fin n)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ L.complement) (hz : q.2.2 = 0 ∨ q.2.2 = L.height) :
    planePhase (p i) q ≠ 0 := by
  rcases hz with hz | hz
  · intro h0
    have hre := planePhase_re (p i) q
    have him := planePhase_im (p i) q
    rw [h0] at hre him
    simp only [Complex.zero_re, Complex.zero_im] at hre him
    apply hq.2
    refine Or.inl (mem_iUnion.2 ⟨i, 1, ⟨zero_le_one, le_refl _⟩, ?_⟩)
    rw [(hL.2 i).2]
    ext
    · change p i = q.1
      linarith
    · change (0 : ℝ) = q.2.1
      exact him
    · change (0 : ℝ) = q.2.2
      exact hz.symm
  · exact hL.planePhase_ne_zero_of_mem_complement_top i hq hz

/-- **Winding of the rectangle loops in the two faces.**  In the bottom face or in the top face
of the box of a string link, take the loop of five segments that runs from the midpoint of the
front edge along this edge to the left of the end point of the `l`-th string, to the back on the
left of the point, to the right behind it, to the front on its right, and back along the front
edge; in the top face this is the meridian loop of the string.  Along it, a continuous logarithm
of a function that on the face is the horizontal position relative to the end point of the
`i`-th string changes by `-2 π i` if `l = i`, and does not change otherwise.  Nothing is asked
of the function off the face. -/
theorem pathLogChange_rectLoop_of_face (hL : L.IsStringLink p) {φ : ℝ × ℝ × ℝ → ℂ}
    (hφ : Continuous φ) (i l : Fin n) {z : ℝ} (hz : z = 0 ∨ z = L.height)
    (hface : ∀ q : ℝ × ℝ × ℝ, q.2.2 = z → φ q = planePhase (p i) q)
    (h₁ : ∀ t : I, segPoint (L.width / 2, -1, z) (p l - gap p l, -1, z) t ∈ L.complement)
    (h₂ : ∀ t : I, segPoint (p l - gap p l, -1, z) (p l - gap p l, 1 / 2, z) t ∈ L.complement)
    (h₃ : ∀ t : I,
      segPoint (p l - gap p l, 1 / 2, z) (p l + gap p l, 1 / 2, z) t ∈ L.complement)
    (h₄ : ∀ t : I, segPoint (p l + gap p l, 1 / 2, z) (p l + gap p l, -1, z) t ∈ L.complement)
    (h₅ : ∀ t : I, segPoint (p l + gap p l, -1, z) (L.width / 2, -1, z) t ∈ L.complement) :
    Complex.pathLogChange (fun q : L.complement => φ q)
        ((segPath _ _ h₁).trans ((segPath _ _ h₂).trans ((segPath _ _ h₃).trans
          ((segPath _ _ h₄).trans (segPath _ _ h₅))))) =
      if l = i then -(2 * π * Complex.I) else 0 := by
  have hg := gap_pos hL.point_injective hL.point_mem l
  have hφ' : Continuous fun q : L.complement => φ q := hφ.comp continuous_subtype_val
  have key : ∀ (x y : ℝ × ℝ × ℝ) (h : ∀ t : I, segPoint x y t ∈ L.complement),
      x.2.2 = z → y.2.2 = z → ∀ t : I, φ (segPath x y h t) ≠ 0 := by
    intro x y h hx hy t
    have hzt : (segPoint x y t).2.2 = z := segPoint_height hx hy t
    change φ (segPoint x y t) ≠ 0
    rw [hface _ hzt]
    exact hL.planePhase_ne_zero_of_mem_complement_face i (h t) (by rw [hzt]; exact hz)
  rw [Complex.pathLogChange_trans₅_of_ne hφ' _ _ _ _ _ (key _ _ _ rfl rfl)
    (key _ _ _ rfl rfl) (key _ _ _ rfl rfl) (key _ _ _ rfl rfl) (key _ _ _ rfl rfl)]
  change rectLogChange φ z (L.width / 2) (p l - gap p l) (p l + gap p l) = _
  by_cases hli : l = i
  · subst hli
    rw [if_pos rfl]
    exact rectLogChange_of_lt_of_lt hface (by linarith) (by linarith)
  · rw [if_neg hli]
    have hgl := gap_le p l (x := p i) (Or.inr (Or.inr ⟨i, fun h => hli h.symm, rfl⟩))
    rcases lt_or_gt_of_ne (fun h : p i = p l => hli (hL.point_injective h).symm) with hlt | hgt
    · rw [abs_of_neg (by linarith)] at hgl
      exact rectLogChange_of_lt hface (by linarith) (by linarith)
    · rw [abs_of_pos (by linarith)] at hgl
      exact rectLogChange_of_gt hface (by linarith) (by linarith)

end IsStringLink

end TangleB
