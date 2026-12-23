/-
The fundamental group of the standard handlebody, with its crossing function.
-/
import Canon.Lemmas.FundamentalGroup.FreeOfSheets
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.FundamentalGroup.PuncturedTorus.Basic
import Canon.Lemmas.Knot.BridgeArcsFree
import Canon.Manifold3.Handlebody
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Topology.Subpath

/-!
# The fundamental group of the standard handlebody

The standard handlebody `Manifold3.handlebody g` is the product of the disc with `g` holes and
the unit interval.  Cut it along the half-strips that go up from the holes: over the hole
about `k`, the points `(x + iy, s)` with `|x - k| ≤ 1 / 4` and `0 ≤ y`.  What remains
(`Manifold3.handlebodyCut`) is pushed down onto an arc below the holes and is simply connected.
The points near the half-strip over the hole about `k` (`Manifold3.handlebodyColumn`) form a
simply connected set, which is pushed radially away from the hole onto its top point, and the
columns of different holes are disjoint.  A column meets the cut handlebody in its two sides
(`Manifold3.handlebodySide`), each of which is path connected.  So
`FundamentalGroup.exists_mulEquiv_cocycle_of_sheets_univ` applies.

The resulting isomorphism with the free group comes with a crossing function on paths
(`Manifold3.IsHandleCrossing`).  It computes the class of a loop from a subdivision of the loop
into pieces inside the cut handlebody and pieces inside one column
(`Manifold3.IsHandleCrossing.map_of_crossing`).
-/

namespace Manifold3

open Set unitInterval MulOpposite

/-! ### Real coordinates -/

/-- A complex number has norm at most `R` when the sum of the squares of its coordinates is at
most `R ^ 2`. -/
theorem norm_le_iff_sq {z : ℂ} {R : ℝ} (hR : 0 ≤ R) :
    ‖z‖ ≤ R ↔ z.re ^ 2 + z.im ^ 2 ≤ R ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg z) hR, Complex.sq_norm, Complex.normSq_apply]
  simp only [sq]

/-- A complex number has norm at least `r` when the sum of the squares of its coordinates is at
least `r ^ 2`. -/
theorem le_norm_iff_sq {z : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    r ≤ ‖z‖ ↔ r ^ 2 ≤ z.re ^ 2 + z.im ^ 2 := by
  rw [← sq_le_sq₀ hr (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply]
  simp only [sq]

/-- The disc with `g` holes in real coordinates. -/
theorem mem_discWithHoles_iff (g : ℕ) (z : ℂ) :
    z ∈ discWithHoles g ↔ z.re ^ 2 + z.im ^ 2 ≤ ((g : ℝ) + 1) ^ 2 ∧
      ∀ k : ℕ, k < g → 1 / 16 ≤ (z.re - k) ^ 2 + z.im ^ 2 := by
  have h1 : ∀ k : ℕ, (1 / 4 : ℝ) ≤ ‖z - k‖ ↔ 1 / 16 ≤ (z.re - k) ^ 2 + z.im ^ 2 := fun k => by
    rw [le_norm_iff_sq (by norm_num)]
    norm_num
  show (‖z‖ ≤ g + 1 ∧ ∀ k : ℕ, k < g → 1 / 4 ≤ ‖z - k‖) ↔ _
  rw [norm_le_iff_sq (by positivity)]
  simp only [h1]

/-- The standard handlebody in real coordinates. -/
theorem mem_handlebody_iff (g : ℕ) (q : ℂ × ℝ) :
    q ∈ handlebody g ↔ q.1.re ^ 2 + q.1.im ^ 2 ≤ ((g : ℝ) + 1) ^ 2 ∧
      (∀ k : ℕ, k < g → 1 / 16 ≤ (q.1.re - k) ^ 2 + q.1.im ^ 2) ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 := by
  show q.1 ∈ discWithHoles g ∧ q.2 ∈ Icc (0 : ℝ) 1 ↔ _
  rw [mem_discWithHoles_iff, mem_Icc, and_assoc]

/-- The real part of `x + iy`. -/
theorem re_add_mul_I (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp

/-- The imaginary part of `x + iy`. -/
theorem im_add_mul_I (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp

/-- A real number at distance more than `1 / 4` from `c` has square distance more than
`1 / 16`. -/
theorem sixteenth_lt_sq_of_quarter_lt_abs {x c : ℝ} (h : 1 / 4 < |x - c|) :
    1 / 16 < (x - c) ^ 2 := by
  nlinarith [abs_nonneg (x - c), sq_abs (x - c)]

/-! ### The cut handlebody -/

/-- The standard handlebody cut along the half-strips over the holes: the points `(x + iy, s)`
of the handlebody such that, for no hole `k`, both `|x - k| ≤ 1 / 4` and `0 ≤ y`. -/
def handlebodyCut (g : ℕ) : Set (ℂ × ℝ) :=
  {q | q ∈ handlebody g ∧ ∀ k : ℕ, k < g → ¬(|q.1.re - k| ≤ 1 / 4 ∧ 0 ≤ q.1.im)}

/-- The cut handlebody lies in the handlebody. -/
theorem handlebodyCut_subset (g : ℕ) : handlebodyCut g ⊆ handlebody g := fun _ h => h.1

/-- The height over `x` of the arc of parabola below the holes that joins the two end points
`± (g + 1)` of the disc through its lowest point. -/
noncomputable def arcHeight (g : ℕ) (x : ℝ) : ℝ :=
  (((g : ℝ) + 1) ^ 2 - x ^ 2) / ((g : ℝ) + 1)

/-- The height of the arc is continuous. -/
theorem continuous_arcHeight (g : ℕ) : Continuous (arcHeight g) := by
  unfold arcHeight
  fun_prop

/-- The arc lies below the real axis. -/
theorem arcHeight_nonneg {g : ℕ} {x : ℝ} (hx : x ^ 2 ≤ ((g : ℝ) + 1) ^ 2) :
    0 ≤ arcHeight g x :=
  div_nonneg (sub_nonneg.2 hx) (by positivity)

/-- The arc lies in the disc. -/
theorem sq_add_arcHeight_sq_le {g : ℕ} {x : ℝ} (hx : x ^ 2 ≤ ((g : ℝ) + 1) ^ 2) :
    x ^ 2 + arcHeight g x ^ 2 ≤ ((g : ℝ) + 1) ^ 2 := by
  have hR : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have h0 := arcHeight_nonneg hx
  have h1 : arcHeight g x * ((g : ℝ) + 1) = ((g : ℝ) + 1) ^ 2 - x ^ 2 := by
    unfold arcHeight
    field_simp
  have h2 : arcHeight g x ≤ (g : ℝ) + 1 := by
    by_contra h
    nlinarith [sq_nonneg x, not_le.1 h]
  nlinarith

/-- Below a hole, the arc is at depth at least `1`. -/
theorem one_le_arcHeight {g k : ℕ} (hk : k < g) {x : ℝ} (hx : |x - k| ≤ 1 / 4) :
    1 ≤ arcHeight g x := by
  have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hR : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  unfold arcHeight
  rw [le_div_iff₀ hR]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ x + 1 / 4 by linarith)
    (show (0 : ℝ) ≤ (g : ℝ) - 3 / 4 - x by linarith)]

/-- A point of the cut handlebody stays in it when it is moved vertically towards the arc. -/
theorem mem_handlebodyCut_push {g : ℕ} {q : ℂ × ℝ} (hq : q ∈ handlebodyCut g) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (((q.1.re : ℝ) : ℂ) +
      (((1 - t) * q.1.im - t * arcHeight g q.1.re : ℝ) : ℂ) * Complex.I, q.2) ∈
      handlebodyCut g := by
  obtain ⟨hq1, hq2⟩ := hq
  rw [mem_handlebody_iff] at hq1
  obtain ⟨hd, hh, hs0, hs1⟩ := hq1
  obtain ⟨ht0, ht1⟩ := ht
  have hx : q.1.re ^ 2 ≤ ((g : ℝ) + 1) ^ 2 := (le_add_of_nonneg_right (sq_nonneg q.1.im)).trans hd
  have hA := arcHeight_nonneg hx
  have hB := sq_add_arcHeight_sq_le hx
  refine ⟨?_, ?_⟩
  · rw [mem_handlebody_iff]
    simp only [re_add_mul_I, im_add_mul_I]
    refine ⟨?_, ?_, hs0, hs1⟩
    · nlinarith [mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1))
        (sq_nonneg (q.1.im + arcHeight g q.1.re)), mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hd),
        mul_nonneg ht0 (sub_nonneg.2 hB)]
    · intro k hk
      by_cases hxk : |q.1.re - k| ≤ 1 / 4
      · have hy : q.1.im < 0 := by
          by_contra hy
          exact hq2 k hk ⟨hxk, not_lt.1 hy⟩
        have h1 := one_le_arcHeight hk hxk
        have hk2 := hh k hk
        rcases le_total (-q.1.im) (arcHeight g q.1.re) with hle | hle
        · have hc : -q.1.im ≤ -((1 - t) * q.1.im - t * arcHeight g q.1.re) := by nlinarith
          nlinarith
        · have hc : 1 ≤ -((1 - t) * q.1.im - t * arcHeight g q.1.re) := by nlinarith
          nlinarith [sq_nonneg (q.1.re - k)]
      · have h3 := sixteenth_lt_sq_of_quarter_lt_abs (not_le.1 hxk)
        nlinarith [sq_nonneg ((1 - t) * q.1.im - t * arcHeight g q.1.re)]
  · rintro k hk ⟨hxk, hy'⟩
    simp only [re_add_mul_I, im_add_mul_I] at hxk hy'
    have hy : q.1.im < 0 := by
      by_contra hy
      exact hq2 k hk ⟨hxk, not_lt.1 hy⟩
    have h1 := one_le_arcHeight hk hxk
    have ht' : t ≤ 0 := by
      nlinarith [mul_nonneg (sub_nonneg.2 ht1) (neg_nonneg.2 hy.le),
        mul_nonneg ht0 (sub_nonneg.2 h1)]
    have ht'' : t = 0 := le_antisymm ht' ht0
    rw [ht''] at hy'
    norm_num at hy'
    exact hy.not_ge hy'

/-- The points of the arc, at every height of the handlebody, lie in the cut handlebody. -/
theorem mem_handlebodyCut_slide (g : ℕ) {x s t : ℝ} (hx : x ^ 2 ≤ ((g : ℝ) + 1) ^ 2)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((((1 - t) * x : ℝ) : ℂ) + ((-arcHeight g ((1 - t) * x) : ℝ) : ℂ) * Complex.I,
      (1 - t) * s) ∈ handlebodyCut g := by
  obtain ⟨ht0, ht1⟩ := ht
  obtain ⟨hs0, hs1⟩ := hs
  have hx' : ((1 - t) * x) ^ 2 ≤ ((g : ℝ) + 1) ^ 2 := by
    have h1 : ((1 - t) * x) ^ 2 ≤ x ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) (sq_nonneg x),
        mul_nonneg ht0 (sq_nonneg x)]
    linarith
  have hB := sq_add_arcHeight_sq_le hx'
  refine ⟨?_, ?_⟩
  · rw [mem_handlebody_iff]
    simp only [re_add_mul_I, im_add_mul_I]
    refine ⟨by nlinarith, ?_, by nlinarith, by nlinarith⟩
    intro k hk
    by_cases hxk : |(1 - t) * x - k| ≤ 1 / 4
    · have h1 := one_le_arcHeight hk hxk
      nlinarith [sq_nonneg ((1 - t) * x - k)]
    · have h3 := sixteenth_lt_sq_of_quarter_lt_abs (not_le.1 hxk)
      nlinarith [sq_nonneg (arcHeight g ((1 - t) * x))]
  · rintro k hk ⟨hxk, hy'⟩
    simp only [re_add_mul_I, im_add_mul_I] at hxk hy'
    have h1 := one_le_arcHeight hk hxk
    linarith

/-- The cut handlebody is simply connected: it is pushed vertically onto the arc below the holes,
and the arc is then contracted to its lowest point. -/
theorem isSimplyConnected_handlebodyCut (g : ℕ) : IsSimplyConnected (handlebodyCut g) := by
  have hcont := continuous_arcHeight g
  obtain ⟨a₁, b₁, ha₁, hb₁, h₁⟩ :=
    ContinuousMap.exists_homotopic_of_forall_mem (S := handlebodyCut g)
      (F := fun p : (ℂ × ℝ) × ℝ => (((p.1.1.re : ℝ) : ℂ) +
        (((1 - p.2) * p.1.1.im - p.2 * arcHeight g p.1.1.re : ℝ) : ℂ) * Complex.I, p.1.2))
      (by fun_prop)
      (fun q hq t ht => mem_handlebodyCut_push hq ht)
  obtain ⟨a₂, b₂, ha₂, hb₂, h₂⟩ :=
    ContinuousMap.exists_homotopic_of_forall_mem (S := handlebodyCut g)
      (F := fun p : (ℂ × ℝ) × ℝ => ((((1 - p.2) * p.1.1.re : ℝ) : ℂ) +
        ((-arcHeight g ((1 - p.2) * p.1.1.re) : ℝ) : ℂ) * Complex.I, (1 - p.2) * p.1.2))
      (by fun_prop)
      (fun q hq t ht => by
        have hq1 := (mem_handlebody_iff g q).1 hq.1
        exact mem_handlebodyCut_slide g ((le_add_of_nonneg_right (sq_nonneg q.1.im)).trans hq1.1)
          ⟨hq1.2.2.1, hq1.2.2.2⟩ ht)
  have hc : (((-arcHeight g 0 : ℝ) : ℂ) * Complex.I, (0 : ℝ)) ∈ handlebodyCut g := by
    have h := mem_handlebodyCut_slide g (x := 0) (s := 0) (t := 1)
      (by nlinarith [sq_nonneg ((g : ℝ) + 1)])
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simpa using h
  have e₁ : a₁ = ContinuousMap.id _ := by
    ext x : 1
    refine Subtype.ext ?_
    rw [ha₁]
    refine Prod.ext ?_ rfl
    simp
  have e₂ : b₁ = a₂ := by
    ext x : 1
    refine Subtype.ext ?_
    rw [hb₁, ha₂]
    simp
  have e₃ : b₂ = ContinuousMap.const _ ⟨_, hc⟩ := by
    ext x : 1
    refine Subtype.ext ?_
    rw [hb₂]
    simp
  rw [e₁, e₂] at h₁
  rw [e₃] at h₂
  exact IsSimplyConnected.of_id_homotopic_const (h₁.trans h₂)

/-! ### The columns over the holes -/

/-- The column over the hole about `k`: the points `(x + iy, s)` of the standard handlebody with
`|x - k| < 1 / 2` and `-2 |x - k| < y`. -/
def handlebodyColumn (g k : ℕ) : Set (ℂ × ℝ) :=
  {q | q ∈ handlebody g ∧ |q.1.re - k| < 1 / 2 ∧ -2 * |q.1.re - k| < q.1.im}

/-- The columns lie in the handlebody. -/
theorem handlebodyColumn_subset (g k : ℕ) : handlebodyColumn g k ⊆ handlebody g :=
  fun _ h => h.1

/-- The factor by which a vector `w` is stretched to reach the circle of radius `1 / 4`; it is
`1` for the vectors outside this circle. -/
noncomputable def pushFactor (w : ℂ) : ℝ := max 1 ((1 / 4) / ‖w‖)

/-- The stretching factor is at least `1`. -/
theorem one_le_pushFactor (w : ℂ) : 1 ≤ pushFactor w := le_max_left _ _

/-- The stretched vector has norm `max ‖w‖ (1 / 4)`. -/
theorem pushFactor_mul_norm {w : ℂ} (hw : w ≠ 0) : pushFactor w * ‖w‖ = max ‖w‖ (1 / 4) := by
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  rw [pushFactor, max_mul_of_nonneg _ _ (norm_nonneg w), one_mul, div_mul_cancel₀ _ hn]

/-- The vectors outside the circle of radius `1 / 4` are not stretched. -/
theorem pushFactor_eq_one {w : ℂ} (h : 1 / 4 ≤ ‖w‖) : pushFactor w = 1 := by
  have hn : (0 : ℝ) < ‖w‖ := by linarith
  exact max_eq_left ((div_le_one hn).2 h)

/-- The stretched vector has real part at most `max |w.re| (1 / 4)` in absolute value. -/
theorem pushFactor_mul_abs_re_le {w : ℂ} (hw : w ≠ 0) :
    pushFactor w * |w.re| ≤ max |w.re| (1 / 4) := by
  have hn : (0 : ℝ) < ‖w‖ := norm_pos_iff.2 hw
  rw [pushFactor, max_mul_of_nonneg _ _ (abs_nonneg w.re), one_mul]
  refine max_le_max le_rfl ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hn]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm w) (by norm_num)

/-- The stretching factor is continuous away from the zero vector. -/
theorem continuousOn_pushFactor : ContinuousOn pushFactor {w : ℂ | w ≠ 0} := by
  unfold pushFactor
  refine (continuous_const.max continuous_id).comp_continuousOn
    (ContinuousOn.div continuousOn_const continuous_norm.continuousOn ?_)
  intro w hw
  exact norm_ne_zero_iff.2 hw

/-- A point of a column stays in it when it is moved straight towards the top point of the hole
and pushed radially out of the hole. -/
theorem mem_handlebodyColumn_push {g k : ℕ} (hk : k < g) {q : ℂ × ℝ}
    (hq : q ∈ handlebodyColumn g k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t : ℝ) : ℂ) * (q.1 - k) + ((t : ℝ) : ℂ) * (Complex.I / 4) ≠ 0 ∧
      ((k : ℂ) + ((pushFactor (((1 - t : ℝ) : ℂ) * (q.1 - k) +
        ((t : ℝ) : ℂ) * (Complex.I / 4)) : ℝ) : ℂ) *
        (((1 - t : ℝ) : ℂ) * (q.1 - k) + ((t : ℝ) : ℂ) * (Complex.I / 4)), (1 - t) * q.2) ∈
        handlebodyColumn g k := by
  obtain ⟨⟨⟨hd, hh⟩, hs0, hs1⟩, hu, hv⟩ := hq
  obtain ⟨ht0, ht1⟩ := ht
  have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set w : ℂ := ((1 - t : ℝ) : ℂ) * (q.1 - k) + ((t : ℝ) : ℂ) * (Complex.I / 4) with hwdef
  have hre : w.re = (1 - t) * (q.1.re - k) := by simp [hwdef]
  have him : w.im = (1 - t) * q.1.im + t / 4 := by
    simp [hwdef]
    ring
  have habs : |w.re| = (1 - t) * |q.1.re - k| := by
    rw [hre, abs_mul, abs_of_nonneg (sub_nonneg.2 ht1)]
  have hpos : 0 < w.im + 2 * |w.re| := by
    rw [habs, him]
    rcases ht0.eq_or_lt with rfl | ht0'
    · simp
      linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 ht1)
        (show (0 : ℝ) ≤ q.1.im + 2 * |q.1.re - k| by linarith)]
  have hw : w ≠ 0 := by
    intro h0
    rw [h0] at hpos
    simp at hpos
  have h1 := one_le_pushFactor w
  have hnorm : ‖((pushFactor w : ℝ) : ℂ) * w‖ = max ‖w‖ (1 / 4) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans h1), pushFactor_mul_norm
        hw]
  have hreabs : pushFactor w * |w.re| < 1 / 2 := by
    refine lt_of_le_of_lt (pushFactor_mul_abs_re_le hw) (max_lt ?_ (by norm_num))
    rw [habs]
    nlinarith [abs_nonneg (q.1.re - k)]
  have hre' : ((k : ℂ) + ((pushFactor w : ℝ) : ℂ) * w).re = k + pushFactor w * w.re := by simp
  have him' : ((k : ℂ) + ((pushFactor w : ℝ) : ℂ) * w).im = pushFactor w * w.im := by simp
  have hlow : -(1 / 2) < pushFactor w * w.re := by
    have := neg_abs_le w.re
    nlinarith
  have hhigh : pushFactor w * w.re < 1 / 2 := by
    have := le_abs_self w.re
    nlinarith
  refine ⟨hw, ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩⟩
  · rcases le_total (1 / 4) ‖w‖ with h4 | h4
    · rw [pushFactor_eq_one h4, Complex.ofReal_one, one_mul]
      have e : (k : ℂ) + w = ((1 - t : ℝ) : ℂ) * q.1 +
          ((t : ℝ) : ℂ) * ((k : ℂ) + Complex.I / 4) := by
        rw [hwdef]
        push_cast
        ring
      have hb : ‖(k : ℂ) + Complex.I / 4‖ ≤ (g : ℝ) + 1 := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_natCast, norm_div, Complex.norm_I]
        norm_num
        linarith
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 ht1), Real.norm_of_nonneg ht0]
      nlinarith [mul_le_mul_of_nonneg_left hd (sub_nonneg.2 ht1),
        mul_le_mul_of_nonneg_left hb ht0]
    · refine (norm_add_le _ _).trans ?_
      rw [hnorm, max_eq_right h4, Complex.norm_natCast]
      linarith
  · intro j hj
    by_cases hjk : j = k
    · subst hjk
      rw [add_sub_cancel_left, hnorm]
      exact le_max_right _ _
    · refine le_trans ?_ (Complex.abs_re_le_norm _)
      have hre'' : ((k : ℂ) + ((pushFactor w : ℝ) : ℂ) * w - j).re =
          k + pushFactor w * w.re - j := by simp
      rw [hre'']
      rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
      · have hjk' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
        exact le_trans (by linarith) (le_abs_self _)
      · have hjk' : (k : ℝ) + 1 ≤ j := by exact_mod_cast hgt
        exact le_trans (by linarith) (neg_le_abs _)
  · show 0 ≤ (1 - t) * q.2
    exact mul_nonneg (sub_nonneg.2 ht1) hs0
  · show (1 - t) * q.2 ≤ 1
    exact (mul_le_of_le_one_left hs0 (sub_le_self _ ht0)).trans hs1
  · show |((k : ℂ) + ((pushFactor w : ℝ) : ℂ) * w).re - k| < 1 / 2
    rw [hre', add_sub_cancel_left, abs_lt]
    exact ⟨hlow, hhigh⟩
  · show -2 * |((k : ℂ) + ((pushFactor w : ℝ) : ℂ) * w).re - k| <
      ((k : ℂ) + ((pushFactor w : ℝ) : ℂ) * w).im
    rw [hre', him', add_sub_cancel_left, abs_mul, abs_of_nonneg
        (zero_le_one.trans h1 : 0 ≤ pushFactor w)]
    nlinarith

/-- The top point of the hole about `k` lies in the column over this hole. -/
theorem top_mem_handlebodyColumn {g k : ℕ} (hk : k < g) :
    ((k : ℂ) + Complex.I / 4, (0 : ℝ)) ∈ handlebodyColumn g k := by
  have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_handlebody_iff]
    refine ⟨?_, fun j _ => ?_, le_rfl, zero_le_one⟩
    · simp
      nlinarith
    · simp
      nlinarith [sq_nonneg ((k : ℝ) - j)]
  · simp
  · simp

/-- The columns are simply connected: a column is pushed radially away from its hole onto the top
point of the hole. -/
theorem isSimplyConnected_handlebodyColumn {g k : ℕ} (hk : k < g) :
    IsSimplyConnected (handlebodyColumn g k) := by
  refine FundamentalGroup.PuncturedTorus.isSimplyConnected_of_deformation
    (fun p : ℝ × ℂ × ℝ => ((k : ℂ) + ((pushFactor (((1 - p.1 : ℝ) : ℂ) * (p.2.1 - k) +
      ((p.1 : ℝ) : ℂ) * (Complex.I / 4)) : ℝ) : ℂ) * (((1 - p.1 : ℝ) : ℂ) * (p.2.1 - k) +
      ((p.1 : ℝ) : ℂ) * (Complex.I / 4)), (1 - p.1) * p.2.2)) ?_ ?_ ?_
    (top_mem_handlebodyColumn hk) ?_
  · have hG : Continuous fun p : ℝ × ℂ × ℝ =>
        ((1 - p.1 : ℝ) : ℂ) * (p.2.1 - k) + ((p.1 : ℝ) : ℂ) * (Complex.I / 4) := by fun_prop
    have hpf : ContinuousOn (fun p : ℝ × ℂ × ℝ => pushFactor (((1 - p.1 : ℝ) : ℂ) * (p.2.1 - k) +
        ((p.1 : ℝ) : ℂ) * (Complex.I / 4))) (Icc (0 : ℝ) 1 ×ˢ handlebodyColumn g k) :=
      continuousOn_pushFactor.comp hG.continuousOn
        fun p hp => (mem_handlebodyColumn_push hk hp.2 hp.1).1
    refine ContinuousOn.prodMk (continuousOn_const.add
      ((Complex.continuous_ofReal.comp_continuousOn hpf).mul hG.continuousOn)) ?_
    exact (by fun_prop : Continuous fun p : ℝ × ℂ × ℝ => (1 - p.1) * p.2.2).continuousOn
  · intro t ht q hq
    exact (mem_handlebodyColumn_push hk hq ht).2
  · intro q hq
    have h4 : (1 / 4 : ℝ) ≤ ‖q.1 - k‖ := hq.1.1.2 k hk
    refine Prod.ext ?_ (by simp)
    simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero]
    rw [pushFactor_eq_one h4]
    simp
  · intro q hq
    refine Prod.ext ?_ (by simp)
    simp only [sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul]
    rw [pushFactor_eq_one (by simp [Complex.norm_I])]
    simp

/-- Two holes whose columns share a point are equal. -/
theorem eq_of_mem_handlebodyColumn {g i j : ℕ} {q : ℂ × ℝ} (hi : q ∈ handlebodyColumn g i)
    (hj : q ∈ handlebodyColumn g j) : i = j := by
  have h1 := abs_lt.1 hi.2.1
  have h2 := abs_lt.1 hj.2.1
  have h3 : |((i : ℤ) : ℝ) - ((j : ℤ) : ℝ)| < 1 := by
    rw [abs_lt]
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [← Int.cast_sub, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h3
  omega

/-- A real number at distance less than `1 / 2` from a natural number `k` is at distance more
than `1 / 2` from every other natural number. -/
theorem half_lt_abs_sub_natCast {j k : ℕ} (hjk : j ≠ k) {x : ℝ} (hx : |x - k| < 1 / 2) :
    1 / 2 < |x - j| := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
  · have hjk' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · have hjk' : (k : ℝ) + 1 ≤ j := by exact_mod_cast hgt
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

/-! ### The two sides of a column -/

/-- The side of sign `ε` of the column over the hole about `k`: the points `(x + iy, s)` of the
column that lie in the cut handlebody and have `0 < ε (x - k)`.  The sign `1` gives the right
side and the sign `-1` the left side. -/
def handlebodySide (g k : ℕ) (ε : ℝ) : Set (ℂ × ℝ) :=
  {q | q ∈ handlebodyColumn g k ∧ q ∈ handlebodyCut g ∧ 0 < ε * (q.1.re - k)}

/-- A column meets the cut handlebody in its two sides. -/
theorem handlebodyColumn_inter_handlebodyCut {g k : ℕ} (hk : k < g) :
    handlebodyColumn g k ∩ handlebodyCut g = handlebodySide g k 1 ∪ handlebodySide g k (-1) := by
  ext q
  constructor
  · rintro ⟨hc, hy⟩
    rcases lt_trichotomy q.1.re (k : ℝ) with h | h | h
    · exact Or.inr ⟨hc, hy, by linarith⟩
    · exfalso
      refine hy.2 k hk ⟨by simp [h], ?_⟩
      have := hc.2.2
      rw [h] at this
      simp at this
      exact this.le
    · exact Or.inl ⟨hc, hy, by linarith⟩
  · rintro (h | h)
    · exact ⟨h.1, h.2.1⟩
    · exact ⟨h.1, h.2.1⟩

/-- The two sides of a column are disjoint. -/
theorem disjoint_handlebodySide (g k : ℕ) :
    Disjoint (handlebodySide g k 1) (handlebodySide g k (-1)) :=
  disjoint_left.2 fun q h1 h2 => by
    have a := h1.2.2
    have b := h2.2.2
    linarith

/-- The coordinates of a point of a side of a column. -/
theorem handlebodySide_coords {g k : ℕ} (hk : k < g) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {q : ℂ × ℝ}
    (hq : q ∈ handlebodySide g k ε) :
    0 < ε * (q.1.re - k) ∧ ε * (q.1.re - k) < 1 / 2 ∧ -2 * (ε * (q.1.re - k)) < q.1.im ∧
      (ε * (q.1.re - k) ≤ 1 / 4 → q.1.im < 0) ∧
      q.1.re ^ 2 + q.1.im ^ 2 ≤ ((g : ℝ) + 1) ^ 2 ∧
      1 / 16 ≤ (ε * (q.1.re - k)) ^ 2 + q.1.im ^ 2 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 := by
  obtain ⟨⟨hh, hu, hv⟩, hcut, hpos⟩ := hq
  have habs : |q.1.re - k| = ε * (q.1.re - k) := by
    rcases hε with rfl | rfl
    · rw [one_mul] at hpos ⊢
      exact abs_of_pos hpos
    · rw [neg_one_mul] at hpos ⊢
      exact abs_of_neg (by linarith)
  have hsq : (ε * (q.1.re - k)) ^ 2 = (q.1.re - k) ^ 2 := by
    rcases hε with rfl | rfl <;> ring
  rw [mem_handlebody_iff] at hh
  refine ⟨hpos, habs ▸ hu, habs ▸ hv, fun h4 => ?_, hh.1, ?_, hh.2.2.1, hh.2.2.2⟩
  · by_contra hy
    exact hcut.2 k hk ⟨habs ▸ h4, not_lt.1 hy⟩
  · rw [hsq]
    exact hh.2.1 k hk

/-- A point with the coordinates of a point of a side of a column lies in this side. -/
theorem mem_handlebodySide_of {g k : ℕ} (hk : k < g) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {q : ℂ × ℝ}
    (hu0 : 0 < ε * (q.1.re - k)) (hu1 : ε * (q.1.re - k) < 1 / 2)
    (hv : -2 * (ε * (q.1.re - k)) < q.1.im) (hcut : ε * (q.1.re - k) ≤ 1 / 4 → q.1.im < 0)
    (hdisc : q.1.re ^ 2 + q.1.im ^ 2 ≤ ((g : ℝ) + 1) ^ 2)
    (hhole : 1 / 16 ≤ (ε * (q.1.re - k)) ^ 2 + q.1.im ^ 2) (hs0 : 0 ≤ q.2) (hs1 : q.2 ≤ 1) :
    q ∈ handlebodySide g k ε := by
  have habs : |q.1.re - k| = ε * (q.1.re - k) := by
    rcases hε with rfl | rfl
    · rw [one_mul] at hu0 ⊢
      exact abs_of_pos hu0
    · rw [neg_one_mul] at hu0 ⊢
      exact abs_of_neg (by linarith)
  have hsq : (ε * (q.1.re - k)) ^ 2 = (q.1.re - k) ^ 2 := by
    rcases hε with rfl | rfl <;> ring
  have hx : |q.1.re - k| < 1 / 2 := habs ▸ hu1
  have hh : q ∈ handlebody g := by
    rw [mem_handlebody_iff]
    refine ⟨hdisc, fun j hj => ?_, hs0, hs1⟩
    by_cases hjk : j = k
    · subst hjk
      rw [← hsq]
      exact hhole
    · have h1 := half_lt_abs_sub_natCast hjk hx
      nlinarith [abs_nonneg (q.1.re - j), sq_abs (q.1.re - j), sq_nonneg q.1.im]
  refine ⟨⟨hh, hx, habs ▸ hv⟩, ⟨hh, fun j hj => ?_⟩, hu0⟩
  rintro ⟨h4, hy⟩
  by_cases hjk : j = k
  · subst hjk
    exact absurd (hcut (habs ▸ h4)) (not_lt.2 hy)
  · have h1 := half_lt_abs_sub_natCast hjk hx
    linarith

/-- A point `x + iy` with `0 < ε (x - k) < 1 / 2` and `|y| ≤ 1` lies in the disc of radius
`g + 1`. -/
theorem sq_add_sq_le_of_abs_le_one {g k : ℕ} (hk : k < g) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {x y : ℝ} (hu0 : 0 < ε * (x - k)) (hu1 : ε * (x - k) < 1 / 2) (hy : |y| ≤ 1) :
    x ^ 2 + y ^ 2 ≤ ((g : ℝ) + 1) ^ 2 := by
  have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  have hx1 : -(1 / 2) < x := by rcases hε with rfl | rfl <;> linarith
  have hx2 : x < (g : ℝ) - 1 / 2 := by rcases hε with rfl | rfl <;> linarith
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ x + 1 / 2 by linarith)
    (show (0 : ℝ) ≤ (g : ℝ) - 1 / 2 - x from sub_nonneg.2 hx2.le)]

/-- The middle point of a side of a column, at the height of the centre of the hole. -/
theorem middle_mem_handlebodySide {g k : ℕ} (hk : k < g) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ((((k : ℝ) + ε * (3 / 8) : ℝ) : ℂ), (0 : ℝ)) ∈ handlebodySide g k ε := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hu : ε * ((k : ℝ) + ε * (3 / 8) - k) = 3 / 8 := by
    have : ε * ((k : ℝ) + ε * (3 / 8) - k) = (ε * ε) * (3 / 8) := by ring
    rw [this, hε2, one_mul]
  refine mem_handlebodySide_of hk hε ?_ ?_ ?_ ?_ ?_ ?_ le_rfl zero_le_one
  · simp only [Complex.ofReal_re]
    rw [hu]
    norm_num
  · simp only [Complex.ofReal_re]
    rw [hu]
    norm_num
  · simp only [Complex.ofReal_re, Complex.ofReal_im]
    rw [hu]
    norm_num
  · simp only [Complex.ofReal_re, Complex.ofReal_im]
    rw [hu]
    norm_num
  · simp only [Complex.ofReal_re, Complex.ofReal_im]
    refine sq_add_sq_le_of_abs_le_one hk hε (y := 0) ?_ ?_ (by norm_num)
    · rw [hu]
      norm_num
    · rw [hu]
      norm_num
  · simp only [Complex.ofReal_re, Complex.ofReal_im]
    rw [hu]
    norm_num

/-- A point of a side of a column at distance more than `1 / 4` from the axis of the column is
joined to the middle point inside the side: first vertically to the height of the centre of the
hole, then horizontally. -/
theorem joinedIn_handlebodySide_of_quarter_lt {g k : ℕ} (hk : k < g) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) {q : ℂ × ℝ} (hq : q ∈ handlebodySide g k ε)
    (h4 : 1 / 4 < ε * (q.1.re - k)) :
    JoinedIn (handlebodySide g k ε) q ((((k : ℝ) + ε * (3 / 8) : ℝ) : ℂ), (0 : ℝ)) := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨hu0, hu1, hv, -, hdisc, hhole, hs0, hs1⟩ := handlebodySide_coords hk hε hq
  have step1 : JoinedIn (handlebodySide g k ε) q (((q.1.re : ℝ) : ℂ), (0 : ℝ)) := by
    refine JoinedIn.of_segment_subset ?_
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have hre : (a • q + b • (((q.1.re : ℝ) : ℂ), (0 : ℝ))).1.re = q.1.re := by
      simp only [Prod.fst_add, Prod.smul_fst, Complex.add_re, Complex.smul_re,
        Complex.ofReal_re, smul_eq_mul]
      rw [← add_mul, hab, one_mul]
    have him : (a • q + b • (((q.1.re : ℝ) : ℂ), (0 : ℝ))).1.im = a * q.1.im := by
      simp only [Prod.fst_add, Prod.smul_fst, Complex.add_im, Complex.smul_im,
        Complex.ofReal_im, smul_eq_mul, mul_zero, add_zero]
    have hsnd : (a • q + b • (((q.1.re : ℝ) : ℂ), (0 : ℝ))).2 = a * q.2 := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
    have ha1 : a ≤ 1 := (le_add_of_nonneg_right hb).trans_eq hab
    refine mem_handlebodySide_of hk hε ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hre]
      exact hu0
    · rw [hre]
      exact hu1
    · rw [hre, him]
      rcases le_or_gt 0 q.1.im with h | h
      · exact (mul_neg_of_neg_of_pos (by norm_num) hu0).trans_le (mul_nonneg ha h)
      · nlinarith [mul_nonneg hb (neg_nonneg.2 h.le)]
    · rw [hre]
      intro h
      linarith
    · rw [hre, him]
      have h : (a * q.1.im) ^ 2 ≤ q.1.im ^ 2 := by
        have e : q.1.im ^ 2 - (a * q.1.im) ^ 2 = (1 - a) * (1 + a) * q.1.im ^ 2 := by ring
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ha1)
            (add_nonneg zero_le_one ha : (0 : ℝ) ≤ 1 + a))
          (sq_nonneg q.1.im)]
      exact (add_le_add le_rfl h).trans hdisc
    · rw [hre, him]
      nlinarith [sq_nonneg (a * q.1.im)]
    · rw [hsnd]
      exact mul_nonneg ha hs0
    · rw [hsnd]
      nlinarith
  have step2 : JoinedIn (handlebodySide g k ε) (((q.1.re : ℝ) : ℂ), (0 : ℝ))
      ((((k : ℝ) + ε * (3 / 8) : ℝ) : ℂ), (0 : ℝ)) := by
    refine JoinedIn.of_segment_subset ?_
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have hre : (a • (((q.1.re : ℝ) : ℂ), (0 : ℝ)) +
        b • ((((k : ℝ) + ε * (3 / 8) : ℝ) : ℂ), (0 : ℝ))).1.re =
        a * q.1.re + b * ((k : ℝ) + ε * (3 / 8)) := by
      simp only [Prod.fst_add, Prod.smul_fst, Complex.add_re, Complex.smul_re,
        Complex.ofReal_re, smul_eq_mul]
    have him : (a • (((q.1.re : ℝ) : ℂ), (0 : ℝ)) +
        b • ((((k : ℝ) + ε * (3 / 8) : ℝ) : ℂ), (0 : ℝ))).1.im = 0 := by
      simp only [Prod.fst_add, Prod.smul_fst, Complex.add_im, Complex.smul_im,
        Complex.ofReal_im, smul_eq_mul, mul_zero, add_zero]
    have hsnd : (a • (((q.1.re : ℝ) : ℂ), (0 : ℝ)) +
        b • ((((k : ℝ) + ε * (3 / 8) : ℝ) : ℂ), (0 : ℝ))).2 = 0 := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
    have hu : ε * (a * q.1.re + b * ((k : ℝ) + ε * (3 / 8)) - k) =
        a * (ε * (q.1.re - k)) + b * (3 / 8) := by
      calc ε * (a * q.1.re + b * ((k : ℝ) + ε * (3 / 8)) - k)
          = a * (ε * (q.1.re - k)) + (ε * ε) * (b * (3 / 8)) + ε * k * (a + b - 1) := by ring
        _ = a * (ε * (q.1.re - k)) + b * (3 / 8) := by
          rw [hε2, hab]
          ring
    have hlo : 1 / 4 < a * (ε * (q.1.re - k)) + b * (3 / 8) := by nlinarith
    have hhi : a * (ε * (q.1.re - k)) + b * (3 / 8) < 1 / 2 := by nlinarith
    refine mem_handlebodySide_of hk hε ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hre, hu]
      exact lt_of_le_of_lt (by norm_num) hlo
    · rw [hre, hu]
      exact hhi
    · rw [hre, him, hu]
      linarith
    · rw [hre, hu]
      intro h
      linarith
    · rw [him]
      refine sq_add_sq_le_of_abs_le_one hk hε (y := 0) ?_ ?_ (by norm_num)
      · rw [hre, hu]
        exact lt_of_le_of_lt (by norm_num) hlo
      · rw [hre, hu]
        exact hhi
    · rw [hre, him, hu]
      nlinarith
    · rw [hsnd]
    · rw [hsnd]
      exact zero_le_one
  exact step1.trans step2

/-- The sides of the columns are path connected. -/
theorem isPathConnected_handlebodySide {g k : ℕ} (hk : k < g) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    IsPathConnected (handlebodySide g k ε) := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨_, middle_mem_handlebodySide hk hε, fun {q} hq => JoinedIn.symm ?_⟩
  obtain ⟨hu0, hu1, hv, hcut, hdisc, hhole, hs0, hs1⟩ := handlebodySide_coords hk hε hq
  rcases lt_or_ge (1 / 4) (ε * (q.1.re - k)) with h4 | h4
  · exact joinedIn_handlebodySide_of_quarter_lt hk hε hq h4
  · have hy := hcut h4
    have hu : ε * ((k : ℝ) + ε * (3 / 8) - k) = 3 / 8 := by
      have : ε * ((k : ℝ) + ε * (3 / 8) - k) = (ε * ε) * (3 / 8) := by ring
      rw [this, hε2, one_mul]
    have hq₂ : ((((k : ℝ) + ε * (3 / 8) : ℝ) : ℂ) + ((q.1.im : ℝ) : ℂ) * Complex.I, q.2) ∈
        handlebodySide g k ε := by
      refine mem_handlebodySide_of hk hε ?_ ?_ ?_ ?_ ?_ ?_ hs0 hs1
      · simp only [re_add_mul_I]
        rw [hu]
        norm_num
      · simp only [re_add_mul_I]
        rw [hu]
        norm_num
      · simp only [re_add_mul_I, im_add_mul_I]
        rw [hu]
        linarith
      · simp only [im_add_mul_I]
        exact fun _ => hy
      · simp only [re_add_mul_I, im_add_mul_I]
        refine sq_add_sq_le_of_abs_le_one hk hε ?_ ?_ (abs_le.2 ⟨by linarith, by linarith⟩)
        · rw [hu]
          norm_num
        · rw [hu]
          norm_num
      · simp only [re_add_mul_I, im_add_mul_I]
        rw [hu]
        nlinarith [sq_nonneg q.1.im]
    have step : JoinedIn (handlebodySide g k ε) q
        ((((k : ℝ) + ε * (3 / 8) : ℝ) : ℂ) + ((q.1.im : ℝ) : ℂ) * Complex.I, q.2) := by
      refine JoinedIn.of_segment_subset ?_
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      have hre : (a • q + b • ((((k : ℝ) + ε * (3 / 8) : ℝ) : ℂ) +
          ((q.1.im : ℝ) : ℂ) * Complex.I, q.2)).1.re =
          a * q.1.re + b * ((k : ℝ) + ε * (3 / 8)) := by
        simp only [Prod.fst_add, Prod.smul_fst, Complex.add_re, Complex.smul_re, smul_eq_mul,
          Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, sub_zero, add_zero]
      have him : (a • q + b • ((((k : ℝ) + ε * (3 / 8) : ℝ) : ℂ) +
          ((q.1.im : ℝ) : ℂ) * Complex.I, q.2)).1.im = q.1.im := by
        simp only [Prod.fst_add, Prod.smul_fst, Complex.add_im, Complex.smul_im, smul_eq_mul,
          Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, zero_add, add_zero]
        rw [← add_mul, hab, one_mul]
      have hsnd : (a • q + b • ((((k : ℝ) + ε * (3 / 8) : ℝ) : ℂ) +
          ((q.1.im : ℝ) : ℂ) * Complex.I, q.2)).2 = q.2 := by
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [← add_mul, hab, one_mul]
      have hu' : ε * (a * q.1.re + b * ((k : ℝ) + ε * (3 / 8)) - k) =
          a * (ε * (q.1.re - k)) + b * (3 / 8) := by
        calc ε * (a * q.1.re + b * ((k : ℝ) + ε * (3 / 8)) - k)
            = a * (ε * (q.1.re - k)) + (ε * ε) * (b * (3 / 8)) + ε * k * (a + b - 1) := by
              ring
          _ = a * (ε * (q.1.re - k)) + b * (3 / 8) := by
            rw [hε2, hab]
            ring
      have hlo : ε * (q.1.re - k) ≤ a * (ε * (q.1.re - k)) + b * (3 / 8) := by nlinarith
      have hhi : a * (ε * (q.1.re - k)) + b * (3 / 8) < 1 / 2 := by nlinarith
      refine mem_handlebodySide_of hk hε ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hre, hu']
        exact hu0.trans_le hlo
      · rw [hre, hu']
        exact hhi
      · rw [hre, him, hu']
        linarith
      · rw [him]
        exact fun _ => hy
      · rw [him]
        refine sq_add_sq_le_of_abs_le_one hk hε ?_ ?_ (abs_le.2 ⟨by linarith, hy.le.trans
            zero_le_one⟩)
        · rw [hre, hu']
          exact hu0.trans_le hlo
        · rw [hre, hu']
          exact hhi
      · rw [hre, him, hu']
        nlinarith
      · rw [hsnd]
        exact hs0
      · rw [hsnd]
        exact hs1
    refine step.trans (joinedIn_handlebodySide_of_quarter_lt hk hε hq₂ ?_)
    simp only [re_add_mul_I]
    rw [hu]
    norm_num

/-! ### The crossing function -/

/-- The base point `(-i/2, 0)` lies in the cut handlebody. -/
theorem base_mem_handlebodyCut (g : ℕ) :
    ((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)) ∈ handlebodyCut g := by
  refine ⟨?_, fun k _ h => ?_⟩
  · rw [mem_handlebody_iff]
    refine ⟨?_, fun k _ => ?_, le_rfl, zero_le_one⟩
    · norm_num
      nlinarith [Nat.cast_nonneg (α := ℝ) g]
    · norm_num
      nlinarith [sq_nonneg (k : ℝ)]
  · have h2 : (0 : ℝ) ≤ -(1 / 2) := h.2
    exact h.2.not_gt (neg_lt_zero.2 (by norm_num))

/-- The base point `(-i/2, 0)` lies in the standard handlebody. -/
theorem base_mem_handlebody (g : ℕ) : ((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)) ∈ handlebody g :=
  handlebodyCut_subset g (base_mem_handlebodyCut g)

/-- The cut handlebody is open in the handlebody. -/
theorem isOpen_preimage_handlebodyCut (g : ℕ) :
    IsOpen ((Subtype.val : handlebody g → ℂ × ℝ) ⁻¹' handlebodyCut g) := by
  have hU : IsOpen {q : ℂ × ℝ | ∀ k : ℕ, k < g → ¬(|q.1.re - k| ≤ 1 / 4 ∧ 0 ≤ q.1.im)} := by
    have e : {q : ℂ × ℝ | ∀ k : ℕ, k < g → ¬(|q.1.re - k| ≤ 1 / 4 ∧ 0 ≤ q.1.im)} =
        ⋂ k ∈ Finset.range g, {q : ℂ × ℝ | |q.1.re - k| ≤ 1 / 4 ∧ 0 ≤ q.1.im}ᶜ := by
      ext q
      simp
    rw [e]
    refine isOpen_biInter_finset fun k _ => isOpen_compl_iff.2 ?_
    exact (isClosed_le (f := fun q : ℂ × ℝ => |q.1.re - k|) (g := fun _ => (1 / 4 : ℝ))
      (by fun_prop) continuous_const).inter
      (isClosed_le (f := fun _ : ℂ × ℝ => (0 : ℝ)) (g := fun q => q.1.im) continuous_const
        (by fun_prop))
  convert hU.preimage continuous_subtype_val using 1
  ext q
  exact ⟨fun h => h.2, fun h => ⟨q.2, h⟩⟩

/-- The columns are open in the handlebody. -/
theorem isOpen_preimage_handlebodyColumn (g k : ℕ) :
    IsOpen ((Subtype.val : handlebody g → ℂ × ℝ) ⁻¹' handlebodyColumn g k) := by
  have hU : IsOpen {q : ℂ × ℝ | |q.1.re - k| < 1 / 2 ∧ -2 * |q.1.re - k| < q.1.im} :=
    (isOpen_lt (f := fun q : ℂ × ℝ => |q.1.re - k|) (g := fun _ => (1 / 2 : ℝ))
      (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun q : ℂ × ℝ => -2 * |q.1.re - k|) (g := fun q => q.1.im)
        (by fun_prop) (by fun_prop))
  convert hU.preimage continuous_subtype_val using 1
  ext q
  exact ⟨fun h => h.2, fun h => ⟨q.2, h⟩⟩

/-- The sides of the columns are open in the handlebody. -/
theorem isOpen_preimage_handlebodySide (g k : ℕ) (ε : ℝ) :
    IsOpen ((Subtype.val : handlebody g → ℂ × ℝ) ⁻¹' handlebodySide g k ε) := by
  have e : (Subtype.val : handlebody g → ℂ × ℝ) ⁻¹' handlebodySide g k ε =
      (Subtype.val ⁻¹' handlebodyColumn g k ∩ Subtype.val ⁻¹' handlebodyCut g) ∩
        Subtype.val ⁻¹' {q : ℂ × ℝ | 0 < ε * (q.1.re - k)} := by
    ext q
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [e]
  exact ((isOpen_preimage_handlebodyColumn g k).inter (isOpen_preimage_handlebodyCut g)).inter
    ((isOpen_lt (f := fun _ : ℂ × ℝ => (0 : ℝ)) (g := fun q => ε * (q.1.re - k))
      continuous_const (by fun_prop)).preimage continuous_subtype_val)

/-- The cut handlebody and the columns over the holes cover the handlebody. -/
theorem handlebodyCut_union_handlebodyColumn (g : ℕ) :
    ((Subtype.val : handlebody g → ℂ × ℝ) ⁻¹' handlebodyCut g) ∪
      ⋃ i : Fin g, (Subtype.val : handlebody g → ℂ × ℝ) ⁻¹' handlebodyColumn g i = univ := by
  refine eq_univ_of_forall fun q => ?_
  by_cases hc : ∃ k : ℕ, k < g ∧ |q.1.1.re - k| ≤ 1 / 4 ∧ 0 ≤ q.1.1.im
  · obtain ⟨k, hk, h1, h2⟩ := hc
    refine Or.inr (mem_iUnion.2 ⟨⟨k, hk⟩, q.2, lt_of_le_of_lt h1 (by norm_num), ?_⟩)
    have hh := ((mem_handlebody_iff g q.1).1 q.2).2.1 k hk
    show -2 * |q.1.1.re - k| < q.1.1.im
    by_contra hlt
    have h3 : q.1.1.im ≤ -2 * |q.1.1.re - k| := not_lt.1 hlt
    have h4 := abs_nonneg (q.1.1.re - k)
    have h5 : q.1.1.im = 0 := by linarith
    have h6 : |q.1.1.re - k| = 0 := by linarith
    rw [abs_eq_zero] at h6
    rw [h5, h6] at hh
    norm_num at hh
  · exact Or.inl ⟨q.2, fun k hk h => hc ⟨k, hk, h⟩⟩

/-- A simply connected subset of a set `W` is simply connected as a subset of the space `W`. -/
theorem isSimplyConnected_preimage_val_of_subset {X : Type*} [TopologicalSpace X] {W S : Set X}
    (hS : S ⊆ W) (h : IsSimplyConnected S) :
    IsSimplyConnected ((Subtype.val : W → X) ⁻¹' S) := by
  rw [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 hS]
  exact h

/-- A path connected subset of a set `W` is path connected as a subset of the space `W`. -/
theorem isPathConnected_preimage_val_of_subset {X : Type*} [TopologicalSpace X] {W S : Set X}
    (hS : S ⊆ W) (h : IsPathConnected S) :
    IsPathConnected ((Subtype.val : W → X) ⁻¹' S) := by
  rw [Topology.IsEmbedding.subtypeVal.isInducing.isPathConnected_iff,
    Subtype.image_preimage_coe, inter_eq_right.2 hS]
  exact h

/-- A crossing function of the standard handlebody of genus `g`: an isomorphism `ψ` from its
fundamental group at the base point `(-i/2, 0)` to the free group on `g` generators, together
with a function `Ψ` on its paths, with values in the opposite group, that is multiplicative on
composable paths, invariant under homotopy, equal to `1` on the paths that avoid the half-strips
going up from the holes, equal to the generator `i` on the paths that stay in the column over
the hole about `i` and go from its right side to its left side, equal to the inverse of this
generator on those that go from the left side to the right side, and that computes `ψ` on
loops. -/
structure IsHandleCrossing (g : ℕ)
    (ψ : FundamentalGroup (handlebody g)
      ⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩ ≃* FreeGroup (Fin g))
    (Ψ : ∀ a b : handlebody g, Path a b → (FreeGroup (Fin g))ᵐᵒᵖ) : Prop where
  /-- The crossing function is multiplicative on composable paths. -/
  map_trans : ∀ {a b c : handlebody g} (p : Path a b) (q : Path b c),
    Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q
  /-- The crossing function is invariant under homotopy. -/
  map_homotopic : ∀ {a b : handlebody g} (p q : Path a b), p.Homotopic q → Ψ _ _ p = Ψ _ _ q
  /-- The crossing function is `1` on the paths inside the cut handlebody. -/
  map_cut : ∀ {a b : handlebody g} (p : Path a b),
    (∀ t, (p t : ℂ × ℝ) ∈ handlebodyCut g) → Ψ _ _ p = 1
  /-- The crossing function is the generator `i` on the paths inside the column over the hole
  about `i` that go from its right side to its left side. -/
  map_leftward : ∀ (i : Fin g) {a b : handlebody g} (p : Path a b),
    (∀ t, (p t : ℂ × ℝ) ∈ handlebodyColumn g i) → (a : ℂ × ℝ) ∈ handlebodySide g i 1 →
    (b : ℂ × ℝ) ∈ handlebodySide g i (-1) → Ψ _ _ p = op (FreeGroup.of i)
  /-- The crossing function is the inverse of the generator `i` on the paths inside the column
  over the hole about `i` that go from its left side to its right side. -/
  map_rightward : ∀ (i : Fin g) {a b : handlebody g} (p : Path a b),
    (∀ t, (p t : ℂ × ℝ) ∈ handlebodyColumn g i) → (a : ℂ × ℝ) ∈ handlebodySide g i (-1) →
    (b : ℂ × ℝ) ∈ handlebodySide g i 1 → Ψ _ _ p = op (FreeGroup.of i)⁻¹
  /-- The crossing function computes the isomorphism on loops. -/
  map_loop : ∀ l : Path (⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩ : handlebody g)
      ⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩,
    ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = (Ψ _ _ l).unop

/-- **The fundamental group of the standard handlebody is free on its holes, with its crossing
function.**  The standard handlebody of genus `g` has a crossing function: an isomorphism from
its fundamental group at the base point `(-i/2, 0)` to the free group on `g` generators,
together with a function on its paths that computes this isomorphism on the loops that are cut
into pieces inside the cut handlebody or inside one column. -/
theorem exists_isHandleCrossing (g : ℕ) :
    ∃ (ψ : FundamentalGroup (handlebody g)
          ⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩ ≃* FreeGroup (Fin g))
      (Ψ : ∀ a b : handlebody g, Path a b → (FreeGroup (Fin g))ᵐᵒᵖ),
      IsHandleCrossing g ψ Ψ := by
  have hdisj : ∀ i j : Fin g, i ≠ j →
      Disjoint ((Subtype.val : handlebody g → ℂ × ℝ) ⁻¹' handlebodyColumn g i)
        (Subtype.val ⁻¹' handlebodyColumn g j) := fun i j hij =>
    disjoint_left.2 fun q hi hj => hij (Fin.ext (eq_of_mem_handlebodyColumn hi hj))
  have hSpuniq : ∀ (i j : Fin g) (x : handlebody g),
      x ∈ (Subtype.val : handlebody g → ℂ × ℝ) ⁻¹' handlebodySide g i (-1) →
      x ∈ (Subtype.val : handlebody g → ℂ × ℝ) ⁻¹' handlebodySide g j (-1) → i = j :=
    fun i j x hi hj => Fin.ext (eq_of_mem_handlebodyColumn hi.1 hj.1)
  obtain ⟨ψ, Ψ, h2, h3, hY, hO, hψ, -⟩ :=
    FundamentalGroup.exists_mulEquiv_cocycle_of_sheets_univ
      (Y₀ := (Subtype.val : handlebody g → ℂ × ℝ) ⁻¹' handlebodyCut g)
      (O := fun i : Fin g => (Subtype.val : handlebody g → ℂ × ℝ) ⁻¹' handlebodyColumn g i)
      (Sm := fun i : Fin g => (Subtype.val : handlebody g → ℂ × ℝ) ⁻¹' handlebodySide g i 1)
      (Sp := fun i : Fin g => (Subtype.val : handlebody g → ℂ × ℝ) ⁻¹' handlebodySide g i (-1))
      (isOpen_preimage_handlebodyCut g) (fun i => isOpen_preimage_handlebodyColumn g i)
      (handlebodyCut_union_handlebodyColumn g)
      (isSimplyConnected_preimage_val_of_subset (handlebodyCut_subset g)
        (isSimplyConnected_handlebodyCut g))
      (fun i => isSimplyConnected_preimage_val_of_subset (handlebodyColumn_subset g i)
        (isSimplyConnected_handlebodyColumn i.2))
      hdisj (fun i => isOpen_preimage_handlebodySide g i 1)
      (fun i => isOpen_preimage_handlebodySide g i (-1))
      (fun i => by
        rw [← preimage_inter, handlebodyColumn_inter_handlebodyCut i.2, preimage_union])
      (fun i => (disjoint_handlebodySide g i).preimage _)
      (fun i => isPathConnected_preimage_val_of_subset
        (fun q hq => handlebodyColumn_subset g i hq.1)
        (isPathConnected_handlebodySide i.2 (Or.inl rfl)))
      (fun i => isPathConnected_preimage_val_of_subset
        (fun q hq => handlebodyColumn_subset g i hq.1)
        (isPathConnected_handlebodySide i.2 (Or.inr rfl)))
      (y₀ := ⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩)
      (base_mem_handlebodyCut g)
  have hleft : ∀ {i : Fin g} {x : handlebody g}, (x : ℂ × ℝ) ∈ handlebodySide g i (-1) →
      FundamentalGroup.sideValue
        (fun i : Fin g => (Subtype.val : handlebody g → ℂ × ℝ) ⁻¹' handlebodySide g i (-1)) x =
        FreeGroup.of i := fun {i x} hx => FundamentalGroup.sideValue_of_mem hSpuniq hx
  have hright : ∀ {i : Fin g} {x : handlebody g}, (x : ℂ × ℝ) ∈ handlebodySide g i 1 →
      FundamentalGroup.sideValue
        (fun i : Fin g => (Subtype.val : handlebody g → ℂ × ℝ) ⁻¹' handlebodySide g i (-1)) x =
        1 := fun {i x} hx => FundamentalGroup.sideValue_of_forall_notMem fun j hj => by
    have hij : i = j := Fin.ext (eq_of_mem_handlebodyColumn hx.1 hj.1)
    subst hij
    exact (disjoint_handlebodySide g i).le_bot ⟨hx, hj⟩
  refine ⟨ψ, Ψ, ⟨h2, h3, fun p hp => hY p hp, fun i a b p hp ha hb => ?_,
    fun i a b p hp ha hb => ?_, hψ⟩⟩
  · rw [hO i p hp, hleft hb, hright ha, inv_one, mul_one]
  · rw [hO i p hp, hleft ha, hright hb, one_mul]

end Manifold3
