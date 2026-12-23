/-
A closed surface made of a torus with two holes and a tube between them, with a chain of four
curves on it.
-/
import Canon.Lemmas.Surface.CrossOnce
import Canon.Lemmas.Topology.TorusChain.Genus
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.TorusDisjointCurves
import Canon.Surface.RegularNeighbourhood
import Canon.Topology.DeformationRetract
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A torus with two holes and a tube

The torus has the two angles `x, y ∈ [-π, π]`.  Two round holes of radius `1/2` about
`(π/2, 0)` and `(-π/2, 0)` are removed, and the tube, half of a torus of revolution about the
`y`-axis, joins their rims above the torus.  The circles `x = π`, `y = π` and `x = 0` are the first
three curves of a chain; the fourth runs from hole to hole along `y = 0` and back over the tube.
The torus with two holes deformation retracts onto the first three curves, along the rays from
the centres of the holes.

## Main results

* `Surface.ChainModel.isOfType_sheet`: the torus with two holes has type `(1, 2, 0)`.
* `Surface.ChainModel.isDeformationRetract_sheet`: the retraction onto the three curves.
* `Surface.ChainModel.crossOnce_rimR_four` and the other crossings.
* `Surface.ChainModel.isPlanarAt_of_mem_sheet`: near the sheet, its two rims included, the surface
  is homeomorphic to open sets of the plane.
* `Surface.ChainModel.isRegularNeighbourhood_sheet`: the sheet is a regular neighbourhood of
  the first three curves, bounded by the two rims; it meets the fourth in an arc.
-/

open Set Real Topology StandardSurface.TorusChain.Genus

noncomputable section

namespace Surface.ChainModel

/-- The absolute value of the angle of a point of the circle. -/
def absArg (z : Circle) : ℝ := |Complex.arg (z : ℂ)|

/-- The absolute value of the angle is continuous. -/
theorem continuous_absArg : Continuous absArg := by
  have h : absArg = fun z => Real.sqrt (StandardSurface.distSqOne (z, 1)) := by
    funext z
    simp [absArg, StandardSurface.distSqOne, Real.sqrt_sq_eq_abs]
  rw [h]
  exact (StandardSurface.TorusChain.Topo.continuous_distSqOne.comp
    (continuous_id.prodMk continuous_const)).sqrt

/-- The absolute angle is not negative. -/
theorem absArg_nonneg (z : Circle) : 0 ≤ absArg z := abs_nonneg _

/-- The absolute angle of `exp t` for `|t| ≤ π`. -/
theorem absArg_exp {t : ℝ} (h : |t| ≤ π) : absArg (Circle.exp t) = |t| := by
  rcases eq_or_lt_of_le (neg_le_of_abs_le h) with e | e
  · have h1 : Circle.exp t = Circle.exp π := by
      rw [← e, Circle.exp_eq_exp]
      exact ⟨-1, by push_cast; ring⟩
    rw [absArg, h1, Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl, ← e, abs_neg]
  · rw [absArg, Circle.arg_exp e ((le_abs_self t).trans h)]

/-- A point of absolute angle `0` is `1`. -/
theorem absArg_eq_zero {z : Circle} : absArg z = 0 ↔ z = 1 := by
  constructor
  · intro h
    rw [← Circle.exp_arg z, abs_eq_zero.1 h, Circle.exp_zero]
  · rintro rfl
    simp [absArg]

/-- A point of absolute angle `π` is `-1`. -/
theorem absArg_eq_pi {z : Circle} : absArg z = π ↔ z = Circle.exp π := by
  constructor
  · intro h
    rw [← Circle.exp_arg z]
    rcases abs_choice (Complex.arg (z : ℂ)) with e | e <;> rw [absArg, e] at h
    · rw [h]
    · rw [show Complex.arg (z : ℂ) = -π by linarith, Circle.exp_eq_exp]
      exact ⟨-1, by push_cast; ring⟩
  · rintro rfl
    rw [absArg_exp (abs_of_pos Real.pi_pos).le, abs_of_pos Real.pi_pos]

/-- The squared distance from the nearer centre of a hole. -/
def dist2 (p : Circle × Circle) : ℝ := (absArg p.1 - π / 2) ^ 2 + absArg p.2 ^ 2

/-- The squared distance from the nearer centre is continuous. -/
theorem continuous_dist2 : Continuous dist2 :=
  (((continuous_absArg.comp continuous_fst).sub continuous_const).pow 2).add
    ((continuous_absArg.comp continuous_snd).pow 2)

/-- The torus with two holes. -/
def base : Set (Circle × Circle) := {p | 1 / 4 ≤ dist2 p}

/-- The centre of one of the two holes. -/
def centre (s : ℝ) : Circle × Circle := (Circle.exp (s * (π / 2)), 1)

/-- The squared distance from a centre, for angles off by less than a turn and a half. -/
theorem distSqTo_centre {s : ℝ} (hs : s = 1 ∨ s = -1) (p : Circle × Circle) :
    distSqTo (centre s) p = (absArg p.1 - π / 2) ^ 2 + absArg p.2 ^ 2 ∧
        0 ≤ s * Complex.arg (p.1 : ℂ) ∨
      1 ≤ distSqTo (centre s) p ∧ s * Complex.arg (p.1 : ℂ) < 0 := by
  have hπ := Real.pi_gt_three
  set x := Complex.arg (p.1 : ℂ) with hx
  have hx1 : -π < x := Complex.neg_pi_lt_arg _
  have hx2 : x ≤ π := Complex.arg_le_pi _
  have hd : distSqTo (centre s) p =
      absArg ((Circle.exp (s * (π / 2)))⁻¹ * p.1) ^ 2 + absArg p.2 ^ 2 := by
    simp [distSqTo, StandardSurface.distSqOne, centre, absArg, sq_abs]
  have hp : (Circle.exp (s * (π / 2)))⁻¹ * p.1 = Circle.exp (x - s * (π / 2)) := by
    conv_lhs => rw [← Circle.exp_arg p.1]
    rw [← hx, ← Circle.exp_neg, ← Circle.exp_add]
    ring_nf
  rcases le_or_gt 0 (s * x) with h | h
  · refine Or.inl ⟨?_, h⟩
    rw [hd, hp, absArg_exp, sq_abs, add_left_inj]
    · rcases hs with rfl | rfl
      · rw [absArg, ← hx, abs_of_nonneg (by linarith)]; ring
      · rw [absArg, ← hx, abs_of_nonpos (by linarith)]; ring
    · rcases hs with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  · refine Or.inr ⟨?_, h⟩
    rw [hd, hp]
    have : π / 2 ≤ absArg (Circle.exp (x - s * (π / 2))) := by
      rcases hs with rfl | rfl
      · rcases le_or_gt (-π) (x - 1 * (π / 2)) with h' | h'
        · rw [absArg_exp (abs_le.2 ⟨h', by linarith⟩), abs_of_nonpos (by linarith)]; linarith
        · rw [show Circle.exp (x - 1 * (π / 2)) = Circle.exp (x - 1 * (π / 2) + 2 * π) from
              (Circle.exp_add_two_pi _).symm,
            absArg_exp (abs_le.2 ⟨by linarith, by linarith⟩), abs_of_nonneg (by linarith)]
          linarith
      · rcases le_or_gt (x - -1 * (π / 2)) π with h' | h'
        · rw [absArg_exp (abs_le.2 ⟨by linarith, h'⟩), abs_of_nonneg (by linarith)]; linarith
        · rw [show Circle.exp (x - -1 * (π / 2)) = Circle.exp (x - -1 * (π / 2) - 2 * π) from
              (Circle.exp_sub_two_pi _).symm,
            absArg_exp (abs_le.2 ⟨by linarith, by linarith⟩), abs_of_nonpos (by linarith)]
          linarith
    nlinarith [sq_nonneg (absArg p.2)]

/-- The torus with two holes is the torus without two discs of radius `1/2`. -/
theorem base_eq : base = {p | ∀ j, 1 / 4 ≤ distSqTo (![centre 1, centre (-1)] j) p} := by
  ext p
  simp only [base, dist2, mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rcases distSqTo_centre (Or.inl rfl) p with ⟨e, h⟩ | ⟨e, h⟩ <;>
    rcases distSqTo_centre (Or.inr rfl) p with ⟨e', h'⟩ | ⟨e', h'⟩
  · rw [e, e', and_self]
  · rw [e]; exact ⟨fun h => ⟨h, by linarith⟩, fun h => h.1⟩
  · rw [e']; exact ⟨fun h => ⟨by linarith, h⟩, fun h => h.2⟩
  · linarith

/-- The torus with two holes has type `(1, 2, 0)`. -/
theorem isOfType_base : IsOfType base 1 2 0 := by
  rw [base_eq]
  refine isOfType_compl_discs _ fun i j hij p hi hj => ?_
  have key : ∀ p, distSqTo (centre 1) p < 1 → distSqTo (centre (-1)) p < 1 → False := by
    intro p h1 h2
    rcases distSqTo_centre (Or.inl rfl) p with ⟨e, ha⟩ | ⟨e, ha⟩ <;>
      rcases distSqTo_centre (Or.inr rfl) p with ⟨e', hb⟩ | ⟨e', hb⟩
    · have h0 : absArg p.1 = 0 := abs_eq_zero.2 (by linarith)
      rw [e, h0] at h1
      nlinarith [Real.pi_gt_three, sq_nonneg (absArg p.2)]
    all_goals linarith
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | exact key p (by simpa using hi) (by simpa using hj)
      | exact key p (by simpa using hj) (by simpa using hi)

/-! ### The surface -/

/-- The tube between the rims of the holes. -/
def tube : Set (Circle × Circle × ℝ) :=
  {q | 0 ≤ q.2.2 ∧ (√(absArg q.1 ^ 2 + q.2.2 ^ 2) - π / 2) ^ 2 + absArg q.2.1 ^ 2 = 1 / 4}

/-- The surface: the torus with two holes at height `0` and the tube. -/
def carrier : Set (Circle × Circle × ℝ) :=
  {q | (q.2.2 = 0 ∧ (q.1, q.2.1) ∈ base) ∨ q ∈ tube}

/-- The height of a point. -/
def height (q : carrier) : ℝ := q.1.2.2

/-- The point of the torus below a point. -/
def below (q : carrier) : Circle × Circle := (q.1.1, q.1.2.1)

/-- The height is continuous. -/
theorem continuous_height : Continuous height := by unfold height; fun_prop

/-- The projection to the torus is continuous. -/
theorem continuous_below : Continuous below := by unfold below; fun_prop

/-- The torus with two holes inside the surface. -/
def sheet : Set carrier := {q | height q = 0}

/-- A point at height `0` lies over the torus with two holes. -/
theorem below_mem_base {q : carrier} (h : q ∈ sheet) : below q ∈ base := by
  rcases q.2 with ⟨-, hb⟩ | ⟨-, ht⟩
  · exact hb
  · have h0 : q.1.2.2 = 0 := h
    rw [h0, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (absArg_nonneg _)] at ht
    show 1 / 4 ≤ dist2 (below q)
    rw [dist2]
    exact ht.ge

/-- A point of the torus with two holes, in the surface. -/
def lift (p : base) : carrier := ⟨(p.1.1, p.1.2, 0), Or.inl ⟨rfl, p.2⟩⟩

/-- The torus with two holes and the sheet are homeomorphic. -/
def sheetHomeo : base ≃ₜ sheet where
  toFun p := ⟨lift p, rfl⟩
  invFun q := ⟨below q.1, below_mem_base q.2⟩
  left_inv _ := rfl
  right_inv q := Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl q.2.symm)))
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop
  continuous_invFun := (continuous_below.comp continuous_subtype_val).subtype_mk _

/-- The sheet has type `(1, 2, 0)`. -/
theorem isOfType_sheet : IsOfType sheet 1 2 0 :=
  isOfType_base.of_homeomorph sheetHomeo

/-- The base is compact. -/
theorem isCompact_base : IsCompact base :=
  (isClosed_le continuous_const continuous_dist2).isCompact

/-- The sheet is compact. -/
theorem isCompact_sheet : IsCompact sheet := by
  have := isCompact_iff_compactSpace.1 isCompact_base
  have h := isCompact_range (continuous_subtype_val.comp sheetHomeo.continuous)
  rwa [Set.range_comp, sheetHomeo.surjective.range_eq, image_univ, Subtype.range_coe] at h

/-- The tube is closed in the surface. -/
theorem isClosed_tube : IsClosed {q : carrier | q.1 ∈ tube} := by
  have := continuous_absArg
  refine IsClosed.preimage continuous_subtype_val ?_
  rw [tube, ofPred_and]
  refine (isClosed_le ?_ ?_).inter (isClosed_eq ?_ ?_)
  all_goals fun_prop

/-- The points of the rims are those of the sheet on the tube. -/
theorem mem_tube_iff {q : carrier} (h : q ∈ sheet) :
    q.1 ∈ tube ↔ dist2 (below q) = 1 / 4 := by
  have h0 : q.1.2.2 = 0 := h
  constructor
  · rintro ⟨-, ht⟩
    rw [h0, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (absArg_nonneg _)] at ht
    exact ht
  · intro ht
    refine ⟨h0.ge, ?_⟩
    rw [h0, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (absArg_nonneg _)]
    exact ht

/-- Points off the tube lie in the sheet. -/
theorem mem_sheet_of_notMem_tube {q : carrier} (h : q.1 ∉ tube) : q ∈ sheet := by
  rcases q.2 with ⟨h0, -⟩ | ht
  exacts [h0, absurd ht h]

/-- A point of the surface with given angles. -/
theorem mem_carrier_exp {x y h : ℝ} (hy : |y| ≤ π) (hh : 0 ≤ h) (hx : |x| ≤ π)
    (e : (√(x ^ 2 + h ^ 2) - π / 2) ^ 2 + y ^ 2 = 1 / 4) :
    (Circle.exp x, Circle.exp y, h) ∈ tube :=
  ⟨hh, by simpa [absArg_exp hx, absArg_exp hy, sq_abs] using e⟩

/-- The interior of the sheet consists of its points off the tube. -/
theorem interior_sheet : interior sheet = sheet \ {q | q.1 ∈ tube} := by
  refine subset_antisymm ?_ ?_
  · intro q hq
    refine ⟨interior_subset hq, fun ht => ?_⟩
    have hs : q ∈ sheet := interior_subset hq
    have hd := (mem_tube_iff hs).1 ht
    set a := absArg q.1.1 with ha
    have ha0 : 0 < a := by
      rcases (absArg_nonneg q.1.1).lt_or_eq with h | h
      · exact h
      · have : dist2 (below q) = (0 - π / 2) ^ 2 + absArg q.1.2.1 ^ 2 := by
          rw [dist2, below, h]
        nlinarith [Real.pi_gt_three, sq_nonneg (absArg q.1.2.1)]
    set x := Complex.arg (q.1.1 : ℂ) with hx
    have hax : |x| = a := rfl
    -- the meridian of the tube through the point, rotated by the angle `t`
    have hmem : ∀ t : ℝ, (Circle.exp (x * Real.cos t), q.1.2.1, a * |Real.sin t|) ∈ tube := by
      intro t
      refine ⟨by positivity, ?_⟩
      have hle : |x * Real.cos t| ≤ π := by
        rw [abs_mul]
        exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one t))
          (Complex.abs_arg_le_pi _)
      rw [absArg_exp hle]
      have : |x * Real.cos t| ^ 2 + (a * |Real.sin t|) ^ 2 = a ^ 2 := by
        rw [sq_abs, mul_pow, mul_pow, sq_abs, ← hax, sq_abs]
        nlinarith [Real.sin_sq_add_cos_sq t]
      rw [this, Real.sqrt_sq ha0.le]
      exact hd
    let γ : ℝ → carrier := fun t => ⟨_, Or.inr (hmem t)⟩
    have hγ : Continuous γ := by
      refine Continuous.subtype_mk ?_ _
      fun_prop
    have hγ0 : γ 0 = q := by
      refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl ?_))
      · show Circle.exp (x * Real.cos 0) = q.1.1
        rw [Real.cos_zero, mul_one, hx, Circle.exp_arg]
      · simpa [γ] using (show q.1.2.2 = 0 from hs).symm
    have hopen := (isOpen_interior (s := sheet)).preimage hγ
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (hopen.mem_nhds (show (0 : ℝ) ∈ γ ⁻¹' interior sheet by simpa [hγ0] using hq))
    have hm : min (ε / 2) 1 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hε) one_pos)]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have h0 : a * |Real.sin (min (ε / 2) 1)| = 0 :=
      (interior_subset (hball hm) : γ (min (ε / 2) 1) ∈ sheet)
    have hsin : 0 < Real.sin (min (ε / 2) 1) := Real.sin_pos_of_pos_of_lt_pi
      (lt_min (half_pos hε) one_pos) ((min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three]))
    exact (mul_pos ha0 (abs_pos.2 hsin.ne')).ne' h0
  · exact interior_maximal (fun q hq => hq.1) (by
      have : sheet \ {q | q.1 ∈ tube} = {q : carrier | q.1 ∈ tube}ᶜ := by
        ext q
        exact ⟨fun h => h.2, fun h => ⟨mem_sheet_of_notMem_tube h, h⟩⟩
      rw [this]
      exact isClosed_tube.isOpen_compl)

/-- The sheet is the closure of its interior. -/
theorem closure_interior_sheet : closure (interior sheet) = sheet := by
  refine subset_antisymm (closure_minimal interior_subset
    (isClosed_eq continuous_height continuous_const)) fun q hq => ?_
  rw [interior_sheet]
  by_cases ht : q.1 ∈ tube
  swap
  · exact subset_closure ⟨hq, ht⟩
  have hd : (absArg q.1.1 - π / 2) ^ 2 + absArg q.1.2.1 ^ 2 = 1 / 4 := (mem_tube_iff hq).1 ht
  set x := Complex.arg (q.1.1 : ℂ) with hx
  set y := Complex.arg (q.1.2.1 : ℂ) with hy
  set c := if 0 ≤ x then π / 2 else -(π / 2) with hc
  have hxc : (x - c) ^ 2 + y ^ 2 = 1 / 4 := by
    rw [absArg, absArg, sq_abs] at hd
    rw [hc]
    split_ifs with h
    · rwa [abs_of_nonneg h] at hd
    · rw [abs_of_neg (not_le.1 h)] at hd
      linarith
  have hπ := Real.pi_gt_three
  have hxb : |x - c| ≤ 1 / 2 := by nlinarith [sq_abs (x - c), abs_nonneg (x - c), sq_nonneg y]
  have hyb : |y| ≤ 1 / 2 := by nlinarith [sq_abs y, abs_nonneg y, sq_nonneg (x - c)]
  -- points further out along the ray from the centre
  have hout : ∀ e ∈ Ioo (0 : ℝ) 1,
      (1 / 4 : ℝ) < dist2 (Circle.exp (c + (1 + e) * (x - c)), Circle.exp ((1 + e) * y)) := by
    intro e he
    rw [abs_le] at hxb hyb
    have h1 : |c + (1 + e) * (x - c)| =
        π / 2 + (if 0 ≤ x then 1 else -1) * ((1 + e) * (x - c)) := by
      rw [hc] at hxb ⊢
      split_ifs with h
      · rw [if_pos h] at hxb
        rw [abs_of_nonneg (by nlinarith [he.1, he.2]), one_mul]
      · rw [if_neg h] at hxb
        rw [abs_of_nonpos (by nlinarith [he.1, he.2])]
        ring
    have h2 : |c + (1 + e) * (x - c)| ≤ π := by
      rw [h1]
      split_ifs <;> nlinarith [he.1, he.2]
    have h3 : |(1 + e) * y| ≤ π := by
      rw [abs_le]
      constructor <;> nlinarith [he.1, he.2]
    rw [dist2, absArg_exp h2, absArg_exp h3, h1, sq_abs]
    split_ifs <;> nlinarith [he.1, he.2, hxc, mul_pos he.1 (add_pos he.1 two_pos)]
  let f : ℝ → Circle × Circle × ℝ :=
    fun e => (Circle.exp (c + (1 + e) * (x - c)), Circle.exp ((1 + e) * y), 0)
  have hf : Continuous f := by fun_prop
  have hf0 : f 0 = q.1 := by
    refine Prod.ext ?_ (Prod.ext ?_ (show q.1.2.2 = 0 from hq).symm) <;> simp [f, hx, hy]
  rw [closure_subtype]
  have hmem : f 0 ∈ closure (f '' Ioo 0 1) :=
    image_closure_subset_closure_image hf ⟨0, by rw [closure_Ioo zero_ne_one]; simp, rfl⟩
  rw [hf0] at hmem
  refine closure_mono ?_ hmem
  rintro _ ⟨e, he, rfl⟩
  let w : carrier := ⟨f e, Or.inl ⟨rfl, (hout e he).le⟩⟩
  have hw : w ∈ sheet := show w.1.2.2 = 0 from rfl
  exact ⟨w, ⟨hw, fun h => (hout e he).ne' ((mem_tube_iff hw).1 h)⟩, rfl⟩

/-! ### Retraction onto the three curves -/

/-- The set of the three circles `x = π`, `y = π` and `x = 0`. -/
def grid : Set (Circle × Circle) :=
  {p | p.1 = Circle.exp π ∨ p.2 = Circle.exp π ∨ p.1 = 1}

/-- The rectangle norm about the nearer centre. -/
def gauge (v : ℝ × ℝ) : ℝ := max (|(|v.1| - π / 2)| / (π / 2)) (|v.2| / π)

/-- The factor that stretches the rays. -/
def stretchBy (t : ℝ) (v : ℝ × ℝ) : ℝ := (1 - t) + t / gauge v

/-- The motion along the rays, on angles. -/
def push (t : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (if 0 ≤ v.1 then π / 2 + stretchBy t v * (v.1 - π / 2)
    else -(π / 2) + stretchBy t v * (v.1 + π / 2), stretchBy t v * v.2)

/-- The angles of the points of the torus with two holes. -/
def rect : Set (ℝ × ℝ) :=
  {v | |v.1| ≤ π ∧ |v.2| ≤ π ∧ 1 / 4 ≤ (|v.1| - π / 2) ^ 2 + v.2 ^ 2}

/-- The rectangle norm is positive and at most one. -/
theorem gauge_mem {v : ℝ × ℝ} (h : v ∈ rect) : 0 < gauge v ∧ gauge v ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hπ := Real.pi_pos
  refine ⟨?_, max_le ?_ ?_⟩
  · by_contra hle
    obtain ⟨ha, hb⟩ := max_le_iff.1 (not_lt.1 hle)
    rw [div_le_iff₀ (by positivity), zero_mul] at ha hb
    have ha' := abs_nonpos_iff.1 ha
    have hb' := abs_nonpos_iff.1 hb
    rw [ha', hb'] at h3
    norm_num at h3
  · rw [div_le_one (by positivity), abs_le]
    constructor <;> linarith [abs_nonneg v.1]
  · rwa [div_le_one hπ]

/-- On the sides of the rectangles nothing moves. -/
theorem push_eq_self {t : ℝ} {v : ℝ × ℝ} (h : gauge v = 1) : push t v = v := by
  have : stretchBy t v = 1 := by rw [stretchBy, h, div_one]; ring
  refine Prod.ext ?_ ?_
  · simp only [push, this]
    split_ifs <;> ring
  · simp [push, this]

/-- A point on a side has rectangle norm one. -/
theorem gauge_eq_one_iff {v : ℝ × ℝ} (h : v ∈ rect) :
    gauge v = 1 ↔ |v.1| = 0 ∨ |v.1| = π ∨ |v.2| = π := by
  obtain ⟨h1, h2, -⟩ := h
  have hπ := Real.pi_pos
  constructor
  · intro hg
    rcases max_choice (|(|v.1| - π / 2)| / (π / 2)) (|v.2| / π) with e | e <;>
      rw [gauge, e, div_eq_one_iff_eq (by positivity)] at hg
    · rcases abs_choice (|v.1| - π / 2) with f | f <;> rw [f] at hg
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr hg)
  · intro hv
    refine le_antisymm (max_le ?_ ((div_le_one hπ).2 h2)) ?_
    · rw [div_le_one (by positivity), abs_le]
      constructor <;> linarith [abs_nonneg v.1]
    · rcases hv with e | e | e
      · refine le_trans ?_ (le_max_left _ _)
        rw [e, zero_sub, abs_neg, abs_of_pos (by positivity), div_self (by positivity)]
      · refine le_trans ?_ (le_max_left _ _)
        rw [e, show π - π / 2 = π / 2 by ring, abs_of_pos (by positivity),
          div_self (by positivity)]
      · refine le_trans ?_ (le_max_right _ _)
        rw [e, div_self hπ.ne']

/-- The pushed point stays in its rectangle. -/
theorem push_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v : ℝ × ℝ} (h : v ∈ rect) :
    push t v ∈ rect ∧ (t = 1 → gauge (push t v) = 1) := by
  obtain ⟨hg0, hg1⟩ := gauge_mem h
  obtain ⟨h1, h2, h3⟩ := h
  have hπ := Real.pi_pos
  have hs1 : 1 ≤ stretchBy t v := by
    rw [stretchBy]
    have : t ≤ t / gauge v := by rw [le_div_iff₀ hg0]; nlinarith [ht.1]
    linarith
  have hsg : stretchBy t v * gauge v ≤ 1 := by
    rw [stretchBy, add_mul, div_mul_cancel₀ _ hg0.ne']
    nlinarith [ht.1, ht.2]
  have hgx : |(|v.1| - π / 2)| ≤ gauge v * (π / 2) :=
    (div_le_iff₀ (by positivity)).1 (le_max_left _ _)
  have hgy : |v.2| ≤ gauge v * π := (div_le_iff₀ hπ).1 (le_max_right _ _)
  have hb : stretchBy t v * |(|v.1| - π / 2)| ≤ π / 2 := by nlinarith
  have hx : |(push t v).1| = π / 2 + stretchBy t v * (|v.1| - π / 2) := by
    have hb' : -(π / 2) ≤ stretchBy t v * (|v.1| - π / 2) := by
      nlinarith [neg_abs_le (|v.1| - π / 2)]
    simp only [push]
    split_ifs with h0
    · rw [abs_of_nonneg h0] at hb' ⊢
      exact abs_of_nonneg (by linarith)
    · rw [abs_of_neg (not_le.1 h0)] at hb' ⊢
      rw [abs_of_nonpos (by nlinarith)]
      ring
  have hy : |(push t v).2| = stretchBy t v * |v.2| := by
    rw [push, abs_mul, abs_of_nonneg (show 0 ≤ stretchBy t v by linarith)]
  refine ⟨⟨?_, ?_, ?_⟩, fun e => ?_⟩
  · rw [hx]
    nlinarith [le_abs_self (|v.1| - π / 2)]
  · rw [hy]
    nlinarith
  · rw [hx, ← sq_abs (push t v).2, hy, add_sub_cancel_left, mul_pow, mul_pow, sq_abs]
    have hsq : 1 ≤ stretchBy t v ^ 2 := by nlinarith
    nlinarith [sq_nonneg (|v.1| - π / 2), sq_nonneg v.2]
  · have hs : stretchBy t v = 1 / gauge v := by rw [stretchBy, e]; ring
    rw [gauge, hx, hy, add_sub_cancel_left, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ stretchBy t v),
      mul_div_assoc, mul_div_assoc, ← mul_max_of_nonneg _ _ (by linarith : 0 ≤ stretchBy t v)]
    show stretchBy t v * gauge v = 1
    rw [hs, one_div_mul_cancel hg0.ne']

/-- The motion is continuous on the rectangles. -/
theorem continuous_push : Continuous fun p : unitInterval × rect => push p.1 p.2.1 := by
  have hg : Continuous fun p : unitInterval × rect => gauge p.2.1 := by unfold gauge; fun_prop
  have hs : Continuous fun p : unitInterval × rect => stretchBy p.1 p.2.1 := by
    unfold stretchBy
    exact Continuous.add (by fun_prop)
      (Continuous.div (by fun_prop) hg fun p => (gauge_mem p.2.2).1.ne')
  refine Continuous.prodMk ?_ (hs.mul (by fun_prop))
  refine continuous_if_le continuous_const (by fun_prop) (by fun_prop) (by fun_prop) fun p hp => ?_
  have : gauge p.2.1 = 1 := (gauge_eq_one_iff p.2.2).2 (Or.inl (by rw [← hp, abs_zero]))
  rw [stretchBy, this, ← hp]
  ring

/-- The angles of a point. -/
def anglesOf (p : base) : rect :=
  ⟨(Complex.arg (p.1.1 : ℂ), Complex.arg (p.1.2 : ℂ)),
    Complex.abs_arg_le_pi _, Complex.abs_arg_le_pi _, by
      have h : 1 / 4 ≤ dist2 p.1 := p.2
      simpa [dist2, absArg, sq_abs] using h⟩

/-- The point with given angles. -/
def pointOf (v : rect) : base :=
  ⟨(Circle.exp v.1.1, Circle.exp v.1.2), by
    show 1 / 4 ≤ dist2 _
    rw [dist2, absArg_exp v.2.1, absArg_exp v.2.2.1, sq_abs v.1.2]
    exact v.2.2.2⟩

/-- The motion on the torus with two holes. -/
def motion (p : unitInterval × base) : base :=
  pointOf ⟨push p.1 (anglesOf p.2).1, (push_mem p.1.2 (anglesOf p.2).2).1⟩

/-- The motion is continuous. -/
theorem continuous_motion : Continuous motion := by
  have hK : IsCompact rect := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · rw [show rect = {v : ℝ × ℝ | |v.1| ≤ π} ∩ ({v | |v.2| ≤ π} ∩
        {v | 1 / 4 ≤ (|v.1| - π / 2) ^ 2 + v.2 ^ 2}) from rfl]
      exact (isClosed_le (by fun_prop) continuous_const).inter
        ((isClosed_le (by fun_prop) continuous_const).inter
          (isClosed_le continuous_const (by fun_prop)))
    · exact (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := π)).subset fun v hv => by
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
        exact max_le hv.1 hv.2.1
  have := isCompact_iff_compactSpace.1 hK
  let q : unitInterval × rect → unitInterval × base := fun p => (p.1, pointOf p.2)
  have hp : Continuous pointOf := by unfold pointOf; fun_prop
  have hq : IsQuotientMap q := by
    refine IsClosedMap.isQuotientMap (Continuous.isClosedMap (by fun_prop)) (by fun_prop) ?_
    rintro ⟨t, p⟩
    exact ⟨(t, anglesOf p),
      Prod.ext rfl (Subtype.ext (Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)))⟩
  rw [hq.continuous_iff]
  have key : motion ∘ q = fun p => pointOf ⟨push p.1 p.2.1, (push_mem p.1.2 p.2.2).1⟩ := by
    funext p
    by_cases hv : (anglesOf (pointOf p.2)).1 = p.2.1
    · simp only [Function.comp_apply, motion, q, hv]
    · have hside : |p.2.1.1| = π ∨ |p.2.1.2| = π := by
        by_contra hcon
        push Not at hcon
        have h1 := abs_lt.1 (lt_of_le_of_ne p.2.2.1 hcon.1)
        have h2 := abs_lt.1 (lt_of_le_of_ne p.2.2.2.1 hcon.2)
        exact hv (Prod.ext (Circle.arg_exp h1.1 h1.2.le) (Circle.arg_exp h2.1 h2.2.le))
      have hg : gauge p.2.1 = 1 := (gauge_eq_one_iff p.2.2).2 (Or.inr hside)
      have hg' : gauge (anglesOf (pointOf p.2)).1 = 1 := by
        refine (gauge_eq_one_iff (anglesOf _).2).2 (Or.inr ?_)
        rcases hside with e | e
        · exact Or.inl ((absArg_exp p.2.2.1).trans e)
        · exact Or.inr ((absArg_exp p.2.2.2.1).trans e)
      refine Subtype.ext (Prod.ext ?_ ?_)
      · show Circle.exp (push p.1 (anglesOf (pointOf p.2)).1).1 = Circle.exp (push p.1 p.2.1).1
        rw [push_eq_self hg, push_eq_self hg']
        exact Circle.exp_arg _
      · show Circle.exp (push p.1 (anglesOf (pointOf p.2)).1).2 = Circle.exp (push p.1 p.2.1).2
        rw [push_eq_self hg, push_eq_self hg']
        exact Circle.exp_arg _
  rw [key]
  exact hp.comp (continuous_push.subtype_mk _)

/-- Membership of the grid, by the rectangle norm. -/
theorem mem_grid_iff (p : base) : p.1 ∈ grid ↔ gauge (anglesOf p).1 = 1 := by
  rw [gauge_eq_one_iff (anglesOf p).2]
  show _ ↔ absArg p.1.1 = 0 ∨ absArg p.1.1 = π ∨ absArg p.1.2 = π
  rw [absArg_eq_zero, absArg_eq_pi, absArg_eq_pi]
  exact ⟨fun h => by rcases h with h | h | h <;> simp [h],
    fun h => by rcases h with h | h | h <;> simp [grid, h]⟩

/-- The torus with two holes deformation retracts onto the grid. -/
theorem isDeformationRetract_base :
    Topology.IsDeformationRetract (Subtype.val ⁻¹' grid : Set base) := by
  refine ⟨⟨fun p => motion (1, p), continuous_motion.comp (by fun_prop)⟩, fun p => ?_, ⟨?_⟩⟩
  · show (motion (1, p)).1 ∈ grid
    have hm := push_mem (t := 1) ⟨zero_le_one, le_rfl⟩ (anglesOf p).2
    rcases (gauge_eq_one_iff hm.1).1 (hm.2 rfl) with e | e | e
    · right; right
      exact absArg_eq_zero.1 (by rw [← e]; exact absArg_exp hm.1.1)
    · left
      exact absArg_eq_pi.1 (by rw [← e]; exact absArg_exp hm.1.1)
    · right; left
      exact absArg_eq_pi.1 (by rw [← e]; exact absArg_exp hm.1.2.1)
  · exact
    { toContinuousMap := ⟨motion, continuous_motion⟩
      map_zero_left := fun p => by
        refine Subtype.ext (Prod.ext ?_ ?_) <;>
          simp [motion, pointOf, push, stretchBy, anglesOf]
      map_one_left := fun p => rfl
      prop' := fun t p hp => by
        show motion (t, p) = p
        refine Subtype.ext (Prod.ext ?_ ?_) <;>
          simp only [motion, pointOf, push_eq_self ((mem_grid_iff p).1 hp)] <;>
          exact Circle.exp_arg _ }

/-- The sheet deformation retracts onto its part over the grid. -/
theorem isDeformationRetract_sheet :
    Topology.IsDeformationRetract
      (Subtype.val ⁻¹' {q : carrier | q ∈ sheet ∧ below q ∈ grid} : Set sheet) := by
  obtain ⟨r, hr, ⟨H⟩⟩ := isDeformationRetract_base
  refine ⟨(sheetHomeo : C(base, sheet)).comp (r.comp (sheetHomeo.symm : C(sheet, base))),
    fun q => ⟨(sheetHomeo _).2, hr _⟩, ⟨?_⟩⟩
  exact
    { toContinuousMap := ⟨fun p => sheetHomeo (H (p.1, sheetHomeo.symm p.2)), by fun_prop⟩
      map_zero_left := fun q => by simp
      map_one_left := fun q => by simp
      prop' := fun t q hq => by
        show sheetHomeo (H (t, sheetHomeo.symm q)) = q
        rw [H.eq_fst t (show sheetHomeo.symm q ∈ (Subtype.val ⁻¹' grid : Set base) from hq.2)]
        exact sheetHomeo.apply_symm_apply q }

/-! ### Curves and crossings -/

/-- The inner radius of the tube. -/
def innerRadius : ℝ := π / 2 - 1 / 2

/-- The first curve, `x = π`. -/
def one : Set carrier := {q | q ∈ sheet ∧ q.1.1 = Circle.exp π}

/-- The second curve, `y = π`. -/
def two : Set carrier := {q | q ∈ sheet ∧ q.1.2.1 = Circle.exp π}

/-- The third curve, `x = 0`. -/
def three : Set carrier := {q | q ∈ sheet ∧ q.1.1 = 1}

/-- The fourth curve, along `y = 0` and over the tube on its inner side. -/
def four : Set carrier := {q | q.1.2.1 = 1 ∧ absArg q.1.1 ^ 2 + q.1.2.2 ^ 2 ≤ innerRadius ^ 2}

/-- The rim of the hole at `x = π/2`. -/
def rimR : Set carrier := {q | q ∈ sheet ∧ q.1 ∈ tube ∧ 0 ≤ Complex.arg (q.1.1 : ℂ)}

/-- The rim of the hole at `x = -π/2`. -/
def rimL : Set carrier := {q | q ∈ sheet ∧ q.1 ∈ tube ∧ Complex.arg (q.1.1 : ℂ) < 0}

/-- The inner radius lies between `1` and `π`. -/
theorem innerRadius_bounds : 1 < innerRadius ∧ innerRadius < π / 2 :=
  ⟨by unfold innerRadius; linarith [Real.pi_gt_three], by unfold innerRadius; linarith⟩

/-- The off-tube part of the sheet as an open part of the torus. -/
def openBase : Set (Circle × Circle) := {p | 1 / 4 < dist2 p}

/-- A point of the open torus with two holes, in the surface. -/
def inc (p : openBase) : carrier := lift ⟨p.1, le_of_lt (show 1 / 4 < dist2 p.1 from p.2)⟩

/-- The inclusion of the open torus with two holes is an open embedding. -/
theorem isOpenEmbedding_inc : IsOpenEmbedding inc := by
  have hr : range inc = {q : carrier | q.1 ∈ tube}ᶜ := by
    ext q
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨p, rfl⟩ ht
      have hs : inc p ∈ sheet := show (inc p).1.2.2 = 0 from rfl
      exact (show 1 / 4 < dist2 p.1 from p.2).ne' ((mem_tube_iff hs).1 ht)
    · have hs := mem_sheet_of_notMem_tube h
      have hd : 1 / 4 < dist2 (below q) :=
        lt_of_le_of_ne (below_mem_base hs) fun e => h ((mem_tube_iff hs).2 e.symm)
      exact ⟨⟨below q, hd⟩, Subtype.ext (Prod.ext rfl (Prod.ext rfl hs.symm))⟩
  refine ⟨?_, by rw [hr]; exact isClosed_tube.isOpen_compl⟩
  refine IsEmbedding.of_comp (g := below) ?_ continuous_below IsEmbedding.subtypeVal
  exact Continuous.subtype_mk (by fun_prop) _

/-- Crossings off the tube are read in the torus. -/
theorem crossOnce_of_torus {A B : Set carrier} {a b : Set (Circle × Circle)}
    (hA : inc ⁻¹' A = Subtype.val ⁻¹' a) (hB : inc ⁻¹' B = Subtype.val ⁻¹' b)
    (hAB : ∀ q ∈ A ∩ B, q.1 ∉ tube) (hab : a ∩ b ⊆ openBase) (h : CrossOnce a b) :
    CrossOnce A B := by
  have hv : IsOpenEmbedding (Subtype.val : openBase → Circle × Circle) :=
    (isOpen_lt continuous_const continuous_dist2).isOpenEmbedding_subtypeVal
  refine (crossOnce_preimage_iff isOpenEmbedding_inc ?_).1 ?_
  · intro q hq
    have hs := mem_sheet_of_notMem_tube (hAB q hq)
    have hd : 1 / 4 < dist2 (below q) :=
      lt_of_le_of_ne (below_mem_base hs) fun e => hAB q hq ((mem_tube_iff hs).2 e.symm)
    exact ⟨⟨below q, hd⟩, Subtype.ext (Prod.ext rfl (Prod.ext rfl hs.symm))⟩
  · rw [hA, hB]
    exact (crossOnce_preimage_iff hv (by rwa [Subtype.range_coe])).2 h

/-- Two coordinate circles of the torus cross once. -/
theorem crossOnce_coordinate (s t : Circle) :
    CrossOnce {p : Circle × Circle | p.1 = s} {p | p.2 = t} := by
  have h0 : CrossOnce {p : Circle × Circle | p.1 = 1} {p | p.2 = 1} := by
    refine CrossOnce.symm ⟨Prod.map circleArc circleArc,
      isOpenEmbedding_circleArc.prodMap isOpenEmbedding_circleArc, ?_, ?_, ?_⟩
    · have hz : Prod.map circleArc circleArc (0, 0) = ((1, 1) : Circle × Circle) :=
        Prod.ext circleArc_zero circleArc_zero
      rw [hz]
      ext x
      exact ⟨fun h => Prod.ext h.2 h.1, fun h => by rw [mem_singleton_iff.1 h]; exact ⟨rfl, rfl⟩⟩
    · ext p
      exact circleArc_eq_one
    · ext p
      exact circleArc_eq_one
  have h := (crossOnce_image_homeomorph (Homeomorph.mulRight ((s, t) : Circle × Circle))).2 h0
  refine (congrArg₂ CrossOnce ?_ ?_).mp h <;> rw [Homeomorph.image_eq_preimage_symm] <;> ext x
  · exact mul_inv_eq_one (a := x.1) (b := s)
  · exact mul_inv_eq_one (a := x.2) (b := t)

/-- A point with absolute angle `π` or `0` in the first coordinate is far from the holes. -/
theorem mem_openBase {p : Circle × Circle} (h : p.1 = 1 ∨ p.1 = Circle.exp π) :
    p ∈ openBase := by
  show 1 / 4 < dist2 p
  have hπ := Real.pi_gt_three
  rcases h with h | h
  · rw [dist2, h, absArg_eq_zero.2 rfl]
    nlinarith [sq_nonneg (absArg p.2)]
  · rw [dist2, h, absArg_eq_pi.2 rfl]
    nlinarith [sq_nonneg (absArg p.2)]

/-- Points of the first and third curves are off the tube. -/
theorem notMem_tube {q : carrier} (hq : q ∈ one ∪ three) : q.1 ∉ tube := fun ht => by
  have hs : q ∈ sheet := hq.elim (fun h => h.1) fun h => h.1
  have hd : 1 / 4 < dist2 (below q) :=
    mem_openBase (hq.elim (fun h => Or.inr h.2) fun h => Or.inl h.2)
  exact hd.ne' ((mem_tube_iff hs).1 ht)

/-- The preimages of the curves in the open torus with two holes. -/
theorem preimage_inc :
    inc ⁻¹' one = Subtype.val ⁻¹' {p : Circle × Circle | p.1 = Circle.exp π} ∧
    inc ⁻¹' two = Subtype.val ⁻¹' {p : Circle × Circle | p.2 = Circle.exp π} ∧
    inc ⁻¹' three = Subtype.val ⁻¹' {p : Circle × Circle | p.1 = 1} := by
  refine ⟨?_, ?_, ?_⟩ <;> ext p <;> exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- The first curve crosses the second once. -/
theorem crossOnce_one_two : CrossOnce one two :=
  crossOnce_of_torus preimage_inc.1 preimage_inc.2.1 (fun _ h => notMem_tube (Or.inl h.1))
    (fun _ h => mem_openBase (Or.inr h.1)) (crossOnce_coordinate _ _)

/-- The second curve crosses the third once. -/
theorem crossOnce_two_three : CrossOnce two three :=
  (crossOnce_of_torus preimage_inc.2.2 preimage_inc.2.1 (fun _ h => notMem_tube (Or.inr h.1))
    (fun _ h => mem_openBase (Or.inl h.1)) (crossOnce_coordinate _ _)).symm

/-- The third curve crosses once both the fourth and its part on the sheet. -/
theorem crossOnce_three_four : CrossOnce three four ∧ CrossOnce three (sheet ∩ four) := by
  obtain ⟨hr1, hr2⟩ := innerRadius_bounds
  have hU : IsOpen {p : Circle × Circle | absArg p.1 < innerRadius} :=
    isOpen_lt (continuous_absArg.comp continuous_fst) continuous_const
  have h := crossOnce_coordinate (1 : Circle) (1 : Circle)
  have h' : CrossOnce {p : Circle × Circle | p.1 = 1}
      {p | p.2 = 1 ∧ absArg p.1 ^ 2 ≤ innerRadius ^ 2} := by
    have hsub : ({p : Circle × Circle | p.1 = 1} ∩ {p | p.2 = 1}) ⊆
        {p | absArg p.1 < innerRadius} := fun p hp => by
      show absArg p.1 < innerRadius
      rw [show p.1 = 1 from hp.1, absArg_eq_zero.2 rfl]
      linarith
    refine (crossOnce_inter_open_iff hU fun p hp => hsub ⟨hp.1, hp.2.1⟩).1 ?_
    have he : {p : Circle × Circle | p.2 = 1 ∧ absArg p.1 ^ 2 ≤ innerRadius ^ 2} ∩
        {p | absArg p.1 < innerRadius} = {p | p.2 = 1} ∩ {p | absArg p.1 < innerRadius} := by
      ext p
      exact ⟨fun h => ⟨h.1.1, h.2⟩,
        fun h => ⟨⟨h.1, pow_le_pow_left₀ (absArg_nonneg _) (le_of_lt h.2) 2⟩, h.2⟩⟩
    rw [he]
    exact (crossOnce_inter_open_iff hU hsub).2 h
  have hpre : inc ⁻¹' four =
      Subtype.val ⁻¹' {p : Circle × Circle | p.2 = 1 ∧ absArg p.1 ^ 2 ≤ innerRadius ^ 2} := by
    ext p
    simp [four, inc, lift]
  refine ⟨crossOnce_of_torus preimage_inc.2.2 hpre (fun _ h => notMem_tube (Or.inr h.1))
      (fun _ h => mem_openBase (Or.inl h.1)) h',
    crossOnce_of_torus preimage_inc.2.2 ?_ (fun _ h => notMem_tube (Or.inr h.1))
      (fun _ h => mem_openBase (Or.inl h.1)) h'⟩
  rw [preimage_inter, hpre, inter_eq_right]
  exact fun _ _ => rfl

/-- A real number squeezed into `(-1, 1)`. -/
def squeeze (s : ℝ) : ℝ := s / (1 + |s|)

/-- The inverse of the squeezing. -/
def unsqueeze (s : ℝ) : ℝ := s / (1 - |s|)

/-- The squeezed number lies in `(-1, 1)`, and the inverse undoes the squeezing. -/
theorem squeeze_spec (s : ℝ) : |squeeze s| < 1 ∧ unsqueeze (squeeze s) = s := by
  have h : 0 < 1 + |s| := by positivity
  have ha : |squeeze s| = |s| / (1 + |s|) := by rw [squeeze, abs_div, abs_of_pos h]
  refine ⟨by rw [ha, div_lt_one h]; linarith, ?_⟩
  rw [unsqueeze, ha, squeeze]
  field_simp
  ring

/-- Squeezing undoes its inverse on `(-1, 1)`. -/
theorem squeeze_unsqueeze {s : ℝ} (hs : |s| < 1) : squeeze (unsqueeze s) = s := by
  have h : 0 < 1 - |s| := by linarith
  rw [squeeze, unsqueeze, abs_div, abs_of_pos h]
  field_simp
  ring

/-- Squeezing vanishes only at zero. -/
theorem squeeze_eq_zero {s : ℝ} : squeeze s = 0 ↔ s = 0 := by
  rw [squeeze, div_eq_zero_iff]
  exact ⟨fun h => h.resolve_right (by positivity), Or.inl⟩

/-- The radius about the centre of the hole of the point with parameter `u`. -/
def radial (u : ℝ) : ℝ := 1 / 2 + max u 0

/-- The distance from the axis of the tube of the point with parameters `a`, `u`. -/
def axial (a u : ℝ) : ℝ := π / 2 - radial u * Real.cos a

/-- The chart at the crossing of the right rim and the fourth curve, in the parameters. -/
def crossPoint (a u : ℝ) : Circle × Circle × ℝ :=
  (Circle.exp (axial a u * Real.cos (max (-u) 0)), Circle.exp (radial u * Real.sin a),
    axial a u * Real.sin (max (-u) 0))

/-- Bounds for the parameters of the chart. -/
theorem crossPoint_bounds {a u : ℝ} (hu : |u| < 1) :
    0 < axial a u ∧ axial a u < π ∧ 0 < Real.cos (max (-u) 0) ∧
      0 ≤ Real.sin (max (-u) 0) ∧ |axial a u * Real.cos (max (-u) 0)| ≤ π ∧
      |radial u * Real.sin a| ≤ π := by
  have hπ := Real.pi_gt_three
  rw [abs_lt] at hu
  have hr : 1 / 2 ≤ radial u ∧ radial u < 3 / 2 := by
    unfold radial
    exact ⟨by linarith [le_max_right u 0], by
      rcases max_choice u 0 with e | e <;> rw [e] <;> linarith⟩
  have hθ : 0 ≤ max (-u) 0 ∧ max (-u) 0 < 1 := ⟨le_max_right _ _, max_lt (by linarith) one_pos⟩
  have hax : 0 < axial a u := by unfold axial; nlinarith [Real.cos_le_one a]
  have hax' : axial a u < π := by unfold axial; nlinarith [Real.neg_one_le_cos a]
  refine ⟨hax, hax', Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩,
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith), ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hax]
    nlinarith [Real.abs_cos_le_one (max (-u) 0)]
  · rw [abs_mul, abs_of_pos (by linarith : 0 < radial u)]
    nlinarith [Real.abs_sin_le_one a]

/-- The chart lands in the surface. -/
theorem crossPoint_mem {a u : ℝ} (hu : |u| < 1) : crossPoint a u ∈ carrier := by
  obtain ⟨h0, h0', hc, hs, hx, hy⟩ := crossPoint_bounds (a := a) hu
  rcases le_total 0 u with h | h
  · have e : max (-u) 0 = 0 := max_eq_right (by linarith)
    refine Or.inl ⟨by simp [crossPoint, e], ?_⟩
    show 1 / 4 ≤ dist2 _
    simp only [crossPoint, e, Real.cos_zero, mul_one] at hx ⊢
    rw [dist2, absArg_exp hx, absArg_exp hy, abs_of_pos h0, sq_abs,
      show axial a u - π / 2 = -(radial u * Real.cos a) by unfold axial; ring]
    have hr : 1 / 2 ≤ radial u := by unfold radial; linarith [le_max_right u 0]
    rw [show (-(radial u * Real.cos a)) ^ 2 + (radial u * Real.sin a) ^ 2 = radial u ^ 2 by
      linear_combination radial u ^ 2 * Real.sin_sq_add_cos_sq a]
    nlinarith
  · have e : radial u = 1 / 2 := by rw [radial, max_eq_right h, add_zero]
    refine Or.inr (mem_carrier_exp hy (mul_nonneg h0.le hs) hx ?_)
    rw [show (axial a u * Real.cos (max (-u) 0)) ^ 2 + (axial a u * Real.sin (max (-u) 0)) ^ 2 =
        axial a u ^ 2 by linear_combination axial a u ^ 2 * Real.sin_sq_add_cos_sq (max (-u) 0),
      Real.sqrt_sq h0.le,
      show axial a u - π / 2 = -(radial u * Real.cos a) by unfold axial; ring, e]
    linear_combination (1 / 4 : ℝ) * Real.sin_sq_add_cos_sq a

/-- The chart at the crossing of the right rim and the fourth curve. -/
def crossChart (p : ℝ × ℝ) : carrier :=
  ⟨crossPoint (squeeze p.1) (squeeze p.2),
    crossPoint_mem (squeeze_spec p.2).1⟩

/-- The inner coordinate: `π/2` minus the distance from the axis of the tube. -/
def coordIn (q : carrier) : ℝ := π / 2 - √(Complex.arg (q.1.1 : ℂ) ^ 2 + q.1.2.2 ^ 2)

/-- The angle about the core of the tube. -/
def coordA (q : carrier) : ℝ := Real.arctan (Complex.arg (q.1.2.1 : ℂ) / coordIn q)

/-- The signed distance from the rim. -/
def coordU (q : carrier) : ℝ :=
  √(coordIn q ^ 2 + Complex.arg (q.1.2.1 : ℂ) ^ 2) - 1 / 2 -
    Real.arctan (q.1.2.2 / Complex.arg (q.1.1 : ℂ))

/-- The image of the chart. -/
def window : Set carrier :=
  {q | (0 < Complex.arg (q.1.1 : ℂ) ∧ Complex.arg (q.1.1 : ℂ) < π) ∧
    (-π < Complex.arg (q.1.2.1 : ℂ) ∧ Complex.arg (q.1.2.1 : ℂ) < π) ∧
    0 < coordIn q ∧ |coordA q| < 1 ∧ |coordU q| < 1}

/-- The angles and distances at a point with given parameters. -/
theorem coord_crossPoint_aux {a u : ℝ} (hu : |u| < 1) :
    let q : carrier := ⟨crossPoint a u, crossPoint_mem hu⟩
    (0 < Complex.arg (q.1.1 : ℂ) ∧ Complex.arg (q.1.1 : ℂ) < π) ∧
      (-π < Complex.arg (q.1.2.1 : ℂ) ∧ Complex.arg (q.1.2.1 : ℂ) < π) ∧
      coordIn q = radial u * Real.cos a ∧ Complex.arg (q.1.2.1 : ℂ) = radial u * Real.sin a ∧
      coordU q = u := by
  intro q
  obtain ⟨h0, h0', hc, hs, hx, hy⟩ := crossPoint_bounds (a := a) hu
  have hπ := Real.pi_gt_three
  rw [abs_lt] at hu
  have hx0 : 0 < axial a u * Real.cos (max (-u) 0) := mul_pos h0 hc
  have hx1 : axial a u * Real.cos (max (-u) 0) < π := by
    nlinarith [Real.cos_le_one (max (-u) 0)]
  have hr : 1 / 2 ≤ radial u ∧ radial u < 3 / 2 := by
    unfold radial
    exact ⟨by linarith [le_max_right u 0], by
      rcases max_choice u 0 with e | e <;> rw [e] <;> linarith⟩
  have hy1 : -π < radial u * Real.sin a ∧ radial u * Real.sin a < π := by
    constructor <;> nlinarith [Real.neg_one_le_sin a, Real.sin_le_one a]
  have ex : Complex.arg (q.1.1 : ℂ) = axial a u * Real.cos (max (-u) 0) :=
    Circle.arg_exp (by linarith) hx1.le
  have ey : Complex.arg (q.1.2.1 : ℂ) = radial u * Real.sin a := Circle.arg_exp hy1.1 hy1.2.le
  have ein : coordIn q = radial u * Real.cos a := by
    rw [coordIn, ex, show q.1.2.2 = axial a u * Real.sin (max (-u) 0) from rfl,
      show (axial a u * Real.cos (max (-u) 0)) ^ 2 + (axial a u * Real.sin (max (-u) 0)) ^ 2 =
        axial a u ^ 2 by linear_combination axial a u ^ 2 * Real.sin_sq_add_cos_sq (max (-u) 0),
      Real.sqrt_sq h0.le, axial]
    ring
  have hθ1 : max (-u) 0 < π / 2 := (max_lt (by linarith) one_pos).trans (by linarith)
  refine ⟨⟨ex ▸ hx0, ex ▸ hx1⟩, ⟨ey ▸ hy1.1, ey ▸ hy1.2⟩, ein, ey, ?_⟩
  rw [coordU, ey, ein, ex, show q.1.2.2 = axial a u * Real.sin (max (-u) 0) from rfl,
    mul_div_mul_left _ _ h0.ne', ← Real.tan_eq_sin_div_cos,
    Real.arctan_tan (by linarith [le_max_right (-u) 0]) hθ1,
    show (radial u * Real.cos a) ^ 2 + (radial u * Real.sin a) ^ 2 = radial u ^ 2 by
      linear_combination radial u ^ 2 * Real.sin_sq_add_cos_sq a,
    Real.sqrt_sq (by linarith : 0 ≤ radial u), radial]
  rcases le_total 0 u with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -u ≤ 0)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -u)]; ring

/-- The coordinates of a point of the chart. -/
theorem coord_crossPoint {a u : ℝ} (ha : |a| < 1) (hu : |u| < 1) :
    let q : carrier := ⟨crossPoint a u, crossPoint_mem hu⟩
    q ∈ window ∧ coordA q = a ∧ coordU q = u := by
  intro q
  obtain ⟨hx, hy, ein, ey, eU⟩ := coord_crossPoint_aux (a := a) hu
  have hπ := Real.pi_gt_three
  rw [abs_lt] at ha
  have hca : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hr : 0 < radial u := by unfold radial; linarith [le_max_right u 0]
  have eA : coordA q = a := by
    rw [coordA, ey, ein, mul_div_mul_left _ _ hr.ne', ← Real.tan_eq_sin_div_cos,
      Real.arctan_tan (by linarith) (by linarith)]
  refine ⟨⟨hx, hy, ?_, ?_, ?_⟩, eA, eU⟩
  · rw [ein]; exact mul_pos hr hca
  · rw [eA]; exact abs_lt.2 ha
  · rw [eU]; exact hu

/-- A point right of the axis is given by its distance from the rim and any angle whose direction
is that of its polar coordinates about the core of the tube. -/
theorem crossPoint_eq_of_polar {q : carrier} (hx0 : 0 < Complex.arg (q.1.1 : ℂ)) {a : ℝ}
    (hne : coordIn q ^ 2 + Complex.arg (q.1.2.1 : ℂ) ^ 2 ≠ 0)
    (hc : √(coordIn q ^ 2 + Complex.arg (q.1.2.1 : ℂ) ^ 2) * Real.cos a = coordIn q)
    (hs : √(coordIn q ^ 2 + Complex.arg (q.1.2.1 : ℂ) ^ 2) * Real.sin a =
      Complex.arg (q.1.2.1 : ℂ)) :
    crossPoint a (coordU q) = q.1 := by
  set x := Complex.arg (q.1.1 : ℂ) with hxd
  set y := Complex.arg (q.1.2.1 : ℂ) with hyd
  set z := q.1.2.2 with hzd
  set ρ := √(x ^ 2 + z ^ 2) with hρd
  set R := √(coordIn q ^ 2 + y ^ 2) with hRd
  have hρ : coordIn q = π / 2 - ρ := rfl
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hR0 : 0 < R := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) hne.symm)
  have hax : absArg q.1.1 = x := abs_of_pos hx0
  have hay : absArg q.1.2.1 ^ 2 = y ^ 2 := sq_abs _
  have key : (z = 0 ∧ 1 / 2 ≤ R) ∨ (0 ≤ z ∧ R = 1 / 2) := by
    rcases q.2 with ⟨h0, hb⟩ | ⟨h0, ht⟩
    · refine Or.inl ⟨h0, ?_⟩
      have hb' : 1 / 4 ≤ dist2 (q.1.1, q.1.2.1) := hb
      have hρx : ρ = x := by
        rw [hρd, hzd, h0, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hx0.le]
      rw [dist2, hax, hay] at hb'
      rw [hRd, hρ, hρx]
      exact Real.le_sqrt_of_sq_le (by linear_combination hb')
    · refine Or.inr ⟨h0, ?_⟩
      rw [hax, hay] at ht
      rw [hRd, hρ, show (π / 2 - ρ) ^ 2 + y ^ 2 = (1 / 2) ^ 2 by linear_combination ht,
        Real.sqrt_sq (by norm_num)]
  have hU : coordU q = R - 1 / 2 - Real.arctan (z / x) := rfl
  have hz0 : 0 ≤ z := key.elim (fun h => h.1.ge) fun h => h.1
  have hat : 0 ≤ Real.arctan (z / x) := Real.arctan_nonneg.2 (by positivity)
  have hrad : radial (coordU q) = R ∧ max (-coordU q) 0 = Real.arctan (z / x) := by
    rcases key with ⟨e, hR⟩ | ⟨-, hR⟩
    · rw [hU, radial, e, zero_div, Real.arctan_zero, sub_zero, max_eq_left (by linarith),
        max_eq_right (by linarith)]
      exact ⟨by ring, rfl⟩
    · rw [hU, radial, hR, sub_self, zero_sub, neg_neg, max_eq_right (by linarith),
        max_eq_left hat, add_zero]
      exact ⟨rfl, rfl⟩
  have hB : √(1 + (z / x) ^ 2) = ρ / x := by
    rw [show 1 + (z / x) ^ 2 = (x ^ 2 + z ^ 2) / x ^ 2 by field_simp,
      Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hx0.le]
  have haxial : axial a (coordU q) = ρ := by
    rw [axial, hrad.1, hc, hρ]; ring
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show Circle.exp _ = _
    rw [haxial, hrad.2, Real.cos_arctan, hB,
      show ρ * (1 / (ρ / x)) = x by field_simp, hxd, Circle.exp_arg]
  · show Circle.exp _ = _
    rw [hrad.1, hs, hyd, Circle.exp_arg]
  · show axial _ _ * _ = _
    rw [haxial, hrad.2, Real.sin_arctan, hB]
    field_simp
    rfl

/-- In the window the chart undoes the coordinates. -/
theorem crossPoint_coord {q : carrier} (h : q ∈ window) :
    crossPoint (coordA q) (coordU q) = q.1 := by
  obtain ⟨⟨hx0, -⟩, -, hin, -, -⟩ := h
  have hne : coordIn q ^ 2 + Complex.arg (q.1.2.1 : ℂ) ^ 2 ≠ 0 := by positivity
  have hA : √(1 + (Complex.arg (q.1.2.1 : ℂ) / coordIn q) ^ 2) =
      √(coordIn q ^ 2 + Complex.arg (q.1.2.1 : ℂ) ^ 2) / coordIn q := by
    rw [show 1 + (Complex.arg (q.1.2.1 : ℂ) / coordIn q) ^ 2 =
        (coordIn q ^ 2 + Complex.arg (q.1.2.1 : ℂ) ^ 2) / coordIn q ^ 2 by field_simp,
      Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hin.le]
  have hR0 : 0 < √(coordIn q ^ 2 + Complex.arg (q.1.2.1 : ℂ) ^ 2) :=
    Real.sqrt_pos.2 (by positivity)
  refine crossPoint_eq_of_polar hx0 hne ?_ ?_
  · rw [coordA, Real.cos_arctan, hA]; field_simp
  · rw [coordA, Real.sin_arctan, hA]; field_simp

/-- The chart is an open embedding. -/
theorem isOpenEmbedding_crossChart : IsOpenEmbedding crossChart := by
  have hargOn : ∀ (f : carrier → Circle), Continuous f → ∀ q,
      (-π < Complex.arg (f q : ℂ) ∧ Complex.arg (f q : ℂ) < π) →
      ContinuousAt (fun q => Complex.arg (f q : ℂ)) q := fun f hf q hq =>
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2
      ⟨hq.2.ne, Circle.coe_ne_zero _⟩)).comp (f := fun q => ((f q : Circle) : ℂ))
        (continuous_subtype_val.comp hf).continuousAt
  have hx : Continuous fun q : carrier => q.1.1 := by fun_prop
  have hy : Continuous fun q : carrier => q.1.2.1 := by fun_prop
  let box : Set carrier := {q | (0 < Complex.arg (q.1.1 : ℂ) ∧ Complex.arg (q.1.1 : ℂ) < π) ∧
    (-π < Complex.arg (q.1.2.1 : ℂ) ∧ Complex.arg (q.1.2.1 : ℂ) < π)}
  let big : Set carrier := {q | (-π < Complex.arg (q.1.1 : ℂ) ∧ Complex.arg (q.1.1 : ℂ) < π) ∧
    (-π < Complex.arg (q.1.2.1 : ℂ) ∧ Complex.arg (q.1.2.1 : ℂ) < π)}
  have hbig : IsOpen big := by
    have h : ∀ (f : carrier → Circle), Continuous f →
        IsOpen {q | -π < Complex.arg (f q : ℂ) ∧ Complex.arg (f q : ℂ) < π} := by
      intro f hf
      have : {q | -π < Complex.arg (f q : ℂ) ∧ Complex.arg (f q : ℂ) < π} =
          (fun q => (f q : ℂ)) ⁻¹' Complex.slitPlane := by
        ext q
        rw [mem_preimage, Complex.mem_slitPlane_iff_arg]
        exact ⟨fun h => ⟨h.2.ne, Circle.coe_ne_zero _⟩,
          fun h => ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) h.1⟩⟩
      rw [this]
      exact Complex.isOpen_slitPlane.preimage (continuous_subtype_val.comp hf)
    exact (h _ hx).inter (h _ hy)
  have hcb : ContinuousOn (fun q : carrier => Complex.arg (q.1.1 : ℂ)) big := fun q hq =>
    (hargOn _ hx q hq.1).continuousWithinAt
  have hcy : ContinuousOn (fun q : carrier => Complex.arg (q.1.2.1 : ℂ)) big := fun q hq =>
    (hargOn _ hy q hq.2).continuousWithinAt
  have hz : Continuous fun q : carrier => q.1.2.2 := by fun_prop
  have hcin : ContinuousOn coordIn big :=
    continuousOn_const.sub ((hcb.pow 2).add (hz.continuousOn.pow 2)).sqrt
  have hpos : IsOpen {q : carrier | q ∈ big ∧ 0 < Complex.arg (q.1.1 : ℂ) ∧ 0 < coordIn q} := by
    have h := (hcb.prodMk hcin).isOpen_inter_preimage hbig
      ((isOpen_Ioi (a := (0 : ℝ))).prod (isOpen_Ioi (a := (0 : ℝ))))
    exact h
  set P := {q : carrier | q ∈ big ∧ 0 < Complex.arg (q.1.1 : ℂ) ∧ 0 < coordIn q} with hP
  have hsub : P ⊆ big := fun q h => h.1
  have hA : ContinuousOn coordA P :=
    Real.continuous_arctan.comp_continuousOn
      ((hcy.mono hsub).div (hcin.mono hsub) fun q h => h.2.2.ne')
  have hU : ContinuousOn coordU P :=
    ((((hcin.mono hsub).pow 2).add ((hcy.mono hsub).pow 2)).sqrt.sub continuousOn_const).sub
      (Real.continuous_arctan.comp_continuousOn
        (hz.continuousOn.div (hcb.mono hsub) fun q h => h.2.1.ne'))
  have hopen : IsOpen window := by
    have h := (hA.prodMk hU).isOpen_inter_preimage hpos
      ((isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).prod (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)))
    convert h using 1
    ext q
    simp only [window, hP, big, mem_inter_iff, mem_preimage, mem_prod, mem_Ioo, mem_ofPred_eq,
      abs_lt]
    constructor
    · rintro ⟨⟨a, b⟩, c, d, e⟩
      exact ⟨⟨⟨⟨by linarith [Real.pi_pos], b⟩, c⟩, a, d⟩, e⟩
    · rintro ⟨⟨⟨⟨-, b⟩, c⟩, a, d⟩, e⟩
      exact ⟨⟨a, b⟩, c, d, e⟩
  have hg : ∀ (g : carrier → ℝ), ContinuousOn g window → (∀ q ∈ window, |g q| < 1) →
      ContinuousOn (fun q => unsqueeze (g q)) window := fun g hg h1 =>
    hg.div (continuousOn_const.sub hg.abs) fun q hq => by linarith [h1 q hq]
  have hwP : window ⊆ P := fun q h => ⟨⟨⟨by linarith [h.1.1, Real.pi_pos], h.1.2⟩, h.2.1⟩,
    h.1.1, h.2.2.1⟩
  have hspec : ∀ p : ℝ × ℝ, crossChart p ∈ window ∧ coordA (crossChart p) = squeeze p.1 ∧
      coordU (crossChart p) = squeeze p.2 := fun p =>
    coord_crossPoint (squeeze_spec p.1).1 (squeeze_spec p.2).1
  refine isOpenEmbedding_of_continuousOn_leftInverse
    (g := fun q => (unsqueeze (coordA q), unsqueeze (coordU q))) hopen ?_
    ((hg _ (hA.mono hwP) fun q h => h.2.2.2.1).prodMk (hg _ (hU.mono hwP) fun q h => h.2.2.2.2))
    (fun p => (hspec p).1) (fun p => ?_) fun q hq => Subtype.ext ?_
  · have hsq : Continuous squeeze :=
      continuous_id.div (continuous_const.add continuous_abs) fun s => by positivity
    refine Continuous.subtype_mk ?_ _
    unfold crossPoint axial radial
    fun_prop
  · rw [(hspec p).2.1, (hspec p).2.2, (squeeze_spec _).2, (squeeze_spec _).2]
  · show crossPoint (squeeze (unsqueeze (coordA q))) (squeeze (unsqueeze (coordU q))) = q.1
    rw [squeeze_unsqueeze hq.2.2.2.1, squeeze_unsqueeze hq.2.2.2.2]
    exact crossPoint_coord hq

/-- The point where the right rim meets the fourth curve. -/
def rightPoint : carrier := crossChart (0, 0)

/-- The right rim crosses the fourth curve once. -/
theorem crossOnce_rimR_four : CrossOnce rimR four := by
  obtain ⟨hr1, hr2⟩ := innerRadius_bounds
  have h00 : (rightPoint : carrier).1 = (Circle.exp innerRadius, 1, 0) := by
    simp [rightPoint, crossChart, crossPoint, squeeze, axial, radial, innerRadius]
  refine ⟨crossChart, isOpenEmbedding_crossChart, ?_, ?_, ?_⟩
  · ext q
    rw [mem_singleton_iff]
    constructor
    · rintro ⟨⟨hs, ht, hx⟩, hy, hle⟩
      have h0 : q.1.2.2 = 0 := hs
      have hd : (absArg q.1.1 - π / 2) ^ 2 + absArg q.1.2.1 ^ 2 = 1 / 4 := (mem_tube_iff hs).1 ht
      rw [hy, absArg_eq_zero.2 rfl, zero_pow two_ne_zero, add_zero] at hd
      rw [h0, zero_pow two_ne_zero, add_zero] at hle
      have hle' := pow_le_pow_iff_left₀ (absArg_nonneg _) (by linarith) two_ne_zero |>.1 hle
      have he : absArg q.1.1 = innerRadius := by
        unfold innerRadius at hle' ⊢
        nlinarith
      rw [absArg, abs_of_nonneg hx] at he
      refine Subtype.ext (Prod.ext ?_ (Prod.ext hy h0) |>.trans h00.symm)
      rw [← Circle.exp_arg q.1.1, he]
    · intro hq
      have hq1 : q.1 = (Circle.exp innerRadius, 1, 0) := by rw [hq]; exact h00
      have ha : Complex.arg (q.1.1 : ℂ) = innerRadius := by
        rw [hq1]; exact Circle.arg_exp (by linarith) (by linarith)
      have hz : q ∈ sheet := show q.1.2.2 = 0 by rw [hq1]
      refine ⟨⟨hz, (mem_tube_iff hz).2 ?_, by rw [ha]; linarith⟩, by rw [hq1], ?_⟩
      · show dist2 (q.1.1, q.1.2.1) = _
        rw [dist2, absArg, ha, hq1, absArg_eq_zero.2 rfl, abs_of_pos (by linarith), innerRadius]
        ring
      · rw [absArg, ha, sq_abs, show q.1.2.2 = 0 from hz]
        linarith
  · ext p
    obtain ⟨hw, hA, hU⟩ :=
      coord_crossPoint (squeeze_spec p.1).1 (squeeze_spec p.2).1
    obtain ⟨hb0, -, hc, hs, hx, hy⟩ :=
      crossPoint_bounds (a := squeeze p.1) (squeeze_spec p.2).1
    show crossChart p ∈ rimR ↔ p.2 = 0
    constructor
    · rintro ⟨h0, ht, -⟩
      have hz : axial (squeeze p.1) (squeeze p.2) * Real.sin (max (-squeeze p.2) 0) = 0 := h0
      have hsin := (mul_eq_zero.1 hz).resolve_left hb0.ne'
      have hu1 := abs_lt.1 (squeeze_spec p.2).1
      have hθ : max (-squeeze p.2) 0 = 0 :=
        (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [le_max_right (-squeeze p.2) 0,
          Real.pi_gt_three]) (max_lt (by linarith [Real.pi_gt_three]) Real.pi_pos)).1 hsin
      have hu : 0 ≤ squeeze p.2 := by linarith [le_max_left (-squeeze p.2) 0]
      have hd := (mem_tube_iff h0).1 ht
      rw [hθ, Real.cos_zero, mul_one] at hx
      have hd' : (axial (squeeze p.1) (squeeze p.2) - π / 2) ^ 2 +
          (radial (squeeze p.2) * Real.sin (squeeze p.1)) ^ 2 = 1 / 4 := by
        rw [← hd, dist2]
        simp only [below, crossChart, crossPoint, hθ, Real.cos_zero, mul_one]
        rw [absArg_exp hx, absArg_exp hy, abs_of_pos hb0, sq_abs]
      have hr : radial (squeeze p.2) ^ 2 = (1 / 2) ^ 2 := by
        rw [axial] at hd'
        linear_combination hd' - radial (squeeze p.2) ^ 2 * Real.sin_sq_add_cos_sq (squeeze p.1)
      rw [radial, max_eq_left hu] at hr
      exact squeeze_eq_zero.1 (by nlinarith)
    · intro hp
      have hu : squeeze p.2 = 0 := squeeze_eq_zero.2 hp
      have h0 : crossChart p ∈ sheet := by
        show axial _ _ * Real.sin _ = 0
        simp [hu]
      refine ⟨h0, (mem_tube_iff h0).2 ?_, (hw.1.1).le⟩
      rw [dist2]
      simp only [below, crossChart, crossPoint, hu, neg_zero, max_self, Real.cos_zero, mul_one]
      simp only [hu, neg_zero, max_self, Real.cos_zero, mul_one] at hx hy hb0
      rw [absArg_exp hx, absArg_exp hy, abs_of_pos hb0, sq_abs]
      simp only [axial, radial, max_self, add_zero]
      linear_combination (1 / 4 : ℝ) * Real.sin_sq_add_cos_sq (squeeze p.1)
  · ext p
    obtain ⟨hb0, -, hc, hs, hx, hy⟩ :=
      crossPoint_bounds (a := squeeze p.1) (squeeze_spec p.2).1
    have ha1 := abs_lt.1 (squeeze_spec p.1).1
    have hr : 1 / 2 ≤ radial (squeeze p.2) := by
      unfold radial; linarith [le_max_right (squeeze p.2) 0]
    show crossChart p ∈ four ↔ p.1 = 0
    have hsum : absArg (crossChart p).1.1 ^ 2 + (crossChart p).1.2.2 ^ 2 =
        axial (squeeze p.1) (squeeze p.2) ^ 2 := by
      simp only [crossChart, crossPoint]
      rw [absArg_exp hx, sq_abs]
      linear_combination axial (squeeze p.1) (squeeze p.2) ^ 2 *
        Real.sin_sq_add_cos_sq (max (-squeeze p.2) 0)
    constructor
    · rintro ⟨h1, -⟩
      have h2 : absArg (crossChart p).1.2.1 = 0 := absArg_eq_zero.2 h1
      simp only [crossChart, crossPoint] at h2
      rw [absArg_exp hy, abs_eq_zero, mul_eq_zero] at h2
      exact squeeze_eq_zero.1 ((Real.sin_eq_zero_iff_of_lt_of_lt
        (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])).1
          (h2.resolve_left (by linarith)))
    · intro hp
      have ha : squeeze p.1 = 0 := squeeze_eq_zero.2 hp
      refine ⟨by simp [crossChart, crossPoint, ha], ?_⟩
      rw [hsum]
      refine pow_le_pow_left₀ hb0.le ?_ 2
      rw [axial, ha, Real.cos_zero, mul_one, innerRadius]
      linarith

/-- The reflection in the plane `x = 0`. -/
def flip : carrier ≃ₜ carrier :=
  Homeomorph.subtype ((Homeomorph.inv Circle).prodCongr (Homeomorph.refl (Circle × ℝ))) fun q => by
    have h : absArg q.1⁻¹ = absArg q.1 := by
      have := absArg_exp (t := -Complex.arg (q.1 : ℂ))
        (by rw [abs_neg]; exact Complex.abs_arg_le_pi _)
      rwa [Circle.exp_neg, Circle.exp_arg, abs_neg] at this
    simp [carrier, tube, base, dist2, h]

/-- The left rim crosses the fourth curve once. -/
theorem crossOnce_rimL_four : CrossOnce rimL four := by
  have habs : ∀ z : Circle, absArg z⁻¹ = absArg z := fun z => by
    have := absArg_exp (t := -Complex.arg (z : ℂ))
      (by rw [abs_neg]; exact Complex.abs_arg_le_pi _)
    rwa [Circle.exp_neg, Circle.exp_arg, abs_neg] at this
  have hneg : ∀ z : Circle, absArg z < π →
      Complex.arg ((z⁻¹ : Circle) : ℂ) = -Complex.arg (z : ℂ) := fun z hz => by
    have hz' := abs_lt.1 hz
    conv_lhs =>
      rw [← Circle.exp_arg z, ← Circle.exp_neg, Circle.arg_exp (by linarith) (by linarith)]
  have hsym : flip.symm = flip := by
    ext q : 2
    rfl
  have hfour : flip '' four = four := by
    rw [Homeomorph.image_eq_preimage_symm, hsym]
    ext q
    show q.1.2.1 = 1 ∧ absArg q.1.1⁻¹ ^ 2 + q.1.2.2 ^ 2 ≤ innerRadius ^ 2 ↔
      q.1.2.1 = 1 ∧ absArg q.1.1 ^ 2 + q.1.2.2 ^ 2 ≤ innerRadius ^ 2
    rw [habs]
  have hrim : flip '' rimR = rimL := by
    rw [Homeomorph.image_eq_preimage_symm, hsym]
    ext q
    have ht : (flip q).1 ∈ tube ↔ q.1 ∈ tube := by
      show (0 ≤ q.1.2.2 ∧ (√(absArg q.1.1⁻¹ ^ 2 + q.1.2.2 ^ 2) - π / 2) ^ 2 + _ = _) ↔ _
      rw [habs]
      rfl
    have hb : q ∈ sheet → q.1 ∈ tube → absArg q.1.1 < π ∧ absArg q.1.1 ≠ 0 := fun h0 h => by
      have hd : (absArg q.1.1 - π / 2) ^ 2 + absArg q.1.2.1 ^ 2 = 1 / 4 :=
        (mem_tube_iff h0).1 h
      refine ⟨?_, fun e => ?_⟩
      · by_contra h
        nlinarith [Real.pi_gt_three, sq_nonneg (absArg q.1.2.1)]
      · rw [e] at hd
        nlinarith [Real.pi_gt_three, sq_nonneg (absArg q.1.2.1)]
    show (q ∈ sheet ∧ (flip q).1 ∈ tube ∧ 0 ≤ Complex.arg ((q.1.1⁻¹ : Circle) : ℂ)) ↔
      q ∈ sheet ∧ q.1 ∈ tube ∧ Complex.arg (q.1.1 : ℂ) < 0
    rw [ht]
    constructor
    · rintro ⟨h0, h, hx⟩
      obtain ⟨h1, h2⟩ := hb h0 h
      rw [hneg _ h1] at hx
      exact ⟨h0, h, lt_of_le_of_ne (by linarith) fun e => h2 (abs_eq_zero.2 e)⟩
    · rintro ⟨h0, h, hx⟩
      rw [hneg _ (hb h0 h).1]
      exact ⟨h0, h, by linarith⟩
  rw [← hrim, ← hfour]
  exact (crossOnce_image_homeomorph flip).2 crossOnce_rimR_four

/-! ### The sheet as a regular neighbourhood -/

/-- The frontier of the sheet consists of the two rims. -/
theorem frontier_sheet : frontier sheet = rimR ∪ rimL := by
  rw [frontier, isCompact_sheet.isClosed.closure_eq, interior_sheet, sdiff_sdiff_right_self]
  ext q
  constructor
  · rintro ⟨h0, ht⟩
    rcases le_or_gt 0 (Complex.arg (q.1.1 : ℂ)) with h | h
    exacts [Or.inl ⟨h0, ht, h⟩, Or.inr ⟨h0, ht, h⟩]
  · rintro (h | h) <;> exact ⟨h.1, h.2.1⟩

/-- The two rims are disjoint. -/
theorem disjoint_rims : Disjoint rimR rimL :=
  Set.disjoint_left.2 fun _ h h' => absurd h.2.2 (not_le.2 h'.2.2)

/-- The first three curves lie in the interior of the sheet. -/
theorem subset_interior_sheet : one ∪ two ∪ three ⊆ interior sheet := by
  rw [interior_sheet]
  rintro q ((h | h) | h)
  · exact ⟨h.1, notMem_tube (Or.inl h)⟩
  · refine ⟨h.1, fun ht => ?_⟩
    have hd := (mem_tube_iff h.1).1 ht
    rw [dist2, below, absArg_eq_pi.2 h.2] at hd
    nlinarith [Real.pi_gt_three, sq_nonneg (absArg q.1.1 - π / 2)]
  · exact ⟨h.1, notMem_tube (Or.inr h)⟩

/-- The real and imaginary parts of a point of the circle. -/
theorem re_sq_add_im_sq (w : Circle) : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe w
  rw [Complex.normSq_apply] at this
  linarith [sq (w : ℂ).re, sq (w : ℂ).im]

/-- The point of the circle with given coordinates. -/
def circlePoint (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) : Circle :=
  ⟨⟨u, v⟩, mem_sphere_zero_iff_norm.2 (by
    rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
    linarith [sq u, sq v])⟩

/-- A curve of the surface along a coordinate circle of the torus. -/
theorem isSimpleClosedCurve_lift {e : Circle → Circle × Circle} (he : IsEmbedding e)
    (hb : ∀ z, e z ∈ base) :
    IsSimpleClosedCurve (range fun z => lift ⟨e z, hb z⟩) := by
  have : Continuous e := he.continuous
  refine isSimpleClosedCurve_range_of_injective
    ⟨fun z => lift ⟨e z, hb z⟩, Continuous.subtype_mk (by fun_prop) _⟩ fun z w h => he.injective ?_
  exact congrArg below h

/-- The first three curves are simple closed curves. -/
theorem isSimpleClosedCurve_grid :
    IsSimpleClosedCurve one ∧ IsSimpleClosedCurve two ∧ IsSimpleClosedCurve three := by
  have h1 : ∀ z : Circle, (Circle.exp π, z) ∈ base := fun z =>
    (show 1 / 4 < dist2 _ from mem_openBase (p := (Circle.exp π, z)) (Or.inr rfl)).le
  have h3 : ∀ z : Circle, ((1 : Circle), z) ∈ base := fun z =>
    (show 1 / 4 < dist2 _ from mem_openBase (p := ((1 : Circle), z)) (Or.inl rfl)).le
  have h2 : ∀ z : Circle, (z, Circle.exp π) ∈ base := fun z => by
    show 1 / 4 ≤ dist2 _
    rw [dist2, absArg_eq_pi.2 rfl]
    nlinarith [Real.pi_gt_three, sq_nonneg (absArg z - π / 2)]
  refine ⟨?_, ?_, ?_⟩
  · convert isSimpleClosedCurve_lift (isEmbedding_prodMkRight _) h1
    ext q
    exact ⟨fun h => ⟨q.1.2.1, Subtype.ext (Prod.ext h.2.symm (Prod.ext rfl h.1.symm))⟩,
      by rintro ⟨z, rfl⟩; exact ⟨rfl, rfl⟩⟩
  · convert isSimpleClosedCurve_lift (isEmbedding_prodMkLeft _) h2
    ext q
    exact ⟨fun h => ⟨q.1.1, Subtype.ext (Prod.ext rfl (Prod.ext h.2.symm h.1.symm))⟩,
      by rintro ⟨z, rfl⟩; exact ⟨rfl, rfl⟩⟩
  · convert isSimpleClosedCurve_lift (isEmbedding_prodMkRight _) h3
    ext q
    exact ⟨fun h => ⟨q.1.2.1, Subtype.ext (Prod.ext h.2.symm (Prod.ext rfl h.1.symm))⟩,
      by rintro ⟨z, rfl⟩; exact ⟨rfl, rfl⟩⟩

/-- The fourth curve is a simple closed curve. -/
theorem isSimpleClosedCurve_four : IsSimpleClosedCurve four := by
  obtain ⟨hr1, hr2⟩ := innerRadius_bounds
  have hπ := Real.pi_pos
  have hle : ∀ w : Circle, |innerRadius * (w : ℂ).re| ≤ innerRadius := fun w => by
    rw [abs_mul, abs_of_pos (by linarith)]
    exact mul_le_of_le_one_right (by linarith) ((Complex.abs_re_le_norm _).trans
      (Circle.norm_coe w).le)
  have hpi : ∀ w : Circle, |innerRadius * (w : ℂ).re| ≤ π := fun w =>
    (hle w).trans (by linarith)
  have hmem : ∀ w : Circle, (Circle.exp (innerRadius * (w : ℂ).re), (1 : Circle),
      innerRadius * max (w : ℂ).im 0) ∈ carrier := fun w => by
    rcases le_total (w : ℂ).im 0 with h | h
    · refine Or.inl ⟨by simp [max_eq_right h], ?_⟩
      show 1 / 4 ≤ dist2 _
      rw [dist2, absArg_exp (hpi w), absArg_eq_zero.2 rfl]
      have := hle w
      unfold innerRadius at this ⊢
      nlinarith
    · refine Or.inr ⟨mul_nonneg (by linarith) (le_max_right _ _), ?_⟩
      rw [absArg_exp (hpi w), absArg_eq_zero.2 rfl, max_eq_left h, sq_abs,
        show (innerRadius * (w : ℂ).re) ^ 2 + (innerRadius * (w : ℂ).im) ^ 2 = innerRadius ^ 2 by
          linear_combination innerRadius ^ 2 * re_sq_add_im_sq w,
        Real.sqrt_sq (by linarith)]
      rw [innerRadius]
      ring
  let γ : C(Circle, carrier) := ⟨fun w => ⟨_, hmem w⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have hinj : Function.Injective γ := by
    intro w w' h
    have h1 : absArg (γ w).1.1 = absArg (γ w').1.1 := by rw [h]
    have e1 : Circle.exp (innerRadius * (w : ℂ).re) = Circle.exp (innerRadius * (w' : ℂ).re) :=
      congrArg (fun q : carrier => q.1.1) h
    have e2 : innerRadius * max (w : ℂ).im 0 = innerRadius * max (w' : ℂ).im 0 :=
      congrArg (fun q : carrier => q.1.2.2) h
    have a := abs_le.1 (hle w)
    have b := abs_le.1 (hle w')
    have e3 : innerRadius * (w : ℂ).re = innerRadius * (w' : ℂ).re := by
      have := congrArg (fun z : Circle => Complex.arg (z : ℂ)) e1
      rwa [Circle.arg_exp (by linarith) (by linarith),
        Circle.arg_exp (by linarith) (by linarith)] at this
    have e4 := mul_left_cancel₀ (by linarith : innerRadius ≠ 0) e3
    have e5 := mul_left_cancel₀ (by linarith : innerRadius ≠ 0) e2
    refine Subtype.ext (Complex.ext e4 ?_)
    have hs : (w : ℂ).im ^ 2 = (w' : ℂ).im ^ 2 := by
      linear_combination re_sq_add_im_sq w - re_sq_add_im_sq w' -
        ((w : ℂ).re + (w' : ℂ).re) * e4
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs with e | e
    · exact e
    · rcases le_total (w : ℂ).im 0 with ha | ha
      · rw [max_eq_right ha, max_eq_left (by linarith)] at e5
        linarith
      · rw [max_eq_left ha, max_eq_right (by linarith)] at e5
        linarith
  convert isSimpleClosedCurve_range_of_injective γ hinj
  ext q
  constructor
  · rintro ⟨hy, hq⟩
    set x := Complex.arg (q.1.1 : ℂ) with hx
    have hd : absArg q.1.1 ^ 2 = x ^ 2 := sq_abs _
    rw [hd] at hq
    have hu : (x / innerRadius) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]
      nlinarith [sq_nonneg q.1.2.2]
    rcases q.2 with ⟨h0, -⟩ | ⟨h0, ht⟩
    · refine ⟨circlePoint (x / innerRadius) (-√(1 - (x / innerRadius) ^ 2))
        (by rw [neg_sq, Real.sq_sqrt (by linarith)]; ring), Subtype.ext ?_⟩
      refine Prod.ext ?_ (Prod.ext hy.symm ?_)
      · show Circle.exp (innerRadius * (x / innerRadius)) = q.1.1
        rw [mul_div_cancel₀ _ (by linarith), hx, Circle.exp_arg]
      · show innerRadius * max (-√(1 - (x / innerRadius) ^ 2)) 0 = q.1.2.2
        rw [max_eq_right (neg_nonpos.2 (Real.sqrt_nonneg _)), mul_zero, h0]
    · rw [hy, absArg_eq_zero.2 rfl, hd] at ht
      have hs := Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + q.1.2.2 ^ 2)
      have hr : √(x ^ 2 + q.1.2.2 ^ 2) ≤ innerRadius :=
        Real.sqrt_le_iff.2 ⟨by linarith, hq⟩
      have he : √(x ^ 2 + q.1.2.2 ^ 2) = innerRadius := by
        unfold innerRadius at hr ⊢
        nlinarith
      rw [he] at hs
      refine ⟨circlePoint (x / innerRadius) (q.1.2.2 / innerRadius)
        (by field_simp; linarith), Subtype.ext ?_⟩
      refine Prod.ext ?_ (Prod.ext hy.symm ?_)
      · show Circle.exp (innerRadius * (x / innerRadius)) = q.1.1
        rw [mul_div_cancel₀ _ (by linarith), hx, Circle.exp_arg]
      · show innerRadius * max (q.1.2.2 / innerRadius) 0 = q.1.2.2
        rw [max_eq_left (div_nonneg h0 (by linarith)), mul_div_cancel₀ _ (by linarith)]
  · rintro ⟨w, rfl⟩
    refine ⟨rfl, ?_⟩
    show absArg (Circle.exp (innerRadius * (w : ℂ).re)) ^ 2 +
      (innerRadius * max (w : ℂ).im 0) ^ 2 ≤ innerRadius ^ 2
    rw [absArg_exp (hpi w), sq_abs]
    rcases le_total (w : ℂ).im 0 with h | h
    · rw [max_eq_right h]
      nlinarith [re_sq_add_im_sq w]
    · rw [max_eq_left h]
      nlinarith [re_sq_add_im_sq w]

/-- The two rims are simple closed curves. -/
theorem isSimpleClosedCurve_rims : IsSimpleClosedCurve rimR ∧ IsSimpleClosedCurve rimL := by
  have hπ := Real.pi_gt_three
  have key : ∀ c : ℝ, |c| = π / 2 → IsSimpleClosedCurve
      {q : carrier | q ∈ sheet ∧ (Complex.arg (q.1.1 : ℂ) - c) ^ 2 +
        Complex.arg (q.1.2.1 : ℂ) ^ 2 = 1 / 4} := by
    intro c hc
    have hre : ∀ w : Circle, |(w : ℂ).re| ≤ 1 := fun w =>
      (Complex.abs_re_le_norm _).trans (Circle.norm_coe w).le
    have him : ∀ w : Circle, |(w : ℂ).im| ≤ 1 := fun w =>
      (Complex.abs_im_le_norm _).trans (Circle.norm_coe w).le
    have harg : ∀ w : Circle, Complex.arg (Circle.exp (c + (w : ℂ).re / 2) : ℂ) =
        c + (w : ℂ).re / 2 ∧ Complex.arg (Circle.exp ((w : ℂ).im / 2) : ℂ) = (w : ℂ).im / 2 ∧
        |c + (w : ℂ).re / 2| = π / 2 + (if 0 ≤ c then 1 else -1) * ((w : ℂ).re / 2) := by
      intro w
      have a := abs_le.1 (hre w)
      have b := abs_le.1 (him w)
      rcases abs_choice c with e | e <;> rw [e] at hc
      · refine ⟨Circle.arg_exp (by linarith) (by linarith),
          Circle.arg_exp (by linarith) (by linarith), ?_⟩
        rw [if_pos (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · refine ⟨Circle.arg_exp (by linarith) (by linarith),
          Circle.arg_exp (by linarith) (by linarith), ?_⟩
        rw [if_neg (by linarith), abs_of_nonpos (by linarith)]
        linarith
    have hb : ∀ w : Circle, (Circle.exp (c + (w : ℂ).re / 2), Circle.exp ((w : ℂ).im / 2)) ∈ base :=
      fun w => by
        show 1 / 4 ≤ dist2 _
        rw [dist2, absArg, absArg, (harg w).1, (harg w).2.1, (harg w).2.2, sq_abs]
        split_ifs <;> nlinarith [re_sq_add_im_sq w]
    have he : IsEmbedding fun w : Circle =>
        (Circle.exp (c + (w : ℂ).re / 2), Circle.exp ((w : ℂ).im / 2)) := by
      refine (Continuous.isClosedEmbedding (by fun_prop) fun w w' h => ?_).isEmbedding
      have h1 := congrArg (fun z : Circle × Circle => Complex.arg (z.1 : ℂ)) h
      have h2 := congrArg (fun z : Circle × Circle => Complex.arg (z.2 : ℂ)) h
      simp only [(harg w).1, (harg w).2.1, (harg w').1, (harg w').2.1] at h1 h2
      exact Subtype.ext (Complex.ext (by linarith) (by linarith))
    convert isSimpleClosedCurve_lift he hb
    ext q
    constructor
    · rintro ⟨h0, h⟩
      refine ⟨circlePoint (2 * (Complex.arg (q.1.1 : ℂ) - c)) (2 * Complex.arg (q.1.2.1 : ℂ))
        (by linear_combination 4 * h), Subtype.ext ?_⟩
      refine Prod.ext ?_ (Prod.ext ?_ h0.symm)
      · show Circle.exp (c + 2 * (Complex.arg (q.1.1 : ℂ) - c) / 2) = q.1.1
        conv_rhs => rw [← Circle.exp_arg q.1.1]
        ring_nf
      · show Circle.exp (2 * Complex.arg (q.1.2.1 : ℂ) / 2) = q.1.2.1
        conv_rhs => rw [← Circle.exp_arg q.1.2.1]
        ring_nf
    · rintro ⟨w, rfl⟩
      refine ⟨rfl, ?_⟩
      show (Complex.arg (Circle.exp (c + (w : ℂ).re / 2) : ℂ) - c) ^ 2 +
        Complex.arg (Circle.exp ((w : ℂ).im / 2) : ℂ) ^ 2 = 1 / 4
      rw [(harg w).1, (harg w).2.1]
      linear_combination (1 / 4 : ℝ) * re_sq_add_im_sq w
  have hd : ∀ q : carrier, q ∈ sheet → (q.1 ∈ tube ↔
      (|Complex.arg (q.1.1 : ℂ)| - π / 2) ^ 2 + Complex.arg (q.1.2.1 : ℂ) ^ 2 = 1 / 4) :=
    fun q hq => by rw [mem_tube_iff hq, dist2, below, absArg, absArg, sq_abs]
  constructor
  · convert key (π / 2) (abs_of_pos (by linarith))
    ext q
    refine ⟨fun h => ⟨h.1, by simpa [abs_of_nonneg h.2.2] using (hd q h.1).1 h.2.1⟩, fun h => ?_⟩
    have hx : 0 ≤ Complex.arg (q.1.1 : ℂ) := by
      nlinarith [h.2, sq_nonneg (Complex.arg (q.1.2.1 : ℂ))]
    exact ⟨h.1, (hd q h.1).2 (by rw [abs_of_nonneg hx]; exact h.2), hx⟩
  · convert key (-(π / 2)) (by rw [abs_neg, abs_of_pos (by linarith)])
    ext q
    refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ?_⟩
    · have := (hd q h.1).1 h.2.1
      rw [abs_of_neg h.2.2] at this
      linear_combination this
    · have hx : Complex.arg (q.1.1 : ℂ) < 0 := by
        nlinarith [h.2, sq_nonneg (Complex.arg (q.1.2.1 : ℂ))]
      refine ⟨h.1, (hd q h.1).2 ?_, hx⟩
      rw [abs_of_neg hx]
      linear_combination h.2

/-! ### The surface near the sheet -/

/-- The band about the right rim: `(w, p)` has direction `w` about the core of the tube and signed
distance `squeeze p` from the rim. -/
def rimChart (p : Circle × ℝ) : carrier :=
  ⟨crossPoint (Complex.arg (p.1 : ℂ)) (squeeze p.2), crossPoint_mem (squeeze_spec p.2).1⟩

/-- The band about the right rim depends continuously on its parameters. -/
theorem continuous_rimChart : Continuous rimChart := by
  refine Continuous.subtype_mk ?_ _
  have hs : Continuous squeeze :=
    continuous_id.div (continuous_const.add continuous_abs) fun s => by positivity
  have hc : ∀ w : Circle, Real.cos (Complex.arg (w : ℂ)) = (w : ℂ).re := fun w => by
    rw [Complex.cos_arg (Circle.coe_ne_zero w), Circle.norm_coe, div_one]
  have hi : ∀ w : Circle, Real.sin (Complex.arg (w : ℂ)) = (w : ℂ).im := fun w => by
    rw [Complex.sin_arg, Circle.norm_coe, div_one]
  unfold crossPoint axial radial
  simp only [hc, hi]
  fun_prop

/-- The surface near the right rim is an open annulus. -/
theorem isOpenEmbedding_rimChart : IsOpenEmbedding rimChart := by
  let W : Set carrier := {q | (0 < Complex.arg (q.1.1 : ℂ) ∧ Complex.arg (q.1.1 : ℂ) < π) ∧
    (-π < Complex.arg (q.1.2.1 : ℂ) ∧ Complex.arg (q.1.2.1 : ℂ) < π) ∧
    coordIn q ^ 2 + Complex.arg (q.1.2.1 : ℂ) ^ 2 ≠ 0 ∧ |coordU q| < 1}
  let big : Set carrier :=
    {q | (q.1.1 : ℂ) ∈ Complex.slitPlane ∧ (q.1.2.1 : ℂ) ∈ Complex.slitPlane}
  have hbig : IsOpen big :=
    (Complex.isOpen_slitPlane.preimage (f := fun q : carrier => (q.1.1 : ℂ)) (by fun_prop)).inter
      (Complex.isOpen_slitPlane.preimage (f := fun q : carrier => (q.1.2.1 : ℂ)) (by fun_prop))
  have hslit : ∀ w : Circle, (-π < Complex.arg (w : ℂ) ∧ Complex.arg (w : ℂ) < π) ↔
      (w : ℂ) ∈ Complex.slitPlane := fun w => by
    rw [Complex.mem_slitPlane_iff_arg]
    exact ⟨fun h => ⟨h.2.ne, Circle.coe_ne_zero _⟩,
      fun h => ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) h.1⟩⟩
  have hcx : ContinuousOn (fun q : carrier => Complex.arg (q.1.1 : ℂ)) big := fun q hq =>
    ((Complex.continuousAt_arg hq.1).comp (f := fun q : carrier => (q.1.1 : ℂ))
      (by fun_prop)).continuousWithinAt
  have hcy : ContinuousOn (fun q : carrier => Complex.arg (q.1.2.1 : ℂ)) big := fun q hq =>
    ((Complex.continuousAt_arg hq.2).comp (f := fun q : carrier => (q.1.2.1 : ℂ))
      (by fun_prop)).continuousWithinAt
  have hz : Continuous fun q : carrier => q.1.2.2 := by fun_prop
  have hcin : ContinuousOn coordIn big :=
    continuousOn_const.sub ((hcx.pow 2).add (hz.continuousOn.pow 2)).sqrt
  set P := {q : carrier | q ∈ big ∧ 0 < Complex.arg (q.1.1 : ℂ)} with hP
  have hPo : IsOpen P := hcx.isOpen_inter_preimage hbig (isOpen_Ioi (a := (0 : ℝ)))
  have hsub : P ⊆ big := fun q h => h.1
  have hN : ContinuousOn (fun q : carrier => coordIn q ^ 2 + Complex.arg (q.1.2.1 : ℂ) ^ 2) P :=
    ((hcin.mono hsub).pow 2).add ((hcy.mono hsub).pow 2)
  have hU : ContinuousOn coordU P :=
    (hN.sqrt.sub continuousOn_const).sub (Real.continuous_arctan.comp_continuousOn
      (hz.continuousOn.div (hcx.mono hsub) fun q h => h.2.ne'))
  have hWP : W ⊆ P := fun q h =>
    ⟨⟨(hslit _).1 ⟨by linarith [h.1.1, Real.pi_pos], h.1.2⟩, (hslit _).1 h.2.1⟩, h.1.1⟩
  have hopen : IsOpen W := by
    have h := (hN.prodMk hU).isOpen_inter_preimage hPo
      ((isOpen_compl_singleton (x := (0 : ℝ))).prod (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)))
    convert h using 1
    ext q
    simp only [W, hP, big, mem_inter_iff, mem_preimage, mem_prod, mem_Ioo, mem_ofPred_eq,
      mem_compl_iff, mem_singleton_iff, abs_lt, ← hslit]
    constructor
    · rintro ⟨⟨a, b⟩, c, d, e⟩
      exact ⟨⟨⟨⟨by linarith [Real.pi_pos], b⟩, c⟩, a⟩, d, e⟩
    · rintro ⟨⟨⟨⟨-, b⟩, c⟩, a⟩, d, e⟩
      exact ⟨⟨a, b⟩, c, d, e⟩
  classical
  let dir : carrier → Circle := fun q =>
    if h : (⟨coordIn q, Complex.arg (q.1.2.1 : ℂ)⟩ : ℂ) = 0 then 1
    else Circle.ofNonzero ⟨_, h⟩
  have hne : ∀ q ∈ W, (⟨coordIn q, Complex.arg (q.1.2.1 : ℂ)⟩ : ℂ) ≠ 0 := fun q hq h => by
    obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h
    exact hq.2.2.1 (by simp only [Complex.zero_re, Complex.zero_im] at h1 h2; simp [h1, h2])
  have hdir : ContinuousOn dir W := by
    have hv : ContinuousOn (fun q : carrier =>
        (⟨coordIn q, Complex.arg (q.1.2.1 : ℂ)⟩ : ℂ)) W :=
      Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
        ((hcin.mono (hWP.trans hsub)).prodMk (hcy.mono (hWP.trans hsub)))
    rw [continuousOn_iff_continuous_domRestrict]
    have h2 : Continuous fun q : W => Circle.ofNonzero
        ⟨(⟨coordIn q.1, Complex.arg (q.1.1.2.1 : ℂ)⟩ : ℂ), hne q.1 q.2⟩ :=
      (by fun_prop : Continuous Circle.ofNonzero).comp
        ((continuousOn_iff_continuous_domRestrict.1 hv).subtype_mk fun q => hne q.1 q.2)
    refine h2.congr fun q => ?_
    show _ = dir q.1
    simp only [dir, dif_neg (hne q.1 q.2)]
  have hdir_eq : ∀ q ∈ W, (dir q : ℂ) =
      (⟨coordIn q, Complex.arg (q.1.2.1 : ℂ)⟩ : ℂ) /
        (‖(⟨coordIn q, Complex.arg (q.1.2.1 : ℂ)⟩ : ℂ)‖ : ℂ) := fun q hq => by
    simp only [dir, dif_neg (hne q hq)]
    rfl
  have hunsq : ContinuousOn (fun q => unsqueeze (coordU q)) W :=
    (hU.mono hWP).div (continuousOn_const.sub (hU.mono hWP).abs)
      fun q hq => by linarith [hq.2.2.2]
  refine isOpenEmbedding_of_continuousOn_leftInverse
    (g := fun q => (dir q, unsqueeze (coordU q))) hopen continuous_rimChart
    (hdir.prodMk hunsq) (fun p => ?_) (fun p => ?_) fun q hq => Subtype.ext ?_
  · obtain ⟨hx, hy, ein, ey, eU⟩ :=
      coord_crossPoint_aux (a := Complex.arg (p.1 : ℂ)) (squeeze_spec p.2).1
    refine ⟨hx, hy, ?_, ?_⟩
    · show coordIn (rimChart p) ^ 2 + _ ≠ 0
      rw [show coordIn (rimChart p) = _ from ein, show Complex.arg ((rimChart p).1.2.1 : ℂ) = _
        from ey, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      have : 0 < radial (squeeze p.2) := by
        unfold radial; linarith [le_max_right (squeeze p.2) 0]
      positivity
    · show |coordU (rimChart p)| < 1
      rw [show coordU (rimChart p) = _ from eU]
      exact (squeeze_spec p.2).1
  · obtain ⟨-, -, ein, ey, eU⟩ :=
      coord_crossPoint_aux (a := Complex.arg (p.1 : ℂ)) (squeeze_spec p.2).1
    have hr : 0 < radial (squeeze p.2) := by
      unfold radial; linarith [le_max_right (squeeze p.2) 0]
    have hv : (⟨coordIn (rimChart p), Complex.arg ((rimChart p).1.2.1 : ℂ)⟩ : ℂ) =
        (radial (squeeze p.2) : ℂ) * (p.1 : ℂ) := by
      rw [show coordIn (rimChart p) = _ from ein,
        show Complex.arg ((rimChart p).1.2.1 : ℂ) = _ from ey]
      apply Complex.ext <;>
        simp [Complex.cos_arg (Circle.coe_ne_zero p.1), Complex.sin_arg, Circle.norm_coe]
    refine Prod.ext ?_ ?_
    · refine Circle.ext ?_
      have hW : (⟨coordIn (rimChart p), Complex.arg ((rimChart p).1.2.1 : ℂ)⟩ : ℂ) ≠ 0 := by
        rw [hv]
        exact mul_ne_zero (by exact_mod_cast hr.ne') (Circle.coe_ne_zero _)
      show (dir (rimChart p) : ℂ) = p.1
      simp only [dir, dif_neg hW]
      show (⟨coordIn (rimChart p), Complex.arg ((rimChart p).1.2.1 : ℂ)⟩ : ℂ) /
        (‖(⟨coordIn (rimChart p), Complex.arg ((rimChart p).1.2.1 : ℂ)⟩ : ℂ)‖ : ℂ) = p.1
      rw [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one,
        mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne')]
    · show unsqueeze (coordU (rimChart p)) = p.2
      rw [show coordU (rimChart p) = _ from eU, (squeeze_spec p.2).2]
  · show crossPoint (Complex.arg (dir q : ℂ)) (squeeze (unsqueeze (coordU q))) = q.1
    rw [squeeze_unsqueeze hq.2.2.2]
    set v : ℂ := ⟨coordIn q, Complex.arg (q.1.2.1 : ℂ)⟩ with hvd
    have harg : Complex.arg (dir q : ℂ) = Complex.arg v := by
      rw [hdir_eq q hq, div_eq_inv_mul, ← Complex.ofReal_inv,
        Complex.arg_real_mul _ (inv_pos.2 (norm_pos_iff.2 (hne q hq)))]
    have hnorm : ‖v‖ = √(coordIn q ^ 2 + Complex.arg (q.1.2.1 : ℂ) ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq]
    rw [harg]
    refine crossPoint_eq_of_polar hq.1.1 hq.2.2.1 ?_ ?_
    · rw [← hnorm, Complex.norm_mul_cos_arg]
    · rw [← hnorm, Complex.norm_mul_sin_arg]

/-- Every point of the sheet has a neighbourhood in the surface homeomorphic to an open set of
the plane. -/
theorem isPlanarAt_of_mem_sheet {q : carrier} (hq : q ∈ sheet) : IsPlanarAt q := by
  by_cases ht : q.1 ∈ tube
  swap
  · have hd : below q ∈ openBase :=
      lt_of_le_of_ne (below_mem_base hq) fun e => ht ((mem_tube_iff hq).2 e.symm)
    have hdo : IsOpen openBase := isOpen_lt continuous_const continuous_dist2
    have := ((isPlanarAt_subtype_iff hdo (x := ⟨_, hd⟩)).1
      (isPlanarAt_circle_prod_circle _)).map isOpenEmbedding_inc
    convert this
    exact Subtype.ext (Prod.ext rfl (Prod.ext rfl hq))
  have hcyl : ∀ p : Circle × ℝ, IsPlanarAt p := fun p => by
    refine IsPlanarAt.comap (f := fun p : Circle × ℝ => (p.1, (circleComplOneHomeomorph p.2).1))
      ?_ (isPlanarAt_circle_prod_circle _)
    exact IsOpenEmbedding.id.prodMap
      ((isOpen_compl_singleton (x := (1 : Circle))).isOpenEmbedding_subtypeVal.comp
        circleComplOneHomeomorph.isOpenEmbedding)
  have key : ∀ r ∈ rimR, IsPlanarAt r := by
    rintro r ⟨hr, hrt, hx⟩
    have hd := (mem_tube_iff hr).1 hrt
    have hπ := Real.pi_gt_three
    set x := Complex.arg (r.1.1 : ℂ) with hxd
    set y := Complex.arg (r.1.2.1 : ℂ) with hyd
    rw [dist2, below, absArg, absArg, sq_abs, ← hxd, ← hyd, abs_of_nonneg hx] at hd
    have hr0 : r.1.2.2 = 0 := hr
    have hx0 : 0 < x := by
      rcases hx.lt_or_eq with h | h
      · exact h
      · rw [← h] at hd
        nlinarith [sq_nonneg y]
    have hx1 : x < π := by nlinarith [sq_nonneg y]
    have hin : coordIn r = π / 2 - x := by
      rw [coordIn, hr0, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hx0.le]
    have hne : coordIn r ^ 2 + y ^ 2 ≠ 0 := by rw [hin]; nlinarith
    have hU : coordU r = 0 := by
      rw [coordU, hr0, zero_div, Real.arctan_zero, sub_zero, hin,
        show (π / 2 - x) ^ 2 + y ^ 2 = (1 / 2) ^ 2 by linarith, Real.sqrt_sq (by norm_num)]
      ring
    set v : ℂ := ⟨coordIn r, y⟩
    have hnorm : ‖v‖ = √(coordIn r ^ 2 + y ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq]
    have h := crossPoint_eq_of_polar (a := Complex.arg v) hx0 hne
      (by rw [← hnorm, Complex.norm_mul_cos_arg]) (by rw [← hnorm, Complex.norm_mul_sin_arg])
    have hmk : rimChart (Circle.exp (Complex.arg v), 0) = r := by
      refine Subtype.ext ?_
      show crossPoint _ (squeeze 0) = r.1
      rw [Circle.arg_exp (Complex.neg_pi_lt_arg v) (Complex.arg_le_pi v),
        squeeze_eq_zero.2 rfl, ← hU, h]
    exact hmk ▸ (hcyl _).map isOpenEmbedding_rimChart
  rcases le_or_gt 0 (Complex.arg (q.1.1 : ℂ)) with h | h
  · exact key q ⟨hq, ht, h⟩
  · have hf : flip q ∈ rimR := by
      have habs : absArg q.1.1⁻¹ = absArg q.1.1 := by
        have := absArg_exp (t := -Complex.arg (q.1.1 : ℂ))
          (by rw [abs_neg]; exact Complex.abs_arg_le_pi _)
        rwa [Circle.exp_neg, Circle.exp_arg, abs_neg] at this
      refine ⟨hq, ?_, ?_⟩
      · show 0 ≤ q.1.2.2 ∧ (√(absArg q.1.1⁻¹ ^ 2 + q.1.2.2 ^ 2) - π / 2) ^ 2 + _ = _
        rw [habs]
        exact ht
      · show 0 ≤ Complex.arg ((q.1.1⁻¹ : Circle) : ℂ)
        conv_rhs =>
          rw [← Circle.exp_arg q.1.1, ← Circle.exp_neg, Circle.arg_exp
            (by linarith [Real.pi_pos]) (by linarith [Complex.neg_pi_lt_arg (q.1.1 : ℂ)])]
        linarith
    exact (isPlanarAt_homeomorph_iff flip).1 (key _ hf)

/-- The sheet is a regular neighbourhood of the first three curves. -/
theorem isRegularNeighbourhood_sheet : IsRegularNeighbourhood sheet (one ∪ two ∪ three) := by
  refine ⟨isCompact_sheet, subset_interior_sheet, closure_interior_sheet,
    ⟨2, ![rimR, rimL], Fin.forall_fin_two.2 isSimpleClosedCurve_rims, ?_, ?_⟩, ?_,
    fun _ hq => isPlanarAt_of_mem_sheet hq⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact disjoint_rims | exact disjoint_rims.symm
  · rw [frontier_sheet]
    ext q
    simp [Fin.exists_fin_two]
  · convert isDeformationRetract_sheet using 1
    ext ⟨q, hq⟩
    simp only [mem_preimage, mem_union, one, two, three, grid, below, mem_ofPred_eq]
    tauto

/-- The sheet meets the fourth curve in an arc. -/
theorem nonempty_arc_homeo : Nonempty ((sheet ∩ four : Set carrier) ≃ₜ unitInterval) := by
  obtain ⟨hr1, hr2⟩ := innerRadius_bounds
  have habs : ∀ t : unitInterval, |innerRadius * (2 * (t : ℝ) - 1)| ≤ innerRadius := fun t => by
    rw [abs_mul, abs_of_pos (by linarith)]
    exact mul_le_of_le_one_right (by linarith) (abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)
  have hb : ∀ t : unitInterval,
      (Circle.exp (innerRadius * (2 * (t : ℝ) - 1)), (1 : Circle)) ∈ base :=
    fun t => by
      show 1 / 4 ≤ dist2 _
      rw [dist2, absArg_exp ((habs t).trans (by linarith)), absArg_eq_zero.2 rfl]
      have := habs t
      unfold innerRadius at this ⊢
      nlinarith
  have hm : ∀ t : unitInterval, lift ⟨_, hb t⟩ ∈ sheet ∩ four := fun t => by
    refine ⟨rfl, rfl, ?_⟩
    show absArg (Circle.exp _) ^ 2 + (0 : ℝ) ^ 2 ≤ _
    rw [absArg_exp ((habs t).trans (by linarith)), zero_pow two_ne_zero, add_zero]
    exact pow_le_pow_left₀ (abs_nonneg _) (habs t) 2
  let γ : unitInterval → (sheet ∩ four : Set carrier) := fun t => ⟨_, hm t⟩
  have hγ : Continuous γ :=
    (Continuous.subtype_mk (by fun_prop) _ : Continuous fun t => lift ⟨_, hb t⟩).subtype_mk _
  refine ⟨(hγ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective γ ⟨fun s t h => ?_, ?_⟩)).symm⟩
  · have h1 : Circle.exp (innerRadius * (2 * (s : ℝ) - 1)) =
        Circle.exp (innerRadius * (2 * (t : ℝ) - 1)) := congrArg (fun q => q.1.1.1) h
    have a := abs_le.1 (habs s)
    have b := abs_le.1 (habs t)
    have h2 := congrArg (fun z : Circle => Complex.arg (z : ℂ)) h1
    rw [Circle.arg_exp (by linarith) (by linarith),
      Circle.arg_exp (by linarith) (by linarith)] at h2
    exact Subtype.ext (by nlinarith)
  · rintro ⟨q, h0, hy, hq⟩
    set x := Complex.arg (q.1.1 : ℂ) with hx
    rw [show q.1.2.2 = 0 from h0, zero_pow two_ne_zero, add_zero] at hq
    have hle := abs_le.1
      (pow_le_pow_iff_left₀ (absArg_nonneg q.1.1) (by linarith) two_ne_zero |>.1 hq)
    refine ⟨⟨(x / innerRadius + 1) / 2, ?_, ?_⟩, Subtype.ext (Subtype.ext ?_)⟩
    · have : -1 ≤ x / innerRadius := (le_div_iff₀ (by linarith)).2 (by linarith [hle.1])
      linarith
    · have : x / innerRadius ≤ 1 := (div_le_iff₀ (by linarith)).2 (by linarith [hle.2])
      linarith
    · refine Prod.ext ?_ (Prod.ext hy.symm h0.symm)
      show Circle.exp (innerRadius * (2 * ((x / innerRadius + 1) / 2) - 1)) = q.1.1
      rw [show innerRadius * (2 * ((x / innerRadius + 1) / 2) - 1) = x by field_simp; ring, hx,
        Circle.exp_arg]

/-- The meridian circle on the top of the tube. -/
def top : Set carrier := {q | q.1 ∈ tube ∧ q.1.1 = 1}

/-- The top meridian is a simple closed curve that misses the sheet. -/
theorem top_spec : IsSimpleClosedCurve top ∧ Disjoint sheet top := by
  have hπ := Real.pi_gt_three
  have hb : ∀ w : Circle, |(w : ℂ).re| ≤ 1 ∧ |(w : ℂ).im / 2| ≤ π := fun w => by
    refine ⟨(Complex.abs_re_le_norm _).trans (Circle.norm_coe w).le, ?_⟩
    have := (Complex.abs_im_le_norm _).trans (Circle.norm_coe w).le
    rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]
    linarith
  have hmem : ∀ w : Circle,
      ((1 : Circle), Circle.exp ((w : ℂ).im / 2), π / 2 + (w : ℂ).re / 2) ∈ tube := fun w => by
    have a := abs_le.1 (hb w).1
    refine ⟨by linarith, ?_⟩
    rw [absArg_eq_zero.2 rfl, absArg_exp (hb w).2, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq (by linarith), sq_abs]
    linear_combination (1 / 4 : ℝ) * re_sq_add_im_sq w
  refine ⟨?_, Set.disjoint_left.2 fun q h0 h => ?_⟩
  · let γ : C(Circle, carrier) :=
      ⟨fun w => ⟨_, Or.inr (hmem w)⟩, Continuous.subtype_mk (by fun_prop) _⟩
    have hinj : Function.Injective γ := fun w w' h => by
      have e1 : π / 2 + (w : ℂ).re / 2 = π / 2 + (w' : ℂ).re / 2 :=
        congrArg (fun q : carrier => q.1.2.2) h
      have e2 : Circle.exp ((w : ℂ).im / 2) = Circle.exp ((w' : ℂ).im / 2) :=
        congrArg (fun q : carrier => q.1.2.1) h
      have e3 := congrArg (fun z : Circle => Complex.arg (z : ℂ)) e2
      have a := abs_le.1 ((Complex.abs_im_le_norm _).trans (Circle.norm_coe w).le)
      have b := abs_le.1 ((Complex.abs_im_le_norm _).trans (Circle.norm_coe w').le)
      rw [Circle.arg_exp (by linarith) (by linarith),
        Circle.arg_exp (by linarith) (by linarith)] at e3
      exact Subtype.ext (Complex.ext (by linarith) (by linarith))
    convert isSimpleClosedCurve_range_of_injective γ hinj
    ext q
    constructor
    · rintro ⟨⟨h0, ht⟩, hx⟩
      rw [hx, absArg_eq_zero.2 rfl, zero_pow two_ne_zero, zero_add, Real.sqrt_sq h0,
        show absArg q.1.2.1 ^ 2 = Complex.arg (q.1.2.1 : ℂ) ^ 2 from sq_abs _] at ht
      refine ⟨circlePoint (2 * (q.1.2.2 - π / 2)) (2 * Complex.arg (q.1.2.1 : ℂ))
        (by linear_combination 4 * ht), Subtype.ext ?_⟩
      refine Prod.ext hx.symm (Prod.ext ?_ ?_)
      · show Circle.exp (2 * Complex.arg (q.1.2.1 : ℂ) / 2) = q.1.2.1
        conv_rhs => rw [← Circle.exp_arg q.1.2.1]
        ring_nf
      · show π / 2 + 2 * (q.1.2.2 - π / 2) / 2 = q.1.2.2
        ring
    · rintro ⟨w, rfl⟩
      exact ⟨hmem w, rfl⟩
  · exact notMem_tube (Or.inr ⟨h0, h.2⟩) h.1

/-- The pairs of the four curves that are not next to each other are disjoint. -/
theorem disjoint_curves : Disjoint one three ∧ Disjoint one four ∧ Disjoint two four := by
  have hne : (1 : Circle) ≠ Circle.exp π := fun h => by
    have := (absArg_eq_pi (z := 1)).2 h
    rw [absArg_eq_zero.2 rfl] at this
    exact Real.pi_pos.ne this
  refine ⟨Set.disjoint_left.2 fun q h h' => hne (h'.2.symm.trans h.2),
    Set.disjoint_left.2 fun q h h' => ?_,
    Set.disjoint_left.2 fun q h h' => hne (h'.1.symm.trans h.2)⟩
  obtain ⟨hr1, hr2⟩ := innerRadius_bounds
  have h2 : π ^ 2 + q.1.2.2 ^ 2 ≤ innerRadius ^ 2 := by
    rw [← absArg_eq_pi.2 h.2]
    exact h'.2
  nlinarith [Real.pi_pos, sq_nonneg q.1.2.2]

end Surface.ChainModel
