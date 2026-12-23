import Canon.Other.Proofs.Lemmas.Analysis.SwellMonotone
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Examples
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The branches of a layer of the realisation

In the layer of a slice the realisation of a sliced diagram consists of branches, each a graph
over the height: the vertical strands, the two strands of a crossing, the two halves of an
extremum and the legs of a coupon. The strands on either side stay away from the elementary
tangle: left of `l + 1 / 8` and right of a wall that moves with them.

## Main definitions

* `Canon.SlicedTangle.Branch`, `Canon.SlicedTangle.Branch.Shows`
* `Canon.SlicedTangle.Generator.branches`: the branches of an elementary tangle.
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Canon.SlicedTangle

open RibbonGraphExamples

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A branch in a layer: the colour and direction of an end, a range of heights above the bottom of
the layer, and the position and the depth at each of these heights. -/
structure Branch (κ : Type u) where
  /-- The colour and the direction. -/
  orientedEnd : TangleEnd κ
  /-- The lowest height. -/
  lo : ℝ
  /-- The highest height. -/
  hi : ℝ
  /-- The position at a height. -/
  pos : ℝ → ℝ
  /-- The depth at a height. -/
  depth : ℝ → ℝ

/-- The point of a branch at the height `t` of the layer above height `k`. -/
def Branch.point (b : Branch κ) (k t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[b.pos t, b.depth t, k + t]

/-- A drawn point lies on the branch and has its colour, and inside the range its direction. -/
def Branch.Shows (b : Branch κ) (k : ℝ)
    (q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ t ∈ Icc b.lo b.hi, q.2.1 = b.point k t ∧ q.1 = b.orientedEnd.1 ∧
    (t ∈ Ioo b.lo b.hi → bif b.orientedEnd.2 then 0 < q.2.2 2 else q.2.2 2 < 0)

/-- What a list of pieces draws. -/
def drawnBy (l : List (κ × (ℝ → EuclideanSpace ℝ (Fin 3)))) :
    Set (κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {q | ∃ γ ∈ l, ∃ u ∈ Icc (0 : ℝ) 1, q = (γ.1, γ.2 u, directionOf (deriv γ.2 u))}

lemma drawnBy_append (l l' : List (κ × (ℝ → EuclideanSpace ℝ (Fin 3)))) :
    drawnBy (l ++ l') = drawnBy l ∪ drawnBy l' := by
  ext q
  simp only [drawnBy, List.mem_append, or_and_right, exists_or, mem_union, mem_ofPred_eq]

lemma mem_drawnBy_mapIdx {α : Type*} {l : List α}
    {f : ℕ → α → κ × (ℝ → EuclideanSpace ℝ (Fin 3))}
    {q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    q ∈ drawnBy (l.mapIdx f) ↔ ∃ j : Fin l.length, q ∈ drawnBy [f j l[j]] := by
  simp only [drawnBy, List.mem_mapIdx, List.mem_singleton, exists_eq_left, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, h⟩
    exact ⟨⟨j, hj⟩, h⟩
  · rintro ⟨j, h⟩
    exact ⟨_, ⟨j, j.isLt, rfl⟩, h⟩

/-- The third coordinate of a direction has the sign of that of the vector. -/
lemma directionOf_two_pos {v : EuclideanSpace ℝ (Fin 3)} (h : 0 < v 2) : 0 < directionOf v 2 := by
  have hv : v ≠ 0 := fun e => by simp [e] at h
  simpa [directionOf] using mul_pos (inv_pos.2 (norm_pos_iff.2 hv)) h

lemma directionOf_two_neg {v : EuclideanSpace ℝ (Fin 3)} (h : v 2 < 0) : directionOf v 2 < 0 := by
  have hv : v ≠ 0 := fun e => by simp [e] at h
  simpa [directionOf] using mul_neg_of_pos_of_neg (inv_pos.2 (norm_pos_iff.2 hv)) h

/-- An oriented piece draws the points of its upward curve, with the reversed direction when its
end points down. -/
lemma mem_drawnBy_orientPiece {a : TangleEnd κ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    q ∈ drawnBy [orientPiece a γ] ↔
      ∃ u ∈ Icc (0 : ℝ) 1, q = (a.1, γ u, bif a.2 then directionOf (deriv γ u)
        else directionOf (-deriv γ u)) := by
  simp only [drawnBy, List.mem_singleton, exists_eq_left, mem_ofPred_eq, orientPiece]
  rcases a with ⟨c, _ | _⟩
  · simp only [Bool.false_eq_true, if_false, cond_false, deriv_comp_const_sub]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by simp⟩
  · simp

/-- A point of an oriented piece lies on a branch through which its curve runs, upwards with the
end of the piece or downwards with the opposite one. -/
lemma shows_orientPiece {a : TangleEnd κ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {b : Branch κ}
    {k t u : ℝ} (ht : t ∈ Icc b.lo b.hi) (hc : b.orientedEnd.1 = a.1) (hp : γ u = b.point k t)
    (hs : t ∈ Ioo b.lo b.hi →
      b.orientedEnd = a ∧ 0 < deriv γ u 2 ∨ b.orientedEnd = a.flip ∧ deriv γ u 2 < 0) :
    b.Shows k (a.1, γ u,
      bif a.2 then directionOf (deriv γ u) else directionOf (-deriv γ u)) := by
  refine ⟨t, ht, hp, hc.symm, fun hi => ?_⟩
  rcases hs hi with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;>
    rcases a with ⟨c, _ | _⟩ <;>
    simp only [TangleEnd.flip, Bool.not_true, Bool.not_false, cond_true, cond_false]
  · exact directionOf_two_neg (by simpa using h)
  · exact directionOf_two_pos h
  · exact directionOf_two_pos (by simpa using h)
  · exact directionOf_two_neg h

/-- A piece that rises steadily from the height `h₀` to `h₀ + len` is one branch. -/
lemma shows_of_rising {a : TangleEnd κ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {b : Branch κ}
    {k h₀ len : ℝ} (hlen : 0 < len) (hlo : b.lo = h₀) (hhi : b.hi = h₀ + len)
    (ha : b.orientedEnd = a)
    (hγ : ∀ u ∈ Icc (0 : ℝ) 1, γ u = b.point k (h₀ + len * u) ∧ deriv γ u 2 = len)
    (q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (q ∈ drawnBy [orientPiece a γ] → b.Shows k q) ∧
      ∀ t ∈ Icc b.lo b.hi, ∃ q' ∈ drawnBy [orientPiece a γ], q'.2.1 = b.point k t := by
  refine ⟨fun h => ?_, fun t ht => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := mem_drawnBy_orientPiece.1 h
    refine shows_orientPiece (t := h₀ + len * u) ⟨?_, ?_⟩ (by rw [ha]) (hγ u hu).1
      fun _ => .inl ⟨ha, (hγ u hu).2 ▸ hlen⟩
    · rw [hlo]; nlinarith [hu.1]
    · rw [hhi]; nlinarith [hu.2]
  · rw [hlo, hhi] at ht
    have hu : (t - h₀) / len ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (by linarith [ht.1]) hlen.le
      · rw [div_le_one hlen]; linarith [ht.2]
    refine ⟨_, mem_drawnBy_orientPiece.2 ⟨_, hu, rfl⟩, ?_⟩
    simp only [(hγ _ hu).1]
    rw [mul_div_cancel₀ _ hlen.ne', add_sub_cancel]

/-! ### Derivatives of the curves -/

lemma hasDerivAt_swell (t : ℝ) : HasDerivAt swell (deriv swell t) t :=
  (contDiff_swell.differentiable (by simp) t).hasDerivAt

lemma differentiable_overDepth : Differentiable ℝ overDepth := fun t =>
  ((contDiff_swell.differentiable (by simp) (2 * t)).comp t
    (differentiableAt_id.const_mul (2 : ℝ))).neg

lemma deriv_risingCurve_two (k a b : ℝ) {y : ℝ → ℝ} (hy : Differentiable ℝ y) (u : ℝ) :
    deriv (risingCurve k a b y) u 2 = 1 := by
  unfold risingCurve
  rw [deriv_vec ((hasDerivAt_swell u).const_mul (b - a) |>.const_add a) (hy u).hasDerivAt
    ((hasDerivAt_id' u).const_add k)]
  simp

lemma deriv_leg_two (a c z u : ℝ) :
    deriv (fun u => (!₂[a + c * swell u, 0, z + u / 3] : EuclideanSpace ℝ (Fin 3))) u 2 =
      1 / 3 := by
  rw [deriv_vec ((hasDerivAt_swell u).const_mul c |>.const_add a) (hasDerivAt_const u (0 : ℝ))
    (((hasDerivAt_id' u).div_const 3).const_add z)]
  simp

lemma deriv_cupCurve_two (k a u : ℝ) :
    deriv (cupCurve k a) u 2 = -(π * cos (π * u) / 4) := by
  unfold cupCurve
  rw [deriv_vec ((hasDerivAt_swell u).const_add a) (hasDerivAt_const u (0 : ℝ))
    (((((hasDerivAt_id' u).const_mul π).sin).div_const 4).const_sub (k + 1))]
  simp [mul_comm]

lemma deriv_capCurve_two (k a u : ℝ) :
    deriv (capCurve k a) u 2 = π * cos (π * u) / 4 := by
  unfold capCurve
  rw [deriv_vec ((hasDerivAt_swell u).const_add a) (hasDerivAt_const u (0 : ℝ))
    (((((hasDerivAt_id' u).const_mul π).sin).div_const 4).const_add k)]
  simp [mul_comm]

/-- The parameter on the first half of an extremum at the distance `y` from its line. -/
def extremumParam (y : ℝ) : ℝ := arcsin (4 * y) / π

lemma extremumParam_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1 / 4)) :
    extremumParam y ∈ Icc (0 : ℝ) (1 / 2) := by
  refine ⟨div_nonneg (arcsin_nonneg.2 (by linarith [hy.1])) pi_pos.le, ?_⟩
  rw [extremumParam, div_le_iff₀ pi_pos]
  linarith [arcsin_le_pi_div_two (4 * y)]

lemma sin_extremumParam {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1 / 4)) :
    sin (π * extremumParam y) = 4 * y := by
  rw [extremumParam, mul_div_cancel₀ _ pi_ne_zero,
    sin_arcsin (by linarith [hy.1]) (by linarith [hy.2])]

lemma extremumParam_sin {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
    extremumParam (sin (π * u) / 4) = u := by
  rw [extremumParam, mul_div_cancel₀ _ (four_ne_zero' ℝ), arcsin_sin
    (by nlinarith [pi_pos, hu.1]) (by nlinarith [pi_pos, hu.2]), mul_div_cancel_left₀ _ pi_ne_zero]

lemma extremumParam_sin' {u : ℝ} (hu : u ∈ Icc (1 / 2 : ℝ) 1) :
    extremumParam (sin (π * u) / 4) = 1 - u := by
  rw [← sin_pi_sub, show π - π * u = π * (1 - u) by ring]
  exact extremumParam_sin ⟨by linarith [hu.2], by linarith [hu.1]⟩

lemma extremumParam_lt_half {y : ℝ} (h : y < 1 / 4) : extremumParam y < 1 / 2 := by
  rw [extremumParam, div_lt_iff₀ pi_pos]
  linarith [arcsin_lt_pi_div_two.2 (show 4 * y < 1 by linarith)]

/-- The parameter is at least the distance from the line. -/
lemma le_extremumParam {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1 / 4)) : y ≤ extremumParam y := by
  have h := extremumParam_mem hy
  have := sin_le (mul_nonneg pi_pos.le h.1)
  rw [sin_extremumParam hy] at this
  nlinarith [pi_le_four, h.1]

lemma sin_pi_mul_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : sin (π * u) / 4 ∈ Icc (0 : ℝ) (1 / 4) :=
  ⟨div_nonneg (sin_nonneg_of_mem_Icc
      ⟨mul_nonneg pi_pos.le hu.1, mul_le_of_le_one_right pi_pos.le hu.2⟩) (by norm_num),
    by linarith [sin_le_one (π * u)]⟩

lemma cos_pi_mul_pos {u : ℝ} (h : u ∈ Ico (0 : ℝ) (1 / 2)) : 0 < cos (π * u) :=
  cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos, h.1], by nlinarith [pi_pos, h.2]⟩

lemma cos_pi_mul_neg {u : ℝ} (h : u ∈ Ioc (1 / 2 : ℝ) 1) : cos (π * u) < 0 :=
  cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [pi_pos, h.1]) (by nlinarith [pi_pos, h.2])

/-! ### The branches of an elementary tangle -/

/-- A strand that rises through the layer from `x` to `y`. -/
def risingBranch (a : TangleEnd κ) (x y : ℝ) (depth : ℝ → ℝ) : Branch κ :=
  ⟨a, 0, 1, fun t => x + (y - x) * swell t, depth⟩

/-- A leg in the lowest third of the layer. -/
def lowerLeg (a : TangleEnd κ) (x y : ℝ) : Branch κ :=
  ⟨a, 0, 1 / 3, fun t => x + (y - x) * swell (3 * t), fun _ => 0⟩

/-- A leg in the highest third of the layer. -/
def upperLeg (a : TangleEnd κ) (x y : ℝ) : Branch κ :=
  ⟨a, 2 / 3, 1, fun t => x + (y - x) * swell (3 * t - 2), fun _ => 0⟩

/-- The number of branches of an elementary tangle. -/
def Generator.numBranches : Generator κ Coupon → ℕ
  | .crossing _ _ _ => 2
  | .cup _ => 2
  | .cap _ => 2
  | @Generator.coupon _ _ s t _ => s.length + t.length

/-- The branches of an elementary tangle with `l` strands to its left. -/
def Generator.branches (l : ℝ) : (g : Generator κ Coupon) → Fin g.numBranches → Branch κ
  | .crossing a b o =>
    ![risingBranch a (l + 1) (l + 2) (if o then overDepth else 0),
      risingBranch b (l + 2) (l + 1) (if o then 0 else overDepth)]
  | .cup a =>
    ![⟨a, 3 / 4, 1, fun t => l + 1 + swell (extremumParam (1 - t)), fun _ => 0⟩,
      ⟨a.flip, 3 / 4, 1, fun t => l + 2 - swell (extremumParam (1 - t)), fun _ => 0⟩]
  | .cap a =>
    ![⟨a, 0, 1 / 4, fun t => l + 1 + swell (extremumParam t), fun _ => 0⟩,
      ⟨a.flip, 0, 1 / 4, fun t => l + 2 - swell (extremumParam t), fun _ => 0⟩]
  | @Generator.coupon _ _ s t _ =>
    Fin.append
      (fun j : Fin s.length => lowerLeg s[j] (l + ((j : ℕ) + 1))
        (l + 1 / 4 + (((j : ℕ) + 1 : ℝ) / (s.length + 1)) / 2))
      fun j : Fin t.length => upperLeg t[j]
        (l + 1 / 4 + (((j : ℕ) + 1 : ℝ) / (t.length + 1)) / 2) (l + ((j : ℕ) + 1))

lemma shows_risingCurve (a : TangleEnd κ) (k x y : ℝ) {depth : ℝ → ℝ}
    (hd : Differentiable ℝ depth)
    (q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (q ∈ drawnBy [orientPiece a (risingCurve k x y depth)] →
        (risingBranch a x y depth).Shows k q) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ q' ∈ drawnBy [orientPiece a (risingCurve k x y depth)],
        q'.2.1 = (risingBranch a x y depth).point k t :=
  shows_of_rising (b := risingBranch a x y depth) (h₀ := 0) one_pos rfl
    (by norm_num [risingBranch]) rfl
    (fun u _ => ⟨by rw [zero_add, one_mul]; rfl, deriv_risingCurve_two k x y hd u⟩) q

lemma shows_lowerLeg (a : TangleEnd κ) (k x y : ℝ)
    (q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (q ∈ drawnBy [orientPiece a fun u => !₂[x + (y - x) * swell u, 0, k + u / 3]] →
        (lowerLeg a x y).Shows k q) ∧
      ∀ t ∈ Icc (0 : ℝ) (1 / 3),
        ∃ q' ∈ drawnBy [orientPiece a fun u => !₂[x + (y - x) * swell u, 0, k + u / 3]],
          q'.2.1 = (lowerLeg a x y).point k t :=
  shows_of_rising (b := lowerLeg a x y) (h₀ := 0) (len := 1 / 3) (by norm_num) rfl
    (by norm_num [lowerLeg]) rfl
    (fun u _ => ⟨by simp only [Branch.point, lowerLeg]; ring_nf, deriv_leg_two _ _ _ u⟩) q

lemma shows_upperLeg (a : TangleEnd κ) (k x y : ℝ)
    (q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (q ∈ drawnBy [orientPiece a fun u => !₂[x + (y - x) * swell u, 0, k + 2 / 3 + u / 3]] →
        (upperLeg a x y).Shows k q) ∧
      ∀ t ∈ Icc (2 / 3 : ℝ) 1,
        ∃ q' ∈ drawnBy [orientPiece a fun u => !₂[x + (y - x) * swell u, 0, k + 2 / 3 + u / 3]],
          q'.2.1 = (upperLeg a x y).point k t :=
  shows_of_rising (b := upperLeg a x y) (h₀ := 2 / 3) (len := 1 / 3) (by norm_num) rfl
    (by norm_num [upperLeg]) rfl
    (fun u _ => ⟨by simp only [Branch.point, upperLeg]; ring_nf, deriv_leg_two _ _ _ u⟩) q

/-- An elementary tangle draws its branches. -/
theorem Generator.shows_branches (k l : ℝ) (g : Generator κ Coupon) :
    (∀ q ∈ drawnBy (g.pieces k l), ∃ i, (g.branches l i).Shows k q) ∧
      ∀ i, ∀ t ∈ Icc (g.branches l i).lo (g.branches l i).hi,
        ∃ q ∈ drawnBy (g.pieces k l), q.2.1 = (g.branches l i).point k t := by
  cases g with
  | crossing a b o =>
    have hd : ∀ f : Bool, Differentiable ℝ (if f then overDepth else 0) := fun f => by
      cases f
      exacts [differentiable_const 0, differentiable_overDepth]
    have hd' : ∀ f : Bool, Differentiable ℝ (if f then 0 else overDepth) := fun f => by
      cases f
      exacts [differentiable_overDepth, differentiable_const 0]
    simp only [Generator.pieces]
    rw [← List.singleton_append, drawnBy_append]
    refine ⟨fun q hq => ?_, Fin.forall_fin_two.2 ⟨fun t ht => ?_, fun t ht => ?_⟩⟩
    · rcases hq with h | h
      exacts [⟨(0 : Fin 2), (shows_risingCurve a k _ _ (hd o) q).1 h⟩,
        ⟨(1 : Fin 2), (shows_risingCurve b k _ _ (hd' o) q).1 h⟩]
    · obtain ⟨q, hq, e⟩ := (shows_risingCurve a k (l + 1) (l + 2) (hd o) ⟨a.1, 0, 0⟩).2 t ht
      exact ⟨q, .inl hq, e⟩
    · obtain ⟨q, hq, e⟩ := (shows_risingCurve b k (l + 2) (l + 1) (hd' o) ⟨a.1, 0, 0⟩).2 t ht
      exact ⟨q, .inr hq, e⟩
  | cup a =>
    simp only [Generator.pieces]
    have hk : ∀ u, k + (1 - sin (π * u) / 4) = k + 1 - sin (π * u) / 4 := fun u => by ring
    refine ⟨fun q hq => ?_, Fin.forall_fin_two.2 ⟨fun t ht => ?_, fun t ht => ?_⟩⟩
    · obtain ⟨u, hu, rfl⟩ := mem_drawnBy_orientPiece.1 hq
      obtain ⟨hy0, hy1⟩ := sin_pi_mul_mem hu
      rcases le_total u (1 / 2) with h | h
      · refine ⟨(0 : Fin 2), shows_orientPiece (t := 1 - sin (π * u) / 4)
          (show 1 - sin (π * u) / 4 ∈ Icc (3 / 4 : ℝ) 1 from ⟨by linarith, by linarith⟩)
          (by simp [Generator.branches, TangleEnd.flip]) ?_
          fun hi => .inr ⟨by simp [Generator.branches], ?_⟩⟩
        · simp [Generator.branches, Branch.point, cupCurve, extremumParam_sin ⟨hu.1, h⟩, hk]
        · have hu2 : u ≠ 1 / 2 := fun e => by
            obtain ⟨hi, -⟩ : 1 - sin (π * u) / 4 ∈ Ioo (3 / 4 : ℝ) 1 := hi
            rw [e, mul_one_div, sin_pi_div_two] at hi
            norm_num at hi
          rw [deriv_cupCurve_two]
          have := cos_pi_mul_pos ⟨hu.1, h.lt_of_ne hu2⟩
          nlinarith [pi_pos]
      · refine ⟨(1 : Fin 2), shows_orientPiece (t := 1 - sin (π * u) / 4)
          (show 1 - sin (π * u) / 4 ∈ Icc (3 / 4 : ℝ) 1 from ⟨by linarith, by linarith⟩)
          (by simp [Generator.branches, TangleEnd.flip]) ?_
          fun hi => .inl ⟨by simp [Generator.branches], ?_⟩⟩
        · simp [Generator.branches, Branch.point, cupCurve, extremumParam_sin' ⟨h, hu.2⟩, hk,
            swell_one_sub]
          ring
        · have hu2 : u ≠ 1 / 2 := fun e => by
            obtain ⟨hi, -⟩ : 1 - sin (π * u) / 4 ∈ Ioo (3 / 4 : ℝ) 1 := hi
            rw [e, mul_one_div, sin_pi_div_two] at hi
            norm_num at hi
          rw [deriv_cupCurve_two]
          have := cos_pi_mul_neg ⟨h.lt_of_ne' hu2, hu.2⟩
          nlinarith [pi_pos]
    all_goals
      have hy : 1 - t ∈ Icc (0 : ℝ) (1 / 4) := by
        simp only [Generator.branches, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc] at ht
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      obtain ⟨hp0, hp1⟩ := extremumParam_mem hy
    · refine ⟨_, mem_drawnBy_orientPiece.2 ⟨extremumParam (1 - t), ⟨hp0, by linarith⟩, rfl⟩, ?_⟩
      simp [Generator.branches, Branch.point, cupCurve, sin_extremumParam hy]
      ring
    · refine ⟨_, mem_drawnBy_orientPiece.2
        ⟨1 - extremumParam (1 - t), ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
      simp [Generator.branches, Branch.point, cupCurve, swell_one_sub,
        show π * (1 - extremumParam (1 - t)) = π - π * extremumParam (1 - t) by ring,
        sin_pi_sub, sin_extremumParam hy]
      constructor <;> ring
  | cap a =>
    simp only [Generator.pieces]
    refine ⟨fun q hq => ?_, Fin.forall_fin_two.2 ⟨fun t ht => ?_, fun t ht => ?_⟩⟩
    · obtain ⟨u, hu, rfl⟩ := mem_drawnBy_orientPiece.1 hq
      obtain ⟨hy0, hy1⟩ := sin_pi_mul_mem hu
      rcases le_total u (1 / 2) with h | h
      · refine ⟨(0 : Fin 2), shows_orientPiece (t := sin (π * u) / 4) ⟨hy0, hy1⟩
          (by simp [Generator.branches, TangleEnd.flip]) ?_
          fun hi => .inl ⟨by simp [Generator.branches], ?_⟩⟩
        · simp [Generator.branches, Branch.point, capCurve, extremumParam_sin ⟨hu.1, h⟩]
        · have hu2 : u ≠ 1 / 2 := fun e => by
            obtain ⟨-, hi⟩ : sin (π * u) / 4 ∈ Ioo (0 : ℝ) (1 / 4) := hi
            rw [e, mul_one_div, sin_pi_div_two] at hi
            linarith
          rw [deriv_capCurve_two]
          have := cos_pi_mul_pos ⟨hu.1, h.lt_of_ne hu2⟩
          positivity
      · refine ⟨(1 : Fin 2), shows_orientPiece (t := sin (π * u) / 4) ⟨hy0, hy1⟩
          (by simp [Generator.branches, TangleEnd.flip]) ?_
          fun hi => .inr ⟨by simp [Generator.branches], ?_⟩⟩
        · simp [Generator.branches, Branch.point, capCurve, extremumParam_sin' ⟨h, hu.2⟩,
            swell_one_sub]
          ring
        · have hu2 : u ≠ 1 / 2 := fun e => by
            obtain ⟨-, hi⟩ : sin (π * u) / 4 ∈ Ioo (0 : ℝ) (1 / 4) := hi
            rw [e, mul_one_div, sin_pi_div_two] at hi
            linarith
          rw [deriv_capCurve_two]
          have := cos_pi_mul_neg ⟨h.lt_of_ne' hu2, hu.2⟩
          nlinarith [pi_pos]
    all_goals
      have hy : t ∈ Icc (0 : ℝ) (1 / 4) := by simpa [Generator.branches] using ht
      obtain ⟨hp0, hp1⟩ := extremumParam_mem hy
    · refine ⟨_, mem_drawnBy_orientPiece.2 ⟨extremumParam t, ⟨hp0, by linarith⟩, rfl⟩, ?_⟩
      simp [Generator.branches, Branch.point, capCurve, sin_extremumParam hy]
    · refine ⟨_, mem_drawnBy_orientPiece.2
        ⟨1 - extremumParam t, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
      simp [Generator.branches, Branch.point, capCurve, swell_one_sub,
        show π * (1 - extremumParam t) = π - π * extremumParam t by ring, sin_pi_sub,
        sin_extremumParam hy]
      ring
  | @coupon s t box =>
    simp only [Generator.pieces, drawnBy_append]
    refine ⟨fun q hq => ?_, Fin.addCases (fun j u hu => ?_) fun j u hu => ?_⟩
    · rcases hq with h | h <;> obtain ⟨j, hj⟩ := mem_drawnBy_mapIdx.1 h
      · refine ⟨Fin.castAdd _ j, ?_⟩
        simpa [Generator.branches] using (shows_lowerLeg _ k _ _ q).1 hj
      · refine ⟨Fin.natAdd _ j, ?_⟩
        simpa [Generator.branches] using (shows_upperLeg _ k _ _ q).1 hj
    · simp only [Generator.branches, Fin.append_left] at hu ⊢
      obtain ⟨q, hq, e⟩ := (shows_lowerLeg _ k _ _ ⟨(s[j]).1, 0, 0⟩).2 u hu
      exact ⟨q, .inl (mem_drawnBy_mapIdx.2 ⟨j, hq⟩), e⟩
    · simp only [Generator.branches, Fin.append_right] at hu ⊢
      obtain ⟨q, hq, e⟩ := (shows_upperLeg _ k _ _ ⟨(t[j]).1, 0, 0⟩).2 u hu
      exact ⟨q, .inr (mem_drawnBy_mapIdx.2 ⟨j, hq⟩), e⟩

/-! ### The walls -/

/-- The wall to the right of an elementary tangle with `l` strands to its left, at the height `t`
of the layer. -/
def Generator.rightWall (l : ℝ) (g : Generator κ Coupon) (t : ℝ) : ℝ :=
  l + 7 / 8 + (g.src.length + (g.tgt.length - g.src.length : ℝ) * swell t)

lemma Generator.continuous_rightWall (l : ℝ) (g : Generator κ Coupon) :
    Continuous (g.rightWall l) :=
  continuous_const.add (continuous_const.add (continuous_const.mul contDiff_swell.continuous))

lemma Generator.lt_rightWall (l : ℝ) (g : Generator κ Coupon) (t : ℝ) :
    l + 1 / 8 < g.rightWall l t := by
  have h0 : (0 : ℝ) ≤ g.src.length * (1 - swell t) + g.tgt.length * swell t :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (swell_le_one t)))
      (mul_nonneg (Nat.cast_nonneg _) (swell_nonneg t))
  rw [Generator.rightWall]
  linarith

/-- The branches of an elementary tangle lie right of `l + 1 / 4` and left of the right wall, at a
depth between `-1` and `0`. -/
theorem Generator.branches_mem (l : ℝ) (g : Generator κ Coupon) (i : Fin g.numBranches) {t : ℝ}
    (ht : t ∈ Icc (g.branches l i).lo (g.branches l i).hi) :
    t ∈ Icc (0 : ℝ) 1 ∧ l + 1 / 4 ≤ (g.branches l i).pos t ∧
      (g.branches l i).pos t < g.rightWall l t ∧ (g.branches l i).depth t ∈ Icc (-1 : ℝ) 0 := by
  have h0 := swell_nonneg
  have h1 := swell_le_one
  cases g with
  | crossing a b o =>
    have hd : ∀ (f : Bool) s, (if f then overDepth else 0) s ∈ Icc (-1 : ℝ) 0 := fun f s => by
      cases f <;> simp [overDepth, swell_nonneg, swell_le_one]
    revert ht
    revert i
    refine Fin.forall_fin_two.2 ⟨fun ht => ?_, fun ht => ?_⟩ <;>
      simp only [Generator.branches, risingBranch, Generator.rightWall, Generator.src,
        Generator.tgt, List.length_cons, List.length_nil, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] at ht ⊢ <;>
      refine ⟨ht, by linarith [h0 t, h1 t], by push_cast; linarith [h0 t, h1 t], ?_⟩
    · exact hd o t
    · cases o
      exacts [hd true t, hd false t]
  | cup a =>
    revert ht
    revert i
    refine Fin.forall_fin_two.2 ⟨fun ht => ?_, fun ht => ?_⟩ <;>
      simp only [Generator.branches, Generator.rightWall, Generator.src, Generator.tgt,
        List.length_cons, List.length_nil, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] at ht ⊢ <;>
      obtain ⟨ht0, ht1⟩ := ht <;>
      have hy : 1 - t ∈ Icc (0 : ℝ) (1 / 4) := ⟨by linarith, by linarith⟩ <;>
      obtain ⟨hp0, hp1⟩ := extremumParam_mem hy <;>
      have hs : swell (extremumParam (1 - t)) ≤ 1 / 2 :=
        swell_half ▸ swell_le_swell ⟨hp0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hp1 <;>
      have hp : swell (1 - t) ≤ swell (extremumParam (1 - t)) :=
        swell_le_swell ⟨hy.1, by linarith⟩ ⟨hp0, by linarith⟩ (le_extremumParam hy) <;>
      refine ⟨⟨by linarith, ht1⟩, by linarith [h0 (extremumParam (1 - t))], ?_,
        by norm_num⟩ <;>
      push_cast <;> linarith [swell_one_sub t, h0 (extremumParam (1 - t))]
  | cap a =>
    revert ht
    revert i
    refine Fin.forall_fin_two.2 ⟨fun ht => ?_, fun ht => ?_⟩ <;>
      simp only [Generator.branches, Generator.rightWall, Generator.src, Generator.tgt,
        List.length_cons, List.length_nil, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] at ht ⊢ <;>
      obtain ⟨hp0, hp1⟩ := extremumParam_mem ht <;>
      have hs : swell (extremumParam t) ≤ 1 / 2 :=
        swell_half ▸ swell_le_swell ⟨hp0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hp1 <;>
      have hp : swell t ≤ swell (extremumParam t) :=
        swell_le_swell ⟨ht.1, by linarith [ht.2]⟩ ⟨hp0, by linarith⟩ (le_extremumParam ht) <;>
      refine ⟨⟨ht.1, by linarith [ht.2]⟩, by linarith [h0 (extremumParam t)], ?_,
        by norm_num⟩ <;>
      push_cast <;> linarith [h0 (extremumParam t)]
  | @coupon s u box =>
    have hfrac : ∀ n : ℕ, ∀ j : Fin n, 0 < ((j : ℕ) + 1 : ℝ) / (n + 1) ∧
        ((j : ℕ) + 1 : ℝ) / (n + 1) ≤ 1 := fun n j => by
      refine ⟨div_pos (by positivity) (by positivity), (div_le_one (by positivity)).2 ?_⟩
      exact_mod_cast Nat.succ_le_succ j.isLt.le
    revert ht
    refine Fin.addCases (fun j ht => ?_) (fun j ht => ?_) i <;>
      simp only [Generator.branches, Fin.append_left, Fin.append_right, lowerLeg, upperLeg,
        Generator.rightWall, Generator.src, Generator.tgt] at ht ⊢ <;>
      obtain ⟨ht0, ht1⟩ := ht
    · obtain ⟨hf0, hf1⟩ := hfrac _ j
      have hj : ((j : ℕ) + 1 : ℝ) ≤ s.length := by exact_mod_cast j.isLt
      have hs : swell t ≤ swell (3 * t) :=
        swell_le_swell ⟨ht0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      refine ⟨⟨ht0, by linarith⟩, ?_, ?_, by norm_num⟩
      · nlinarith [mul_nonneg (h0 (3 * t)) hf0.le, mul_nonneg (sub_nonneg.2 (h1 (3 * t)))
          (j : ℕ).cast_nonneg (α := ℝ), h1 (3 * t), h0 (3 * t)]
      · nlinarith [mul_le_mul_of_nonneg_left hs (s.length : ℕ).cast_nonneg (α := ℝ),
          mul_le_mul_of_nonneg_left hj (sub_nonneg.2 (h1 (3 * t))),
          mul_le_mul_of_nonneg_left hf1 (h0 (3 * t)),
          mul_nonneg (u.length : ℕ).cast_nonneg (α := ℝ) (h0 t), h1 (3 * t), h0 (3 * t)]
    · obtain ⟨hf0, hf1⟩ := hfrac _ j
      have hj : ((j : ℕ) + 1 : ℝ) ≤ u.length := by exact_mod_cast j.isLt
      have hs : swell (3 * t - 2) ≤ swell t :=
        swell_le_swell ⟨by linarith, by linarith⟩ ⟨by linarith, ht1⟩ (by linarith)
      refine ⟨⟨by linarith, ht1⟩, ?_, ?_, by norm_num⟩
      · nlinarith [mul_nonneg (sub_nonneg.2 (h1 (3 * t - 2))) hf0.le,
          mul_nonneg (h0 (3 * t - 2)) (j : ℕ).cast_nonneg (α := ℝ), h1 (3 * t - 2),
          h0 (3 * t - 2)]
      · nlinarith [mul_le_mul_of_nonneg_left hs (u.length : ℕ).cast_nonneg (α := ℝ),
          mul_le_mul_of_nonneg_left hj (h0 (3 * t - 2)),
          mul_le_mul_of_nonneg_left hf1 (sub_nonneg.2 (h1 (3 * t - 2))),
          mul_nonneg (s.length : ℕ).cast_nonneg (α := ℝ) (sub_nonneg.2 (h1 t)),
          h1 (3 * t - 2), h0 (3 * t - 2)]

/-- Two branches through one point have one colour, and are one inside the range of the first. -/
theorem Generator.branches_eq_of_point_eq (k l : ℝ) (g : Generator κ Coupon)
    {i i' : Fin g.numBranches} {t t' : ℝ} (hi : t ∈ Icc (g.branches l i).lo (g.branches l i).hi)
    (hi' : t' ∈ Icc (g.branches l i').lo (g.branches l i').hi)
    (h : (g.branches l i).point k t = (g.branches l i').point k t') :
    (g.branches l i).orientedEnd.1 = (g.branches l i').orientedEnd.1 ∧
      (t ∈ Ioo (g.branches l i).lo (g.branches l i).hi → i = i') := by
  obtain rfl : t' = t := by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    simpa [Branch.point] using this.symm
  have hx : (g.branches l i).pos t' = (g.branches l i').pos t' :=
    by simpa [Branch.point] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have hy : (g.branches l i).depth t' = (g.branches l i').depth t' :=
    by simpa [Branch.point] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  suffices hor : i = i' ∨ (g.branches l i).orientedEnd.1 = (g.branches l i').orientedEnd.1 ∧
      t' ∉ Ioo (g.branches l i).lo (g.branches l i).hi from
    hor.elim (fun e => ⟨e ▸ rfl, fun _ => e⟩) fun hh => ⟨hh.1, fun ho => absurd ho hh.2⟩
  by_contra hor
  push Not at hor
  obtain ⟨hne, himp⟩ := hor
  cases g with
  | crossing a b o =>
    have key : swell t' = 1 / 2 → (if o then overDepth else 0) t' ≠
        (if o then 0 else overDepth) t' := fun e => by
      have ht : t' ∈ Icc (0 : ℝ) 1 := (Generator.branches_mem l _ i' hi').1
      have : t' = 1 / 2 := strictMonoOn_swell.injOn ht (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
        (e.trans swell_half.symm)
      subst this
      cases o <;> simp [overDepth_half, -one_div]
    obtain rfl | rfl : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := Fin.exists_fin_two.1 ⟨i, rfl⟩ <;>
      obtain rfl | rfl : i' = (0 : Fin 2) ∨ i' = (1 : Fin 2) := Fin.exists_fin_two.1 ⟨i', rfl⟩ <;>
      first | exact hne rfl | simp [Generator.branches, risingBranch] at hx hy
    · exact key (by linarith) hy
    · exact key (by linarith) hy.symm
  | cup a =>
    replace hi := himp (by
      revert i i'
      simp [Fin.forall_fin_two, Generator.branches, TangleEnd.flip, numBranches])
    obtain rfl | rfl : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := Fin.exists_fin_two.1 ⟨i, rfl⟩ <;>
      obtain rfl | rfl : i' = (0 : Fin 2) ∨ i' = (1 : Fin 2) := Fin.exists_fin_two.1 ⟨i', rfl⟩ <;>
      first | exact hne rfl | simp [Generator.branches] at hx hi hi'
    all_goals
      have hy' : 1 - t' ∈ Icc (0 : ℝ) (1 / 4) := ⟨by linarith [hi.2], by linarith [hi.1]⟩
      have := (swell_lt_half_iff ⟨(extremumParam_mem hy').1,
        by linarith [(extremumParam_mem hy').2]⟩).2 (extremumParam_lt_half (by linarith [hi.1]))
      linarith
  | cap a =>
    replace hi := himp (by
      revert i i'
      simp [Fin.forall_fin_two, Generator.branches, TangleEnd.flip, numBranches])
    obtain rfl | rfl : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := Fin.exists_fin_two.1 ⟨i, rfl⟩ <;>
      obtain rfl | rfl : i' = (0 : Fin 2) ∨ i' = (1 : Fin 2) := Fin.exists_fin_two.1 ⟨i', rfl⟩ <;>
      first | exact hne rfl | simp [Generator.branches] at hx hi hi'
    all_goals
      have hy' : t' ∈ Icc (0 : ℝ) (1 / 4) := ⟨hi.1.le, by linarith [hi.2]⟩
      have := (swell_lt_half_iff ⟨(extremumParam_mem hy').1,
        by linarith [(extremumParam_mem hy').2]⟩).2 (extremumParam_lt_half (by linarith [hi.2]))
      linarith
  | @coupon s u box =>
    have hinj : ∀ {n : ℕ} {c : ℝ} {j j' : Fin n}, c ∈ Icc (0 : ℝ) 1 →
        (1 - c) * ((j : ℕ) + 1) + c * (((j : ℕ) + 1 : ℝ) / (n + 1) / 2) =
          (1 - c) * ((j' : ℕ) + 1) + c * (((j' : ℕ) + 1 : ℝ) / (n + 1) / 2) → j = j' := by
      intro n c j j' hc e
      have hpos : 0 < (1 - c) + c / (n + 1) / 2 := by
        rcases hc.2.eq_or_lt with rfl | hlt
        · simp; positivity
        · have := div_nonneg (div_nonneg hc.1 (by positivity : (0 : ℝ) ≤ n + 1)) zero_le_two
          linarith
      have e' : ((j : ℕ) - (j' : ℕ) : ℝ) * ((1 - c) + c / (n + 1) / 2) = 0 := by
        linear_combination e
      exact Fin.ext (by exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 e').resolve_right hpos.ne'))
    clear himp
    revert hi hi' hx hne
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      refine Fin.addCases (fun j' => ?_) (fun j' => ?_) i' <;>
      intro hi' hi hx hne <;>
      simp only [Generator.branches, Fin.append_left, Fin.append_right, lowerLeg, upperLeg,
        mem_Icc] at hi hi' hx
    · refine hne (congrArg _ (hinj (c := swell (3 * t')) ⟨swell_nonneg _, swell_le_one _⟩ ?_))
      linear_combination hx
    · linarith [hi.2, hi'.1]
    · linarith [hi.1, hi'.2]
    · refine hne (congrArg _ (hinj (c := 1 - swell (3 * t' - 2))
        ⟨sub_nonneg.2 (swell_le_one _), sub_le_self _ (swell_nonneg _)⟩ ?_))
      linear_combination hx

end Canon.SlicedTangle

end
