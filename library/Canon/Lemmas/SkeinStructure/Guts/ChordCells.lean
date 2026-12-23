/-
The cells into which disjoint chords cut the disc.
-/
import Canon.Lemmas.SkeinStructure.Guts.DiscChords
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The cells of disjoint chords

Disjoint chords cut the disc into convex cells.  The cell of a point is cut out by the chords that
lie on it, and each of these lies on it as a whole.

## Main definitions

* `SkeinStructure.Guts.chordCell`: the closed cell of a point.

## Main results

* `SkeinStructure.Guts.chordMap_exp`: the side of a point of the rim.
* `SkeinStructure.Guts.connectedComponentIn_chords`, `SkeinStructure.Guts.closure_chords`: the
  cell is the closure of a component off the chords.
* `SkeinStructure.Guts.mem_chordCell_of_chord`: a chord meeting a cell lies on it.
* `SkeinStructure.Guts.chordCell_eq_of_bordering`: the chords on a cell cut it out.
-/

open Set Metric Topology
open scoped ComplexConjugate

noncomputable section

namespace SkeinStructure.Guts

/-- The side of a point of the rim with respect to a chord, by the angles. -/
theorem chordMap_exp (a b c : ℝ) :
    chordMap (Circle.exp a) (Circle.exp b) (Circle.exp c) =
      4 * Real.sin ((b - a) / 2) * Real.sin ((c - a) / 2) * Real.sin ((c - b) / 2) := by
  have e : chordMap (Circle.exp a) (Circle.exp b) (Circle.exp c) =
      Real.sin (c - b) - Real.sin (c - a) + Real.sin (b - a) := by
    simp only [chordMap_apply, Circle.coe_exp, map_sub, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.sin_sub]
    ring
  rw [e]
  obtain ⟨x, rfl⟩ : ∃ x, b = a + 2 * x := ⟨(b - a) / 2, by ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, c = a + 2 * y := ⟨(c - a) / 2, by ring⟩
  rw [show a + 2 * y - (a + 2 * x) = 2 * (y - x) by ring, show a + 2 * y - a = 2 * y by ring,
    show a + 2 * x - a = 2 * x by ring, mul_div_cancel_left₀ x two_ne_zero,
    mul_div_cancel_left₀ y two_ne_zero, mul_div_cancel_left₀ (y - x) two_ne_zero,
    Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul, Real.cos_sub, Real.sin_sub]
  linear_combination (2 * Real.sin y * Real.cos y) * Real.sin_sq_add_cos_sq x -
    (2 * Real.sin x * Real.cos x) * Real.sin_sq_add_cos_sq y

/-- A point of the rim past both ends of a chord is on the positive side, one between them on
the negative side. -/
theorem chordMap_exp_neg_iff {a b c : ℝ} (hab : a < b) (hb : b < a + 2 * Real.pi) (hac : a ≤ c)
    (hc : c < a + 2 * Real.pi) :
    chordMap (Circle.exp a) (Circle.exp b) (Circle.exp c) < 0 ↔ a < c ∧ c < b := by
  rw [chordMap_exp]
  have h1 : 0 < Real.sin ((b - a) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rcases hac.eq_or_lt with rfl | hac
  · simp
  have h2 : 0 < Real.sin ((c - a) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  constructor
  · intro h
    refine ⟨hac, ?_⟩
    by_contra! hbc
    have h3 : 0 ≤ Real.sin ((c - b) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have : 0 ≤ 4 * Real.sin ((b - a) / 2) * Real.sin ((c - a) / 2) * Real.sin ((c - b) / 2) := by
      positivity
    linarith
  · rintro ⟨-, hcb⟩
    have h3 : Real.sin ((c - b) / 2) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    exact mul_neg_of_pos_of_neg (by positivity) h3

/-- The function of a chord taken backwards changes sign. -/
theorem chordMap_swap (p q z : ℂ) : chordMap q p z = -chordMap p q z := by
  simp [chordMap_apply]
  ring

variable {ι : Type*} {p q : ι → ℂ} {x : ℂ}

/-- The closed cell of the point `x` cut out of the disc by the chords from `p j` to `q j`. -/
def chordCell (p q : ι → ℂ) (x : ℂ) : Set ℂ :=
  closedBall 0 1 ∩ {z | ∀ j, 0 ≤ chordMap (p j) (q j) x * chordMap (p j) (q j) z}

/-- The cell is convex. -/
theorem convex_chordCell (p q : ι → ℂ) (x : ℂ) : Convex ℝ (chordCell p q x) := by
  refine (convex_closedBall 0 1).inter fun y hy z hz a b ha hb hab j => ?_
  rw [Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul, mul_add]
  nlinarith [mul_nonneg ha (hy j), mul_nonneg hb (hz j)]

/-- The cell is compact. -/
theorem isCompact_chordCell (p q : ι → ℂ) (x : ℂ) : IsCompact (chordCell p q x) := by
  refine (isCompact_closedBall 0 1).inter_right ?_
  rw [show {z | ∀ j, 0 ≤ chordMap (p j) (q j) x * chordMap (p j) (q j) z} =
    ⋂ j, {z | 0 ≤ chordMap (p j) (q j) x * chordMap (p j) (q j) z} by ext; simp]
  exact isClosed_iInter fun j =>
    isClosed_le continuous_const (continuous_const.mul (continuous_chordMap _ _))

/-- The point lies on its cell. -/
theorem mem_chordCell_self (hx : ‖x‖ ≤ 1) : x ∈ chordCell p q x :=
  ⟨mem_closedBall_zero_iff.2 hx, fun _ => mul_self_nonneg _⟩

/-- The value of an affine function on a line through a point. -/
theorem chordMap_lineMap (p q u v : ℂ) (t : ℝ) :
    chordMap p q (AffineMap.lineMap u v t) = (1 - t) * chordMap p q u + t * chordMap p q v := by
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]

variable [Finite ι]

/-- The interior of a cell. -/
theorem interior_chordCell (hpq : ∀ j, p j ≠ q j) (hx0 : ∀ j, chordMap (p j) (q j) x ≠ 0) :
    interior (chordCell p q x) =
      ball 0 1 ∩ {z | ∀ j, 0 < chordMap (p j) (q j) x * chordMap (p j) (q j) z} := by
  refine Subset.antisymm (fun z hz => ⟨?_, fun j => ?_⟩) (interior_maximal ?_ ?_)
  · rw [← interior_closedBall (0 : ℂ) one_ne_zero]
    exact interior_mono inter_subset_left hz
  · refine ((interior_subset hz).2 j).lt_of_ne fun h0 => ?_
    have h0' : chordMap (p j) (q j) z = 0 := (mul_eq_zero.1 h0.symm).resolve_left (hx0 j)
    set u := Complex.I * (q j - p j)
    have hu : ∀ t : ℝ, chordMap (p j) (q j) (z + t • u) = t * Complex.normSq (q j - p j) := by
      intro t
      rw [BallCut.affine_apply_add, h0', zero_add, map_smul, smul_eq_mul]
      congr 1
      simp [chordMap, u, Complex.normSq_apply]
      ring
    have hc : Continuous fun t : ℝ => z + t • u := by fun_prop
    have hev := hc.continuousAt.preimage_mem_nhds (x := (0 : ℝ))
      (t := chordCell p q x) (by simpa using mem_interior_iff_mem_nhds.1 hz)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hev
    have hs : 0 < Complex.normSq (q j - p j) :=
      Complex.normSq_pos.2 (sub_ne_zero.2 (hpq j).symm)
    have h1 := (hball (show -(ε / 2) ∈ ball (0 : ℝ) ε by simp [abs_of_pos, hε])).2 j
    have h2 := (hball (show ε / 2 ∈ ball (0 : ℝ) ε by simp [abs_of_pos, hε])).2 j
    rw [hu] at h1 h2
    rcases (hx0 j).lt_or_gt with h | h <;> nlinarith [mul_pos (half_pos hε) hs]
  · exact fun z hz => ⟨ball_subset_closedBall hz.1, fun j => (hz.2 j).le⟩
  · rw [show {z | ∀ j, 0 < chordMap (p j) (q j) x * chordMap (p j) (q j) z} =
      ⋂ j, {z | 0 < chordMap (p j) (q j) x * chordMap (p j) (q j) z} by ext; simp]
    exact isOpen_ball.inter (isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const (continuous_const.mul (continuous_chordMap _ _)))

omit [Finite ι] in
/-- The component of a point off the chords is its open cell. -/
theorem connectedComponentIn_chords (hx : ‖x‖ ≤ 1) (hx0 : ∀ j, chordMap (p j) (q j) x ≠ 0) :
    connectedComponentIn (closedBall (0 : ℂ) 1 ∩ {z | ∀ j, chordMap (p j) (q j) z ≠ 0}) x =
      closedBall 0 1 ∩ {z | ∀ j, 0 < chordMap (p j) (q j) x * chordMap (p j) (q j) z} := by
  have hsub := connectedComponentIn_subset
    (closedBall (0 : ℂ) 1 ∩ {z | ∀ j, chordMap (p j) (q j) z ≠ 0}) x
  have hmem : x ∈ closedBall (0 : ℂ) 1 ∩ {z | ∀ j, chordMap (p j) (q j) z ≠ 0} :=
    ⟨mem_closedBall_zero_iff.2 hx, hx0⟩
  refine Subset.antisymm (fun z hz => ⟨(hsub hz).1, fun j => ?_⟩) ?_
  · by_contra! h
    obtain ⟨w, hw, hw0⟩ : ∃ w ∈ connectedComponentIn
        (closedBall (0 : ℂ) 1 ∩ {z | ∀ j, chordMap (p j) (q j) z ≠ 0}) x,
        chordMap (p j) (q j) w = 0 := by
      have hc := (continuous_chordMap (p j) (q j)).continuousOn
        (s := connectedComponentIn (closedBall (0 : ℂ) 1 ∩ {z | ∀ j, chordMap (p j) (q j) z ≠ 0}) x)
      have hmx := mem_connectedComponentIn hmem
      rcases mul_nonpos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact isPreconnected_connectedComponentIn.intermediate_value₂ hz hmx hc continuousOn_const
          h2 h1
      · exact isPreconnected_connectedComponentIn.intermediate_value₂ hmx hz hc continuousOn_const
          h1 h2
    exact (hsub hw).2 j hw0
  · refine IsPreconnected.subset_connectedComponentIn ?_
      ⟨hmem.1, fun j => mul_self_pos.2 (hx0 j)⟩ fun z hz => ⟨hz.1, fun j h => ?_⟩
    · refine Convex.isPreconnected ((convex_closedBall 0 1).inter fun y hy z hz a b ha hb hab j => ?_)
      rw [Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul, mul_add]
      rcases ha.eq_or_lt with rfl | ha
      · simp only [zero_add] at hab
        simpa [hab] using hz j
      · nlinarith [mul_pos ha (hy j), mul_nonneg hb (hz j).le]
    · have := hz.2 j
      rw [h, mul_zero] at this
      exact lt_irrefl 0 this

omit [Finite ι] in
/-- The cell is the closure of its open part. -/
theorem closure_chords (hx : ‖x‖ ≤ 1) (hx0 : ∀ j, chordMap (p j) (q j) x ≠ 0) :
    closure (closedBall 0 1 ∩ {z | ∀ j, 0 < chordMap (p j) (q j) x * chordMap (p j) (q j) z}) =
      chordCell p q x := by
  refine Subset.antisymm ?_ fun z hz => ?_
  · exact closure_minimal (fun z hz => ⟨hz.1, fun j => (hz.2 j).le⟩)
      (isCompact_chordCell p q x).isClosed
  · have hl : Continuous fun t : ℝ => AffineMap.lineMap x z t := by fun_prop
    have hcl : z ∈ (fun t : ℝ => AffineMap.lineMap x z t) '' closure (Ico (0 : ℝ) 1) :=
      ⟨1, by rw [closure_Ico zero_ne_one]; simp, AffineMap.lineMap_apply_one _ _⟩
    refine closure_mono ?_ (image_closure_subset_closure_image hl hcl)
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨(convex_closedBall 0 1).lineMap_mem (mem_closedBall_zero_iff.2 hx) hz.1 ⟨ht0, ht1.le⟩,
      fun j => ?_⟩
    rw [chordMap_lineMap]
    nlinarith [mul_pos (sub_pos.2 ht1) (mul_self_pos.2 (hx0 j)), mul_nonneg ht0 (hz.2 j)]

omit [Finite ι] in
/-- A chord that meets a cell lies on it. -/
theorem mem_chordCell_of_chord (hx0 : ∀ j, chordMap (p j) (q j) x ≠ 0)
    (hp : ∀ j, ‖p j‖ = 1) (hq : ∀ j, ‖q j‖ = 1) (hpq : ∀ j, p j ≠ q j)
    (hd : Pairwise fun i j => Disjoint (segment ℝ (p i) (q i)) (segment ℝ (p j) (q j)))
    {j : ι} {z w : ℂ} (hz : z ∈ chordCell p q x) (hzj : z ∈ segment ℝ (p j) (q j))
    (hw : w ∈ segment ℝ (p j) (q j)) : w ∈ chordCell p q x := by
  have hseg : segment ℝ (p j) (q j) ⊆ closedBall (0 : ℂ) 1 :=
    (convex_closedBall 0 1).segment_subset (mem_closedBall_zero_iff.2 (hp j).le)
      (mem_closedBall_zero_iff.2 (hq j).le)
  refine ⟨hseg hw, fun l => ?_⟩
  rcases eq_or_ne l j with rfl | hl
  · have hw' : w ∈ {z | chordMap (p l) (q l) z = 0} :=
      ((setOf_chordMap_eq_zero (hp l) (hq l) (hpq l)).symm.subset hw).2
    rw [show chordMap (p l) (q l) w = 0 from hw', mul_zero]
  · by_contra! h
    have h0 : ∀ v ∈ segment ℝ (p j) (q j), chordMap (p l) (q l) v ≠ 0 := fun v hv hv0 =>
      disjoint_left.1 (hd hl) ((setOf_chordMap_eq_zero (hp l) (hq l) (hpq l)).subset
        ⟨hseg hv, hv0⟩) hv
    have hpre : IsPreconnected (segment ℝ (p j) (q j)) := (convex_segment _ _).isPreconnected
    have hne := h0 z hzj
    have hzl : 0 ≤ chordMap (p l) (q l) x * chordMap (p l) (q l) z := hz.2 l
    obtain ⟨v, hv, hv0⟩ : ∃ v ∈ segment ℝ (p j) (q j),
        chordMap (p l) (q l) x * chordMap (p l) (q l) v = 0 :=
      hpre.intermediate_value₂ hw hzj
        (continuous_const.mul (continuous_chordMap _ _)).continuousOn continuousOn_const h.le hzl
    exact h0 v hv ((mul_eq_zero.1 hv0).resolve_left (hx0 l))

/-- The chords on a cell cut it out of the disc. -/
theorem chordCell_eq_of_bordering (hx : ‖x‖ ≤ 1) (hx0 : ∀ j, chordMap (p j) (q j) x ≠ 0)
    {z : ℂ} (hz : ‖z‖ ≤ 1)
    (h : ∀ j, (∃ w ∈ chordCell p q x, chordMap (p j) (q j) w = 0) →
      0 ≤ chordMap (p j) (q j) x * chordMap (p j) (q j) z) :
    z ∈ chordCell p q x := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨mem_closedBall_zero_iff.2 hz, fun j₀ => ?_⟩
  by_contra! h₀
  let g : ι → ℝ → ℝ := fun j t =>
    (1 - t) * (chordMap (p j) (q j) x * chordMap (p j) (q j) x) +
      t * (chordMap (p j) (q j) x * chordMap (p j) (q j) z)
  let τ : ι → ℝ := fun j => chordMap (p j) (q j) x * chordMap (p j) (q j) x /
    (chordMap (p j) (q j) x * chordMap (p j) (q j) x -
      chordMap (p j) (q j) x * chordMap (p j) (q j) z)
  let bad := Finset.univ.filter fun j => chordMap (p j) (q j) x * chordMap (p j) (q j) z < 0
  obtain ⟨l, hl, hmin⟩ := bad.exists_min_image τ ⟨j₀, by simp [bad, h₀]⟩
  have hl' : chordMap (p l) (q l) x * chordMap (p l) (q l) z < 0 := by simpa [bad] using hl
  have hxx := fun j => mul_self_pos.2 (hx0 j)
  have hden : 0 < chordMap (p l) (q l) x * chordMap (p l) (q l) x -
      chordMap (p l) (q l) x * chordMap (p l) (q l) z := by linarith [hxx l]
  have ht0 : 0 ≤ τ l := div_nonneg (hxx l).le hden.le
  have ht1 : τ l ≤ 1 := (div_le_one hden).2 (by linarith)
  have hval : ∀ j, chordMap (p j) (q j) x *
      chordMap (p j) (q j) (AffineMap.lineMap x z (τ l)) = g j (τ l) := fun j => by
    rw [chordMap_lineMap]; ring
  have hw : AffineMap.lineMap x z (τ l) ∈ chordCell p q x := by
    refine ⟨(convex_closedBall 0 1).lineMap_mem (mem_closedBall_zero_iff.2 hx)
      (mem_closedBall_zero_iff.2 hz) ⟨ht0, ht1⟩, fun j => ?_⟩
    rw [hval]
    by_cases hj : chordMap (p j) (q j) x * chordMap (p j) (q j) z < 0
    · have h1 : τ l ≤ τ j := hmin j (by simp [bad, hj])
      have h2 : τ l * (chordMap (p j) (q j) x * chordMap (p j) (q j) x -
          chordMap (p j) (q j) x * chordMap (p j) (q j) z) ≤
          chordMap (p j) (q j) x * chordMap (p j) (q j) x :=
        (le_div_iff₀ (by linarith [hxx j])).1 h1
      simp only [g]
      linarith
    · exact add_nonneg (mul_nonneg (by linarith) (hxx j).le) (mul_nonneg ht0 (not_lt.1 hj))
  have hw0 : chordMap (p l) (q l) (AffineMap.lineMap x z (τ l)) = 0 := by
    have h1 := hval l
    have h2 : g l (τ l) = 0 := by
      have : τ l * (chordMap (p l) (q l) x * chordMap (p l) (q l) x -
          chordMap (p l) (q l) x * chordMap (p l) (q l) z) =
          chordMap (p l) (q l) x * chordMap (p l) (q l) x := div_mul_cancel₀ _ hden.ne'
      simp only [g]
      linarith
    rw [h2] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hx0 l)
  exact hl'.not_ge (h l ⟨_, hw, hw0⟩)

end SkeinStructure.Guts

end
