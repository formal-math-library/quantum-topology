/-
The manifold with boundary glued from copies of a right-angled polyhedron.
-/
import Canon.Models.FurtherNotions.RightAngledManifold.Mirror
import Mathlib.Topology.PartialHomeomorph.Defs

/-!
# Copies of a right-angled polyhedron, glued along their faces

Let finitely many planes of hyperbolic 3-space bound a polyhedron, any two of them orthogonal or
without a common point.  Each face but one is glued to the same face of another copy.  The result is
the set of the points `(p, s)` where `p` is a point of the polyhedron and `s i` is, up to sign, the
square root of the linear function of the `i`-th plane at `p`, with `s b` not negative for the one
face `b` that is left free.

Near a point of this space the commuting reflections in the faces through it unfold the copies to
a part of hyperbolic space, or of the half-space bounded by the free face.

## Main definitions and results

* `ComparisonTheorems.RightAngled.space u b`: the glued space.
* `ComparisonTheorems.RightAngled.chart`: the unfolding near a point.
* `ComparisonTheorems.RightAngled.exists_chart_eq`: two unfoldings differ by one isometry.
-/

open Hyperbolic Hyperbolic.Wall Set

noncomputable section

namespace ComparisonTheorems.RightAngled

variable {ι : Type*} (u : ι → Wall) (b : ι)

/-- Two different planes of the family are orthogonal or have no common point. -/
def IsRightAngled : Prop :=
  ∀ i j, i ≠ j → (u i).inner (u j) = 0 ∨ ∀ p, (u i).value p = 0 → (u j).value p ≠ 0

/-- The copies of the polyhedron bounded by the planes `u`, glued along all faces but `b`. -/
def space : Set (UpperHalfSpace × (ι → ℝ)) :=
  {x | (∀ i, x.2 i ^ 2 = (u i).value x.1) ∧ 0 ≤ x.2 b}

open Classical in
/-- The reflection of a point of a copy in the planes of `J` whose sign is negative. -/
def unfold (J : Finset ι) (x : UpperHalfSpace × (ι → ℝ)) : UpperHalfSpace :=
  mirror u {i ∈ J | x.2 i < 0} x.1

open Classical in
/-- The reflection of a point in those planes of `J` on whose negative side it lies. -/
def fold (J : Finset ι) (z : UpperHalfSpace) : UpperHalfSpace :=
  mirror u {i ∈ J | (u i).value z < 0} z

open Classical in
/-- The inverse of the unfolding, for given signs `ε` at the planes outside `J`. -/
def lift (J : Finset ι) (ε : ι → ℝ) (z : UpperHalfSpace) : UpperHalfSpace × (ι → ℝ) :=
  (fold u J z, fun i => if i ∈ J then √((u i).value z) - √(-(u i).value z) else
    ε i * √((u i).value (fold u J z)))

variable {u b}

/-- The root with sign is negative exactly at the negative numbers. -/
theorem sqrt_sub_sqrt_neg_iff {r : ℝ} : √r - √(-r) < 0 ↔ r < 0 := by
  constructor
  · intro h
    by_contra hr
    rw [Real.sqrt_eq_zero_of_nonpos (x := -r) (by linarith), sub_zero] at h
    exact h.not_ge (Real.sqrt_nonneg r)
  · intro h
    rw [Real.sqrt_eq_zero_of_nonpos h.le, zero_sub, neg_lt_zero]
    exact Real.sqrt_pos.2 (neg_pos.2 h)

/-- The square of the root with sign is the absolute value. -/
theorem sqrt_sub_sqrt_sq (r : ℝ) : (√r - √(-r)) ^ 2 = |r| := by
  rcases le_total 0 r with h | h
  · rw [Real.sqrt_eq_zero_of_nonpos (x := -r) (by linarith), sub_zero, Real.sq_sqrt h,
      abs_of_nonneg h]
  · rw [Real.sqrt_eq_zero_of_nonpos h, zero_sub, neg_sq, Real.sq_sqrt (neg_nonneg.2 h),
      abs_of_nonpos h]

section

variable {J : Finset ι} (hJ : IsOrthogonal u J)
include hJ

/-- The function of a plane of `J` after the unfolding is the square with the sign. -/
theorem value_unfold {x : UpperHalfSpace × (ι → ℝ)} (hx : ∀ i, x.2 i ^ 2 = (u i).value x.1) {i : ι}
    (hi : i ∈ J) : (u i).value (unfold u J x) = x.2 i * |x.2 i| := by
  classical
  have hK : IsOrthogonal u {i ∈ J | x.2 i < 0} := hJ.mono (Finset.filter_subset _ _)
  by_cases h : x.2 i < 0
  · rw [unfold, value_mirror_of_mem hK _ (Finset.mem_filter.2 ⟨hi, h⟩), ← hx, abs_of_neg h]
    ring
  · rw [unfold, value_mirror_of_inner_eq_zero hK _ fun j hj => ?_, ← hx,
      abs_of_nonneg (not_lt.1 h), pow_two]
    rw [Finset.mem_filter] at hj
    exact hJ hj.1 hi fun e => h (e ▸ hj.2)

/-- The function of a plane of `J` after the folding is the absolute value. -/
theorem value_fold (z : UpperHalfSpace) {i : ι} (hi : i ∈ J) :
    (u i).value (fold u J z) = |(u i).value z| := by
  classical
  have hK : IsOrthogonal u {i ∈ J | (u i).value z < 0} := hJ.mono (Finset.filter_subset _ _)
  by_cases h : (u i).value z < 0
  · rw [fold, value_mirror_of_mem hK _ (Finset.mem_filter.2 ⟨hi, h⟩), abs_of_neg h]
  · rw [fold, value_mirror_of_inner_eq_zero hK _ fun j hj => ?_, abs_of_nonneg (not_lt.1 h)]
    rw [Finset.mem_filter] at hj
    exact hJ hj.1 hi fun e => h (e ▸ hj.2)

/-- Folding undoes the unfolding. -/
theorem fold_unfold {x : UpperHalfSpace × (ι → ℝ)} (hx : ∀ i, x.2 i ^ 2 = (u i).value x.1) :
    fold u J (unfold u J x) = x.1 := by
  classical
  have h : ({i ∈ J | (u i).value (unfold u J x) < 0} : Finset ι) = {i ∈ J | x.2 i < 0} :=
    Finset.filter_congr fun i hi => by
      rw [value_unfold hJ hx hi]
      refine ⟨fun h => ?_, fun h => mul_neg_of_neg_of_pos h (abs_pos.2 h.ne)⟩
      by_contra h'
      exact h.not_ge (mul_nonneg (not_lt.1 h') (abs_nonneg _))
  rw [fold, h, unfold, mirror_self (hJ.mono (Finset.filter_subset _ _))]

/-- The inverse of the unfolding, on the glued space. -/
theorem lift_unfold {ε : ι → ℝ} {x : UpperHalfSpace × (ι → ℝ)}
    (hx : ∀ i, x.2 i ^ 2 = (u i).value x.1) (hε : ∀ i ∉ J, ε i * |x.2 i| = x.2 i) :
    lift u J ε (unfold u J x) = x := by
  refine Prod.ext (fold_unfold hJ hx) (funext fun i => ?_)
  simp only [lift, fold_unfold hJ hx]
  split_ifs with hi
  · rw [value_unfold hJ hx hi]
    rcases le_total 0 (x.2 i) with h | h
    · rw [abs_of_nonneg h, Real.sqrt_mul_self h, Real.sqrt_eq_zero_of_nonpos (by nlinarith),
        sub_zero]
    · rw [abs_of_nonpos h, Real.sqrt_eq_zero_of_nonpos (by nlinarith), mul_neg, neg_neg,
        Real.sqrt_mul_self_eq_abs, abs_of_nonpos h, zero_sub, neg_neg]
  · rw [← hx, Real.sqrt_sq_eq_abs, hε i hi]

/-- The unfolding undoes its inverse. -/
theorem unfold_lift (ε : ι → ℝ) (z : UpperHalfSpace) : unfold u J (lift u J ε z) = z := by
  classical
  have h : ({i ∈ J | (lift u J ε z).2 i < 0} : Finset ι) = {i ∈ J | (u i).value z < 0} :=
    Finset.filter_congr fun i hi => by
      simp only [lift, if_pos hi, sqrt_sub_sqrt_neg_iff]
  rw [unfold, h]
  exact mirror_self (hJ.mono (Finset.filter_subset _ _)) z

/-- The folding is continuous. -/
theorem continuous_fold : Continuous (fold u J) := by
  classical
  have hK : ∀ z, IsOrthogonal u {i ∈ J | (u i).value z < 0} :=
    fun z => hJ.mono (Finset.filter_subset _ _)
  have hmin : ∀ z i, (if (u i).value z < 0 then (u i).value z else 0) = min ((u i).value z) 0 := by
    intro z i
    split_ifs with h
    · exact (min_eq_left h.le).symm
    · exact (min_eq_right (not_lt.1 h)).symm
  refine continuous_of_coord ?_ ?_
  · have h : (fun z => coordW (fold u J z)) =
        fun z => coordW z - ∑ i ∈ J, (u i).b * (min ((u i).value z) 0 : ℝ) := funext fun z => by
      rw [fold, coordW_mirror (hK z), Finset.sum_filter]
      simp only [← hmin, apply_ite Complex.ofReal, mul_ite, Complex.ofReal_zero, mul_zero]
    rw [h]
    exact continuous_coordW.sub (continuous_finsetSum _ fun i _ => continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_value _).min continuous_const)))
  · have h : (fun z => coordD (fold u J z)) =
        fun z => coordD z + ∑ i ∈ J, (u i).a * min ((u i).value z) 0 := funext fun z => by
      rw [fold, coordD_mirror (hK z), Finset.sum_filter]
      simp only [← hmin, mul_ite, mul_zero]
    rw [h]
    exact continuous_coordD.add (continuous_finsetSum _ fun i _ => continuous_const.mul
      ((continuous_value _).min continuous_const))

/-- The inverse of the unfolding is continuous. -/
theorem continuous_lift (ε : ι → ℝ) : Continuous (lift u J ε) := by
  refine (continuous_fold hJ).prodMk (continuous_pi fun i => ?_)
  by_cases hi : i ∈ J
  · simp only [if_pos hi]
    exact (continuous_value _).sqrt.sub (continuous_value _).neg.sqrt
  · simp only [if_neg hi]
    exact continuous_const.mul ((continuous_value _).comp (continuous_fold hJ)).sqrt

/-- The unfolding is continuous on the glued space. -/
theorem continuous_unfold : Continuous fun x : space u b => unfold u J x := by
  classical
  have hK : ∀ x : space u b, IsOrthogonal u {i ∈ J | x.1.2 i < 0} :=
    fun z => hJ.mono (Finset.filter_subset _ _)
  have hs : ∀ i, Continuous fun x : space u b => x.1.2 i :=
    fun i => (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
  have h1 : Continuous fun x : space u b => x.1.1 := continuous_fst.comp continuous_subtype_val
  have hmin : ∀ (x : space u b) i, (if x.1.2 i < 0 then (u i).value x.1.1 else 0) =
      min (x.1.2 i) 0 ^ 2 := by
    intro x i
    split_ifs with h
    · rw [min_eq_left h.le, x.2.1]
    · rw [min_eq_right (not_lt.1 h), sq, mul_zero]
  refine continuous_of_coord ?_ ?_
  · have h : (fun x : space u b => coordW (unfold u J x)) =
        fun x => coordW x.1.1 - ∑ i ∈ J, (u i).b * (min (x.1.2 i) 0 ^ 2 : ℝ) := funext fun x => by
      rw [unfold, coordW_mirror (hK x), Finset.sum_filter]
      simp only [← hmin, apply_ite Complex.ofReal, mul_ite, Complex.ofReal_zero, mul_zero]
    rw [h]
    exact (continuous_coordW.comp h1).sub (continuous_finsetSum _ fun i _ => continuous_const.mul
      (Complex.continuous_ofReal.comp (((hs i).min continuous_const).pow 2)))
  · have h : (fun x : space u b => coordD (unfold u J x)) =
        fun x => coordD x.1.1 + ∑ i ∈ J, (u i).a * min (x.1.2 i) 0 ^ 2 := funext fun x => by
      rw [unfold, coordD_mirror (hK x), Finset.sum_filter]
      simp only [← hmin, mul_ite, mul_zero]
    rw [h]
    exact (continuous_coordD.comp h1).add (continuous_finsetSum _ fun i _ => continuous_const.mul
      (((hs i).min continuous_const).pow 2))

end

section

variable [Fintype ι]

open Classical in
/-- The faces through a point of the glued space. -/
def faces (x₀ : space u b) : Finset ι :=
  {i | x₀.1.2 i = 0}

/-- A face passes through a point when the corresponding coordinate vanishes. -/
theorem mem_faces {x₀ : space u b} {i : ι} : i ∈ faces x₀ ↔ x₀.1.2 i = 0 := by
  simp [faces]

/-- The planes of the faces through a point are pairwise orthogonal. -/
theorem isOrthogonal_faces (hu : IsRightAngled u) (x₀ : space u b) :
    IsOrthogonal u (faces x₀) := by
  intro i hi j hj hij
  have h : ∀ k ∈ faces x₀, (u k).value x₀.1.1 = 0 := fun k hk => by
    rw [← x₀.2.1, mem_faces.1 hk, sq, mul_zero]
  exact (hu i j hij).resolve_right fun h' => h' _ (h i hi) (h j hj)

/-- The part of the glued space where the unfolding near `x₀` is a chart: the points in copies that
differ from that of `x₀` by faces through `x₀`, on the positive side of the free face unless `x₀`
lies on it. -/
def chartSource (x₀ : space u b) : Set (space u b) :=
  {x | (∀ i ∉ faces x₀, 0 < x₀.1.2 i * x.1.2 i) ∧
    (b ∉ faces x₀ → 0 < (u b).value (unfold u (faces x₀) x))}

/-- The open set whose part in the half-space of the free face is the image of the chart. -/
def chartDomain (x₀ : space u b) : Set UpperHalfSpace :=
  {z | (∀ i ∉ faces x₀, 0 < (u i).value (fold u (faces x₀) z)) ∧
    (b ∉ faces x₀ → 0 < (u b).value z)}

/-- A number with the sign of `r` is its absolute value times this sign. -/
theorem sign_mul_abs_of_mul_pos {r s : ℝ} (h : 0 < r * s) : (SignType.sign r : ℝ) * |s| = s := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [sign_pos h1, abs_of_pos h2, SignType.coe_one, one_mul]
  · rw [sign_neg h1, abs_of_neg h2, SignType.coe_neg, SignType.coe_one]
    ring

/-- The inverse of the chart takes its values in the glued space. -/
theorem lift_mem (hu : IsRightAngled u) (x₀ : space u b) {z : UpperHalfSpace}
    (hz : z ∈ chartDomain x₀) (hb : 0 ≤ (u b).value z) :
    lift u (faces x₀) (fun i => SignType.sign (x₀.1.2 i)) z ∈ space u b := by
  have hJ := isOrthogonal_faces hu x₀
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hi : i ∈ faces x₀
    · simp only [lift, if_pos hi]
      rw [sqrt_sub_sqrt_sq, value_fold hJ z hi]
    · simp only [lift, if_neg hi]
      have h0 : x₀.1.2 i ≠ 0 := fun h => hi (mem_faces.2 h)
      rw [mul_pow, Real.sq_sqrt (hz.1 i hi).le]
      rcases h0.lt_or_gt with h | h
      · rw [sign_neg h]
        simp
      · rw [sign_pos h]
        simp
  · by_cases hi : b ∈ faces x₀
    · simp only [lift, if_pos hi]
      rw [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.2 hb), sub_zero]
      exact Real.sqrt_nonneg _
    · simp only [lift, if_neg hi]
      have h0 : 0 < x₀.1.2 b := lt_of_le_of_ne x₀.2.2 fun h => hi (mem_faces.2 h.symm)
      rw [sign_pos h0, SignType.coe_one, one_mul]
      exact Real.sqrt_nonneg _

open Classical in
/-- **The chart of the glued space near a point.** -/
def chart (hu : IsRightAngled u) (x₀ : space u b) :
    PartialHomeomorph (space u b) UpperHalfSpace where
  toFun x := unfold u (faces x₀) x
  invFun z := if h : lift u (faces x₀) (fun i => SignType.sign (x₀.1.2 i)) z ∈ space u b then
    ⟨_, h⟩ else x₀
  source := chartSource x₀
  target := chartDomain x₀ ∩ {z | 0 ≤ (u b).value z}
  map_source' x hx := by
    have hJ := isOrthogonal_faces hu x₀
    refine ⟨⟨fun i hi => ?_, hx.2⟩, ?_⟩
    · rw [fold_unfold hJ x.2.1, ← x.2.1]
      have := hx.1 i hi
      exact pow_two_pos_of_ne_zero (right_ne_zero_of_mul this.ne')
    · by_cases hb : b ∈ faces x₀
      · rw [mem_ofPred_eq, value_unfold hJ x.2.1 hb]
        exact mul_nonneg x.2.2 (abs_nonneg _)
      · exact (hx.2 hb).le
  map_target' z hz := by
    have hJ := isOrthogonal_faces hu x₀
    rw [dif_pos (lift_mem hu x₀ hz.1 hz.2)]
    refine ⟨fun i hi => ?_, fun hi => ?_⟩
    · simp only [lift, if_neg hi]
      have h0 : x₀.1.2 i ≠ 0 := fun h => hi (mem_faces.2 h)
      rw [← mul_assoc, mul_comm (x₀.1.2 i), sign_mul_self]
      exact mul_pos (abs_pos.2 h0) (Real.sqrt_pos.2 (hz.1.1 i hi))
    · rw [unfold_lift hJ]
      exact hz.1.2 hi
  left_inv' x hx := by
    have hJ := isOrthogonal_faces hu x₀
    have h := lift_unfold hJ x.2.1 (ε := fun i => SignType.sign (x₀.1.2 i))
      fun i hi => sign_mul_abs_of_mul_pos (hx.1 i hi)
    have h' : lift u (faces x₀) (fun i => SignType.sign (x₀.1.2 i)) (unfold u (faces x₀) x) ∈
        space u b := by
      rw [h]
      exact x.2
    rw [dif_pos h']
    exact Subtype.ext h
  right_inv' z hz := by
    have hJ := isOrthogonal_faces hu x₀
    rw [dif_pos (lift_mem hu x₀ hz.1 hz.2)]
    exact unfold_lift hJ _ z
  continuousOn_toFun := (continuous_unfold (isOrthogonal_faces hu x₀)).continuousOn
  continuousOn_invFun := by
    refine continuousOn_iff_continuous_domRestrict.2 (continuous_induced_rng.2 ?_)
    refine ((continuous_lift (isOrthogonal_faces hu x₀) fun i =>
      SignType.sign (x₀.1.2 i)).comp continuous_subtype_val).congr fun z => ?_
    simp only [Function.comp_apply, domRestrict_apply, dif_pos (lift_mem hu x₀ z.2.1 z.2.2)]

/-- The domain of a chart is open. -/
theorem isOpen_chartSource (hu : IsRightAngled u) (x₀ : space u b) : IsOpen (chartSource x₀) := by
  have h : chartSource x₀ = (⋂ i ∈ {i | i ∉ faces x₀}, {x : space u b | 0 < x₀.1.2 i * x.1.2 i}) ∩
      {x | b ∉ faces x₀ → 0 < (u b).value (unfold u (faces x₀) x)} := by
    ext x
    simp [chartSource]
  rw [h]
  refine (Set.toFinite _).isOpen_biInter (fun i _ => ?_) |>.inter ?_
  · exact isOpen_lt continuous_const (continuous_const.mul
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)))
  · by_cases hb : b ∈ faces x₀
    · simp [hb]
    · simp only [hb, not_false_eq_true, forall_const]
      exact isOpen_lt continuous_const ((continuous_value _).comp
        (continuous_unfold (isOrthogonal_faces hu x₀)))

/-- The image of a chart is an open part of the half-space of the free face. -/
theorem isOpen_chartDomain (hu : IsRightAngled u) (x₀ : space u b) : IsOpen (chartDomain x₀) := by
  have h : chartDomain x₀ =
      (⋂ i ∈ {i | i ∉ faces x₀}, {z | 0 < (u i).value (fold u (faces x₀) z)}) ∩
        {z | b ∉ faces x₀ → 0 < (u b).value z} := by
    ext x
    simp [chartDomain]
  rw [h]
  refine (Set.toFinite _).isOpen_biInter (fun i _ => ?_) |>.inter ?_
  · exact isOpen_lt continuous_const ((continuous_value _).comp
      (continuous_fold (isOrthogonal_faces hu x₀)))
  · by_cases hb : b ∈ faces x₀
    · simp [hb]
    · simp only [hb, not_false_eq_true, forall_const]
      exact isOpen_lt continuous_const (continuous_value _)

/-- The chart near a point maps the point to its place in the polyhedron. -/
theorem unfold_self (x₀ : space u b) : unfold u (faces x₀) x₀ = x₀.1.1 := by
  classical
  have h : ({i ∈ faces x₀ | x₀.1.2 i < 0} : Finset ι) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun i hi => by rw [mem_faces.1 hi]; exact lt_irrefl 0
  rw [unfold, h, mirror, Finset.toList_empty]
  rfl

/-- A point lies in the domain of the chart near it. -/
theorem mem_chartSource (x₀ : space u b) : x₀ ∈ chartSource x₀ := by
  have h : ∀ i ∉ faces x₀, 0 < x₀.1.2 i * x₀.1.2 i := fun i hi =>
    mul_self_pos.2 fun h => hi (mem_faces.2 h)
  refine ⟨h, fun hb => ?_⟩
  rw [unfold_self, ← x₀.2.1, sq]
  exact h b hb

/-- **The transition maps are isometries**: on the common domain of two charts the second is the
first followed by one isometry. -/
theorem exists_chart_eq (hu : IsRightAngled u) (x₀ x₁ : space u b) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ x ∈ chartSource x₀ ∩ chartSource x₁,
      chart hu x₁ x = g (chart hu x₀ x) := by
  classical
  have key : ∀ x₀ x₁ x : space u b, x ∈ chartSource x₁ → unfold u (faces x₀) x =
      mirror u {i ∈ faces x₀ \ faces x₁ | x₁.1.2 i < 0}
        (mirror u {i ∈ faces x₀ ∩ faces x₁ | x.1.2 i < 0} x.1.1) := by
    intro x₀ x₁ x hx
    have h : ({i ∈ faces x₀ | x.1.2 i < 0} : Finset ι) =
        {i ∈ faces x₀ \ faces x₁ | x₁.1.2 i < 0} ∪ {i ∈ faces x₀ ∩ faces x₁ | x.1.2 i < 0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      by_cases hi : i ∈ faces x₁
      · simp [hi]
      · have := hx.1 i hi
        have h' : x.1.2 i < 0 ↔ x₁.1.2 i < 0 :=
          ⟨fun h => neg_of_mul_pos_left this h.le, fun h => neg_of_mul_pos_right this h.le⟩
        simp [hi, h']
    rw [unfold, h, mirror_mirror]
    · rw [← h]
      exact (isOrthogonal_faces hu x₀).mono (Finset.filter_subset _ _)
    · refine Finset.disjoint_left.2 fun i hi hi' => ?_
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter] at hi hi'
      exact hi.1.2 hi'.1.2
  refine ⟨mirror u {i ∈ faces x₁ \ faces x₀ | x₀.1.2 i < 0} *
    (mirror u {i ∈ faces x₀ \ faces x₁ | x₁.1.2 i < 0})⁻¹, fun x hx => ?_⟩
  have h : chart hu x₀ x = unfold u (faces x₀) x := rfl
  rw [IsometryEquiv.mul_apply, h, key x₀ x₁ x hx.2, IsometryEquiv.inv_apply_self,
    Finset.inter_comm]
  exact key x₁ x₀ x hx.1

end

end ComparisonTheorems.RightAngled
