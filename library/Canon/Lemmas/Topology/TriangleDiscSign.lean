/-
The local sign of an embedded ideal triangle of the disc and the cyclic order of its corners.
-/
import Canon.Lemmas.FareySet.AngleOrder
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.ConvexCrosscut
import Canon.Lemmas.Knot.PlanarPart
import Canon.Lemmas.MarkedSurface.Parallel.AxisSide
import Canon.Lemmas.Topology.LocalSignComp
import Canon.Lemmas.Topology.PlanarChartSign
import Mathlib.RingTheory.Complex
import Mathlib.Topology.Order.ExtendFrom

/-!
# The local sign of an ideal triangle drawn in the disc

Let `a` be a continuous injective map of the plane triangle with corners `0`, `1`, `i` (without
its corners) into the open unit disc, which runs into three different points of the unit circle
at the three corners.  Then `a` preserves orientation exactly when the three points follow each
other counterclockwise on the circle.

The side from `0` to `1` is mapped to a crosscut of the disc.  A homeomorphism of the plane that
moves no point off the open disc straightens the crosscut to the chord between its ends, and an
affine map carries the chord to the unit interval of the real axis.  The composite map preserves
the real axis, so its local sign is read on the side of the axis to which the triangle goes
(`MarkedSurface.localSign_eq_one_iff_of_axis`, after doubling the map by the reflection in the
axis), and this side is the one of the third corner.

## Main results

* `Complex.localSign_eq_one_iff_of_halfAxis`: the local sign of an injective continuous map of
  the triangle that maps the side on the real axis, and only this side, into the real axis,
  increasingly.
* `Complex.exists_straighten_of_crosscut`: the straightening map of a crosscut of the disc.
* `Complex.localSign_eq_one_iff_sbtw_of_triangle`: the local sign of an ideal triangle drawn in
  the disc is `1` exactly when its corners are in counterclockwise order.
-/

open scoped ComplexConjugate
open Metric Set Filter Topology

namespace Complex

/-- The square of the norm of a point of the line through two points of the unit circle. -/
theorem normSq_add_mul_sub_of_norm_eq_one {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (t : ℝ) :
    normSq (u + t * (v - u)) = 1 - t * (1 - t) * normSq (v - u) := by
  have hu' : u.re * u.re + u.im * u.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hu]
    norm_num
  have hv' : v.re * v.re + v.im * v.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hv]
    norm_num
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im]
  linear_combination (1 - t) * hu' + t * hv'

/-- A point of the open unit disc on the line through two points of the unit circle lies
strictly between them. -/
theorem pos_and_lt_one_of_norm_add_mul_sub_lt_one {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : u ≠ v) {t : ℝ} (h : ‖u + t * (v - u)‖ < 1) : 0 < t ∧ t < 1 := by
  have h1 := normSq_add_mul_sub_of_norm_eq_one hu hv t
  have h2 : normSq (u + t * (v - u)) < 1 := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg (u + t * (v - u))]
  have h3 : 0 < normSq (v - u) := normSq_pos.2 (sub_ne_zero.2 huv.symm)
  have h4 : 0 < t * (1 - t) := by
    by_contra hcon
    have : t * (1 - t) * normSq (v - u) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) h3.le
    linarith
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · exact ⟨h5, by linarith⟩
  · linarith

/-- A point of the unit circle on the line through two points of the unit circle is one of
them. -/
theorem eq_zero_or_eq_one_of_norm_add_mul_sub_eq_one {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : u ≠ v) {t : ℝ} (h : ‖u + t * (v - u)‖ = 1) : t = 0 ∨ t = 1 := by
  have h1 := normSq_add_mul_sub_of_norm_eq_one hu hv t
  rw [normSq_eq_norm_sq, h] at h1
  have h3 : normSq (v - u) ≠ 0 := (normSq_pos.2 (sub_ne_zero.2 huv.symm)).ne'
  have h4 : t * (1 - t) = 0 := by
    have : t * (1 - t) * normSq (v - u) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right h3
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact Or.inl h5
  · exact Or.inr (by linarith)

/-- The determinant of the multiplication by a complex number, as a real linear map of the
plane, is the square of its modulus. -/
theorem det_eq_normSq_of_forall_apply_eq_mul {A : ℂ →L[ℝ] ℂ} {c : ℂ} (hA : ∀ z, A z = c * z) :
    A.det = normSq c := by
  have h : (A : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ c := by
    refine LinearMap.ext fun z => ?_
    simp [hA]
  rw [ContinuousLinearMap.det, h, ← Algebra.norm_apply, Algebra.norm_complex_apply]

/-- A homeomorphism of the plane that is the identity outside a bounded set has local sign `1`
at every point. -/
theorem localSign_homeomorph_eq_one (Φ : ℂ ≃ₜ ℂ) {R : ℝ} (hΦ : ∀ z, R < ‖z‖ → Φ z = z) (z : ℂ) :
    localSign Φ z = 1 := by
  have h1 : localSign Φ z = localSign Φ ((|R| + 1 : ℝ) : ℂ) :=
    localSign_eq_of_isPreconnected isOpen_univ Φ.continuous.continuousOn Φ.injective.injOn
      isPreconnected_univ subset_rfl (mem_univ _) (mem_univ _)
  have hR : R < ‖((|R| + 1 : ℝ) : ℂ)‖ := by
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [le_abs_self R]
  have h2 : (Φ : ℂ → ℂ) =ᶠ[𝓝 ((|R| + 1 : ℝ) : ℂ)] id := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hR] with y hy
    exact hΦ y hy
  rw [h1, localSign_congr h2]
  exact localSign_eq_one_of_hasFDerivAt (hasFDerivAt_id _)
    (Eventually.of_forall fun y => continuousAt_id) (by
      rw [ContinuousLinearMap.det]
      simp)

/-- A complex affine map that is not constant has local sign `1` at every point. -/
theorem localSign_sub_div_eq_one (b : ℂ) {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    localSign (fun y => (y - b) / c) z = 1 := by
  have hd : HasDerivAt (fun y : ℂ => (y - b) / c) (1 / c) z :=
    ((hasDerivAt_id z).sub_const b).div_const c
  refine localSign_eq_one_of_hasFDerivAt (hd.hasFDerivAt.restrictScalars ℝ)
    (Eventually.of_forall fun y => by fun_prop) ?_
  rw [det_eq_normSq_of_forall_apply_eq_mul (c := 1 / c) fun y => by
    simp [mul_comm]]
  exact normSq_pos.2 (one_div_ne_zero hc)

/-- An injective continuous map of the triangle with corners `0`, `1`, `i`, taken with its open
side on the real axis, which maps this side, and no other point, into the real axis, sends the
open triangle to one side of the axis. -/
theorem forall_im_pos_or_forall_im_neg_of_halfAxis {g : ℂ → ℂ}
    (hc : ContinuousOn g {w | 0 < w.re ∧ 0 ≤ w.im ∧ w.re + w.im < 1})
    (haxis : ∀ w : ℂ, 0 < w.re → 0 ≤ w.im → w.re + w.im < 1 → ((g w).im = 0 ↔ w.im = 0)) :
    (∀ z : ℂ, 0 < z.re → 0 < z.im → z.re + z.im < 1 → 0 < (g z).im) ∨
      ∀ z : ℂ, 0 < z.re → 0 < z.im → z.re + z.im < 1 → (g z).im < 0 := by
  have hconv : Convex ℝ {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1} := by
    have e : {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1} =
        {w : ℂ | 0 < w.re} ∩ ({w : ℂ | 0 < w.im} ∩ {w : ℂ | reLm w + imLm w < 1}) := by
      ext w
      simp
    rw [e]
    exact (convex_halfSpace_re_gt 0).inter ((convex_halfSpace_im_gt 0).inter
      (convex_halfSpace_lt (reLm + imLm).isLinear 1))
  have hcont : ContinuousOn (fun w => (g w).im) {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1} :=
    continuous_im.comp_continuousOn (hc.mono fun w hw => ⟨hw.1, hw.2.1.le, hw.2.2⟩)
  have hne : ∀ z : ℂ, 0 < z.re → 0 < z.im → z.re + z.im < 1 → (g z).im ≠ 0 :=
    fun z h1 h2 h3 h => h2.ne' ((haxis z h1 h2.le h3).1 h)
  by_cases hall : ∀ z : ℂ, 0 < z.re → 0 < z.im → z.re + z.im < 1 → 0 < (g z).im
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨y, hy1, hy2, hy3, hy⟩ := hall
    intro z hz1 hz2 hz3
    by_contra hcon
    obtain ⟨c, hc', hc0⟩ := hconv.isPreconnected.intermediate_value
      (show y ∈ {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1} from ⟨hy1, hy2, hy3⟩)
      (show z ∈ {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1} from ⟨hz1, hz2, hz3⟩) hcont
      (show (0 : ℝ) ∈ Icc (g y).im (g z).im from ⟨hy, not_lt.1 hcon⟩)
    exact hne c hc'.1 hc'.2.1 hc'.2.2 hc0

/-- **The local sign of a map of a triangle that preserves a side on the real axis.**  Let `g`
be continuous and injective on the triangle with corners `0`, `1`, `i`, taken with its open side
on the real axis; let it map this side, and no other point, into the real axis, increasingly.
Then the local sign of `g` at the points of the open triangle is `1` exactly when `g` maps the
open triangle to the upper side of the axis. -/
theorem localSign_eq_one_iff_of_halfAxis {g : ℂ → ℂ}
    (hc : ContinuousOn g {w | 0 < w.re ∧ 0 ≤ w.im ∧ w.re + w.im < 1})
    (hi : InjOn g {w | 0 < w.re ∧ 0 ≤ w.im ∧ w.re + w.im < 1})
    (haxis : ∀ w : ℂ, 0 < w.re → 0 ≤ w.im → w.re + w.im < 1 → ((g w).im = 0 ↔ w.im = 0))
    (hmono : ∀ s t : ℝ, 0 < s → s < t → t < 1 → (g s).re < (g t).re)
    {w : ℂ} (hw0 : 0 < w.re) (hw1 : 0 < w.im) (hw2 : w.re + w.im < 1) :
    localSign g w = 1 ↔ ∀ z : ℂ, 0 < z.re → 0 < z.im → z.re + z.im < 1 → 0 < (g z).im := by
  have hsign := forall_im_pos_or_forall_im_neg_of_halfAxis hc haxis
  -- the doubled map and its domain
  set G : ℂ → ℂ := fun z => if 0 ≤ z.im then g z else conj (g (conj z)) with hG
  set U : Set ℂ := {z | 0 < z.re ∧ z.re + z.im < 1 ∧ z.re - z.im < 1} with hU
  have hGpos : ∀ z : ℂ, 0 ≤ z.im → G z = g z := fun z hz => if_pos hz
  have hUD : ∀ z ∈ U, 0 ≤ z.im → 0 < z.re ∧ 0 ≤ z.im ∧ z.re + z.im < 1 :=
    fun z hz h => ⟨hz.1, h, hz.2.1⟩
  have hUD' : ∀ z ∈ U, z.im ≤ 0 →
      0 < (conj z).re ∧ 0 ≤ (conj z).im ∧ (conj z).re + (conj z).im < 1 := by
    intro z hz h
    rw [conj_re, conj_im]
    exact ⟨hz.1, by linarith, by linarith [hz.2.2]⟩
  have hGneg : ∀ z ∈ U, z.im ≤ 0 → G z = conj (g (conj z)) := by
    intro z hzU hz
    rcases hz.lt_or_eq with h | h
    · exact if_neg (not_le.2 h)
    · have hz' : conj z = z := conj_eq_iff_im.2 h
      rw [hGpos z h.ge, hz']
      exact (conj_eq_iff_im.2 ((haxis z hzU.1 h.ge hzU.2.1).2 h)).symm
  have hUe : U = {z : ℂ | 0 < z.re} ∩
      ({z : ℂ | reLm z + imLm z < 1} ∩ {z : ℂ | reLm z - imLm z < 1}) := by
    ext z
    simp [hU]
  have hUopen : IsOpen U := by
    rw [hUe]
    exact (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt (continuous_re.add continuous_im) continuous_const).inter
        (isOpen_lt (continuous_re.sub continuous_im) continuous_const))
  have hUconv : Convex ℝ U := by
    rw [hUe]
    exact (convex_halfSpace_re_gt 0).inter ((convex_halfSpace_lt (reLm + imLm).isLinear 1).inter
      (convex_halfSpace_lt (reLm - imLm).isLinear 1))
  -- the doubled map is continuous
  have hGc : ContinuousOn G U := by
    have hp : ContinuousOn G (U ∩ {z | 0 ≤ z.im}) :=
      (hc.mono fun z hz => hUD z hz.1 hz.2).congr fun z hz => hGpos z hz.2
    have hn : ContinuousOn G (U ∩ {z | z.im ≤ 0}) := by
      have h : ContinuousOn (fun z => conj (g (conj z))) (U ∩ {z | z.im ≤ 0}) :=
        continuous_conj.comp_continuousOn
          (hc.comp continuous_conj.continuousOn fun z hz => hUD' z hz.1 hz.2)
      exact h.congr fun z hz => hGneg z hz.1 hz.2
    intro z hz
    have e : U = (U ∩ {z | 0 ≤ z.im}) ∪ (U ∩ {z | z.im ≤ 0}) := by
      ext y
      constructor
      · intro hy
        rcases le_total 0 y.im with h | h
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, h⟩
      · rintro (h | h) <;> exact h.1
    rw [e]
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases h : 0 ≤ z.im
      · exact hp z ⟨hz, h⟩
      · refine continuousWithinAt_of_notMem_closure fun hcl => h ?_
        have hsub : closure (U ∩ {z : ℂ | 0 ≤ z.im}) ⊆ {z : ℂ | 0 ≤ z.im} :=
          closure_minimal inter_subset_right (isClosed_le continuous_const continuous_im)
        exact hsub hcl
    · by_cases h : z.im ≤ 0
      · exact hn z ⟨hz, h⟩
      · refine continuousWithinAt_of_notMem_closure fun hcl => h ?_
        have hsub : closure (U ∩ {z : ℂ | z.im ≤ 0}) ⊆ {z : ℂ | z.im ≤ 0} :=
          closure_minimal inter_subset_right (isClosed_le continuous_im continuous_const)
        exact hsub hcl
  -- it maps the axis, and only the axis, to the axis
  have hGaxis : ∀ z ∈ U, (G z).im = 0 ↔ z.im = 0 := by
    intro z hz
    rcases le_total 0 z.im with h | h
    · rw [hGpos z h]
      exact haxis z hz.1 h hz.2.1
    · rw [hGneg z hz h, conj_im, neg_eq_zero,
        haxis (conj z) (hUD' z hz h).1 (hUD' z hz h).2.1 (hUD' z hz h).2.2, conj_im, neg_eq_zero]
  -- it is injective: the two open halves go to different sides of the axis
  have hGi : InjOn G U := by
    have key : ∀ y ∈ U, ∀ y' ∈ U, 0 < y.im → y'.im < 0 → G y ≠ G y' := by
      intro y hy y' hy' h h' heq
      rw [hGpos y h.le, hGneg y' hy' h'.le] at heq
      have h1 := congrArg Complex.im heq
      rw [conj_im] at h1
      have hy'D : 0 < (conj y').re ∧ 0 < (conj y').im ∧ (conj y').re + (conj y').im < 1 := by
        rw [conj_re, conj_im]
        exact ⟨hy'.1, by linarith, by linarith [hy'.2.2]⟩
      rcases hsign with hs | hs
      · have a1 := hs y hy.1 h hy.2.1
        have a2 := hs _ hy'D.1 hy'D.2.1 hy'D.2.2
        linarith
      · have a1 := hs y hy.1 h hy.2.1
        have a2 := hs _ hy'D.1 hy'D.2.1 hy'D.2.2
        linarith
    intro z hz z' hz' hzz'
    rcases lt_trichotomy z.im 0 with h | h | h
    · rcases lt_trichotomy z'.im 0 with h' | h' | h'
      · rw [hGneg z hz h.le, hGneg z' hz' h'.le] at hzz'
        exact (starRingEnd ℂ).injective
          (hi (hUD' z hz h.le) (hUD' z' hz' h'.le) ((starRingEnd ℂ).injective hzz'))
      · exact absurd ((hGaxis z hz).1 (by rw [hzz']; exact (hGaxis z' hz').2 h')) h.ne
      · exact absurd hzz'.symm (key z' hz' z hz h' h)
    · rcases lt_trichotomy z'.im 0 with h' | h' | h'
      · exact absurd ((hGaxis z' hz').1 (by rw [← hzz']; exact (hGaxis z hz).2 h)) h'.ne
      · rw [hGpos z h.ge, hGpos z' h'.ge] at hzz'
        exact hi (hUD z hz h.ge) (hUD z' hz' h'.ge) hzz'
      · exact absurd ((hGaxis z' hz').1 (by rw [← hzz']; exact (hGaxis z hz).2 h)) h'.ne'
    · rcases lt_trichotomy z'.im 0 with h' | h' | h'
      · exact absurd hzz' (key z hz z' hz' h h')
      · exact absurd ((hGaxis z hz).1 (by rw [hzz']; exact (hGaxis z' hz').2 h')) h.ne'
      · rw [hGpos z h.le, hGpos z' h'.le] at hzz'
        exact hi (hUD z hz h.le) (hUD z' hz' h'.le) hzz'
  -- it is increasing along the axis
  have hGmono : ∀ z ∈ U, ∀ y ∈ U, z.im = 0 → y.im = 0 → z.re < y.re →
      (G z).re < (G y).re := by
    intro z hz y hy hz0 hy0 hlt
    have ez : (z.re : ℂ) = z := Complex.ext (ofReal_re _) (by rw [ofReal_im, hz0])
    have ey : (y.re : ℂ) = y := Complex.ext (ofReal_re _) (by rw [ofReal_im, hy0])
    have h := hmono z.re y.re hz.1 hlt (by linarith [hy.2.1])
    rw [ez, ey] at h
    rwa [hGpos z hz0.ge, hGpos y hy0.ge]
  -- the sign of the doubled map at a point of the axis
  have hx : (1 / 2 : ℂ) ∈ U := by
    have hre : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    have him : (1 / 2 : ℂ).im = 0 := by norm_num
    refine ⟨?_, ?_, ?_⟩
    · rw [hre]; norm_num
    · rw [hre, him]; norm_num
    · rw [hre, him]; norm_num
  have hx0 : (1 / 2 : ℂ).im = 0 := by norm_num
  have hax := MarkedSurface.localSign_eq_one_iff_of_axis hUopen hGc hGi hx hx0 hGaxis hGmono
  have hwU : w ∈ U := ⟨hw0, hw2, by linarith⟩
  have h1 : localSign G (1 / 2) = localSign G w :=
    localSign_eq_of_isPreconnected hUopen hGc hGi hUconv.isPreconnected subset_rfl hx hwU
  have h2 : localSign G w = localSign g w := by
    refine localSign_congr ?_
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hw1] with y hy
    exact hGpos y (le_of_lt hy)
  rw [← h2, ← h1, hax]
  constructor
  · rintro ⟨r, hr, hup⟩
    rcases hsign with hs | hs
    · exact hs
    · exfalso
      -- a point of the upper half of the disc
      obtain ⟨δ, hδ0, hδr, hδ4⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ δ ≤ 1 / 4 :=
        ⟨min (r / 2) (1 / 4), lt_min (by linarith) (by norm_num),
          (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
      have hre : (1 / 2 + δ * I : ℂ).re = 1 / 2 := by simp
      have him : (1 / 2 + δ * I : ℂ).im = δ := by simp
      have hz : (1 / 2 + δ * I : ℂ) ∈ ball (1 / 2 : ℂ) r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
          Real.norm_of_nonneg hδ0.le]
        exact hδr
      have hzU : (1 / 2 + δ * I : ℂ) ∈ U := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hre]; norm_num
        · rw [hre, him]; linarith
        · rw [hre, him]; linarith
      have h3 := hup _ hz hzU (by rw [him]; exact hδ0)
      rw [hGpos _ (by rw [him]; exact hδ0.le)] at h3
      have h4 := hs _ (by rw [hre]; norm_num) (by rw [him]; exact hδ0)
        (by rw [hre, him]; linarith)
      linarith
  · intro hs
    refine ⟨1, one_pos, fun z _ hzU hz => ?_⟩
    rw [hGpos z hz.le]
    exact hs z hzU.1 hz hzU.2.1

/-- **Straightening a crosscut of the disc.**  Let `a` be continuous and injective on a set `D`
of the plane that contains the open unit interval of the real axis, with values in the open unit
disc, and let `a` run into two different points `ζ₀`, `ζ₁` of the unit circle at the two ends of
the interval.  Then there is an injective continuous map `k` of the plane, of local sign `1`,
which is the affine map `z ↦ (z - ζ₀) / (ζ₁ - ζ₀)` outside the open disc, such that `k ∘ a` maps
the interval, and no other point of `D`, into the real axis, increasingly. -/
theorem exists_straighten_of_crosscut {a : ℂ → ℂ} {D : Set ℂ}
    (hD : ∀ t : ℝ, 0 < t → t < 1 → (t : ℂ) ∈ D) (hc : ContinuousOn a D) (hi : InjOn a D)
    (hb : ∀ w ∈ D, ‖a w‖ < 1) {ζ₀ ζ₁ : ℂ} (hζ₀ : ‖ζ₀‖ = 1) (hζ₁ : ‖ζ₁‖ = 1) (hne : ζ₀ ≠ ζ₁)
    (h0 : Tendsto (fun t : ℝ => a t) (𝓝[>] 0) (𝓝 ζ₀))
    (h1 : Tendsto (fun t : ℝ => a t) (𝓝[<] 1) (𝓝 ζ₁)) :
    ∃ k : ℂ → ℂ, Continuous k ∧ Function.Injective k ∧ (∀ z, localSign k z = 1) ∧
      (∀ z, 1 ≤ ‖z‖ → k z = (z - ζ₀) / (ζ₁ - ζ₀)) ∧
      (∀ w ∈ D, (k (a w)).im = 0 ↔ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ w = t) ∧
      ∀ s t : ℝ, 0 < s → s < t → t < 1 → (k (a s)).re < (k (a t)).re := by
  have hne' : ζ₁ - ζ₀ ≠ 0 := sub_ne_zero.2 hne.symm
  -- the crosscut, as an arc between the two points of the circle
  have hcr : ContinuousOn (fun t : ℝ => a t) (Ioo 0 1) :=
    hc.comp continuous_ofReal.continuousOn fun t ht => hD t ht.1 ht.2
  set γ : ℝ → ℂ := extendFrom (Ioo 0 1) (fun t : ℝ => a t) with hγ
  have hγc : ContinuousOn γ (Icc 0 1) := continuousOn_Icc_extendFrom_Ioo hcr h0 h1
  have hγ0 : γ 0 = ζ₀ := eq_lim_at_left_extendFrom_Ioo zero_lt_one h0
  have hγ1 : γ 1 = ζ₁ := eq_lim_at_right_extendFrom_Ioo zero_lt_one h1
  have hγt : ∀ t ∈ Ioo (0 : ℝ) 1, γ t = a t := fun t ht => extendFrom_extends hcr t ht
  have hat : ∀ t ∈ Ioo (0 : ℝ) 1, ‖a t‖ < 1 := fun t ht => hb _ (hD t ht.1 ht.2)
  have hγi : InjOn γ (Icc 0 1) := by
    intro s hs t ht hst
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs' <;>
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · rfl
    · rw [hγ0, hγ1] at hst
      exact absurd hst hne
    · rw [hγ0, hγt t ht'] at hst
      exact absurd (hst ▸ hat t ht') (by rw [hζ₀]; exact lt_irrefl 1)
    · rw [hγ0, hγ1] at hst
      exact absurd hst.symm hne
    · rfl
    · rw [hγ1, hγt t ht'] at hst
      exact absurd (hst ▸ hat t ht') (by rw [hζ₁]; exact lt_irrefl 1)
    · rw [hγ0, hγt s hs'] at hst
      exact absurd (hst ▸ hat s hs') (by rw [hζ₀]; exact lt_irrefl 1)
    · rw [hγ1, hγt s hs'] at hst
      exact absurd (hst ▸ hat s hs') (by rw [hζ₁]; exact lt_irrefl 1)
    · rw [hγt s hs', hγt t ht'] at hst
      exact ofReal_injective (hi (hD s hs'.1 hs'.2) (hD t ht'.1 ht'.2) hst)
  have hL : Jordan.IsArc (γ '' Icc 0 1) ζ₀ ζ₁ := by
    have h := Jordan.IsArc.of_Icc zero_lt_one hγc hγi
    rwa [hγ0, hγ1] at h
  have hint : interior (closedBall (0 : ℂ) 1) = ball 0 1 := interior_closedBall _ one_ne_zero
  have hfr : frontier (closedBall (0 : ℂ) 1) = sphere 0 1 := frontier_closedBall _ one_ne_zero
  have hLA : γ '' Icc 0 1 ⊆ interior (closedBall (0 : ℂ) 1) ∪ {ζ₀, ζ₁} := by
    rintro _ ⟨t, ht, rfl⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · exact Or.inr (Or.inl hγ0)
    · exact Or.inr (Or.inr hγ1)
    · refine Or.inl ?_
      rw [hint, hγt t ht', mem_ball_zero_iff]
      exact hat t ht'
  have hSA : segment ℝ ζ₀ ζ₁ ⊆ interior (closedBall (0 : ℂ) 1) ∪ {ζ₀, ζ₁} := by
    rw [← insert_endpoints_openSegment]
    rintro z (rfl | rfl | hz)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl ((strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset
        (mem_closedBall_zero_iff.2 hζ₀.le) (mem_closedBall_zero_iff.2 hζ₁.le) hne hz)
  obtain ⟨Φ, hΦfix, hΦL⟩ := Jordan.exists_homeomorph_crosscut_of_convex
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall (0 : ℂ) 1) hL (Jordan.isArc_segment hne)
    (by rw [hfr, mem_sphere_zero_iff_norm]; exact hζ₀)
    (by rw [hfr, mem_sphere_zero_iff_norm]; exact hζ₁) hLA hSA
  have hΦout : ∀ z : ℂ, 1 ≤ ‖z‖ → Φ z = z := fun z hz =>
    hΦfix z (by rw [hint, mem_ball_zero_iff]; exact not_lt.2 hz)
  have hΦball : ∀ z : ℂ, ‖z‖ < 1 → ‖Φ z‖ < 1 := by
    intro z hz
    by_contra hcon
    have h := hΦout (Φ z) (not_lt.1 hcon)
    rw [Φ.injective h] at hcon
    exact hcon hz
  -- the straightening map
  refine ⟨fun z => (Φ z - ζ₀) / (ζ₁ - ζ₀), by fun_prop, fun z z' h => ?_, fun z => ?_,
    fun z hz => by
      show (Φ z - ζ₀) / (ζ₁ - ζ₀) = _
      rw [hΦout z hz], ?_⟩
  · have h' : (Φ z - ζ₀) / (ζ₁ - ζ₀) = (Φ z' - ζ₀) / (ζ₁ - ζ₀) := h
    rw [div_left_inj' hne', sub_left_inj] at h'
    exact Φ.injective h'
  · have e : (fun z => (Φ z - ζ₀) / (ζ₁ - ζ₀)) = (fun y => (y - ζ₀) / (ζ₁ - ζ₀)) ∘ Φ := rfl
    rw [e, localSign_comp isOpen_univ Φ.continuous.continuousOn Φ.injective.injOn isOpen_univ
      (by fun_prop) (fun y _ y' _ h => by
        have h' : (y - ζ₀) / (ζ₁ - ζ₀) = (y' - ζ₀) / (ζ₁ - ζ₀) := h
        rwa [div_left_inj' hne', sub_left_inj] at h') (mem_univ z) (mem_univ _),
      localSign_sub_div_eq_one ζ₀ hne', one_mul]
    exact localSign_homeomorph_eq_one Φ (R := 1) (fun y hy => hΦout y hy.le) z
  -- the points of `D` that go to the axis
  have hline : ∀ w ∈ D, ((Φ (a w) - ζ₀) / (ζ₁ - ζ₀)).im = 0 →
      0 < ((Φ (a w) - ζ₀) / (ζ₁ - ζ₀)).re ∧ ((Φ (a w) - ζ₀) / (ζ₁ - ζ₀)).re < 1 ∧
        Φ (a w) = ζ₀ + (((Φ (a w) - ζ₀) / (ζ₁ - ζ₀)).re : ℂ) * (ζ₁ - ζ₀) := by
    intro w hw him
    have e : (((Φ (a w) - ζ₀) / (ζ₁ - ζ₀)).re : ℂ) = (Φ (a w) - ζ₀) / (ζ₁ - ζ₀) :=
      Complex.ext (ofReal_re _) (by rw [ofReal_im, him])
    have e' : Φ (a w) = ζ₀ + (((Φ (a w) - ζ₀) / (ζ₁ - ζ₀)).re : ℂ) * (ζ₁ - ζ₀) := by
      rw [e, div_mul_cancel₀ _ hne', add_sub_cancel]
    have hlt : ‖ζ₀ + (((Φ (a w) - ζ₀) / (ζ₁ - ζ₀)).re : ℂ) * (ζ₁ - ζ₀)‖ < 1 := by
      rw [← e']
      exact hΦball _ (hb w hw)
    obtain ⟨h2, h3⟩ := pos_and_lt_one_of_norm_add_mul_sub_lt_one hζ₀ hζ₁ hne hlt
    exact ⟨h2, h3, e'⟩
  have haxis : ∀ w ∈ D, ((Φ (a w) - ζ₀) / (ζ₁ - ζ₀)).im = 0 ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ w = t := by
    intro w hw
    constructor
    · intro him
      obtain ⟨h2, h3, e'⟩ := hline w hw him
      -- the point `Φ (a w)` is on the chord, so `a w` is on the crosscut
      have hseg : Φ (a w) ∈ segment ℝ ζ₀ ζ₁ := by
        rw [segment_eq_image']
        refine ⟨((Φ (a w) - ζ₀) / (ζ₁ - ζ₀)).re, ⟨h2.le, h3.le⟩, ?_⟩
        show ζ₀ + ((Φ (a w) - ζ₀) / (ζ₁ - ζ₀)).re • (ζ₁ - ζ₀) = _
        rw [real_smul]
        exact e'.symm
      rw [← hΦL] at hseg
      obtain ⟨y, ⟨t, ht, rfl⟩, hy⟩ := hseg
      have hy' : γ t = a w := Φ.injective hy
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
      · rw [hγ0] at hy'
        exact absurd (hy' ▸ hb w hw) (by rw [hζ₀]; exact lt_irrefl 1)
      · rw [hγ1] at hy'
        exact absurd (hy' ▸ hb w hw) (by rw [hζ₁]; exact lt_irrefl 1)
      · rw [hγt t ht'] at hy'
        exact ⟨t, ht'.1, ht'.2, (hi (hD t ht'.1 ht'.2) hw hy').symm⟩
    · rintro ⟨t, ht0, ht1, rfl⟩
      have hmem : Φ (a t) ∈ segment ℝ ζ₀ ζ₁ := by
        rw [← hΦL]
        exact ⟨γ t, mem_image_of_mem γ ⟨ht0.le, ht1.le⟩, by rw [hγt t ⟨ht0, ht1⟩]⟩
      rw [segment_eq_image'] at hmem
      obtain ⟨θ, -, hθ⟩ := hmem
      have hθ' : ζ₀ + θ • (ζ₁ - ζ₀) = Φ (a t) := hθ
      rw [← hθ', real_smul, add_sub_cancel_left, mul_div_cancel_right₀ _ hne', ofReal_im]
  refine ⟨haxis, ?_⟩
  -- the order along the axis
  have hrc : ContinuousOn (fun t : ℝ => ((Φ (a t) - ζ₀) / (ζ₁ - ζ₀)).re) (Ioo 0 1) :=
    continuous_re.comp_continuousOn
      ((Φ.continuous.comp_continuousOn hcr).sub continuousOn_const |>.div_const _)
  have hri : InjOn (fun t : ℝ => ((Φ (a t) - ζ₀) / (ζ₁ - ζ₀)).re) (Ioo 0 1) := by
    intro s hs t ht hst
    have hs0 := (haxis _ (hD s hs.1 hs.2)).2 ⟨s, hs.1, hs.2, rfl⟩
    have ht0 := (haxis _ (hD t ht.1 ht.2)).2 ⟨t, ht.1, ht.2, rfl⟩
    have h : (Φ (a s) - ζ₀) / (ζ₁ - ζ₀) = (Φ (a t) - ζ₀) / (ζ₁ - ζ₀) :=
      Complex.ext hst (hs0.trans ht0.symm)
    rw [div_left_inj' hne', sub_left_inj] at h
    exact ofReal_injective (hi (hD s hs.1 hs.2) (hD t ht.1 ht.2) (Φ.injective h))
  rcases hrc.strictMonoOn_of_injOn_Ioo zero_lt_one hri with hm | hm
  · exact fun s t hs hst ht => hm ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst
  · exfalso
    -- a decreasing map cannot start at `0` and have positive values
    have hlim : Tendsto (fun t : ℝ => ((Φ (a t) - ζ₀) / (ζ₁ - ζ₀)).re) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun t : ℝ => ((Φ (a t) - ζ₀) / (ζ₁ - ζ₀)).re) (𝓝[>] 0)
          (𝓝 ((Φ ζ₀ - ζ₀) / (ζ₁ - ζ₀)).re) :=
        (continuous_re.tendsto _).comp
          ((((Φ.continuous.tendsto ζ₀).comp h0).sub_const ζ₀).div_const _)
      rwa [hΦout ζ₀ hζ₀.ge, sub_self, zero_div, zero_re] at h
    have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hpos := (hline _ (hD _ hhalf.1 hhalf.2)
      ((haxis _ (hD _ hhalf.1 hhalf.2)).2 ⟨1 / 2, hhalf.1, hhalf.2, rfl⟩)).1
    have hge : ∀ᶠ t : ℝ in 𝓝[>] 0, ((Φ (a ((1 / 2 : ℝ) : ℂ)) - ζ₀) / (ζ₁ - ζ₀)).re ≤
        ((Φ (a t) - ζ₀) / (ζ₁ - ζ₀)).re := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
      exact (hm ⟨ht.1, ht.2.trans (by norm_num)⟩ hhalf ht.2).le
    have := ge_of_tendsto hlim hge
    linarith

/-- **The local sign of an ideal triangle drawn in the disc.**  Let `a` be continuous and
injective on the triangle with corners `0`, `1`, `i` (taken with its open side on the real axis)
with values in the open unit disc, and let `a` run into three different points of the unit
circle, of angles `α`, `β`, `γ`, at the corners `0`, `1`, `i`.  Then the local sign of `a` at the
points of the open triangle is `1` exactly when `α`, `β`, `γ` follow each other
counterclockwise. -/
theorem localSign_eq_one_iff_sbtw_of_triangle {a : ℂ → ℂ}
    (hc : ContinuousOn a {w | 0 < w.re ∧ 0 ≤ w.im ∧ w.re + w.im < 1})
    (hi : InjOn a {w | 0 < w.re ∧ 0 ≤ w.im ∧ w.re + w.im < 1})
    (hb : ∀ w : ℂ, 0 < w.re → 0 ≤ w.im → w.re + w.im < 1 → ‖a w‖ < 1)
    {α β γ : Real.Angle} (hαβ : α ≠ β) (hβγ : β ≠ γ) (hαγ : α ≠ γ)
    (h0 : Tendsto a (𝓝[{w | 0 < w.re ∧ 0 ≤ w.im ∧ w.re + w.im < 1}] 0) (𝓝 (α.toCircle : ℂ)))
    (h1 : Tendsto a (𝓝[{w | 0 < w.re ∧ 0 ≤ w.im ∧ w.re + w.im < 1}] 1) (𝓝 (β.toCircle : ℂ)))
    (h2 : Tendsto a (𝓝[{w | 0 < w.re ∧ 0 ≤ w.im ∧ w.re + w.im < 1}] I) (𝓝 (γ.toCircle : ℂ)))
    {w : ℂ} (hw0 : 0 < w.re) (hw1 : 0 < w.im) (hw2 : w.re + w.im < 1) :
    localSign a w = 1 ↔ sbtw α β γ := by
  set D : Set ℂ := {w | 0 < w.re ∧ 0 ≤ w.im ∧ w.re + w.im < 1} with hD
  have hDr : ∀ t : ℝ, 0 < t → t < 1 → (t : ℂ) ∈ D := fun t h0 h1 =>
    ⟨by rwa [ofReal_re], by rw [ofReal_im], by rwa [ofReal_re, ofReal_im, add_zero]⟩
  have hcirc : ∀ θ : Real.Angle, ‖(θ.toCircle : ℂ)‖ = 1 := fun θ => Circle.norm_coe _
  have hinj : ∀ θ θ' : Real.Angle, (θ.toCircle : ℂ) = θ'.toCircle → θ = θ' := by
    intro θ θ' h
    have h' := congrArg (fun z : ℂ => (Complex.arg z : Real.Angle)) h
    simpa using h'
  have hne : (α.toCircle : ℂ) ≠ β.toCircle := fun h => hαβ (hinj α β h)
  have hne' : (β.toCircle : ℂ) - α.toCircle ≠ 0 := sub_ne_zero.2 hne.symm
  -- the limits along the axis
  have h0' : Tendsto (fun t : ℝ => a t) (𝓝[>] 0) (𝓝 (α.toCircle : ℂ)) := by
    refine h0.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      exact hDr t ht.1 ht.2
  have h1' : Tendsto (fun t : ℝ => a t) (𝓝[<] 1) (𝓝 (β.toCircle : ℂ)) := by
    refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (continuous_ofReal.tendsto' 1 1 ofReal_one).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
      exact hDr t ht.1 ht.2
  obtain ⟨k, hkc, hki, hks, hkout, hkax, hkmono⟩ := exists_straighten_of_crosscut hDr hc hi
    (fun w hw => hb w hw.1 hw.2.1 hw.2.2) (hcirc α) (hcirc β) hne h0' h1'
  -- the straightened triangle
  have hgc : ContinuousOn (k ∘ a) D := hkc.comp_continuousOn hc
  have hgi : InjOn (k ∘ a) D := fun z hz z' hz' h => hi hz hz' (hki h)
  have hgax : ∀ z : ℂ, 0 < z.re → 0 ≤ z.im → z.re + z.im < 1 →
      (((k ∘ a) z).im = 0 ↔ z.im = 0) := by
    intro z hz0 hz1 hz2
    rw [Function.comp_apply, hkax z ⟨hz0, hz1, hz2⟩]
    constructor
    · rintro ⟨t, -, -, rfl⟩
      exact ofReal_im t
    · intro h
      exact ⟨z.re, hz0, by linarith, Complex.ext (ofReal_re _).symm (by rw [ofReal_im, h])⟩
  have hmain := localSign_eq_one_iff_of_halfAxis hgc hgi hgax hkmono hw0 hw1 hw2
  have hsign := forall_im_pos_or_forall_im_neg_of_halfAxis hgc hgax
  -- the sign of the straightened triangle is the sign of the given one
  have hsub : {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1} ⊆ D :=
    fun z hz => ⟨hz.1, hz.2.1.le, hz.2.2⟩
  have hDo : IsOpen {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1} :=
    (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_const continuous_im).inter
        (isOpen_lt (continuous_re.add continuous_im) continuous_const))
  have hcomp : localSign (k ∘ a) w = localSign a w := by
    rw [localSign_comp hDo (hc.mono hsub) (hi.mono hsub) isOpen_univ hkc.continuousOn hki.injOn
      (show w ∈ {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1} from ⟨hw0, hw1, hw2⟩)
      (mem_univ _), hks, one_mul]
  rw [← hcomp, hmain]
  -- the limit at the third corner
  set c : ℂ := ((γ.toCircle : ℂ) - α.toCircle) / ((β.toCircle : ℂ) - α.toCircle) with hc'
  have hlim : Tendsto (fun z => ((k ∘ a) z).im)
      (𝓝[{z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1}] I) (𝓝 c.im) := by
    have h : Tendsto (fun z => (k (a z)).im) (𝓝[D] I) (𝓝 (k (γ.toCircle)).im) :=
      (continuous_im.tendsto _).comp ((hkc.tendsto _).comp h2)
    rw [hkout _ (hcirc γ).ge] at h
    exact h.mono_left (nhdsWithin_mono _ hsub)
  have hNe : (𝓝[{z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1}] I).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, ht0, htε, ht1⟩ : ∃ t : ℝ, 0 < t ∧ 3 * t < ε ∧ t ≤ 1 / 4 :=
      ⟨min (ε / 4) (1 / 4), lt_min (by linarith) (by norm_num),
        by linarith [min_le_left (ε / 4) (1 / 4)], min_le_right _ _⟩
    have hre : ((t : ℂ) + ((1 - 2 * t : ℝ) : ℂ) * I).re = t := by simp
    have him : ((t : ℂ) + ((1 - 2 * t : ℝ) : ℂ) * I).im = 1 - 2 * t := by simp
    refine ⟨(t : ℂ) + ((1 - 2 * t : ℝ) : ℂ) * I, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hre]; exact ht0
    · rw [him]; linarith
    · rw [hre, him]; linarith
    · have e : I - ((t : ℂ) + ((1 - 2 * t : ℝ) : ℂ) * I) = -(t : ℂ) + ((2 * t : ℝ) : ℂ) * I := by
        push_cast
        ring
      rw [dist_eq_norm, e]
      calc ‖-(t : ℂ) + ((2 * t : ℝ) : ℂ) * I‖ ≤ ‖-(t : ℂ)‖ + ‖((2 * t : ℝ) : ℂ) * I‖ :=
            norm_add_le _ _
        _ = 3 * t := by
            rw [norm_neg, norm_real, norm_mul, norm_real, norm_I, Real.norm_of_nonneg ht0.le,
              Real.norm_of_nonneg (by linarith)]
            ring
        _ < ε := htε
  have hcim : c.im ≠ 0 := by
    intro him
    have e : (c.re : ℂ) = c := Complex.ext (ofReal_re _) (by rw [ofReal_im, him])
    have e' : (γ.toCircle : ℂ) = α.toCircle + (c.re : ℂ) * ((β.toCircle : ℂ) - α.toCircle) := by
      rw [e, hc', div_mul_cancel₀ _ hne', add_sub_cancel]
    have hn : ‖(α.toCircle : ℂ) + (c.re : ℂ) * ((β.toCircle : ℂ) - α.toCircle)‖ = 1 := by
      rw [← e']
      exact hcirc γ
    rcases eq_zero_or_eq_one_of_norm_add_mul_sub_eq_one (hcirc α) (hcirc β) hne hn with h | h
    · rw [h, ofReal_zero, zero_mul, add_zero] at e'
      exact hαγ (hinj _ _ e').symm
    · rw [h, ofReal_one, one_mul, add_sub_cancel] at e'
      exact hβγ (hinj _ _ e').symm
  have hpos : (∀ z : ℂ, 0 < z.re → 0 < z.im → z.re + z.im < 1 → 0 < ((k ∘ a) z).im) ↔
      0 < c.im := by
    constructor
    · intro h
      have h' : 0 ≤ c.im := ge_of_tendsto hlim
        (eventually_nhdsWithin_of_forall fun z hz => (h z hz.1 hz.2.1 hz.2.2).le)
      exact lt_of_le_of_ne h' hcim.symm
    · intro h
      rcases hsign with hs | hs
      · exact hs
      · have h' : c.im ≤ 0 := le_of_tendsto hlim
          (eventually_nhdsWithin_of_forall fun z hz => (hs z hz.1 hz.2.1 hz.2.2).le)
        linarith
  rw [hpos]
  -- the side of the chord and the cyclic order
  have hN : 0 < normSq ((β.toCircle : ℂ) - α.toCircle) := normSq_pos.2 hne'
  have hcross : c.im = ((starRingEnd ℂ) ((β.toCircle : ℂ) - α.toCircle) *
      ((γ.toCircle : ℂ) - α.toCircle)).im / normSq ((β.toCircle : ℂ) - α.toCircle) := by
    rw [hc', div_im, mul_im, conj_re, conj_im]
    ring
  rw [hcross, div_pos_iff_of_pos_right hN]
  constructor
  · intro h
    by_contra hnot
    have h' : sbtw α γ β := by
      rw [sbtw_iff_not_btw]
      intro hb'
      have h3 : btw γ β α := by
        by_contra h4
        exact hnot (sbtw_iff_not_btw.2 h4)
      rcases btw_antisymm hb'.cyclic_left.cyclic_left h3 with h5 | h5 | h5
      · exact hαβ h5
      · exact hβγ h5
      · exact hαγ h5.symm
    have h6 := FareySet.cross_pos_of_sbtw h'
    have e : ((starRingEnd ℂ) ((γ.toCircle : ℂ) - α.toCircle) *
        ((β.toCircle : ℂ) - α.toCircle)).im = -((starRingEnd ℂ) ((β.toCircle : ℂ) - α.toCircle) *
        ((γ.toCircle : ℂ) - α.toCircle)).im := by
      simp only [mul_im, conj_re, conj_im]
      ring
    rw [e] at h6
    linarith
  · exact FareySet.cross_pos_of_sbtw

end Complex
