import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Sliding points along the real diameter of the unit disc

Finitely many points of the real diameter of the closed unit disc can be moved to any other
points of the diameter in the same order by a homeomorphism of the disc that fixes the boundary
circle pointwise.

* `DiscSlide.nudge lo hi u v`: the piecewise affine homeomorphism of the line that is the
  identity outside `[lo, hi]` and maps `u` to `v`.
* `DiscSlide.exists_strictMono_interpolation`: an increasing homeomorphism of the line, the
  identity outside a given interval, that maps given points of the interval to given points in
  the same order.
* `DiscSlide.slide φ a`: the self-map `x + i y ↦ x + λ(y) (φ(x) - x) + i y` of the plane, where
  `λ(y) = max 0 (1 - |y| / (1 - a))`; it is `φ` on the real axis and the identity on the lines
  with `|y| ≥ 1 - a`.
* `DiscSlide.exists_homeomorph_closedBall`: the homeomorphism of the disc.
-/

namespace DiscSlide

open Metric Set

/-! ### Moving one point of the line -/

/-- The piecewise affine map of the line that is the identity outside `[lo, hi]`, maps `[lo, u]`
affinely onto `[lo, v]` and `[u, hi]` affinely onto `[v, hi]`. -/
noncomputable def nudge (lo hi u v t : ℝ) : ℝ :=
  min t lo + (v - lo) / (u - lo) * (max lo (min t u) - lo) +
    (hi - v) / (hi - u) * (max u (min t hi) - u) + max (t - hi) 0

/-- The map `nudge lo hi u v` is continuous. -/
theorem continuous_nudge (lo hi u v : ℝ) : Continuous (nudge lo hi u v) := by
  unfold nudge
  fun_prop

/-- The map `nudge lo hi u v` fixes the points below `lo`. -/
theorem nudge_of_le {lo hi u v t : ℝ} (hu : lo < u) (hu' : u < hi) (ht : t ≤ lo) :
    nudge lo hi u v t = t := by
  rw [nudge, min_eq_left ht, min_eq_left (ht.trans hu.le), max_eq_left ht,
    min_eq_left (ht.trans (hu.le.trans hu'.le)), max_eq_left (ht.trans hu.le),
    max_eq_right (sub_nonpos.2 ((ht.trans hu.le).trans hu'.le))]
  ring

/-- The map `nudge lo hi u v` fixes the points above `hi`. -/
theorem nudge_of_ge {lo hi u v t : ℝ} (hu : lo < u) (hu' : u < hi) (ht : hi ≤ t) :
    nudge lo hi u v t = t := by
  have h1 : u - lo ≠ 0 := (sub_pos.2 hu).ne'
  have h2 : hi - u ≠ 0 := (sub_pos.2 hu').ne'
  rw [nudge, min_eq_right (hu.le.trans (hu'.le.trans ht)), min_eq_right (hu'.le.trans ht),
    max_eq_right hu.le, min_eq_right ht, max_eq_right hu'.le, max_eq_left (sub_nonneg.2 ht)]
  field_simp
  ring

/-- The map `nudge lo hi u v` maps `u` to `v`. -/
theorem nudge_self {lo hi u v : ℝ} (hu : lo < u) (hu' : u < hi) : nudge lo hi u v u = v := by
  have h1 : u - lo ≠ 0 := (sub_pos.2 hu).ne'
  rw [nudge, min_eq_right hu.le, min_self, max_eq_right hu.le, min_eq_left hu'.le, max_self,
    max_eq_right (sub_nonpos.2 hu'.le)]
  field_simp
  ring

/-- The four pieces of the line cut out by `lo`, `u` and `hi` add up to the line. -/
theorem min_add_max_add_max_add_max {lo hi u : ℝ} (hu : lo < u) (hu' : u < hi) (t : ℝ) :
    min t lo + (max lo (min t u) - lo) + (max u (min t hi) - u) + max (t - hi) 0 = t := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- The map `nudge lo hi u v` is strictly increasing when `u` and `v` lie strictly between `lo`
and `hi`. -/
theorem strictMono_nudge {lo hi u v : ℝ} (hu : lo < u) (hu' : u < hi) (hv : lo < v)
    (hv' : v < hi) : StrictMono (nudge lo hi u v) := by
  intro s t hst
  have hα : 0 < (v - lo) / (u - lo) := div_pos (sub_pos.2 hv) (sub_pos.2 hu)
  have hβ : 0 < (hi - v) / (hi - u) := div_pos (sub_pos.2 hv') (sub_pos.2 hu')
  have hA : min s lo ≤ min t lo := min_le_min_right lo hst.le
  have hB : max lo (min s u) - lo ≤ max lo (min t u) - lo :=
    sub_le_sub_right (max_le_max_left lo (min_le_min_right u hst.le)) lo
  have hC : max u (min s hi) - u ≤ max u (min t hi) - u :=
    sub_le_sub_right (max_le_max_left u (min_le_min_right hi hst.le)) u
  have hD : max (s - hi) 0 ≤ max (t - hi) 0 := max_le_max_right 0 (sub_le_sub hst.le le_rfl)
  have hs := min_add_max_add_max_add_max hu hu' s
  have ht := min_add_max_add_max_add_max hu hu' t
  unfold nudge
  by_contra hcon
  rw [not_lt] at hcon
  have h1 := mul_le_mul_of_nonneg_left hB hα.le
  have h2 := mul_le_mul_of_nonneg_left hC hβ.le
  have hB0 : (v - lo) / (u - lo) * (max lo (min t u) - lo - (max lo (min s u) - lo)) = 0 := by
    have : 0 ≤ (v - lo) / (u - lo) * (max lo (min t u) - lo - (max lo (min s u) - lo)) :=
      mul_nonneg hα.le (sub_nonneg.2 hB)
    rw [mul_sub] at this ⊢
    linarith
  have hC0 : (hi - v) / (hi - u) * (max u (min t hi) - u - (max u (min s hi) - u)) = 0 := by
    have : 0 ≤ (hi - v) / (hi - u) * (max u (min t hi) - u - (max u (min s hi) - u)) :=
      mul_nonneg hβ.le (sub_nonneg.2 hC)
    rw [mul_sub] at this ⊢
    linarith
  have hB1 := (mul_eq_zero.1 hB0).resolve_left hα.ne'
  have hC1 := (mul_eq_zero.1 hC0).resolve_left hβ.ne'
  rw [mul_sub] at hB0 hC0
  linarith

/-! ### Moving finitely many points of the line -/

/-- Given points `p_0 < ⋯ < p_{n-1}` and `x_0 < ⋯ < x_{n-1}` strictly between `lo` and `hi`,
there is a continuous strictly increasing map of the line that is the identity outside
`[lo, hi]` and maps each `p_j` to `x_j`. -/
theorem exists_strictMono_interpolation (n : ℕ) : ∀ (lo hi : ℝ) (p x : Fin n → ℝ),
    StrictMono p → StrictMono x → (∀ j, lo < p j ∧ p j < hi) → (∀ j, lo < x j ∧ x j < hi) →
    ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ (∀ t, t ≤ lo → φ t = t) ∧
      (∀ t, hi ≤ t → φ t = t) ∧ ∀ j, φ (p j) = x j := by
  induction n with
  | zero =>
    intro lo hi p x _ _ _ _
    exact ⟨id, continuous_id, strictMono_id, fun _ _ => rfl, fun _ _ => rfl, fun j => j.elim0⟩
  | succ n ih =>
    intro lo hi p x hp hx hpb hxb
    have hu := hpb (Fin.last n)
    have hv := hxb (Fin.last n)
    have hψ : StrictMono (nudge lo hi (p (Fin.last n)) (x (Fin.last n))) :=
      strictMono_nudge hu.1 hu.2 hv.1 hv.2
    obtain ⟨φ, hφc, hφm, hφlo, hφhi, hφ⟩ := ih lo (x (Fin.last n))
      (fun j => nudge lo hi (p (Fin.last n)) (x (Fin.last n)) (p j.castSucc))
      (fun j => x j.castSucc)
      (fun i j hij => hψ (hp (Fin.castSucc_lt_castSucc_iff.2 hij)))
      (fun i j hij => hx (Fin.castSucc_lt_castSucc_iff.2 hij))
      (fun j => by
        constructor
        · have h := hψ (hpb j.castSucc).1
          rwa [nudge_of_le hu.1 hu.2 le_rfl] at h
        · have h := hψ (hp (Fin.castSucc_lt_last j))
          rwa [nudge_self hu.1 hu.2] at h)
      (fun j => ⟨(hxb j.castSucc).1, hx (Fin.castSucc_lt_last j)⟩)
    refine ⟨φ ∘ nudge lo hi (p (Fin.last n)) (x (Fin.last n)),
      hφc.comp (continuous_nudge _ _ _ _), hφm.comp hψ, fun t ht => ?_, fun t ht => ?_,
      fun j => ?_⟩
    · rw [Function.comp_apply, nudge_of_le hu.1 hu.2 ht, hφlo t ht]
    · rw [Function.comp_apply, nudge_of_ge hu.1 hu.2 ht, hφhi t (hv.2.le.trans ht)]
    · refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [Function.comp_apply, nudge_self hu.1 hu.2, hφhi _ le_rfl]
      · exact hφ k

/-! ### Spreading a map of the line over the disc -/

/-- The cut-off function `λ(y) = max 0 (1 - |y| / (1 - a))`: it is `1` at `0`, vanishes for
`|y| ≥ 1 - a` and is affine in `|y|` in between. -/
noncomputable def cutoff (a y : ℝ) : ℝ :=
  max 0 (1 - |y| / (1 - a))

/-- The self-map `x + i y ↦ x + λ(y) (φ(x) - x) + i y` of the plane, `λ = cutoff a`: on each
horizontal line it interpolates between the identity and `φ`. -/
noncomputable def slide (φ : ℝ → ℝ) (a : ℝ) (z : ℂ) : ℂ :=
  ((z.re + cutoff a z.im * (φ z.re - z.re) : ℝ) : ℂ) + (z.im : ℂ) * Complex.I

/-- The cut-off function is not negative. -/
theorem cutoff_nonneg (a y : ℝ) : 0 ≤ cutoff a y :=
  le_max_left _ _

/-- The cut-off function is at most `1`. -/
theorem cutoff_le_one {a : ℝ} (ha : a < 1) (y : ℝ) : cutoff a y ≤ 1 :=
  max_le zero_le_one (sub_le_self 1 (div_nonneg (abs_nonneg y) (sub_pos.2 ha).le))

/-- The cut-off function is `1` at `0`. -/
theorem cutoff_zero (a : ℝ) : cutoff a 0 = 1 := by
  simp [cutoff]

/-- The cut-off function vanishes from `1 - a` on. -/
theorem cutoff_of_le {a y : ℝ} (ha : a < 1) (h : 1 - a ≤ |y|) : cutoff a y = 0 := by
  rw [cutoff, max_eq_left]
  rw [sub_nonpos, le_div_iff₀ (sub_pos.2 ha)]
  linarith

/-- The real part of the image of a point under `slide φ a`. -/
theorem slide_re (φ : ℝ → ℝ) (a : ℝ) (z : ℂ) :
    (slide φ a z).re = z.re + cutoff a z.im * (φ z.re - z.re) := by
  simp [slide]

/-- The map `slide φ a` preserves the imaginary part. -/
theorem slide_im (φ : ℝ → ℝ) (a : ℝ) (z : ℂ) : (slide φ a z).im = z.im := by
  simp [slide]

/-- The map `slide φ a` is continuous when `φ` is. -/
theorem continuous_slide {φ : ℝ → ℝ} (hφ : Continuous φ) (a : ℝ) : Continuous (slide φ a) := by
  unfold slide cutoff
  fun_prop

/-- On the real axis `slide φ a` is the map `φ`. -/
theorem slide_ofReal (φ : ℝ → ℝ) (a t : ℝ) : slide φ a (t : ℂ) = (φ t : ℂ) := by
  apply Complex.ext
  · rw [slide_re, Complex.ofReal_im, cutoff_zero, Complex.ofReal_re, Complex.ofReal_re]
    ring
  · rw [slide_im, Complex.ofReal_im, Complex.ofReal_im]

/-- The map `slide φ a` fixes the points over the fixed points of `φ`. -/
theorem slide_of_map_eq {φ : ℝ → ℝ} (a : ℝ) {z : ℂ} (h : φ z.re = z.re) : slide φ a z = z := by
  apply Complex.ext
  · rw [slide_re, h, sub_self, mul_zero, add_zero]
  · rw [slide_im]

/-- The map `slide φ a` fixes the points with `|y| ≥ 1 - a`. -/
theorem slide_of_le (φ : ℝ → ℝ) {a : ℝ} (ha : a < 1) {z : ℂ} (h : 1 - a ≤ |z.im|) :
    slide φ a z = z := by
  apply Complex.ext
  · rw [slide_re, cutoff_of_le ha h, zero_mul, add_zero]
  · rw [slide_im]

/-- A mixture `x ↦ x + c (φ(x) - x)`, `0 ≤ c ≤ 1`, of the identity and a strictly increasing map
is strictly increasing. -/
theorem strictMono_mix {φ : ℝ → ℝ} (hφ : StrictMono φ) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    StrictMono fun x => x + c * (φ x - x) := by
  intro x x' h
  have h2 := hφ h
  rcases h0.eq_or_lt with rfl | hc
  · simpa using h
  · nlinarith [mul_pos hc (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 h).le]

/-- The map `slide φ a` is injective when `φ` is strictly increasing. -/
theorem slide_injective {φ : ℝ → ℝ} (hφ : StrictMono φ) {a : ℝ} (ha : a < 1) :
    Function.Injective (slide φ a) := by
  intro z w h
  have him : z.im = w.im := by
    have := congrArg Complex.im h
    rwa [slide_im, slide_im] at this
  have hre := congrArg Complex.re h
  rw [slide_re, slide_re, ← him] at hre
  exact Complex.ext
    ((strictMono_mix hφ (cutoff_nonneg a z.im) (cutoff_le_one ha z.im)).injective hre) him

/-- A complex number has norm at most `1` exactly when the squares of its real and imaginary
parts add up to at most `1`. -/
theorem norm_le_one_iff (w : ℂ) : ‖w‖ ≤ 1 ↔ w.re ^ 2 + w.im ^ 2 ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg w), Complex.sq_norm, Complex.normSq_apply, sq, sq]

/-- A point of the rectangle `|x| ≤ a`, `|y| ≤ 1 - a` lies in the closed unit disc. -/
theorem norm_le_one_of_abs_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) {w : ℂ} (hre : |w.re| ≤ a)
    (him : |w.im| ≤ 1 - a) : ‖w‖ ≤ 1 := by
  rw [norm_le_one_iff]
  have h1 : w.re ^ 2 ≤ a ^ 2 :=
    sq_le_sq' ((neg_le_neg hre).trans (neg_abs_le w.re)) ((le_abs_self _).trans hre)
  have h2 : w.im ^ 2 ≤ (1 - a) ^ 2 :=
    sq_le_sq' (by linarith [neg_abs_le w.im]) ((le_abs_self _).trans him)
  nlinarith

variable {φ : ℝ → ℝ} {a : ℝ}

/-- If `φ` is strictly increasing and the identity outside `[-a, a]`, then `slide φ a` maps the
strip `|x| ≤ a` into itself. -/
theorem abs_slide_re_le (hφ : StrictMono φ) (ha : a < 1) (hlo : ∀ t, t ≤ -a → φ t = t)
    (hhi : ∀ t, a ≤ t → φ t = t) {z : ℂ} (hz : |z.re| ≤ a) : |(slide φ a z).re| ≤ a := by
  have hm := (strictMono_mix hφ (cutoff_nonneg a z.im) (cutoff_le_one ha z.im)).monotone
  have h1 := hm (neg_le_of_abs_le hz)
  have h2 := hm (le_of_abs_le hz)
  simp only [hlo (-a) le_rfl, hhi a le_rfl, sub_self, mul_zero, add_zero] at h1 h2
  rw [slide_re, abs_le]
  exact ⟨h1, h2⟩

/-- If `φ` is strictly increasing and the identity outside `[-a, a]`, `0 ≤ a < 1`, then
`slide φ a` maps the closed unit disc into itself. -/
theorem norm_slide_le (hφ : StrictMono φ) (ha0 : 0 ≤ a) (ha : a < 1)
    (hlo : ∀ t, t ≤ -a → φ t = t) (hhi : ∀ t, a ≤ t → φ t = t) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖slide φ a z‖ ≤ 1 := by
  rcases le_or_gt (1 - a) |z.im| with h | h
  · rwa [slide_of_le φ ha h]
  rcases le_or_gt |z.re| a with h' | h'
  · refine norm_le_one_of_abs_le ha0 ha (abs_slide_re_le hφ ha hlo hhi h') ?_
    rw [slide_im]
    exact h.le
  · rw [slide_of_map_eq]
    · exact hz
    · rcases lt_abs.1 h' with h'' | h''
      · exact hhi _ h''.le
      · exact hlo _ (le_neg.2 h''.le)

/-- If `φ` is the identity outside `[-a, a]`, `0 ≤ a < 1`, then `slide φ a` fixes every point of
the unit circle. -/
theorem slide_of_norm_eq_one (ha0 : 0 ≤ a) (ha : a < 1) (hlo : ∀ t, t ≤ -a → φ t = t)
    (hhi : ∀ t, a ≤ t → φ t = t) {z : ℂ} (hz : ‖z‖ = 1) : slide φ a z = z := by
  rcases le_or_gt (1 - a) |z.im| with h | h
  · exact slide_of_le φ ha h
  apply slide_of_map_eq
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  have h2 : z.im ^ 2 < (1 - a) ^ 2 :=
    sq_lt_sq' ((neg_lt_neg h).trans_le (neg_abs_le z.im)) (lt_of_le_of_lt (le_abs_self _) h)
  have h3 : a ^ 2 < z.re ^ 2 := by nlinarith
  have h4 : a < |z.re| := by
    have := sq_lt_sq.1 h3
    rwa [abs_of_nonneg ha0] at this
  rcases lt_abs.1 h4 with h5 | h5
  · exact hhi _ h5.le
  · exact hlo _ (le_neg.2 h5.le)

/-- If `φ` is continuous and the identity outside `[-a, a]`, `0 ≤ a < 1`, then every point of
the closed unit disc is the image under `slide φ a` of a point of the disc. -/
theorem exists_slide_eq (hc : Continuous φ) (ha0 : 0 ≤ a) (ha : a < 1)
    (hlo : ∀ t, t ≤ -a → φ t = t) (hhi : ∀ t, a ≤ t → φ t = t) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ slide φ a z = w := by
  rcases le_or_gt (1 - a) |w.im| with h | h
  · exact ⟨w, hw, slide_of_le φ ha h⟩
  rcases le_or_gt |w.re| a with h' | h'
  · have hcont : ContinuousOn (fun x => x + cutoff a w.im * (φ x - x)) (Icc (-a) a) :=
      Continuous.continuousOn (by fun_prop)
    have hmem : w.re ∈ Icc ((fun x => x + cutoff a w.im * (φ x - x)) (-a))
        ((fun x => x + cutoff a w.im * (φ x - x)) a) := by
      simp only [hlo (-a) le_rfl, hhi a le_rfl, sub_self, mul_zero, add_zero]
      exact ⟨neg_le_of_abs_le h', le_of_abs_le h'⟩
    obtain ⟨x, hx, hxw⟩ := intermediate_value_Icc (neg_le_self ha0) hcont hmem
    refine ⟨(x : ℂ) + (w.im : ℂ) * Complex.I, ?_, ?_⟩
    · refine norm_le_one_of_abs_le ha0 ha ?_ ?_
      · simpa using abs_le.2 ⟨hx.1, hx.2⟩
      · simpa using h.le
    · apply Complex.ext
      · rw [slide_re]
        simpa using hxw
      · rw [slide_im]
        simp
  · refine ⟨w, hw, slide_of_map_eq a ?_⟩
    rcases lt_abs.1 h' with h'' | h''
    · exact hhi _ h''.le
    · exact hlo _ (by linarith)

/-- If `φ` is continuous, strictly increasing and the identity outside `[-a, a]`, `0 ≤ a < 1`,
then `slide φ a` restricts to a homeomorphism of the closed unit disc. -/
theorem exists_homeomorph_slide (hc : Continuous φ) (hφ : StrictMono φ) (ha0 : 0 ≤ a)
    (ha : a < 1) (hlo : ∀ t, t ≤ -a → φ t = t) (hhi : ∀ t, a ≤ t → φ t = t) :
    ∃ g : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1, ∀ z, (g z : ℂ) = slide φ a z := by
  have hmaps : ∀ z : closedBall (0 : ℂ) 1, slide φ a z ∈ closedBall (0 : ℂ) 1 := fun z =>
    mem_closedBall_zero_iff.2 (norm_slide_le hφ ha0 ha hlo hhi (mem_closedBall_zero_iff.1 z.2))
  have hbij : Function.Bijective fun z : closedBall (0 : ℂ) 1 =>
      (⟨slide φ a z, hmaps z⟩ : closedBall (0 : ℂ) 1) := by
    constructor
    · intro z w h
      exact Subtype.ext (slide_injective hφ ha (congrArg Subtype.val h))
    · intro w
      obtain ⟨z, hz, hzw⟩ := exists_slide_eq hc ha0 ha hlo hhi (mem_closedBall_zero_iff.1 w.2)
      exact ⟨⟨z, mem_closedBall_zero_iff.2 hz⟩, Subtype.ext hzw⟩
  have hcont : Continuous (Equiv.ofBijective _ hbij) :=
    ((continuous_slide hc a).comp continuous_subtype_val).subtype_mk _
  exact ⟨hcont.homeoOfEquivCompactToT2, fun z => rfl⟩

/-! ### Moving points of the diameter -/

/-- **Points of the diameter can be moved.** Given real numbers `p_0 < ⋯ < p_{n-1}` and
`x_0 < ⋯ < x_{n-1}` strictly between `-1` and `1`, there is a homeomorphism of the closed unit
disc that fixes the boundary circle pointwise and maps each `p_j` to `x_j`. -/
theorem exists_homeomorph_closedBall {n : ℕ} (p x : Fin n → ℝ) (hp : StrictMono p)
    (hx : StrictMono x) (hp1 : ∀ j, |p j| < 1) (hx1 : ∀ j, |x j| < 1) :
    ∃ g : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → g z = z) ∧
        ∀ (j : Fin n) (z : closedBall (0 : ℂ) 1), (z : ℂ) = p j → (g z : ℂ) = x j := by
  obtain ⟨a, ha0, ha, hpa, hxa⟩ : ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ (∀ j, |p j| < a) ∧ ∀ j, |x j| < a := by
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exact ⟨0, le_rfl, one_pos, fun j => isEmptyElim j, fun j => isEmptyElim j⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_max fun j => max |p j| |x j|
      have h1 : max |p j₀| |x j₀| < 1 := max_lt (hp1 j₀) (hx1 j₀)
      refine ⟨(max |p j₀| |x j₀| + 1) / 2, ?_, add_div_two_lt_right.2 h1, fun j => ?_, fun j => ?_⟩
      · have := (abs_nonneg (p j₀)).trans (le_max_left |p j₀| |x j₀|)
        exact div_nonneg (add_nonneg this zero_le_one) zero_le_two
      · have := (le_max_left |p j| |x j|).trans (hj₀ j)
        exact this.trans_lt (left_lt_add_div_two.2 h1)
      · have := (le_max_right |p j| |x j|).trans (hj₀ j)
        exact this.trans_lt (left_lt_add_div_two.2 h1)
  obtain ⟨φ, hφc, hφm, hφlo, hφhi, hφ⟩ := exists_strictMono_interpolation n (-a) a p x hp hx
    (fun j => ⟨(abs_lt.1 (hpa j)).1, (abs_lt.1 (hpa j)).2⟩)
    (fun j => ⟨(abs_lt.1 (hxa j)).1, (abs_lt.1 (hxa j)).2⟩)
  obtain ⟨g, hg⟩ := exists_homeomorph_slide hφc hφm ha0 ha hφlo hφhi
  refine ⟨g, fun z hz => Subtype.ext ?_, fun j z hz => ?_⟩
  · rw [hg, slide_of_norm_eq_one ha0 ha hφlo hφhi hz]
  · rw [hg, hz, slide_ofReal, hφ]

end DiscSlide
