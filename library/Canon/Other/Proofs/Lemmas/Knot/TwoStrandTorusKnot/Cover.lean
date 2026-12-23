import Canon.Other.Proofs.Lemmas.Manifold.Sphere.SeifertFibration
import Canon.Other.Proofs.Lemmas.Topology.CircleValuedDegree
import Mathlib.Analysis.Complex.Arg

/-!
# The two solid tori in the complement of `T(2, 2n + 1)`

With `z`, `w` the coordinates of the sphere let `Q = w ^ 2 conj z ^ (2n + 1)`. The knot is where
`Q ≥ 0` and `|w| = |z| / √3`; the complement is covered by the open sets got by leaving out the
part of `Q ≥ 0` with `√3 |w| ≥ |z|`, or with `√3 |w| ≤ |z|`. Each deforms onto a coordinate circle,
and they meet where `-Q` lies in the slit plane.
-/

noncomputable section

open Complex Set Topology
open scoped unitInterval ComplexConjugate

namespace Canon.TwoStrandTorusKnot

open SphereThree

/-- The ratio `|w| / |z|` on the knot. -/
def radius : ℝ := 1 / √3

lemma radius_pos : 0 < radius := by unfold radius; positivity

/-- The argument of a number, as a point of the circle. -/
def circlePart (z : ℂ) : Circle := Circle.exp z.arg

/-- A number is its norm times its point of the circle. -/
lemma norm_mul_circlePart (z : ℂ) : (‖z‖ : ℂ) * (circlePart z : ℂ) = z := by
  rw [circlePart, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

/-- The point of the circle of a positive multiple of a point of the circle. -/
lemma circlePart_ofReal_mul {c : ℝ} (hc : 0 < c) (s : Circle) :
    circlePart ((c : ℂ) * s) = s := by
  have h := norm_mul_circlePart ((c : ℂ) * s)
  rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos hc] at h
  exact Circle.coe_injective (mul_left_cancel₀ (by exact_mod_cast hc.ne') h)

/-- The point of the circle depends continuously on a number that is not zero. -/
lemma continuousAt_circlePart {z : ℂ} (hz : z ≠ 0) : ContinuousAt circlePart z := by
  have h : (fun y => (circlePart y : ℂ)) =ᶠ[𝓝 z] fun y => y / (‖y‖ : ℂ) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with y hy
    rw [eq_div_iff (by exact_mod_cast norm_ne_zero_iff.2 hy), mul_comm, norm_mul_circlePart]
  exact Topology.IsInducing.subtypeVal.continuousAt_iff.2 (ContinuousAt.congr
    (continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
      (show (‖z‖ : ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.2 hz)) h.symm)

variable (n : ℕ)

/-- The form `w ^ 2 conj z ^ (2n + 1)`. -/
def knotForm (x : SphereThree) : ℂ :=
  secondCoord x ^ 2 * conj (firstCoord x) ^ (2 * n + 1)

/-- The part of `Q ≥ 0` on and outside the torus of the knot. -/
def outerWall : Set SphereThree :=
  {x | (knotForm n x).im = 0 ∧ 0 ≤ (knotForm n x).re ∧
    radius * ‖firstCoord x‖ ≤ ‖secondCoord x‖}

/-- The part of `Q ≥ 0` on and inside the torus of the knot. -/
def innerWall : Set SphereThree :=
  {x | (knotForm n x).im = 0 ∧ 0 ≤ (knotForm n x).re ∧
    ‖secondCoord x‖ ≤ radius * ‖firstCoord x‖}

/-- The knot. -/
def knot : Set SphereThree := outerWall n ∩ innerWall n

/-- The open solid torus about the circle `w = 0`. -/
def innerSet : Set SphereThree := (outerWall n)ᶜ

/-- The open solid torus about the circle `z = 0`. -/
def outerSet : Set SphereThree := (innerWall n)ᶜ

/-- The form is continuous. -/
lemma continuous_knotForm : Continuous (knotForm n) :=
  (continuous_secondCoord.pow 2).mul
    ((Complex.continuous_conj.comp continuous_firstCoord).pow _)

/-- The first torus is open. -/
lemma isOpen_innerSet : IsOpen (innerSet n) :=
  ((isClosed_eq (Complex.continuous_im.comp (continuous_knotForm n)) continuous_const).inter
    ((isClosed_le continuous_const (Complex.continuous_re.comp (continuous_knotForm n))).inter
      (isClosed_le (continuous_const.mul continuous_firstCoord.norm)
        continuous_secondCoord.norm))).isOpen_compl

/-- The second torus is open. -/
lemma isOpen_outerSet : IsOpen (outerSet n) :=
  ((isClosed_eq (Complex.continuous_im.comp (continuous_knotForm n)) continuous_const).inter
    ((isClosed_le continuous_const (Complex.continuous_re.comp (continuous_knotForm n))).inter
      (isClosed_le continuous_secondCoord.norm
        (continuous_const.mul continuous_firstCoord.norm)))).isOpen_compl

/-- The two tori cover the complement. -/
lemma innerSet_union_outerSet : innerSet n ∪ outerSet n = (knot n)ᶜ :=
  (compl_inter _ _).symm

variable {n}

/-- The two tori meet where `-Q` is in the slit plane. -/
lemma mem_inter_iff {x : SphereThree} :
    x ∈ innerSet n ∩ outerSet n ↔ -knotForm n x ∈ Complex.slitPlane := by
  simp only [innerSet, outerSet, outerWall, innerWall,
    Complex.mem_slitPlane_iff, neg_re, neg_im, neg_pos, ne_eq, neg_eq_zero]
  rcases le_total (radius * ‖firstCoord x‖) ‖secondCoord x‖ with h | h
  · constructor
    · rintro ⟨h1, -⟩
      by_contra hc
      push Not at hc
      exact h1 ⟨hc.2, hc.1, h⟩
    · rintro (h1 | h1) <;> constructor <;> rintro ⟨a, b, -⟩
      exacts [absurd b (not_le.2 h1), absurd b (not_le.2 h1), h1 a, h1 a]
  · constructor
    · rintro ⟨-, h1⟩
      by_contra hc
      push Not at hc
      exact h1 ⟨hc.2, hc.1, h⟩
    · rintro (h1 | h1) <;> constructor <;> rintro ⟨a, b, -⟩
      exacts [absurd b (not_le.2 h1), absurd b (not_le.2 h1), h1 a, h1 a]

/-- On the first torus `z` is not zero. -/
lemma firstCoord_ne_zero {x : SphereThree} (hx : x ∈ innerSet n) : firstCoord x ≠ 0 := fun h =>
  hx ⟨by simp [knotForm, h], by simp [knotForm, h], by simp [h]⟩

/-- On the second torus `w` is not zero. -/
lemma secondCoord_ne_zero {x : SphereThree} (hx : x ∈ outerSet n) : secondCoord x ≠ 0 := fun h =>
  hx ⟨by simp [knotForm, h], by simp [knotForm, h], by
    simp only [h, norm_zero]; exact mul_nonneg radius_pos.le (norm_nonneg _)⟩

/-- Where the tori meet both coordinates are not zero. -/
lemma knotForm_ne_zero {x : SphereThree} (hx : x ∈ innerSet n ∩ outerSet n) :
    knotForm n x ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (secondCoord_ne_zero hx.2))
    (pow_ne_zero _ ((map_ne_zero _).2 (firstCoord_ne_zero hx.1)))

/-- The coordinates of a point in the open tube `S¹ × ℂ` about the circle `w = 0`. -/
def tubeCoord (x : SphereThree) : Circle × ℂ :=
  (circlePart (firstCoord x), secondCoord x / (‖firstCoord x‖ : ℂ))

/-- The tube sends these coordinates back to the point. -/
lemma standardTubeMap_tubeCoord {x : SphereThree} (hx : firstCoord x ≠ 0) :
    standardTubeMap (tubeCoord x) = x := by
  have hz := norm_pos_iff.2 hx
  have hs : √(1 + Complex.normSq (secondCoord x / (‖firstCoord x‖ : ℂ))) = ‖firstCoord x‖⁻¹ := by
    rw [Real.sqrt_eq_iff_eq_sq (add_nonneg zero_le_one (Complex.normSq_nonneg _)) (by positivity),
      map_div₀, Complex.normSq_ofReal]
    have h := normSq_firstCoord_add x
    rw [Complex.normSq_eq_norm_sq (firstCoord x)] at h
    field_simp
    linear_combination h
  refine ext_coord ?_ ?_
  · rw [firstCoord_standardTubeMap]
    simp only [tubeCoord, hs, Complex.ofReal_inv, div_inv_eq_mul]
    rw [mul_comm]
    exact norm_mul_circlePart _
  · rw [secondCoord_standardTubeMap]
    simp only [tubeCoord, hs, Complex.ofReal_inv, div_inv_eq_mul]
    exact div_mul_cancel₀ _ (by exact_mod_cast hz.ne')

/-- The tube coordinates are continuous off the circle `z = 0`. -/
lemma continuousAt_tubeCoord {x : SphereThree} (hx : firstCoord x ≠ 0) :
    ContinuousAt tubeCoord x :=
  ((continuousAt_circlePart hx).comp continuous_firstCoord.continuousAt).prodMk
    (continuous_secondCoord.continuousAt.div
      (Complex.continuous_ofReal.continuousAt.comp continuous_firstCoord.norm.continuousAt)
      (by exact_mod_cast norm_ne_zero_iff.2 hx))

/-- Moving towards `w = 0` stays in the first torus. -/
lemma shrink_mem_innerSet {x : SphereThree} (hx : x ∈ innerSet n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    standardTubeMap ((tubeCoord x).1, (t : ℂ) * (tubeCoord x).2) ∈ innerSet n := by
  have hz := norm_pos_iff.2 (firstCoord_ne_zero hx)
  set s := √(1 + Complex.normSq ((t : ℂ) * (tubeCoord x).2))
  set y := standardTubeMap ((tubeCoord x).1, (t : ℂ) * (tubeCoord x).2)
  have hs : 0 < s := Real.sqrt_pos.2 (by
    linarith [Complex.normSq_nonneg ((t : ℂ) * (tubeCoord x).2)])
  set d : ℝ := (s * ‖firstCoord x‖)⁻¹ with hd
  have hd0 : 0 < d := by positivity
  have h1 : firstCoord y = (d : ℂ) * firstCoord x := by
    rw [firstCoord_standardTubeMap]
    conv_rhs => rw [← norm_mul_circlePart (firstCoord x)]
    simp only [d, s, tubeCoord, Complex.ofReal_inv, Complex.ofReal_mul]
    field_simp
    rw [eq_comm, div_mul_cancel_left₀ (by exact_mod_cast hz.ne'), one_div]
  have h2 : secondCoord y = ((t * d : ℝ) : ℂ) * secondCoord x := by
    rw [secondCoord_standardTubeMap]
    simp only [d, s, tubeCoord, Complex.ofReal_inv, Complex.ofReal_mul]
    field_simp
  rintro ⟨hi, hr, hn⟩
  rw [h1, h2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hd0, abs_of_nonneg (mul_nonneg ht.1 hd0.le)] at hn
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul] at hn
    nlinarith [mul_pos radius_pos (mul_pos hd0 hz)]
  have hQ : knotForm n y = ((t * d) ^ 2 * d ^ (2 * n + 1) : ℝ) * knotForm n x := by
    simp only [knotForm, h1, h2, map_mul, Complex.conj_ofReal, mul_pow]
    push_cast
    ring
  rw [hQ] at hi hr
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, sub_zero] at hi hr
  have hc : 0 < (t * d) ^ 2 * d ^ (2 * n + 1) := by positivity
  exact hx ⟨(mul_eq_zero.1 hi).resolve_left hc.ne', nonneg_of_mul_nonneg_right hr hc,
    le_of_mul_le_mul_left (by nlinarith [mul_le_of_le_one_left (mul_nonneg hd0.le
      (norm_nonneg (secondCoord x))) ht.2]) hd0⟩

/-- Moving towards `z = 0` stays in the second torus. -/
lemma shrink_mem_outerSet {x : SphereThree} (hx : x ∈ outerSet n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    swapCoords (standardTubeMap ((tubeCoord (swapCoords x)).1,
      (t : ℂ) * (tubeCoord (swapCoords x)).2)) ∈ outerSet n := by
  have hw := norm_pos_iff.2 (secondCoord_ne_zero hx)
  set s := √(1 + Complex.normSq ((t : ℂ) * (tubeCoord (swapCoords x)).2))
  set y := standardTubeMap ((tubeCoord (swapCoords x)).1,
    (t : ℂ) * (tubeCoord (swapCoords x)).2)
  have hs : 0 < s := Real.sqrt_pos.2 (by
    linarith [Complex.normSq_nonneg ((t : ℂ) * (tubeCoord (swapCoords x)).2)])
  set d : ℝ := (s * ‖secondCoord x‖)⁻¹ with hd
  have hd0 : 0 < d := by positivity
  have h1 : secondCoord (swapCoords y) = (d : ℂ) * secondCoord x := by
    rw [swapCoords, secondCoord_ofCoords, firstCoord_standardTubeMap]
    conv_rhs => rw [← norm_mul_circlePart (secondCoord x)]
    simp only [d, s, tubeCoord, swapCoords, firstCoord_ofCoords, Complex.ofReal_inv,
      Complex.ofReal_mul]
    field_simp
    rw [eq_comm, div_mul_cancel_left₀ (by exact_mod_cast hw.ne'), one_div]
  have h2 : firstCoord (swapCoords y) = ((t * d : ℝ) : ℂ) * firstCoord x := by
    rw [swapCoords, firstCoord_ofCoords, secondCoord_standardTubeMap]
    simp only [d, s, tubeCoord, swapCoords, secondCoord_ofCoords, firstCoord_ofCoords,
      Complex.ofReal_inv, Complex.ofReal_mul]
    field_simp
  rintro ⟨hi, hr, hn⟩
  rw [h1, h2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hd0, abs_of_nonneg (mul_nonneg ht.1 hd0.le)] at hn
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul, mul_zero] at hn
    nlinarith [mul_pos hd0 hw]
  have hQ : knotForm n (swapCoords y) = (d ^ 2 * (t * d) ^ (2 * n + 1) : ℝ) * knotForm n x := by
    simp only [knotForm, h1, h2, map_mul, Complex.conj_ofReal, mul_pow]
    push_cast
    ring
  rw [hQ] at hi hr
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, sub_zero] at hi hr
  have hc : 0 < d ^ 2 * (t * d) ^ (2 * n + 1) := by positivity
  refine hx ⟨(mul_eq_zero.1 hi).resolve_left hc.ne', nonneg_of_mul_nonneg_right hr hc,
    le_of_mul_le_mul_left (hn.trans ?_) hd0⟩
  rw [mul_left_comm d]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hd0.le ht.2) (norm_nonneg _)) radius_pos.le

/-- The circle `w = 0` lies in the first torus. -/
lemma core_mem_innerSet (s : Circle) : standardTubeMap (s, 0) ∈ innerSet n := by
  rintro ⟨-, -, h⟩
  rw [firstCoord_standardTubeMap, secondCoord_standardTubeMap] at h
  norm_num at h
  rw [Circle.norm_coe, mul_one] at h
  linarith [radius_pos]

/-- The circle `z = 0` lies in the second torus. -/
lemma core_mem_outerSet (s : Circle) : swapCoords (standardTubeMap (s, 0)) ∈ outerSet n := by
  rintro ⟨-, -, h⟩
  rw [swapCoords, firstCoord_ofCoords, secondCoord_ofCoords, firstCoord_standardTubeMap,
    secondCoord_standardTubeMap] at h
  norm_num at h

variable (n)

/-- The turning of the first torus about its core. -/
def innerAngle : C(innerSet n, Circle) :=
  ⟨fun x => circlePart (firstCoord x.1), continuous_iff_continuousAt.2 fun x =>
    (continuousAt_circlePart (firstCoord_ne_zero x.2)).comp
      (f := fun y : innerSet n => firstCoord y.1) ((continuous_firstCoord.comp continuous_subtype_val).continuousAt (x := x))⟩

/-- The turning of the second torus about its core. -/
def outerAngle : C(outerSet n, Circle) :=
  ⟨fun x => circlePart (secondCoord x.1), continuous_iff_continuousAt.2 fun x =>
    (continuousAt_circlePart (secondCoord_ne_zero x.2)).comp
      (f := fun y : outerSet n => secondCoord y.1) ((continuous_secondCoord.comp continuous_subtype_val).continuousAt (x := x))⟩

/-- The core of the first torus. -/
def innerCore : C(Circle, innerSet n) :=
  ⟨fun s => ⟨standardTubeMap (s, 0), core_mem_innerSet s⟩,
    (continuous_standardTubeMap.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

/-- The core of the second torus. -/
def outerCore : C(Circle, outerSet n) :=
  ⟨fun s => ⟨swapCoords (standardTubeMap (s, 0)), core_mem_outerSet s⟩,
    (continuous_swapCoords.comp (continuous_standardTubeMap.comp
      (continuous_id.prodMk continuous_const))).subtype_mk _⟩

/-- The first torus deforms onto its core. -/
lemma homotopic_innerCore :
    ((innerCore n).comp (innerAngle n)).Homotopic (ContinuousMap.id _) := by
  let H : C(I × innerSet n, innerSet n) :=
    ⟨fun p => ⟨_, shrink_mem_innerSet p.2.2 p.1.2⟩, by
      refine Continuous.subtype_mk (continuous_standardTubeMap.comp ?_) _
      have ht : Continuous fun p : I × innerSet n => tubeCoord p.2.1 :=
        continuous_iff_continuousAt.2 fun p =>
          (continuousAt_tubeCoord (firstCoord_ne_zero p.2.2)).comp
            (f := fun q : I × innerSet n => q.2.1)
            ((continuous_subtype_val.comp continuous_snd).continuousAt (x := p))
      exact ht.fst.prodMk ((Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp continuous_fst)).mul ht.snd)⟩
  exact ⟨{ toContinuousMap := H
           map_zero_left := fun x => Subtype.ext (by simp [H, innerCore, innerAngle, tubeCoord])
           map_one_left := fun x => Subtype.ext (by
            simp [H, standardTubeMap_tubeCoord (firstCoord_ne_zero x.2)]) }⟩

/-- The second torus deforms onto its core. -/
lemma homotopic_outerCore :
    ((outerCore n).comp (outerAngle n)).Homotopic (ContinuousMap.id _) := by
  have hne : ∀ x : outerSet n, firstCoord (swapCoords x.1) ≠ 0 := fun x => by
    rw [swapCoords, firstCoord_ofCoords]; exact secondCoord_ne_zero x.2
  let H : C(I × outerSet n, outerSet n) :=
    ⟨fun p => ⟨_, shrink_mem_outerSet p.2.2 p.1.2⟩, by
      refine Continuous.subtype_mk (continuous_swapCoords.comp
        (continuous_standardTubeMap.comp ?_)) _
      have ht : Continuous fun p : I × outerSet n => tubeCoord (swapCoords p.2.1) :=
        continuous_iff_continuousAt.2 fun p =>
          (continuousAt_tubeCoord (hne p.2)).comp
            (f := fun q : I × outerSet n => swapCoords q.2.1)
            ((continuous_swapCoords.comp (continuous_subtype_val.comp continuous_snd)).continuousAt (x := p))
      exact ht.fst.prodMk ((Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp continuous_fst)).mul ht.snd)⟩
  exact ⟨{ toContinuousMap := H
           map_zero_left := fun x => Subtype.ext (by
            simp [H, outerCore, outerAngle, tubeCoord, swapCoords])
           map_one_left := fun x => Subtype.ext (by
            simp [H, standardTubeMap_tubeCoord (hne x), swapCoords_swapCoords]) }⟩

/-- The turning of the first torus is the identity on its core. -/
lemma innerAngle_comp_innerCore : (innerAngle n).comp (innerCore n) = ContinuousMap.id _ := by
  ext1 s
  show circlePart (firstCoord (standardTubeMap (s, 0))) = s
  rw [firstCoord_standardTubeMap]
  simpa using circlePart_ofReal_mul one_pos s

/-- The turning of the second torus is the identity on its core. -/
lemma outerAngle_comp_outerCore : (outerAngle n).comp (outerCore n) = ContinuousMap.id _ := by
  ext1 s
  show circlePart (secondCoord (swapCoords (standardTubeMap (s, 0)))) = s
  rw [swapCoords, secondCoord_ofCoords, firstCoord_standardTubeMap]
  simpa using circlePart_ofReal_mul one_pos s

variable {n}

/-- The number of turns of a loop in the first torus. -/
abbrev innerDegree (x : innerSet n) : FundamentalGroup (innerSet n) x →* Multiplicative ℤ :=
  circleDegreeHom (innerAngle n) x

/-- The number of turns of a loop in the second torus. -/
abbrev outerDegree (x : outerSet n) : FundamentalGroup (outerSet n) x →* Multiplicative ℤ :=
  circleDegreeHom (outerAngle n) x

/-- Turns identify the classes of loops in the first torus with the integers. -/
theorem bijective_innerDegree (x : innerSet n) : Function.Bijective (innerDegree x) :=
  bijective_circleDegreeHom (by rw [innerAngle_comp_innerCore]) (homotopic_innerCore n) x

/-- Turns identify the classes of loops in the second torus with the integers. -/
theorem bijective_outerDegree (x : outerSet n) : Function.Bijective (outerDegree x) :=
  bijective_circleDegreeHom (by rw [outerAngle_comp_outerCore]) (homotopic_outerCore n) x

end Canon.TwoStrandTorusKnot
