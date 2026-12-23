/-
Surgery on the circles around the tubes that join pairs of discs on the equator of a double.
-/
import Canon.Topology.Knot.RibbonTangle.Surgery
import Mathlib.Topology.UnitInterval

/-!
# Surgery on circles around tubes

A space `S` is the double of a compact space `B` along a subset `R`, its two halves being the images
of `down` and `up`.  Disjoint tubes in `B` join pairs of discs in `R`.  In the upper half a circle
is laid around each tube, and surgery with the framing `0` is done on these circles.  The result is
the union of the two halves, separated from each other along the open discs, and of a sphere times
an interval for each tube, which joins the spheres made of the two copies of the discs at its ends.

## Main results

* `TubeSurgery.exists_homeomorph_dehnFilling`.
-/

open Metric Set Topology

noncomputable section

namespace TubeSurgery

/-! ### Coordinates in a tube -/

/-- The distance from the axis of a tube, on the disc across the circle around it. -/
def radius (ζ : ℂ) : ℝ := 1 - (√(1 - ζ.im ^ 2) - ζ.re) / 4

/-- The place along a tube, on the disc across the circle around it. -/
def place (ζ : ℂ) : ℝ := (1 + ζ.im) / 2

/-- The radius of the part of a tube that the circle surrounds, at each place. -/
def waist (t : ℝ) : ℝ := 1 - √(t * (1 - t))

/-- In the unit disc the real part is at most the half chord at the height of the point. -/
theorem abs_re_le {ζ : ℂ} (h : ‖ζ‖ ≤ 1) : |ζ.re| ≤ √(1 - ζ.im ^ 2) := by
  refine Real.abs_le_sqrt ?_
  have h1 : ‖ζ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ζ]
  rw [Complex.sq_norm, Complex.normSq_apply] at h1
  nlinarith

/-- In the open unit disc the real part is less than the half chord. -/
theorem abs_re_lt {ζ : ℂ} (h : ‖ζ‖ < 1) : |ζ.re| < √(1 - ζ.im ^ 2) := by
  refine Real.lt_sqrt_of_sq_lt ?_
  have h1 : ‖ζ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ζ]
  rw [Complex.sq_norm, Complex.normSq_apply] at h1
  rw [sq_abs]
  nlinarith

/-- The half chord is at most `1`. -/
theorem sqrt_le_one (ζ : ℂ) : √(1 - ζ.im ^ 2) ≤ 1 :=
  Real.sqrt_le_one.2 (by nlinarith [sq_nonneg ζ.im])

/-- The distance from the axis is at least a half. -/
theorem half_le_radius {ζ : ℂ} (h : ‖ζ‖ ≤ 1) : 1 / 2 ≤ radius ζ := by
  have h1 := sqrt_le_one ζ
  have h2 := abs_le.1 (abs_re_le h)
  unfold radius
  linarith

/-- The distance from the axis is at most `1`. -/
theorem radius_le {ζ : ℂ} (h : ‖ζ‖ ≤ 1) : radius ζ ≤ 1 := by
  have h2 := abs_le.1 (abs_re_le h)
  unfold radius
  linarith

/-- Inside the disc the distance from the axis is less than `1`. -/
theorem radius_lt {ζ : ℂ} (h : ‖ζ‖ < 1) : radius ζ < 1 := by
  have h2 := abs_lt.1 (abs_re_lt h)
  unfold radius
  linarith

/-- The waist at the place of a point of the disc. -/
theorem waist_place (ζ : ℂ) : waist (place ζ) = 1 - √(1 - ζ.im ^ 2) / 2 := by
  have h : place ζ * (1 - place ζ) = (1 - ζ.im ^ 2) / 2 ^ 2 := by
    unfold place
    ring
  rw [waist, h, Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Inside the disc the distance from the axis is more than the waist. -/
theorem waist_lt_radius {ζ : ℂ} (h : ‖ζ‖ < 1) : waist (place ζ) < radius ζ := by
  have h2 := abs_lt.1 (abs_re_lt h)
  rw [waist_place]
  unfold radius
  linarith

/-- The right half of the unit circle runs along the wall of the tube. -/
theorem radius_of_re_nonneg {ζ : ℂ} (h : ‖ζ‖ = 1) (hre : 0 ≤ ζ.re) : radius ζ = 1 := by
  have h1 : ‖ζ‖ ^ 2 = 1 := by rw [h, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply] at h1
  have h2 : 1 - ζ.im ^ 2 = ζ.re ^ 2 := by linarith [sq ζ.im, sq ζ.re]
  rw [radius, h2, Real.sqrt_sq hre, sub_self, zero_div, sub_zero]

/-- The left half of the unit circle runs along the waist. -/
theorem radius_of_re_nonpos {ζ : ℂ} (h : ‖ζ‖ = 1) (hre : ζ.re ≤ 0) :
    radius ζ = waist (place ζ) := by
  have h1 : ‖ζ‖ ^ 2 = 1 := by rw [h, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply] at h1
  have h2 : 1 - ζ.im ^ 2 = (-ζ.re) ^ 2 := by linarith [sq ζ.im, neg_sq ζ.re, sq ζ.re]
  rw [waist_place, radius, h2, Real.sqrt_sq (neg_nonneg.2 hre)]
  ring

/-- The distance from the axis stays in the disc. -/
theorem radius_mul_mem (w : Circle) (ζ : closedBall (0 : ℂ) 1) :
    ((radius ζ : ℂ) * w) ∈ closedBall (0 : ℂ) 1 := by
  have h := mem_closedBall_zero_iff.1 ζ.2
  have h1 := half_le_radius h
  rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  exact radius_le h

/-- The place along a tube lies in the unit interval. -/
theorem place_mem (ζ : closedBall (0 : ℂ) 1) : place ζ ∈ Icc (0 : ℝ) 1 := by
  have h := abs_le.1 ((Complex.abs_im_le_norm (ζ : ℂ)).trans (mem_closedBall_zero_iff.1 ζ.2))
  constructor <;> unfold place <;> linarith

/-- Half a point of the disc lies in the disc. -/
theorem half_mem (ζ : closedBall (0 : ℂ) 1) : (ζ : ℂ) / 2 ∈ closedBall (0 : ℂ) 1 := by
  have h := mem_closedBall_zero_iff.1 ζ.2
  rw [mem_closedBall_zero_iff, norm_div, Complex.norm_ofNat]
  linarith

/-- The waist is positive. -/
theorem waist_pos (t : unitInterval) : 0 < waist t := by
  have h : √((t : ℝ) * (1 - t)) ≤ 1 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)])
  unfold waist
  linarith

/-- The waist is at most `1`. -/
theorem waist_le (t : unitInterval) : waist t ≤ 1 := by
  have h := Real.sqrt_nonneg ((t : ℝ) * (1 - t))
  unfold waist
  linarith

/-- The waist is the whole width exactly at the ends. -/
theorem waist_eq_one {t : unitInterval} : waist t = 1 ↔ t = 0 ∨ t = 1 := by
  have h0 : 0 ≤ (t : ℝ) * (1 - t) := mul_nonneg t.2.1 (by linarith [t.2.2])
  rw [waist, sub_eq_self, Real.sqrt_eq_zero h0, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)),
    Subtype.ext_iff, Subtype.ext_iff, Set.Icc.coe_zero, Set.Icc.coe_one]

/-- The waist times a point of the disc lies in the disc. -/
theorem waist_mul_mem (t : unitInterval) (z : closedBall (0 : ℂ) 1) :
    ((waist t : ℂ) * z) ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (waist_pos t)]
  exact mul_le_one₀ (waist_le t) (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2)

/-- The part of a tube that the circle surrounds, stretched to the whole tube. -/
def inside (z : closedBall (0 : ℂ) 1) (t : unitInterval) : closedBall (0 : ℂ) 1 × unitInterval :=
  (⟨waist t * z, waist_mul_mem t z⟩, t)

/-- The points of a tube around its axis: `w` goes around, `ζ` across. -/
def around (w : Circle) (ζ : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 × unitInterval :=
  (⟨radius ζ * w, radius_mul_mem w ζ⟩, ⟨place ζ, place_mem ζ⟩)

/-- The points around the axis have different coordinates. -/
theorem around_injective {w w' : Circle} {ζ ζ' : closedBall (0 : ℂ) 1}
    (h : around w ζ = around w' ζ') : w = w' ∧ ζ = ζ' := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hz : (radius ζ : ℂ) * w = (radius ζ' : ℂ) * w' := congrArg Subtype.val h1
  have ht : place ζ = place ζ' := congrArg Subtype.val h2
  have hζ := half_le_radius (mem_closedBall_zero_iff.1 ζ.2)
  have hζ' := half_le_radius (mem_closedBall_zero_iff.1 ζ'.2)
  have hr : radius ζ = radius ζ' := by
    have := congrArg norm hz
    rwa [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at this
  have him : (ζ : ℂ).im = (ζ' : ℂ).im := by
    unfold place at ht
    linarith
  refine ⟨Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith)) (hr ▸ hz)),
    Subtype.ext (Complex.ext ?_ him)⟩
  unfold radius at hr
  rw [him] at hr
  linarith

/-- The points around the axis fill the tube outside the waist. -/
theorem exists_around (z : closedBall (0 : ℂ) 1) (t : unitInterval) (h : waist t ≤ ‖(z : ℂ)‖) :
    ∃ w ζ, around w ζ = (z, t) := by
  have hz := mem_closedBall_zero_iff.1 z.2
  have hz0 : 0 < ‖(z : ℂ)‖ := (waist_pos t).trans_le h
  have ht : (2 * (t : ℝ) - 1) ^ 2 ≤ 1 := by nlinarith [t.2.1, t.2.2]
  have hw : waist t = 1 - √(1 - (2 * (t : ℝ) - 1) ^ 2) / 2 := by
    have h1 : (t : ℝ) * (1 - t) = (1 - (2 * (t : ℝ) - 1) ^ 2) / 2 ^ 2 := by ring
    rw [waist, h1, Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num)]
  set c := √(1 - (2 * (t : ℝ) - 1) ^ 2) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = 1 - (2 * (t : ℝ) - 1) ^ 2 := Real.sq_sqrt (by linarith)
  let ζ : ℂ := ⟨4 * (‖(z : ℂ)‖ - 1) + c, 2 * t - 1⟩
  have hre : (4 * (‖(z : ℂ)‖ - 1) + c) ^ 2 ≤ c ^ 2 := by
    refine sq_le_sq.2 ((abs_le.2 ⟨?_, ?_⟩).trans (le_abs_self c)) <;> linarith
  have hζ : ‖ζ‖ ≤ 1 := by
    refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  have hr : radius ζ = ‖(z : ℂ)‖ := by
    change 1 - (c - (4 * (‖(z : ℂ)‖ - 1) + c)) / 4 = _
    ring
  refine ⟨⟨(z : ℂ) / ‖(z : ℂ)‖, mem_sphere_zero_iff_norm.2 ?_⟩, ⟨ζ, mem_closedBall_zero_iff.2 hζ⟩,
    Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hz0.ne']
  · change (radius ζ : ℂ) * ((z : ℂ) / ‖(z : ℂ)‖) = z
    rw [hr, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hz0.ne')]
  · change (1 + (2 * (t : ℝ) - 1)) / 2 = t
    ring

/-- `inside` is continuous. -/
theorem continuous_inside :
    Continuous fun x : closedBall (0 : ℂ) 1 × unitInterval => inside x.1 x.2 := by
  unfold inside waist
  fun_prop

/-- `around` is continuous. -/
theorem continuous_around :
    Continuous fun x : Circle × closedBall (0 : ℂ) 1 => around x.1 x.2 := by
  unfold around radius place
  fun_prop

/-! ### Recognising a Dehn filling -/

/-- A compact space with solid tori attached is a Hausdorff space in which copies of the pieces lie
in the same way. -/
theorem exists_homeomorph_of_pieces {E κ X : Type*} [TopologicalSpace E] [CompactSpace E]
    [Finite κ] [TopologicalSpace X] [T2Space X] {b : κ → C(Circle × Circle, E)} {j : C(E, X)}
    {γ : κ → C(Circle × closedBall (0 : ℂ) 1, X)} (hj : Function.Injective j)
    (hγ : ∀ i i' x x', γ i x = γ i' x' → i = i' ∧ x = x')
    (hb : ∀ i z (u : Circle) v, (u : ℂ) = (v : closedBall (0 : ℂ) 1) → γ i (z, v) = j (b i (z, u)))
    (hjγ : ∀ i z u s, γ i (z, u) = j s → ‖(u : ℂ)‖ = 1)
    (hs : ∀ x, (∃ s, j s = x) ∨ ∃ i y, γ i y = x) :
    ∃ F : DehnFilling b ≃ₜ X, ∀ s, F (DehnFilling.ofSpace b s) = j s := by
  have hc : CompactSpace (DehnFilling b) := inferInstanceAs (CompactSpace (Quot _))
  have key : ∀ i z u s, γ i (z, u) = j s →
      DehnFilling.ofSolidTorus b i (z, u) = DehnFilling.ofSpace b s := by
    intro i z u s h
    let v : Circle := ⟨u, mem_sphere_zero_iff_norm.2 (hjγ i z u s h)⟩
    have h1 : s = b i (z, v) := hj (h.symm.trans (hb i z v u rfl))
    exact Quot.sound ⟨i, z, v, rfl, congrArg _ h1⟩
  let f : DehnFilling b → X := Quot.lift (Sum.elim j fun x => γ x.1 x.2) (by
    rintro _ _ ⟨i, z, u, rfl, rfl⟩
    exact hb i z u _ rfl)
  have hf : Continuous f := continuous_quot_lift _
    (j.continuous.sumElim (continuous_sigma fun i => (γ i).continuous))
  have hinj : Function.Injective f := by
    rintro ⟨s | ⟨i, z, u⟩⟩ ⟨s' | ⟨i', z', u'⟩⟩ h
    · exact congrArg (DehnFilling.ofSpace b) (hj h)
    · exact (key i' z' u' s h.symm).symm
    · exact key i z u s' h
    · obtain ⟨rfl, h1⟩ := hγ i i' _ _ h
      exact congrArg (DehnFilling.ofSolidTorus b i) h1
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨s, h⟩ | ⟨i, y, h⟩ := hs x
    · exact ⟨DehnFilling.ofSpace b s, h⟩
    · exact ⟨DehnFilling.ofSolidTorus b i y, h⟩
  exact ⟨(isHomeomorph_iff_continuous_bijective.2 ⟨hf, hinj, hsurj⟩).homeomorph, fun _ => rfl⟩

/-! ### The circle across a tube -/

/-- The place along a tube of a point of the circle. -/
def height (z : Circle) : unitInterval :=
  ⟨place z, place_mem ⟨z, sphere_subset_closedBall z.2⟩⟩

/-- The place along a tube is continuous on the circle. -/
theorem continuous_height : Continuous height := by
  unfold height place
  fun_prop

/-- The square of the real part of a point of the circle, by its height. -/
theorem re_sq (z : Circle) : (z : ℂ).re ^ 2 = 4 * (height z * (1 - height z) : ℝ) := by
  have h : ‖(z : ℂ)‖ ^ 2 = 1 := by rw [Circle.norm_coe, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  change _ = 4 * ((1 + (z : ℂ).im) / 2 * (1 - (1 + (z : ℂ).im) / 2))
  linarith

/-- The highest and the lowest points of the circle are those on the vertical axis. -/
theorem re_eq_zero_iff (z : Circle) : (z : ℂ).re = 0 ↔ height z = 0 ∨ height z = 1 := by
  rw [← sq_eq_zero_iff, re_sq, mul_eq_zero, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)),
    Subtype.ext_iff, Subtype.ext_iff, Set.Icc.coe_zero, Set.Icc.coe_one]
  norm_num

/-- A point of the circle is determined by its height and its real part. -/
theorem circle_ext {z z' : Circle} (h : height z = height z') (hre : (z : ℂ).re = (z' : ℂ).re) :
    z = z' := by
  refine Circle.ext (Complex.ext hre ?_)
  have h1 : (1 + (z : ℂ).im) / 2 = (1 + (z' : ℂ).im) / 2 := congrArg Subtype.val h
  linarith

/-- Each half of the circle meets each height. -/
theorem exists_height_eq (t : unitInterval) (s : ℝ) (hs : s ^ 2 = 1) :
    ∃ z : Circle, height z = t ∧ 0 ≤ s * (z : ℂ).re := by
  have h0 : 0 ≤ 4 * ((t : ℝ) * (1 - t)) :=
    mul_nonneg (by norm_num) (mul_nonneg t.2.1 (by linarith [t.2.2]))
  refine ⟨⟨⟨s * √(4 * ((t : ℝ) * (1 - t))), 2 * t - 1⟩, mem_sphere_zero_iff_norm.2 ?_⟩,
    Subtype.ext ?_, ?_⟩
  · rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
      Complex.normSq_apply]
    linear_combination s ^ 2 * Real.mul_self_sqrt h0 + 4 * ((t : ℝ) * (1 - t)) * hs
  · change (1 + (2 * (t : ℝ) - 1)) / 2 = t
    ring
  · change 0 ≤ s * (s * _)
    rw [← mul_assoc, ← sq, hs, one_mul]
    exact Real.sqrt_nonneg _

/-! ### The new solid tori -/

section Torus

variable {ι B M : Type*} [TopologicalSpace ι] [TopologicalSpace B] [TopologicalSpace M]
  (T : C(ι × closedBall (0 : ℂ) 1 × unitInterval, B)) (J : C(B, M))
  (P : C(ι × closedBall (0 : ℂ) 1 × unitInterval × Bool, M))

open Classical in
/-- The solid torus made of a tube and of the upper half of the sphere times an interval that joins
its ends: the circle runs up along the tube and down along the other half. -/
def torus (i : ι) (x : Circle × closedBall (0 : ℂ) 1) : M :=
  if 0 ≤ (x.1 : ℂ).re then J (T (i, x.2, height x.1)) else P (i, x.2, height x.1, true)

variable {T J P}

/-- The right half of the solid torus is the tube. -/
theorem torus_of_nonneg {i : ι} {x : Circle × closedBall (0 : ℂ) 1} (h : 0 ≤ (x.1 : ℂ).re) :
    torus T J P i x = J (T (i, x.2, height x.1)) :=
  if_pos h

/-- The left half of the solid torus lies in the sphere times an interval. -/
theorem torus_of_nonpos (hP : ∀ i z t, t = 0 ∨ t = 1 → P (i, z, t, true) = J (T (i, z, t)))
    {i : ι} {x : Circle × closedBall (0 : ℂ) 1} (h : (x.1 : ℂ).re ≤ 0) :
    torus T J P i x = P (i, x.2, height x.1, true) := by
  by_cases h0 : 0 ≤ (x.1 : ℂ).re
  · rw [torus, if_pos h0, hP]
    exact (re_eq_zero_iff x.1).1 (le_antisymm h h0)
  · exact if_neg h0

/-- The solid torus is continuous. -/
theorem continuous_torus (hP : ∀ i z t, t = 0 ∨ t = 1 → P (i, z, t, true) = J (T (i, z, t)))
    (i : ι) : Continuous (torus T J P i) := by
  have h1 : Continuous fun x : Circle × closedBall (0 : ℂ) 1 => height x.1 :=
    continuous_height.comp continuous_fst
  refine Continuous.if_le ?_ ?_ continuous_const ?_ ?_
  · exact J.continuous.comp (T.continuous.comp
      (continuous_const.prodMk (continuous_snd.prodMk h1)))
  · exact P.continuous.comp
      (continuous_const.prodMk (continuous_snd.prodMk (h1.prodMk continuous_const)))
  · exact Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)
  · exact fun x hx => (hP _ _ _ ((re_eq_zero_iff x.1).1 hx.symm)).symm

end Torus

/-! ### The pieces that surgery keeps -/

section Pieces

variable {ι B S M : Type*} [TopologicalSpace ι] [TopologicalSpace B] [TopologicalSpace S]
  [TopologicalSpace M] {R : Set B} {up down : C(B, S)}
  {T : C(ι × closedBall (0 : ℂ) 1 × unitInterval, B)} {J : Bool → C(B, M)}
  {P : C(ι × closedBall (0 : ℂ) 1 × unitInterval × Bool, M)}

/-- The interiors of the tubes, with the open discs at their ends. -/
def openTubes (T : C(ι × closedBall (0 : ℂ) 1 × unitInterval, B)) : Set B :=
  T '' {x | ‖(x.2.1 : ℂ)‖ < 1}

/-- The pieces of the double that surgery keeps: the lower half, the upper half without the open
tubes, and the parts of the tubes that the circles surround. -/
abbrev Kept (T : C(ι × closedBall (0 : ℂ) 1 × unitInterval, B)) : Type _ :=
  (B ⊕ {q // q ∉ openTubes T}) ⊕ ι × closedBall (0 : ℂ) 1 × unitInterval

/-- The place of the pieces in the double. -/
def before (up down : C(B, S)) (T : C(ι × closedBall (0 : ℂ) 1 × unitInterval, B)) :
    Kept T → S :=
  Sum.elim (Sum.elim down fun q => up q) fun x => up (T (x.1, inside x.2.1 x.2.2))

/-- The place of the pieces after surgery. -/
def after (J : Bool → C(B, M)) (P : C(ι × closedBall (0 : ℂ) 1 × unitInterval × Bool, M)) :
    Kept T → M :=
  Sum.elim (Sum.elim (J false) fun q => J true q) fun x => P (x.1, x.2.1, x.2.2, false)

/-- A tube point lies in the open tubes if it is not on the wall. -/
theorem mem_openTubes_iff (hT : Function.Injective T)
    {x : ι × closedBall (0 : ℂ) 1 × unitInterval} : T x ∈ openTubes T ↔ ‖(x.2.1 : ℂ)‖ < 1 :=
  hT.mem_set_image

/-- The pieces are glued after surgery as they were before. -/
theorem before_eq_before_iff (hup : Function.Injective up) (hdown : Function.Injective down)
    (hR : ∀ p q, up p = down q ↔ p = q ∧ p ∈ R) (hT : Function.Injective T)
    (hTR : ∀ i z t, T (i, z, t) ∈ R ↔ t = 0 ∨ t = 1)
    (hJ : ∀ b b' q q', J b q = J b' q' ↔ q = q' ∧ (b = b' ∨ q ∈ R ∧ q ∉ openTubes T))
    (hP : ∀ i i' z z' t t' b b', P (i, z, t, b) = P (i', z', t', b') ↔
      i = i' ∧ z = z' ∧ t = t' ∧ (b = b' ∨ ‖(z : ℂ)‖ = 1))
    (hPJ : ∀ i z t b b' q, P (i, z, t, b) = J b' q ↔
      (t = 0 ∨ t = 1) ∧ T (i, z, t) = q ∧ (b = b' ∨ ‖(z : ℂ)‖ = 1)) (x y : Kept T) :
    before up down T x = before up down T y ↔ after J P x = after J P y := by
  have h1 : ∀ q q' : B, q' ∉ openTubes T → (down q = up q' ↔ J false q = J true q') := by
    intro q q' hq'
    rw [eq_comm, hR, hJ]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, Or.inr ⟨h, hq'⟩⟩
    · rintro ⟨rfl, h | h⟩
      · exact absurd h (by decide)
      · exact ⟨rfl, h.1⟩
  have hin : ∀ z (t : unitInterval), t = 0 ∨ t = 1 → inside z t = (z, t) := by
    intro z t ht
    refine Prod.ext (Subtype.ext ?_) rfl
    change (waist t : ℂ) * z = z
    rw [waist_eq_one.2 ht, Complex.ofReal_one, one_mul]
  have h2 : ∀ (q : B) i z t, down q = up (T (i, inside z t)) ↔ J false q = P (i, z, t, false) := by
    intro q i z t
    rw [eq_comm, hR, eq_comm (a := J false q), hPJ, inside, hTR]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨h, congrArg (fun a => T (i, a)) (hin z t h).symm, Or.inl rfl⟩
    · rintro ⟨h, rfl, -⟩
      exact ⟨congrArg (fun a => T (i, a)) (hin z t h), h⟩
  have h3 : ∀ (q : B) i z t, q ∉ openTubes T →
      (up q = up (T (i, inside z t)) ↔ J true q = P (i, z, t, false)) := by
    intro q i z t hq
    rw [hup.eq_iff, eq_comm (a := J true q), hPJ]
    constructor
    · rintro rfl
      rw [mem_openTubes_iff hT, not_lt] at hq
      change 1 ≤ ‖(waist t : ℂ) * z‖ at hq
      have hz := mem_closedBall_zero_iff.1 z.2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (waist_pos t)] at hq
      have hw : waist t = 1 := by nlinarith [waist_pos t, waist_le t, norm_nonneg (z : ℂ)]
      have ht := waist_eq_one.1 hw
      rw [hw, one_mul] at hq
      exact ⟨ht, congrArg (fun a => T (i, a)) (hin z t ht).symm, Or.inr (le_antisymm hz hq)⟩
    · rintro ⟨h, rfl, -⟩
      exact congrArg (fun a => T (i, a)) (hin z t h).symm
  have h4 : ∀ i z t i' z' t', up (T (i, inside z t)) = up (T (i', inside z' t')) ↔
      P (i, z, t, false) = P (i', z', t', false) := by
    intro i z t i' z' t'
    rw [hup.eq_iff, hT.eq_iff, hP]
    constructor
    · intro h
      obtain ⟨rfl, h1⟩ := Prod.mk.inj h
      obtain rfl : t = t' := congrArg Prod.snd h1
      have hz : (waist t : ℂ) * z = waist t * z' := congrArg (fun a => (a.1 : ℂ)) h1
      refine ⟨rfl, Subtype.ext (mul_left_cancel₀ ?_ hz), rfl, Or.inl rfl⟩
      exact Complex.ofReal_ne_zero.2 (waist_pos t).ne'
    · rintro ⟨rfl, rfl, rfl, -⟩
      rfl
  obtain (q | q) | ⟨i, z, t⟩ := x <;> obtain (q' | q') | ⟨i', z', t'⟩ := y
  · change down q = down q' ↔ J false q = J false q'
    rw [hdown.eq_iff, hJ]
    exact ⟨fun h => ⟨h, Or.inl rfl⟩, fun h => h.1⟩
  · exact h1 q q' q'.2
  · exact h2 q i' z' t'
  · exact eq_comm.trans ((h1 q' q q.2).trans eq_comm)
  · change up q = up q' ↔ J true q = J true q'
    rw [hup.eq_iff, hJ]
    exact ⟨fun h => ⟨h, Or.inl rfl⟩, fun h => h.1⟩
  · exact h3 q i' z' t' q.2
  · exact eq_comm.trans ((h2 q' i z t).trans eq_comm)
  · exact eq_comm.trans ((h3 q' i z t q'.2).trans eq_comm)
  · exact h4 i z t i' z' t'

/-- The points inside the solid torus around a tube lie in no other piece before surgery. -/
theorem before_ne_around (hup : Function.Injective up) (hR : ∀ p q, up p = down q ↔ p = q ∧ p ∈ R)
    (hT : Function.Injective T) (hTR : ∀ i z t, T (i, z, t) ∈ R ↔ t = 0 ∨ t = 1) (x : Kept T)
    (i : ι) (w : Circle) {ζ : closedBall (0 : ℂ) 1} (hζ : ‖(ζ : ℂ)‖ < 1) :
    before up down T x ≠ up (T (i, around w ζ)) := by
  have hr := half_le_radius hζ.le
  have hn : ‖(radius ζ : ℂ) * w‖ = radius ζ := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  intro h
  obtain (q | q) | ⟨i', z, t⟩ := x
  · obtain ⟨-, h1⟩ := (hR _ q).1 (Eq.symm h)
    have h2 := waist_eq_one.2 ((hTR _ _ _).1 h1)
    exact absurd (waist_lt_radius hζ) (not_lt.2 (h2.symm ▸ radius_le hζ.le))
  · refine q.2 (hup h ▸ (mem_openTubes_iff hT).2 ?_)
    change ‖(radius ζ : ℂ) * w‖ < 1
    rw [hn]
    exact radius_lt hζ
  · obtain ⟨rfl, h1⟩ := Prod.mk.inj (hT (hup h))
    obtain rfl : t = ⟨place ζ, place_mem ζ⟩ := congrArg Prod.snd h1
    have h2 : (waist (place ζ) : ℂ) * z = radius ζ * w := congrArg (fun a => (a.1 : ℂ)) h1
    have h3 := congrArg norm h2
    have h4 := mem_closedBall_zero_iff.1 z.2
    have h5 : 0 < waist (place ζ) := waist_pos ⟨place ζ, place_mem ζ⟩
    rw [hn, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h5] at h3
    nlinarith [waist_lt_radius hζ]

/-- The points inside the new solid tori lie in no other piece after surgery. -/
theorem after_ne_torus (hT : Function.Injective T)
    (hJ : ∀ b b' q q', J b q = J b' q' ↔ q = q' ∧ (b = b' ∨ q ∈ R ∧ q ∉ openTubes T))
    (hP : ∀ i i' z z' t t' b b', P (i, z, t, b) = P (i', z', t', b') ↔
      i = i' ∧ z = z' ∧ t = t' ∧ (b = b' ∨ ‖(z : ℂ)‖ = 1))
    (hPJ : ∀ i z t b b' q, P (i, z, t, b) = J b' q ↔
      (t = 0 ∨ t = 1) ∧ T (i, z, t) = q ∧ (b = b' ∨ ‖(z : ℂ)‖ = 1)) (x : Kept T)
    (i : ι) (z : Circle) {v : closedBall (0 : ℂ) 1} (hv : ‖(v : ℂ)‖ < 1) :
    after J P x ≠ torus T (J true) P i (z, v) := by
  have hmem : T (i, v, height z) ∈ openTubes T := (mem_openTubes_iff hT).2 hv
  intro h
  obtain hz | hz := le_total 0 (z : ℂ).re
  · rw [torus_of_nonneg hz] at h
    obtain (q | q) | ⟨i', z', t⟩ := x
    · obtain ⟨rfl, h1 | h1⟩ := (hJ _ _ _ _).1 h
      · exact absurd h1 (by decide)
      · exact h1.2 hmem
    · exact q.2 (((hJ _ _ _ _).1 h).1 ▸ hmem)
    · obtain ⟨-, h1, h2 | h2⟩ := (hPJ _ _ _ _ _ _).1 h
      · exact absurd h2 (by decide)
      · obtain rfl : z' = v := congrArg (fun a => a.2.1) (hT h1)
        exact hv.ne h2
  · rw [torus_of_nonpos (fun i z t ht => (hPJ i z t true true _).2 ⟨ht, rfl, Or.inl rfl⟩) hz] at h
    obtain (q | q) | ⟨i', z', t⟩ := x
    · obtain ⟨-, -, h2 | h2⟩ := (hPJ _ _ _ _ _ _).1 h.symm
      · exact absurd h2 (by decide)
      · exact hv.ne h2
    · exact q.2 (((hPJ _ _ _ _ _ _).1 h.symm).2.1 ▸ hmem)
    · obtain ⟨-, h1, -, h2 | h2⟩ := (hP _ _ _ _ _ _ _ _).1 h.symm
      · exact absurd h2 (by decide)
      · exact hv.ne h2

/-- The new solid tori are disjoint and have no double points. -/
theorem torus_injective (hT : Function.Injective T)
    (hJ : ∀ b b' q q', J b q = J b' q' ↔ q = q' ∧ (b = b' ∨ q ∈ R ∧ q ∉ openTubes T))
    (hP : ∀ i i' z z' t t' b b', P (i, z, t, b) = P (i', z', t', b') ↔
      i = i' ∧ z = z' ∧ t = t' ∧ (b = b' ∨ ‖(z : ℂ)‖ = 1))
    (hPJ : ∀ i z t b b' q, P (i, z, t, b) = J b' q ↔
      (t = 0 ∨ t = 1) ∧ T (i, z, t) = q ∧ (b = b' ∨ ‖(z : ℂ)‖ = 1)) {i i' : ι}
    {x x' : Circle × closedBall (0 : ℂ) 1}
    (h : torus T (J true) P i x = torus T (J true) P i' x') : i = i' ∧ x = x' := by
  have h0 : ∀ i z t, t = 0 ∨ t = 1 → P (i, z, t, true) = J true (T (i, z, t)) :=
    fun i z t ht => (hPJ i z t true true _).2 ⟨ht, rfl, Or.inl rfl⟩
  have key : ∀ z z' : Circle, height z = height z' →
      0 ≤ (z : ℂ).re * (z' : ℂ).re → z = z' := by
    intro z z' hh hre
    have h1 := re_sq z
    rw [hh, ← re_sq z'] at h1
    obtain h2 | h2 := sq_eq_sq_iff_eq_or_eq_neg.1 h1
    · exact circle_ext hh h2
    · have h3 : (z' : ℂ).re = 0 := by nlinarith
      exact circle_ext hh (by rw [h2, h3, neg_zero])
  obtain hz | hz := le_total 0 (x.1 : ℂ).re <;> obtain hz' | hz' := le_total 0 (x'.1 : ℂ).re
  · rw [torus_of_nonneg hz, torus_of_nonneg hz', hJ] at h
    obtain ⟨rfl, h1⟩ := Prod.mk.inj (hT h.1)
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    exact ⟨rfl, Prod.ext (key _ _ h3 (mul_nonneg hz hz')) h2⟩
  · rw [torus_of_nonneg hz, torus_of_nonpos h0 hz', eq_comm, hPJ] at h
    obtain ⟨rfl, h1⟩ := Prod.mk.inj (hT h.2.1)
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    have h4 := (re_eq_zero_iff x'.1).2 h.1
    exact ⟨rfl, Prod.ext (key _ _ h3.symm (by rw [h4, mul_zero])) h2.symm⟩
  · rw [torus_of_nonpos h0 hz, torus_of_nonneg hz', hPJ] at h
    obtain ⟨rfl, h1⟩ := Prod.mk.inj (hT h.2.1)
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    have h4 := (re_eq_zero_iff x.1).2 h.1
    exact ⟨rfl, Prod.ext (key _ _ h3 (by rw [h4, zero_mul])) h2⟩
  · rw [torus_of_nonpos h0 hz, torus_of_nonpos h0 hz', hP] at h
    exact ⟨h.1, Prod.ext (key _ _ h.2.2.1 (mul_nonneg_of_nonpos_of_nonpos hz hz')) h.2.1⟩

end Pieces

/-! ### Polar coordinates on a ring -/

/-- The point of the ring between the radii a half and one with given polar coordinates. -/
def polar (r : Icc (1 / 2 : ℝ) 1) (z : Circle) : closedBall (0 : ℂ) 1 :=
  ⟨(r : ℝ) * z, by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith [r.2.1])]
    exact r.2.2⟩

/-- The norm in polar coordinates. -/
theorem norm_polar (r : Icc (1 / 2 : ℝ) 1) (z : Circle) : ‖(polar r z : ℂ)‖ = r := by
  rw [polar, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [r.2.1])]

/-- Polar coordinates are unique. -/
theorem polar_inj {r r' : Icc (1 / 2 : ℝ) 1} {z z' : Circle} :
    polar r z = polar r' z' ↔ r = r' ∧ z = z' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have hr : r = r' := Subtype.ext (by rw [← norm_polar r z, h, norm_polar])
  subst hr
  have h0 : (r : ℝ) ≠ 0 := by linarith [r.2.1]
  exact ⟨rfl, Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0) (congrArg Subtype.val h))⟩

/-- The points of the ring have polar coordinates. -/
theorem exists_polar {v : closedBall (0 : ℂ) 1} (h : 1 / 2 ≤ ‖(v : ℂ)‖) : ∃ r z, polar r z = v := by
  have h0 : ‖(v : ℂ)‖ ≠ 0 := by linarith
  refine ⟨⟨‖(v : ℂ)‖, h, mem_closedBall_zero_iff.1 v.2⟩,
    ⟨(v : ℂ) / ‖(v : ℂ)‖, mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self h0]
  · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h0)

/-- Polar coordinates are continuous. -/
theorem continuous_polar : Continuous fun x : Icc (1 / 2 : ℝ) 1 × Circle => polar x.1 x.2 := by
  unfold polar
  fun_prop

/-! ### Surgery -/

variable {ι B S M : Type*} [TopologicalSpace ι] [TopologicalSpace B] [TopologicalSpace S]
  [TopologicalSpace M]

/-- The wall of the solid torus around a tube lies in the other pieces, before and after surgery. -/
theorem exists_kept {up down : C(B, S)} {T : C(ι × closedBall (0 : ℂ) 1 × unitInterval, B)}
    {J : Bool → C(B, M)} {P : C(ι × closedBall (0 : ℂ) 1 × unitInterval × Bool, M)}
    (hT : Function.Injective T)
    (hP : ∀ i i' z z' t t' b b', P (i, z, t, b) = P (i', z', t', b') ↔
      i = i' ∧ z = z' ∧ t = t' ∧ (b = b' ∨ ‖(z : ℂ)‖ = 1))
    (hPJ : ∀ i z t b b' q, P (i, z, t, b) = J b' q ↔
      (t = 0 ∨ t = 1) ∧ T (i, z, t) = q ∧ (b = b' ∨ ‖(z : ℂ)‖ = 1))
    (i : ι) (w z : Circle) {r : Icc (1 / 2 : ℝ) 1} (hr : (r : ℝ) = 1) :
    ∃ x : Kept T, before up down T x = up (T (i, around w (polar r z))) ∧
      after J P x = torus T (J true) P i (z, polar r w) := by
  have hpol : ∀ z : Circle, (polar r z : ℂ) = z := by
    intro z
    change ((r : ℝ) : ℂ) * z = z
    rw [hr, Complex.ofReal_one, one_mul]
  have hh : (⟨place (polar r z), place_mem (polar r z)⟩ : unitInterval) = height z :=
    Subtype.ext (congrArg place (hpol z))
  obtain hz | hz := le_total 0 (z : ℂ).re
  · refine ⟨Sum.inl (Sum.inr ⟨T (i, polar r w, height z), fun h => ?_⟩), ?_, ?_⟩
    · rw [mem_openTubes_iff hT, norm_polar, hr] at h
      exact lt_irrefl _ h
    · refine congrArg (fun a => up (T (i, a))) (Prod.ext (Subtype.ext ?_) hh.symm)
      change (polar r w : ℂ) = radius (polar r z) * w
      rw [hpol, hpol, radius_of_re_nonneg (Circle.norm_coe z) hz, Complex.ofReal_one, one_mul]
    · rw [torus_of_nonneg hz]
      rfl
  · refine ⟨Sum.inr (i, polar r w, height z), ?_, ?_⟩
    · refine congrArg (fun a => up (T (i, a))) (Prod.ext (Subtype.ext ?_) hh.symm)
      change (waist (place z) : ℂ) * (polar r w : ℂ) = radius (polar r z) * w
      rw [hpol, hpol, radius_of_re_nonpos (Circle.norm_coe z) hz]
    · rw [torus_of_nonpos (fun i z t ht => (hPJ i z t true true _).2 ⟨ht, rfl, Or.inl rfl⟩) hz]
      exact (hP _ _ _ _ _ _ _ _).2 ⟨rfl, rfl, rfl, Or.inr ((norm_polar r w).trans hr)⟩

/-- The solid tori around the tubes. -/
def meridianTube (up : C(B, S)) (T : C(ι × closedBall (0 : ℂ) 1 × unitInterval, B)) :
    C(ι × Circle × closedBall (0 : ℂ) 1, S) where
  toFun x := up (T (x.1, around x.2.1 ⟨(x.2.2 : ℂ) / 2, half_mem x.2.2⟩))
  continuous_toFun := by
    have h : Continuous fun x : ι × Circle × closedBall (0 : ℂ) 1 =>
        (x.2.1, (⟨(x.2.2 : ℂ) / 2, half_mem x.2.2⟩ : closedBall (0 : ℂ) 1)) :=
      (continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk (by fun_prop) _)
    have h1 := continuous_around.comp h
    exact up.continuous.comp (T.continuous.comp (continuous_fst.prodMk h1))

/-- The solid tori around the tubes are disjoint and have no double points. -/
theorem meridianTube_injective {up : C(B, S)} (hup : Function.Injective up)
    {T : C(ι × closedBall (0 : ℂ) 1 × unitInterval, B)} (hT : Function.Injective T) :
    Function.Injective (meridianTube up T) := by
  rintro ⟨i, w, ζ⟩ ⟨i', w', ζ'⟩ h
  obtain ⟨rfl, h1⟩ := Prod.mk.inj (hT (hup h))
  obtain ⟨rfl, h2⟩ := around_injective h1
  have h3 : (ζ : ℂ) / 2 = ζ' / 2 := congrArg Subtype.val h2
  obtain rfl : ζ = ζ' := Subtype.ext (by linear_combination 2 * h3)
  rfl

/-- The pieces before surgery are continuous. -/
theorem continuous_before (up down : C(B, S))
    (T : C(ι × closedBall (0 : ℂ) 1 × unitInterval, B)) : Continuous (before up down T) := by
  have h := continuous_inside.comp
    (continuous_snd (X := ι) (Y := closedBall (0 : ℂ) 1 × unitInterval))
  exact (down.continuous.sumElim (up.continuous.comp continuous_subtype_val)).sumElim
    (up.continuous.comp (T.continuous.comp (continuous_fst.prodMk h)))

/-- The pieces after surgery are continuous. -/
theorem continuous_after (T : C(ι × closedBall (0 : ℂ) 1 × unitInterval, B)) (J : Bool → C(B, M))
    (P : C(ι × closedBall (0 : ℂ) 1 × unitInterval × Bool, M)) :
    Continuous (after (T := T) J P) :=
  ((J false).continuous.sumElim ((J true).continuous.comp continuous_subtype_val)).sumElim
    (P.continuous.comp (by fun_prop))

open LinkTubularNeighborhood in
/-- **Surgery on circles around tubes.**  A space `S` is the double of `B` along `R`, and disjoint
tubes in `B` meet `R` in their two end discs.  In the upper half a circle is laid around each tube,
and surgery with the framing `0` is done on the circles.  Then `S` becomes the space `M` made of two
copies `J false`, `J true` of `B`, glued along `R` without the open end discs, and of a sphere times
an interval for each tube: its hemispheres are `P (i, ·, ·, false)` and `P (i, ·, ·, true)`, and its
ends are the spheres made of the two copies of the end discs. -/
theorem exists_homeomorph_dehnFilling [Finite ι] [DiscreteTopology ι] [CompactSpace B] [T2Space B]
    [T2Space S] [T2Space M] {R : Set B} {up down : C(B, S)} (hup : Function.Injective up)
    (hdown : Function.Injective down) (hcov : range up ∪ range down = univ)
    (hR : ∀ p q, up p = down q ↔ p = q ∧ p ∈ R)
    {T : C(ι × closedBall (0 : ℂ) 1 × unitInterval, B)} (hT : Function.Injective T)
    (hTR : ∀ i z t, T (i, z, t) ∈ R ↔ t = 0 ∨ t = 1)
    (hTo : IsOpen (T '' {x | ‖(x.2.1 : ℂ)‖ < 1}))
    {J : Bool → C(B, M)} {P : C(ι × closedBall (0 : ℂ) 1 × unitInterval × Bool, M)}
    (hJ : ∀ b b' q q', J b q = J b' q' ↔
      q = q' ∧ (b = b' ∨ q ∈ R ∧ q ∉ T '' {x | ‖(x.2.1 : ℂ)‖ < 1}))
    (hP : ∀ i i' z z' t t' b b', P (i, z, t, b) = P (i', z', t', b') ↔
      i = i' ∧ z = z' ∧ t = t' ∧ (b = b' ∨ ‖(z : ℂ)‖ = 1))
    (hPJ : ∀ i z t b b' q, P (i, z, t, b) = J b' q ↔
      (t = 0 ∨ t = 1) ∧ T (i, z, t) = q ∧ (b = b' ∨ ‖(z : ℂ)‖ = 1))
    (hM : ∀ x, (∃ b q, J b q = x) ∨ ∃ y, P y = x) :
    ∃ F : DehnFilling (surgeryGluing (meridianTube up T)
        (meridianTube_injective hup hT) fun _ => 1) ≃ₜ M,
      (∀ q h, F (DehnFilling.ofSpace _ ⟨down q, h⟩) = J false q) ∧
      ∀ i z t h, F (DehnFilling.ofSpace _ ⟨up (T (i, inside z t)), h⟩) = P (i, z, t, false) := by
  have hclosed : CompactSpace {q // q ∉ openTubes T} :=
    isCompact_iff_compactSpace.1 hTo.isClosed_compl.isCompact
  have hPJ' : ∀ i z t, t = 0 ∨ t = 1 → P (i, z, t, true) = J true (T (i, z, t)) :=
    fun i z t ht => (hPJ i z t true true _).2 ⟨ht, rfl, Or.inl rfl⟩
  -- the pieces of the exterior, before and after surgery
  let Z := Kept T ⊕ ι × Circle × Circle × Icc (1 / 2 : ℝ) 1
  let f : Z → S := Sum.elim (before up down T)
    fun x => up (T (x.1, around x.2.1 (polar x.2.2.2 x.2.2.1)))
  let g : Z → M := Sum.elim (after J P)
    fun x => torus T (J true) P x.1 (x.2.2.1, polar x.2.2.2 x.2.1)
  have hf : Continuous f := by
    have h0 : Continuous fun x : ι × Circle × Circle × Icc (1 / 2 : ℝ) 1 =>
        (x.2.2.2, x.2.2.1) := by fun_prop
    have h1 := continuous_around.comp
      ((continuous_fst.comp continuous_snd).prodMk (continuous_polar.comp h0))
    exact (continuous_before up down T).sumElim
      (up.continuous.comp (T.continuous.comp (continuous_fst.prodMk h1)))
  have hg : Continuous g := by
    refine (continuous_after T J P).sumElim (continuous_prod_of_discrete_left.2 fun i => ?_)
    have h0 : Continuous fun x : Circle × Circle × Icc (1 / 2 : ℝ) 1 => (x.2.2, x.1) := by
      fun_prop
    exact (continuous_torus hPJ' i).comp
      ((continuous_fst.comp continuous_snd).prodMk (continuous_polar.comp h0))
  -- they are glued in the same way
  have hred : ∀ x : Z, (∃ y : Kept T, f x = before up down T y ∧ g x = after J P y) ∨
      ∃ i w z r, ((r : Icc (1 / 2 : ℝ) 1) : ℝ) < 1 ∧ x = Sum.inr (i, w, z, r) := by
    rintro (y | ⟨i, w, z, r⟩)
    · exact Or.inl ⟨y, rfl, rfl⟩
    · obtain h | h := r.2.2.lt_or_eq
      · exact Or.inr ⟨i, w, z, r, h, rfl⟩
      · obtain ⟨y, h1, h2⟩ := exists_kept (up := up) (down := down) hT hP hPJ i w z h
        exact Or.inl ⟨y, h1.symm, h2.symm⟩
  have hfg : ∀ x y : Z, f x = f y ↔ g x = g y := by
    intro x y
    obtain ⟨x', hx, hx'⟩ | ⟨i, w, z, r, hr, rfl⟩ := hred x <;>
      obtain ⟨y', hy, hy'⟩ | ⟨i', w', z', r', hr', rfl⟩ := hred y
    · rw [hx, hx', hy, hy']
      exact before_eq_before_iff hup hdown hR hT hTR hJ hP hPJ x' y'
    · rw [hx, hx']
      exact iff_of_false
        (before_ne_around hup hR hT hTR x' i' w' ((norm_polar r' z').trans_lt hr'))
        (after_ne_torus hT hJ hP hPJ x' i' z' ((norm_polar r' w').trans_lt hr'))
    · rw [hy, hy', eq_comm, eq_comm (b := after J P y')]
      exact iff_of_false
        (before_ne_around hup hR hT hTR y' i w ((norm_polar r z).trans_lt hr))
        (after_ne_torus hT hJ hP hPJ y' i z ((norm_polar r w).trans_lt hr))
    · constructor
      · intro h
        obtain ⟨rfl, h1⟩ := Prod.mk.inj (hT (hup h))
        obtain ⟨rfl, h2⟩ := around_injective h1
        obtain ⟨rfl, rfl⟩ := polar_inj.1 h2
        rfl
      · intro h
        obtain ⟨rfl, h1⟩ := torus_injective hT hJ hP hPJ h
        obtain ⟨rfl, h2⟩ := Prod.mk.inj h1
        obtain ⟨rfl, rfl⟩ := polar_inj.1 h2
        rfl
  -- they fill the exterior
  have hhalf : ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ < 1 → ‖(ζ : ℂ) / 2‖ < 1 / 2 := by
    intro ζ hζ
    rw [norm_div, Complex.norm_ofNat]
    linarith
  have hext : ∀ x, f x ∈ exterior (meridianTube up T) := by
    rintro x ⟨⟨i, w, ζ⟩, hζ, h⟩
    have h1 := hhalf ζ hζ
    obtain ⟨y, hy, -⟩ | ⟨i', w', z, r, -, rfl⟩ := hred x
    · exact before_ne_around hup hR hT hTR y i w (ζ := ⟨_, half_mem ζ⟩) (h1.trans (by norm_num))
        (hy.symm.trans h.symm)
    · obtain ⟨-, h2⟩ := Prod.mk.inj (hT (hup h))
      have h3 := norm_polar r z
      rw [← (around_injective h2).2] at h3
      exact absurd (h3.symm.trans_lt h1) (not_lt.2 r.2.1)
  let f' : C(Z, exterior (meridianTube up T)) := ⟨fun x => ⟨f x, hext x⟩, hf.subtype_mk _⟩
  have hf' : Function.Surjective f' := by
    rintro ⟨s, hs⟩
    suffices h : ∃ x, f x = s from h.imp fun x hx => Subtype.ext hx
    obtain ⟨q, rfl⟩ | ⟨q, rfl⟩ : s ∈ range up ∪ range down := hcov ▸ mem_univ s
    · by_cases hq : q ∈ openTubes T
      · obtain ⟨⟨i, z, t⟩, -, rfl⟩ := hq
        obtain h | h := le_total (waist t) ‖(z : ℂ)‖
        · obtain ⟨w, ζ, h1⟩ := exists_around z t h
          have h2 : 1 / 2 ≤ ‖(ζ : ℂ)‖ := by
            by_contra h3
            have h4 : ‖2 * (ζ : ℂ)‖ < 1 := by
              rw [norm_mul, Complex.norm_ofNat]
              linarith [not_le.1 h3]
            refine hs ⟨(i, w, ⟨2 * (ζ : ℂ), mem_closedBall_zero_iff.2 h4.le⟩), h4, ?_⟩
            refine congrArg (fun a => up (T (i, a))) (Eq.trans ?_ h1)
            exact congrArg (around w) (Subtype.ext (mul_div_cancel_left₀ _ two_ne_zero))
          obtain ⟨r, z', rfl⟩ := exists_polar h2
          exact ⟨Sum.inr (i, w, z', r), congrArg (fun a => up (T (i, a))) h1⟩
        · have h0 := waist_pos t
          have h1 : ‖(z : ℂ) / waist t‖ ≤ 1 := by
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
            exact div_le_one_of_le₀ h h0.le
          refine ⟨Sum.inl (Sum.inr (i, ⟨_, mem_closedBall_zero_iff.2 h1⟩, t)), ?_⟩
          refine congrArg (fun a => up (T (i, a))) (Prod.ext (Subtype.ext ?_) rfl)
          exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h0.ne')
      · exact ⟨Sum.inl (Sum.inl (Sum.inr ⟨q, hq⟩)), rfl⟩
    · exact ⟨Sum.inl (Sum.inl (Sum.inl q)), rfl⟩
  have hE : CompactSpace (exterior (meridianTube up T)) := hf'.compactSpace f'.continuous
  have hquot := IsQuotientMap.of_surjective_continuous hf' f'.continuous
  have hlift : ∀ x y, f' x = f' y → (⟨g, hg⟩ : C(Z, M)) x = (⟨g, hg⟩ : C(Z, M)) y :=
    fun x y h => (hfg x y).1 (congrArg Subtype.val h)
  let j := hquot.lift ⟨g, hg⟩ hlift
  have hj : ∀ x, j (f' x) = g x := DFunLike.congr_fun (hquot.lift_comp ⟨g, hg⟩ hlift)
  -- the new solid tori
  let γ : ι → C(Circle × closedBall (0 : ℂ) 1, M) := fun i =>
    ⟨fun x => torus T (J true) P i (x.1, ⟨(x.2 : ℂ) / 2, half_mem x.2⟩),
      (continuous_torus hPJ' i).comp
        (continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _))⟩
  have htorus : ∀ i z v, (∃ s, j s = torus T (J true) P i (z, v)) ∨
      ∃ i' y, γ i' y = torus T (J true) P i (z, v) := by
    intro i z v
    by_cases hv : 1 / 2 ≤ ‖(v : ℂ)‖
    · obtain ⟨r, w, rfl⟩ := exists_polar hv
      exact Or.inl ⟨f' (Sum.inr (i, w, z, r)), hj _⟩
    · have h4 : ‖2 * (v : ℂ)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_ofNat]
        linarith [not_le.1 hv]
      refine Or.inr ⟨i, (z, ⟨2 * (v : ℂ), mem_closedBall_zero_iff.2 h4⟩), ?_⟩
      exact congrArg (fun a => torus T (J true) P i (z, a))
        (Subtype.ext (mul_div_cancel_left₀ _ two_ne_zero))
  suffices h : ∃ F : DehnFilling (surgeryGluing (meridianTube up T)
      (meridianTube_injective hup hT) fun _ => 1) ≃ₜ M, ∀ s, F (DehnFilling.ofSpace _ s) = j s by
    obtain ⟨F, hF⟩ := h
    exact ⟨F, fun q _ => (hF _).trans (hj (Sum.inl (Sum.inl (Sum.inl q)))),
      fun i z t _ => (hF _).trans (hj (Sum.inl (Sum.inr (i, z, t))))⟩
  refine exists_homeomorph_of_pieces (γ := γ) ?_ ?_ ?_ ?_ ?_
  · intro s s' h
    obtain ⟨x, rfl⟩ := hf' s
    obtain ⟨y, rfl⟩ := hf' s'
    rw [hj, hj] at h
    exact Subtype.ext ((hfg x y).2 h)
  · intro i i' x x' h
    obtain ⟨rfl, h1⟩ := torus_injective hT hJ hP hPJ h
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    have h4 : (x.2 : ℂ) / 2 = x'.2 / 2 := congrArg Subtype.val h3
    exact ⟨rfl, Prod.ext h2 (Subtype.ext (by linear_combination 2 * h4))⟩
  · intro i z u v huv
    let r : Icc (1 / 2 : ℝ) 1 := ⟨1 / 2, le_rfl, by norm_num⟩
    have hr : ∀ y : Circle, (polar r y : ℂ) = y / 2 := by
      intro y
      change ((1 / 2 : ℝ) : ℂ) * y = y / 2
      push_cast
      ring
    have h1 : γ i (z, v) = g (Sum.inr (i, u, z, r)) :=
      congrArg (fun a => torus T (J true) P i (z, a))
        (Subtype.ext ((congrArg (fun a : ℂ => a / 2) huv.symm).trans (hr u).symm))
    rw [h1, ← hj]
    refine congrArg j (Subtype.ext (congrArg (fun a => up (T (i, around u a))) (Subtype.ext ?_)))
    change (polar r z : ℂ) = ((z * 1 : Circle) : ℂ) / 2
    rw [hr, mul_one]
  · intro i z u s h
    obtain ⟨x, rfl⟩ := hf' s
    rw [hj] at h
    by_contra hu
    have hu' : ‖(u : ℂ)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 u.2) hu
    have h1 := hhalf u hu'
    obtain ⟨y, -, hy⟩ | ⟨i', w', z', r, -, rfl⟩ := hred x
    · exact after_ne_torus hT hJ hP hPJ y i z (v := ⟨_, half_mem u⟩) (h1.trans (by norm_num))
        (hy.symm.trans h.symm)
    · obtain ⟨-, h2⟩ := torus_injective hT hJ hP hPJ h
      have h3 := norm_polar r w'
      rw [← (Prod.mk.inj h2).2] at h3
      exact absurd (h3.symm.trans_lt h1) (not_lt.2 r.2.1)
  · intro x
    obtain ⟨b, q, rfl⟩ | ⟨⟨i, z, t, b⟩, rfl⟩ := hM x
    · cases b
      · exact Or.inl ⟨f' (Sum.inl (Sum.inl (Sum.inl q))), hj _⟩
      · by_cases hq : q ∈ openTubes T
        · obtain ⟨⟨i, z, t⟩, -, rfl⟩ := hq
          obtain ⟨y, rfl, hy⟩ := exists_height_eq t 1 (by norm_num)
          rw [one_mul] at hy
          have h1 := htorus i y z
          rwa [torus_of_nonneg hy] at h1
        · exact Or.inl ⟨f' (Sum.inl (Sum.inl (Sum.inr ⟨q, hq⟩))), hj _⟩
    · cases b
      · exact Or.inl ⟨f' (Sum.inl (Sum.inr (i, z, t))), hj _⟩
      · obtain ⟨y, rfl, hy⟩ := exists_height_eq t (-1) (by norm_num)
        have h1 := htorus i y z
        rwa [torus_of_nonpos hPJ' (by linarith)] at h1

end TubeSurgery
