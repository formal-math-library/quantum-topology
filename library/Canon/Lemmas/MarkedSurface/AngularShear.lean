/-
Shears of the angle in the closed upper half-plane which carry given strands to given directions.
-/
import Canon.Lemmas.Analysis.PiecewiseLinear
import Canon.MarkedSurface.CurveDiagram
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Angular shears of the half-plane

A nonzero point of the closed upper half-plane has a norm and an angle in `[0, π]`.  Finitely many
strands, one point on each half-circle of radius at most `δ` and in the same order on all of them,
are carried to fixed directions near the origin by a homeomorphism which changes only the angle,
increasingly on each half-circle, and is the identity outside the half-disc of radius `δ`.

## Main definitions and results

* `MarkedSurface.upperAngle`, `MarkedSurface.polarPoint`: polar coordinates of the half-plane.
* `MarkedSurface.exists_angularShear`: the family of homeomorphisms.
-/

noncomputable section

open Set Filter
open scoped Topology Real

namespace MarkedSurface

/-- The angle of a point of the closed upper half-plane, measured from the positive real axis. -/
def upperAngle (z : ℂ) : ℝ := π / 2 + Complex.arg (-Complex.I * z)

/-- The point at the distance `r` from the origin in the direction `φ`. -/
def polarPoint (r φ : ℝ) : ℂ := r * Complex.exp (φ * Complex.I)

theorem norm_polarPoint {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) : ‖polarPoint r φ‖ = r := by
  rw [polarPoint, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr]

theorem polarPoint_im (r φ : ℝ) : (polarPoint r φ).im = r * Real.sin φ := by
  rw [polarPoint, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem polarPoint_re (r φ : ℝ) : (polarPoint r φ).re = r * Real.cos φ := by
  rw [polarPoint, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem polarPoint_mem_halfPlane {r φ : ℝ} (hr : 0 ≤ r) (hφ : φ ∈ Icc 0 π) :
    polarPoint r φ ∈ halfPlane := by
  show 0 ≤ (polarPoint r φ).im
  rw [polarPoint_im]
  exact mul_nonneg hr (Real.sin_nonneg_of_mem_Icc hφ)

theorem continuous_polarPoint : Continuous fun p : ℝ × ℝ => polarPoint p.1 p.2 := by
  unfold polarPoint
  fun_prop

theorem neg_I_mul_re (z : ℂ) : (-Complex.I * z).re = z.im := by simp

/-- The angle of a point of the half-plane lies in `[0, π]`. -/
theorem upperAngle_mem {z : ℂ} (hz : z ∈ halfPlane) : upperAngle z ∈ Icc 0 π := by
  have h := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 (show 0 ≤ (-Complex.I * z).re from
    (neg_I_mul_re z).symm ▸ hz))
  exact ⟨by rw [upperAngle]; linarith [h.1], by rw [upperAngle]; linarith [h.2]⟩

/-- The angle of a point above the axis lies in `(0, π)`. -/
theorem upperAngle_mem_Ioo {z : ℂ} (hz : 0 < z.im) : upperAngle z ∈ Ioo 0 π := by
  have h := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2
    (Or.inl (show 0 < (-Complex.I * z).re from (neg_I_mul_re z).symm ▸ hz)))
  exact ⟨by rw [upperAngle]; linarith [h.1], by rw [upperAngle]; linarith [h.2]⟩

/-- A point is given by its norm and its angle. -/
theorem polarPoint_upperAngle (z : ℂ) : polarPoint ‖z‖ (upperAngle z) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I (-Complex.I * z)
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul] at h
  have h2 : Complex.exp ((π / 2 : ℝ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  rw [polarPoint, upperAngle, Complex.ofReal_add, add_mul, Complex.exp_add, h2,
    mul_left_comm, h, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

/-- The angle of a point given in polar coordinates. -/
theorem upperAngle_polarPoint {r φ : ℝ} (hr : 0 < r) (hφ : φ ∈ Icc 0 π) :
    upperAngle (polarPoint r φ) = φ := by
  have h : -Complex.I * polarPoint r φ =
      (r : ℂ) * (Complex.cos ((φ - π / 2 : ℝ) : ℂ) + Complex.sin ((φ - π / 2 : ℝ) : ℂ) *
        Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_sub_pi_div_two,
      Real.sin_sub_pi_div_two]
    apply Complex.ext <;>
      simp [polarPoint_re, polarPoint_im, Complex.sin_ofReal_re, Complex.cos_ofReal_re]
  rw [upperAngle, h, Complex.arg_mul_cos_add_sin_mul_I hr
    ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩]
  ring

/-- The angle is continuous away from the origin. -/
theorem continuousAt_upperAngle {z : ℂ} (hz : z ∈ halfPlane) (h0 : z ≠ 0) :
    ContinuousAt upperAngle z := by
  refine continuousAt_const.add ((Complex.continuousAt_arg ?_).comp
    (continuous_const.mul continuous_id).continuousAt)
  rcases (show 0 ≤ z.im from hz).eq_or_lt with him | him
  · exact Complex.mem_slitPlane_iff.2 (Or.inr (by
      simpa using fun hre => h0 (Complex.ext hre him.symm)))
  · exact Complex.mem_slitPlane_iff.2 (Or.inl (by rwa [neg_I_mul_re]))

/-- The nodes on a half-circle: `0`, the given angles and `π`. -/
def angleNodes {m : ℕ} (f : Fin m → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else if h : i - 1 < m then f ⟨i - 1, h⟩ else π

theorem angleNodes_zero {m : ℕ} (f : Fin m → ℝ) : angleNodes f 0 = 0 := if_pos rfl

theorem angleNodes_last {m : ℕ} (f : Fin m → ℝ) : angleNodes f (m + 1) = π := by
  simp [angleNodes]

theorem angleNodes_succ {m : ℕ} (f : Fin m → ℝ) (k : Fin m) :
    angleNodes f ((k : ℕ) + 1) = f k := by
  simp [angleNodes]

theorem strictMonoOn_angleNodes {m : ℕ} {f : Fin m → ℝ} (hf : StrictMono f)
    (h : ∀ k, f k ∈ Ioo 0 π) : StrictMonoOn (angleNodes f) (Set.Iic (m + 1)) := by
  intro i _ j hj hij
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [angleNodes_zero]
    rcases (Set.mem_Iic.1 hj).lt_or_eq with h' | rfl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact (angleNodes_succ f ⟨j, by omega⟩).symm ▸ (h _).1
    · rw [angleNodes_last]
      exact Real.pi_pos
  · have hjm := Set.mem_Iic.1 hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have hi' : i < m := by omega
    rw [angleNodes_succ f ⟨i, hi'⟩]
    rcases hjm.lt_or_eq with h' | rfl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [angleNodes_succ f ⟨j, by omega⟩]
      exact hf (Fin.mk_lt_mk.2 (by omega))
    · rw [angleNodes_last]
      exact (h _).2

/-- The change of angle on every half-circle from the nodes `X r` to the nodes `Y r`. -/
def shearMap {m : ℕ} (X Y : ℝ → Fin m → ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else polarPoint ‖z‖
    (PiecewiseLinear.interp (m + 1) (angleNodes (X ‖z‖)) (angleNodes (Y ‖z‖)) (upperAngle z))

/-- The conditions on a list of angles depending on the radius. -/
def IsAngleList {m : ℕ} (X : ℝ → Fin m → ℝ) : Prop :=
  ∀ r, 0 < r → StrictMono (X r) ∧ ∀ k, X r k ∈ Ioo 0 π

section Shear

variable {m : ℕ} {X Y : ℝ → Fin m → ℝ}

theorem shearMap_angle_mem (hY : IsAngleList Y) {z : ℂ} (h0 : z ≠ 0) :
    PiecewiseLinear.interp (m + 1) (angleNodes (X ‖z‖)) (angleNodes (Y ‖z‖)) (upperAngle z)
      ∈ Icc 0 π := by
  obtain ⟨hY1, hY2⟩ := hY _ (norm_pos_iff.2 h0)
  have h := PiecewiseLinear.interp_mem (x := angleNodes (X ‖z‖))
    (strictMonoOn_angleNodes hY1 hY2).monotoneOn (upperAngle z)
  rwa [angleNodes_zero, angleNodes_last] at h

theorem norm_shearMap (z : ℂ) : ‖shearMap X Y z‖ = ‖z‖ := by
  by_cases h0 : z = 0
  · simp [shearMap, h0]
  · rw [shearMap, if_neg h0, norm_polarPoint (norm_nonneg z)]

theorem shearMap_mem (hY : IsAngleList Y) (z : ℂ) : shearMap X Y z ∈ halfPlane := by
  by_cases h0 : z = 0
  · rw [shearMap, if_pos h0]
    show (0 : ℝ) ≤ (0 : ℂ).im
    simp
  · rw [shearMap, if_neg h0]
    exact polarPoint_mem_halfPlane (norm_nonneg z) (shearMap_angle_mem hY h0)

/-- The angle after a shear. -/
theorem upperAngle_shearMap (hY : IsAngleList Y) {z : ℂ} (h0 : z ≠ 0) :
    upperAngle (shearMap X Y z) =
      PiecewiseLinear.interp (m + 1) (angleNodes (X ‖z‖)) (angleNodes (Y ‖z‖)) (upperAngle z) := by
  rw [shearMap, if_neg h0, upperAngle_polarPoint (norm_pos_iff.2 h0) (shearMap_angle_mem hY h0)]

/-- Exchanging the lists gives the inverse. -/
theorem shearMap_shearMap (hX : IsAngleList X) (hY : IsAngleList Y) {z : ℂ}
    (hz : z ∈ halfPlane) : shearMap Y X (shearMap X Y z) = z := by
  by_cases h0 : z = 0
  · simp [shearMap, h0]
  have hpos := norm_pos_iff.2 h0
  have hne : shearMap X Y z ≠ 0 := norm_pos_iff.1 (by rw [norm_shearMap]; exact hpos)
  rw [shearMap, if_neg hne, upperAngle_shearMap hY h0, norm_shearMap,
    PiecewiseLinear.interp_interp (strictMonoOn_angleNodes (hX _ hpos).1 (hX _ hpos).2)
      (strictMonoOn_angleNodes (hY _ hpos).1 (hY _ hpos).2) (by
        rw [angleNodes_zero, angleNodes_last]; exact upperAngle_mem hz),
    polarPoint_upperAngle]

/-- A shear keeps the order of the angles on a half-circle. -/
theorem upperAngle_shearMap_lt (hX : IsAngleList X) (hY : IsAngleList Y) {z z' : ℂ}
    (hz : z ∈ halfPlane) (hz' : z' ∈ halfPlane) (h0 : z ≠ 0) (hn : ‖z‖ = ‖z'‖)
    (h : upperAngle z < upperAngle z') :
    upperAngle (shearMap X Y z) < upperAngle (shearMap X Y z') := by
  have hpos := norm_pos_iff.2 h0
  have h0' : z' ≠ 0 := norm_pos_iff.1 (hn ▸ hpos)
  rw [upperAngle_shearMap hY h0, upperAngle_shearMap hY h0', ← hn]
  exact PiecewiseLinear.interp_lt_interp (strictMonoOn_angleNodes (hX _ hpos).1 (hX _ hpos).2)
    (strictMonoOn_angleNodes (hY _ hpos).1 (hY _ hpos).2)
    (by rw [angleNodes_zero, angleNodes_last]; exact upperAngle_mem hz)
    (by rw [angleNodes_zero, angleNodes_last]; exact upperAngle_mem hz') h

/-- Where the two lists agree the shear is the identity. -/
theorem shearMap_eq_self (hX : IsAngleList X) {z : ℂ} (hz : z ∈ halfPlane)
    (h : Y ‖z‖ = X ‖z‖) : shearMap X Y z = z := by
  by_cases h0 : z = 0
  · simp [shearMap, h0]
  rw [shearMap, if_neg h0, h, PiecewiseLinear.interp_self
    (strictMonoOn_angleNodes (hX _ (norm_pos_iff.2 h0)).1 (hX _ (norm_pos_iff.2 h0)).2)
    (by rw [angleNodes_zero, angleNodes_last]; exact upperAngle_mem hz), polarPoint_upperAngle]

/-- A shear carries the node of a strand to the node of the other list. -/
theorem shearMap_node (hX : IsAngleList X) {k : Fin m} {r a b : ℝ} (hr : 0 < r)
    (ha : a ∈ Ioo 0 π) {z : ℂ} (hz : z = polarPoint r a) (hXr : X r k = a) (hYr : Y r k = b) :
    shearMap X Y z = polarPoint r b := by
  have hn : ‖z‖ = r := by rw [hz, norm_polarPoint hr.le]
  have h0 : z ≠ 0 := norm_pos_iff.1 (hn.symm ▸ hr)
  have hang : upperAngle z = angleNodes (X r) ((k : ℕ) + 1) := by
    rw [angleNodes_succ, hXr, hz, upperAngle_polarPoint hr (Ioo_subset_Icc_self ha)]
  rw [shearMap, if_neg h0, hn, hang, PiecewiseLinear.interp_node
    (strictMonoOn_angleNodes (hX r hr).1 (hX r hr).2) (by omega), angleNodes_succ, hYr]

/-- Continuity of shears depending on a parameter. -/
theorem continuous_shearMap {T : Type*} [TopologicalSpace T] {X Y : T → ℝ → Fin m → ℝ}
    (hX : ∀ t, IsAngleList (X t))
    (hXc : ∀ k, ∀ p : T × ℝ, 0 < p.2 → ContinuousAt (fun q : T × ℝ => X q.1 q.2 k) p)
    (hYc : ∀ k, ∀ p : T × ℝ, 0 < p.2 → ContinuousAt (fun q : T × ℝ => Y q.1 q.2 k) p) :
    Continuous fun p : T × halfPlane => shearMap (X p.1) (Y p.1) (p.2 : ℂ) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, z, hz⟩
  have hval : Continuous fun p : T × halfPlane => ((p.2 : halfPlane) : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  by_cases h0 : z = 0
  · subst h0
    rw [ContinuousAt, show shearMap (X t) (Y t) (0 : ℂ) = 0 from if_pos rfl]
    refine squeeze_zero_norm (fun p => (norm_shearMap _).le) ?_
    simpa using (hval.norm.tendsto (t, (⟨0, hz⟩ : halfPlane)))
  · have hpos : 0 < ‖z‖ := norm_pos_iff.2 h0
    have hev : ∀ᶠ p : T × halfPlane in 𝓝 (t, ⟨z, hz⟩), (p.2 : ℂ) ≠ 0 :=
      hval.continuousAt.eventually_ne h0
    refine ContinuousAt.congr (f := fun p : T × halfPlane => polarPoint ‖(p.2 : ℂ)‖
      (PiecewiseLinear.interp (m + 1) (angleNodes (X p.1 ‖(p.2 : ℂ)‖))
        (angleNodes (Y p.1 ‖(p.2 : ℂ)‖)) (upperAngle p.2))) ?_
      (hev.mono fun p hp => (if_neg hp).symm)
    have hq : ContinuousAt (fun p : T × halfPlane => (p.1, ‖(p.2 : ℂ)‖)) (t, ⟨z, hz⟩) :=
      (continuous_fst.prodMk hval.norm).continuousAt
    have hnodes : ∀ (Z : T → ℝ → Fin m → ℝ),
        (∀ k, ∀ p : T × ℝ, 0 < p.2 → ContinuousAt (fun q : T × ℝ => Z q.1 q.2 k) p) →
        ∀ i, ContinuousAt (fun p : T × halfPlane => angleNodes (Z p.1 ‖(p.2 : ℂ)‖) i)
          (t, ⟨z, hz⟩) := fun Z hZ i => by
      unfold angleNodes
      split_ifs with h1 h2
      · exact continuousAt_const
      · exact (hZ ⟨i - 1, h2⟩ (t, ‖z‖) hpos).comp
          (f := fun p : T × halfPlane => (p.1, ‖(p.2 : ℂ)‖)) hq
      · exact continuousAt_const
    refine continuous_polarPoint.continuousAt.comp
      (f := fun p : T × halfPlane => (‖(p.2 : ℂ)‖, _)) (hval.norm.continuousAt.prodMk ?_)
    refine PiecewiseLinear.continuousAt_interp (fun i _ => hnodes X hXc i)
      (fun i _ => hnodes Y hYc i)
      (ContinuousAt.comp (g := upperAngle) (f := fun p : T × halfPlane => (p.2 : ℂ))
        (x := (t, (⟨z, hz⟩ : halfPlane))) (continuousAt_upperAngle hz h0)
        hval.continuousAt) fun i hi => ?_
    exact (strictMonoOn_angleNodes (hX t _ hpos).1 (hX t _ hpos).2
      (Set.mem_Iic.2 hi.le) (Set.mem_Iic.2 hi) i.lt_succ_self).ne

end Shear

/-- Shears between two families of lists, as homeomorphisms of the half-plane. -/
theorem exists_shear_of_lists {m : ℕ} {X : ℝ → Fin m → ℝ} {Y : unitInterval → ℝ → Fin m → ℝ}
    (hX : IsAngleList X) (hY : ∀ u, IsAngleList (Y u))
    (hXc : ∀ k, ∀ p : unitInterval × ℝ, 0 < p.2 →
      ContinuousAt (fun q : unitInterval × ℝ => X q.2 k) p)
    (hYc : ∀ k, ∀ p : unitInterval × ℝ, 0 < p.2 →
      ContinuousAt (fun q : unitInterval × ℝ => Y q.1 q.2 k) p) :
    ∃ G G' : unitInterval → halfPlane → halfPlane,
      Continuous (fun p : unitInterval × halfPlane => G p.1 p.2) ∧ (∀ u, Continuous (G' u)) ∧
      (∀ u z, G' u (G u z) = z) ∧ (∀ u z, G u (G' u z) = z) ∧
      ∀ u z, (G u z : ℂ) = shearMap X (Y u) (z : ℂ) := by
  have h1 : Continuous fun p : unitInterval × halfPlane => shearMap X (Y p.1) (p.2 : ℂ) :=
    continuous_shearMap (X := fun _ : unitInterval => X) (Y := Y) (fun _ => hX) hXc hYc
  have h2 : Continuous fun p : unitInterval × halfPlane => shearMap (Y p.1) X (p.2 : ℂ) :=
    continuous_shearMap (X := Y) (Y := fun _ : unitInterval => X) hY hYc hXc
  let G : unitInterval → halfPlane → halfPlane :=
    fun u z => ⟨shearMap X (Y u) z, shearMap_mem (hY u) _⟩
  let G' : unitInterval → halfPlane → halfPlane :=
    fun u z => ⟨shearMap (Y u) X z, shearMap_mem hX _⟩
  refine ⟨G, G', h1.subtype_mk _, fun u => ?_, fun u z => ?_, fun u z => ?_, fun u z => rfl⟩
  · exact (h2.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  · exact Subtype.ext (shearMap_shearMap hX (hY u) z.2)
  · exact Subtype.ext (shearMap_shearMap (hY u) hX z.2)

/-- **Angular shears.**  Strands given by their angles `x k r` at the radius `r ≤ δ`, increasing in
`k`, are carried on the half-circle of radius `r`, at the time `u`, to the angle
`(1 - u χ r) (x k r) + u (χ r) (c k)`; the shears keep the norm and the order of the angles and
are the identity outside the half-disc of radius `δ` and at the time `0`. -/
theorem exists_angularShear {m : ℕ} {δ : ℝ} (hδ : 0 < δ) {x : Fin m → ℝ → ℝ} {c : Fin m → ℝ}
    (hx : ∀ k, ContinuousOn (x k) (Ioc 0 δ)) (hx0 : ∀ k, ∀ r ∈ Ioc 0 δ, x k r ∈ Ioo 0 π)
    (hxord : ∀ k l, k < l → ∀ r ∈ Ioc 0 δ, x k r < x l r)
    (hc : ∀ k, c k ∈ Ioo 0 π) (hcord : StrictMono c)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ01 : ∀ r, χ r ∈ Icc (0 : ℝ) 1)
    (hχδ : ∀ r, δ ≤ r → χ r = 0) :
    ∃ G G' : unitInterval → halfPlane → halfPlane,
      Continuous (fun p : unitInterval × halfPlane => G p.1 p.2) ∧ (∀ u, Continuous (G' u)) ∧
      (∀ u z, G' u (G u z) = z) ∧ (∀ u z, G u (G' u z) = z) ∧
      (∀ u (z : halfPlane), δ ≤ ‖(z : ℂ)‖ → G u z = z) ∧ (∀ z, G 0 z = z) ∧
      (∀ u z, ‖(G u z : ℂ)‖ = ‖(z : ℂ)‖) ∧
      (∀ u (z z' : halfPlane), (z : ℂ) ≠ 0 → ‖(z : ℂ)‖ = ‖(z' : ℂ)‖ →
        upperAngle z < upperAngle z' → upperAngle (G u z) < upperAngle (G u z')) ∧
      ∀ (u : unitInterval) k r, r ∈ Ioc 0 δ → ∀ z : halfPlane, (z : ℂ) = polarPoint r (x k r) →
        (G u z : ℂ) = polarPoint r ((1 - u * χ r) * x k r + u * χ r * c k) := by
  let X : ℝ → Fin m → ℝ := fun r k => x k (min r δ)
  let Y : unitInterval → ℝ → Fin m → ℝ := fun u r k =>
    (1 - u * χ r) * X r k + u * χ r * c k
  have hmem : ∀ r, 0 < r → min r δ ∈ Ioc 0 δ := fun r hr => ⟨lt_min hr hδ, min_le_right _ _⟩
  have hX : IsAngleList X := fun r hr =>
    ⟨fun k l h => hxord k l h _ (hmem r hr), fun k => hx0 k _ (hmem r hr)⟩
  have hY : ∀ u, IsAngleList (Y u) := fun u r hr => by
    have hs0 : 0 ≤ (u : ℝ) * χ r := mul_nonneg u.2.1 (hχ01 r).1
    have hs1 : (u : ℝ) * χ r ≤ 1 := mul_le_one₀ u.2.2 (hχ01 r).1 (hχ01 r).2
    have key : ∀ a a' b b' : ℝ, a < a' → b < b' →
        (1 - u * χ r) * a + u * χ r * b < (1 - u * χ r) * a' + u * χ r * b' := by
      intro a a' b b' ha hb
      rcases hs0.eq_or_lt with h | h
      · rw [← h]; linarith
      · have h1 : (1 - u * χ r) * a ≤ (1 - u * χ r) * a' :=
          mul_le_mul_of_nonneg_left ha.le (by linarith)
        have h2 : u * χ r * b < u * χ r * b' := mul_lt_mul_of_pos_left hb h
        linarith
    refine ⟨fun k l hkl => key _ _ _ _ ((hX r hr).1 hkl) (hcord hkl), fun k => ⟨?_, ?_⟩⟩
    · have := key 0 (X r k) 0 (c k) ((hX r hr).2 k).1 (hc k).1
      simpa [Y] using this
    · have := key (X r k) π (c k) π ((hX r hr).2 k).2 (hc k).2
      linear_combination this
  have hXc : ∀ k, ∀ p : unitInterval × ℝ, 0 < p.2 →
      ContinuousAt (fun q : unitInterval × ℝ => X q.2 k) p := fun k p hp => by
    have h1 : ContinuousWithinAt (x k) (Ioc 0 δ) (min p.2 δ) := hx k _ (hmem _ hp)
    exact h1.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_snd.min continuous_const).tendsto p)
      ((continuous_snd.continuousAt.eventually (eventually_gt_nhds hp)).mono
        fun q hq => hmem _ hq))
  have hYc : ∀ k, ∀ p : unitInterval × ℝ, 0 < p.2 →
      ContinuousAt (fun q : unitInterval × ℝ => Y q.1 q.2 k) p := fun k p hp => by
    have hs : Continuous fun q : unitInterval × ℝ => (q.1 : ℝ) * χ q.2 :=
      (continuous_subtype_val.comp continuous_fst).mul (hχ.comp continuous_snd)
    exact ((continuousAt_const.sub hs.continuousAt).mul (hXc k p hp)).add
      (hs.continuousAt.mul continuousAt_const)
  obtain ⟨G, G', hG, hG', hl, hr, hval⟩ := exists_shear_of_lists hX hY hXc hYc
  refine ⟨G, G', hG, hG', hl, hr, fun u z hz => Subtype.ext ?_, fun z => Subtype.ext ?_,
    fun u z => by rw [hval]; exact norm_shearMap _,
    fun u z z' h0 hn h => by
      rw [hval, hval]; exact upperAngle_shearMap_lt hX (hY u) z.2 z'.2 h0 hn h,
    fun u k r hr z hz => ?_⟩
  · rw [hval]
    exact shearMap_eq_self hX z.2 (funext fun k => by simp [Y, hχδ _ hz])
  · rw [hval]
    exact shearMap_eq_self hX z.2 (funext fun k => by simp [Y])
  rw [hval]
  exact shearMap_node (k := k) hX hr.1 (hx0 k r hr) hz
    (by simp [X, min_eq_left hr.2]) (by simp [Y, X, min_eq_left hr.2])

end MarkedSurface

end
