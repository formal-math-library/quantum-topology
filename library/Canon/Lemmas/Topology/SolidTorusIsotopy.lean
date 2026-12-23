/-
Extension of an isotopy of the torus over the solid torus.
-/
import Canon.Lemmas.Topology.SolidTorusExtension

/-!
# Isotopies of the boundary torus extend over the solid torus

* `SolidTorusExtension.exists_homeomorph_of_isotopy`: a homeomorphism of the torus `S¹ × S¹`
  that is the end of an isotopy starting at the identity extends to a homeomorphism of the solid
  torus `D² × S¹`. The extension moves the torus of radius `r` by the isotopy at a time growing
  from `0`, for `r ≤ 1/2`, to `1`, for `r = 1`.
-/

open Metric Set Topology

noncomputable section

namespace SolidTorusExtension

/-- The time of the isotopy used at radius `r`: it is `0` for `r ≤ 1/2`, and grows linearly to
`1` at `r = 1`. -/
def collarTime (r : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one (2 * r - 1)

/-- The collar time is continuous. -/
theorem continuous_collarTime : Continuous collarTime :=
  continuous_projIcc.comp (by fun_prop)

/-- At the centre the collar time is `0`. -/
theorem collarTime_zero : collarTime 0 = 0 := by
  unfold collarTime
  exact Set.projIcc_of_le_left _ (by norm_num)

/-- On the boundary the collar time is `1`. -/
theorem collarTime_one : collarTime 1 = 1 := by
  unfold collarTime
  exact Set.projIcc_of_right_le _ (by norm_num)

variable (H : unitInterval × (Circle × Circle) → Circle × Circle)

/-- The point of the solid torus with polar coordinates `(r, u, v)`, moved by the isotopy `H` at
the collar time of its radius. -/
def isotopyPolar (p : unitInterval × Circle × Circle) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨((p.1 : ℝ) : ℂ) * ((H (collarTime p.1, p.2)).1 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg p.1.2.1]
    exact p.1.2.2⟩, (H (collarTime p.1, p.2)).2)

/-- The polar map is continuous when the isotopy is. -/
theorem continuous_isotopyPolar (hH : Continuous H) : Continuous (isotopyPolar H) := by
  have h1 : Continuous fun p : unitInterval × Circle × Circle => H (collarTime p.1, p.2) :=
    hH.comp (((continuous_collarTime.comp continuous_subtype_val).comp continuous_fst).prodMk
      continuous_snd)
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (continuous_snd.comp h1)
  exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp (continuous_fst.comp h1))

/-- The point of the solid torus with polar coordinates `(r, u, v)`. -/
def polarPoint (p : unitInterval × Circle × Circle) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨((p.1 : ℝ) : ℂ) * (p.2.1 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg p.1.2.1]
    exact p.1.2.2⟩, p.2.2)

/-- Polar coordinates are continuous. -/
theorem continuous_polarPoint : Continuous polarPoint := by
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (continuous_snd.comp continuous_snd)
  exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))

/-- Every point of the solid torus has polar coordinates. -/
theorem surjective_polarPoint : Function.Surjective polarPoint := by
  rintro ⟨w, v⟩
  have hw : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
  by_cases h0 : (w : ℂ) = 0
  · refine ⟨(0, 1, v), Prod.ext (Subtype.ext ?_) rfl⟩
    simp [polarPoint, h0]
  · have hn : ‖(w : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 h0
    have hu : ‖(w : ℂ) / ‖(w : ℂ)‖‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self hn]
    refine ⟨(⟨‖(w : ℂ)‖, norm_nonneg _, hw⟩, toCircle _ hu, v), Prod.ext (Subtype.ext ?_) rfl⟩
    have hn' : ((‖(w : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
    simp only [polarPoint, coe_toCircle]
    field_simp

/-- Polar coordinates form a quotient map onto the solid torus. -/
theorem isQuotientMap_polarPoint : IsQuotientMap polarPoint :=
  continuous_polarPoint.isClosedMap.isQuotientMap continuous_polarPoint surjective_polarPoint

/-- The map of the solid torus `D² × S¹` defined by an isotopy `H` of the torus `S¹ × S¹`: the
torus of radius `r` is moved by `H` at the collar time of `r`; the centre circle is fixed. -/
def isotopyFun (x : closedBall (0 : ℂ) 1 × Circle) : closedBall (0 : ℂ) 1 × Circle :=
  if h0 : (x.1 : ℂ) = 0 then x
  else isotopyPolar H (⟨‖(x.1 : ℂ)‖, norm_nonneg _, mem_closedBall_zero_iff.1 x.1.2⟩,
    toCircle ((x.1 : ℂ) / ‖(x.1 : ℂ)‖) (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]), x.2)

/-- In polar coordinates the map defined by an isotopy starting at the identity is the polar
map. -/
theorem isotopyFun_polarPoint (h0 : ∀ x, H (0, x) = x) (p : unitInterval × Circle × Circle) :
    isotopyFun H (polarPoint p) = isotopyPolar H p := by
  obtain ⟨r, u, v⟩ := p
  by_cases hr : (r : ℝ) = 0
  · have hr' : r = 0 := Subtype.ext hr
    subst hr'
    have h1 : ((polarPoint ((0 : unitInterval), u, v)).1 : ℂ) = 0 := by simp [polarPoint]
    rw [isotopyFun, dif_pos h1]
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp [polarPoint, isotopyPolar]
    · simp [polarPoint, isotopyPolar, collarTime_zero, h0]
  · have hrpos : 0 < (r : ℝ) := lt_of_le_of_ne r.2.1 (Ne.symm hr)
    have h1 : ((polarPoint (r, u, v)).1 : ℂ) = ((r : ℝ) : ℂ) * (u : ℂ) := rfl
    have h2 : ‖((polarPoint (r, u, v)).1 : ℂ)‖ = r := by
      rw [h1, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hrpos.le]
    have h3 : ((polarPoint (r, u, v)).1 : ℂ) ≠ 0 := by
      rw [← norm_ne_zero_iff, h2]
      exact hr
    have hr'' : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr
    have hq : ((polarPoint (r, u, v)).1 : ℂ) / ((‖((polarPoint (r, u, v)).1 : ℂ)‖ : ℝ) : ℂ) =
        (u : ℂ) := by
      rw [h2, h1]
      field_simp
    rw [isotopyFun, dif_neg h3]
    congr 1
    exact Prod.ext (Subtype.ext h2) (Prod.ext (Circle.ext hq) rfl)

/-- The map defined by a continuous isotopy starting at the identity is continuous. -/
theorem continuous_isotopyFun (hH : Continuous H) (h0 : ∀ x, H (0, x) = x) :
    Continuous (isotopyFun H) := by
  rw [isQuotientMap_polarPoint.continuous_iff]
  have h : isotopyFun H ∘ polarPoint = isotopyPolar H := funext (isotopyFun_polarPoint H h0)
  rw [h]
  exact continuous_isotopyPolar H hH

/-- The polar map keeps the radius. -/
theorem norm_isotopyPolar (p : unitInterval × Circle × Circle) :
    ‖((isotopyPolar H p).1 : ℂ)‖ = p.1 := by
  simp only [isotopyPolar]
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg p.1.2.1]

/-- The polar point keeps the radius. -/
theorem norm_polarPoint (p : unitInterval × Circle × Circle) :
    ‖((polarPoint p).1 : ℂ)‖ = p.1 := by
  simp only [polarPoint]
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg p.1.2.1]

/-- Two polar triples with the same positive radius give the same point only if they are
equal. -/
theorem polarPoint_injective_of_pos {r : unitInterval} (hr : 0 < (r : ℝ)) {u u' v v' : Circle}
    (h : polarPoint (r, u, v) = polarPoint (r, u', v')) : u = u' ∧ v = v' := by
  have h1 : ((r : ℝ) : ℂ) * (u : ℂ) = ((r : ℝ) : ℂ) * (u' : ℂ) :=
    congrArg (fun x : closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ)) h
  have hr' : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  exact ⟨Circle.ext (mul_left_cancel₀ hr' h1), congrArg Prod.snd h⟩

/-- **Extension of an isotopy over the solid torus.** A homeomorphism of the torus `S¹ × S¹`
that is the end of an isotopy `H` starting at the identity extends to a homeomorphism of the
solid torus `D² × S¹` which keeps the radius of every point. -/
theorem exists_homeomorph_of_isotopy (hH : Continuous H)
    (hbij : ∀ t, Function.Bijective fun x => H (t, x)) (h0 : ∀ x, H (0, x) = x) :
    ∃ σ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle,
      (∀ x, ‖((σ x).1 : ℂ)‖ = ‖(x.1 : ℂ)‖) ∧
      ∀ u v : Circle, σ (circleToDisc u, v) =
        (circleToDisc (H (1, (u, v))).1, (H (1, (u, v))).2) := by
  have hnorm : ∀ x, ‖((isotopyFun H x).1 : ℂ)‖ = ‖(x.1 : ℂ)‖ := by
    intro x
    obtain ⟨p, rfl⟩ := surjective_polarPoint x
    rw [isotopyFun_polarPoint H h0, norm_isotopyPolar, norm_polarPoint]
  have hinj : Function.Injective (isotopyFun H) := by
    intro x y hxy
    obtain ⟨⟨r, u, v⟩, rfl⟩ := surjective_polarPoint x
    obtain ⟨⟨r', u', v'⟩, rfl⟩ := surjective_polarPoint y
    have hr : (r : ℝ) = r' := by
      have := congrArg (fun x : closedBall (0 : ℂ) 1 × Circle => ‖(x.1 : ℂ)‖) hxy
      simp only [hnorm, norm_polarPoint] at this
      exact this
    have hr' : r = r' := Subtype.ext hr
    subst hr'
    rw [isotopyFun_polarPoint H h0, isotopyFun_polarPoint H h0] at hxy
    by_cases hz : (r : ℝ) = 0
    · have hr0 : r = 0 := Subtype.ext hz
      subst hr0
      have hc : collarTime ((0 : unitInterval) : ℝ) = 0 := collarTime_zero
      have h2 : (H (collarTime ((0 : unitInterval) : ℝ), (u, v))).2 =
          (H (collarTime ((0 : unitInterval) : ℝ), (u', v'))).2 :=
        congrArg (fun x : closedBall (0 : ℂ) 1 × Circle => x.2) hxy
      rw [hc, h0, h0] at h2
      have h2' : v = v' := h2
      refine Prod.ext (Subtype.ext ?_) h2'
      simp [polarPoint]
    · have hrpos : 0 < (r : ℝ) := lt_of_le_of_ne r.2.1 (Ne.symm hz)
      have hr'' : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz
      have h1 : ((r : ℝ) : ℂ) * ((H (collarTime r, (u, v))).1 : ℂ) =
          ((r : ℝ) : ℂ) * ((H (collarTime r, (u', v'))).1 : ℂ) :=
        congrArg (fun x : closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ)) hxy
      have h2 : (H (collarTime r, (u, v))).2 = (H (collarTime r, (u', v'))).2 :=
        congrArg (fun x : closedBall (0 : ℂ) 1 × Circle => x.2) hxy
      have h3 : H (collarTime r, (u, v)) = H (collarTime r, (u', v')) :=
        Prod.ext (Circle.ext (mul_left_cancel₀ hr'' h1)) h2
      have h4 : ((u, v) : Circle × Circle) = (u', v') := (hbij (collarTime r)).1 h3
      rw [Prod.mk.injEq] at h4
      rw [h4.1, h4.2]
  have hsurj : Function.Surjective (isotopyFun H) := by
    intro y
    obtain ⟨⟨r, u', v'⟩, rfl⟩ := surjective_polarPoint y
    obtain ⟨⟨u, v⟩, huv⟩ := (hbij (collarTime r)).2 (u', v')
    refine ⟨polarPoint (r, u, v), ?_⟩
    rw [isotopyFun_polarPoint H h0]
    have huv' : H (collarTime r, (u, v)) = (u', v') := huv
    simp only [isotopyPolar, polarPoint, huv']
  refine ⟨(continuous_isotopyFun H hH h0).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (isotopyFun H) ⟨hinj, hsurj⟩), hnorm, fun u v => ?_⟩
  have hp : polarPoint ((1 : unitInterval), u, v) = (circleToDisc u, v) := by
    refine Prod.ext (Subtype.ext ?_) rfl
    simp [polarPoint, circleToDisc]
  change isotopyFun H (circleToDisc u, v) = _
  rw [← hp, isotopyFun_polarPoint H h0]
  refine Prod.ext (Subtype.ext ?_) ?_
  · simp [isotopyPolar, circleToDisc, collarTime_one]
  · simp [isotopyPolar, collarTime_one]

end SolidTorusExtension
