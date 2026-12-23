/-
The solid torus as the meridian disc turned about the axis.
-/
import Canon.Lemmas.Knot.HalfSolvable.Slice.HandlebodyDisc

/-!
# The standard solid torus as a turned disc

The hole of the standard surface of genus `1` is centred at the origin, so its solid is symmetric
about the third axis: turning the meridian disc over the chord of the plane `x = 0` about this axis
sweeps the whole solid out, once.

## Main definitions

* `FarTopology.Rank.Base.rotate a`: the turn about the third axis by `a : Circle`.
* `FarTopology.Rank.Base.solidHomeomorph`: the product of the closed disc and the circle, mapped
  onto the solid by `(u, a) ↦ rotate a (discPoint 0 0 u)`.

## Main results

* `FarTopology.Rank.Base.solidHomeomorph_mem_standard_iff`: the surface is the product of the
  unit circle and the circle.
* `FarTopology.Rank.Base.rotate_discPoint_zero_lt_level`: small turns of the disc stay left of the
  cut.
-/

open Set Metric Topology
open Surface.StandardSolid

noncomputable section

namespace FarTopology.Rank.Base

/-- The turn about the third axis by the point `a` of the circle: the first two coordinates, read
as a complex number, are multiplied by `a`. -/
def rotate (a : Circle) (p : EuclideanSpace ℝ (Fin 3)) : (EuclideanSpace ℝ (Fin 3)) :=
  !₂[((a : ℂ) * ⟨p 0, p 1⟩).re, ((a : ℂ) * ⟨p 0, p 1⟩).im, p 2]

/-- The first coordinate of a turned point. -/
theorem rotate_zero (a : Circle) (p : EuclideanSpace ℝ (Fin 3)) :
    rotate a p 0 = ((a : ℂ) * ⟨p 0, p 1⟩).re := rfl

/-- The second coordinate of a turned point. -/
theorem rotate_one (a : Circle) (p : EuclideanSpace ℝ (Fin 3)) :
    rotate a p 1 = ((a : ℂ) * ⟨p 0, p 1⟩).im := rfl

/-- A turn keeps the third coordinate. -/
theorem rotate_two (a : Circle) (p : EuclideanSpace ℝ (Fin 3)) : rotate a p 2 = p 2 := rfl

/-- The turn is continuous in the angle and the point. -/
theorem continuous_rotate :
    Continuous fun x : Circle × EuclideanSpace ℝ (Fin 3) => rotate x.1 x.2 := by
  unfold rotate
  simp only [Complex.mul_re, Complex.mul_im]
  fun_prop

/-- The turn keeps the distance from the axis. -/
theorem rotate_sq_add_sq (a : Circle) (p : EuclideanSpace ℝ (Fin 3)) :
    rotate a p 0 ^ 2 + rotate a p 1 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  have h : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = Complex.normSq z := fun z => by
    rw [Complex.normSq_apply]; ring
  rw [rotate_zero, rotate_one, h, Complex.normSq_mul, Circle.normSq_coe, one_mul, ← h]

/-- In genus `1` the defect only depends on the height and the distance from the axis. -/
theorem defect_rotate (a : Circle) (p : EuclideanSpace ℝ (Fin 3)) :
    Surface.StandardModel.defect 1 (rotate a p) = Surface.StandardModel.defect 1 p := by
  have key : ∀ q : (EuclideanSpace ℝ (Fin 3)), Surface.StandardModel.defect 1 q =
      q 2 ^ 2 - (1 - (q 0 ^ 2 + q 1 ^ 2)) * (q 0 ^ 2 + q 1 ^ 2 - (1 / 3) ^ 2) := fun q => by
    simp [Surface.StandardModel.defect, Surface.StandardModel.profile, sub_sub]
  rw [key, key, rotate_sq_add_sq, rotate_two]

/-- Turns preserve the solid of genus `1`. -/
theorem rotate_mem_smoothHandlebody_iff (a : Circle) (p : EuclideanSpace ℝ (Fin 3)) :
    rotate a p ∈ Manifold3.smoothHandlebody 1 ↔ p ∈ Manifold3.smoothHandlebody 1 := by
  simp only [Manifold3.smoothHandlebody_eq, mem_ofPred_eq, defect_rotate]

/-- Turns preserve the standard torus. -/
theorem rotate_mem_standard_iff (a : Circle) (p : EuclideanSpace ℝ (Fin 3)) :
    rotate a p ∈ Surface.standard 1 ↔ p ∈ Surface.standard 1 := by
  rw [show Surface.standard 1 = {q | Surface.StandardModel.defect 1 q = 0} from
    Surface.StandardModel.carrier_eq_zeroSet 1]
  simp only [mem_ofPred_eq, defect_rotate]

/-- The hole in genus `1` is centred at `0`. -/
theorem holeCentre_one : Surface.holeCentre 1 0 = 0 := by simp [Surface.holeCentre]

/-- Zero lies within the width of the band. -/
theorem abs_zero_le_bandWidth : |(0 : ℝ)| ≤ bandWidth 1 := by
  rw [abs_zero]; exact (bandWidth_pos (0 : Fin 1)).le

/-- The horizontal part of a turned point of the disc. -/
theorem rotate_discPoint_horizontal (a : Circle) (u : ℂ) :
    (⟨rotate a (discPoint (0 : Fin 1) 0 u) 0, rotate a (discPoint (0 : Fin 1) 0 u) 1⟩ : ℂ) =
      (a : ℂ) * (Complex.I * discY (0 : Fin 1) 0 u.re) := by
  rw [rotate_zero, rotate_one, discPoint_zero, discPoint_one, holeCentre_one]
  simp [Complex.ext_iff]

/-- A turned point of the disc is in the solid. -/
theorem rotate_discPoint_mem (a : Circle) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    rotate a (discPoint (0 : Fin 1) 0 u) ∈ Manifold3.smoothHandlebody 1 :=
  (rotate_mem_smoothHandlebody_iff a _).2 (discPoint_mem 0 abs_zero_le_bandWidth hu)

/-- Different points of the disc and the circle give different turned points. -/
theorem injective_rotate_discPoint :
    Function.Injective fun x : closedBall (0 : ℂ) 1 × Circle =>
      rotate x.2 (discPoint (0 : Fin 1) 0 x.1) := by
  rintro ⟨⟨u, hu⟩, a⟩ ⟨⟨u', hu'⟩, a'⟩ e
  simp only at e
  rw [mem_closedBall_zero_iff] at hu hu'
  have hpos : ∀ v : ℂ, ‖v‖ ≤ 1 → 0 < discY (0 : Fin 1) 0 v.re := fun v hv =>
    (chord_ends (0 : Fin 1) abs_zero_le_bandWidth).1.trans_le (chordBottom_le_discY 0
      abs_zero_le_bandWidth (abs_le.1 ((Complex.abs_re_le_norm v).trans hv)).1)
  have h := (rotate_discPoint_horizontal a u).symm.trans
    ((congrArg (fun q : EuclideanSpace ℝ (Fin 3) => (⟨q 0, q 1⟩ : ℂ)) e).trans
      (rotate_discPoint_horizontal a' u'))
  have hY : discY (0 : Fin 1) 0 u.re = discY (0 : Fin 1) 0 u'.re := by
    simpa [Circle.norm_coe, abs_of_pos (hpos u hu), abs_of_pos (hpos u' hu')] using congrArg norm h
  have hd : discPoint (0 : Fin 1) 0 u = discPoint (0 : Fin 1) 0 u' := by
    ext i
    fin_cases i
    · rfl
    · exact hY
    · exact ((rotate_two a _).symm.trans (congrArg
        (fun q : EuclideanSpace ℝ (Fin 3) => q 2) e)).trans
        (rotate_two a' _)
  have hu'' : u = u' := by
    have := congrArg (discCoord (0 : Fin 1)) hd
    rw [discCoord_discPoint 0 abs_zero_le_bandWidth hu,
      discCoord_discPoint 0 abs_zero_le_bandWidth hu'] at this
    exact congrArg Prod.fst this
  rw [hY] at h
  exact Prod.ext (Subtype.ext hu'') (Subtype.ext
    (mul_right_cancel₀ (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.2 (hpos u' hu').ne')) h))

/-- Every point of the solid is a turned point of the disc. -/
theorem exists_rotate_discPoint_eq {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ Manifold3.smoothHandlebody 1) :
    ∃ x : closedBall (0 : ℂ) 1 × Circle, rotate x.2 (discPoint (0 : Fin 1) 0 x.1) = q := by
  set ρ : ℝ := ‖(⟨q 0, q 1⟩ : ℂ)‖ with hρ
  have hρ2 : ρ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
    rw [hρ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hρ0 : 0 < ρ := by
    have h := hq
    rw [Manifold3.smoothHandlebody_eq] at h
    obtain ⟨-, hh⟩ := Surface.StandardModel.profile_nonneg_iff.1
      ((sq_nonneg _).trans (sub_nonpos.1 h))
    have h0 := hh 0
    simp [Surface.StandardModel.hole] at h0
    nlinarith [norm_nonneg (⟨q 0, q 1⟩ : ℂ)]
  let a : Circle := ⟨(⟨q 0, q 1⟩ : ℂ) / (Complex.I * ρ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ0.le, div_self hρ0.ne'])⟩
  have e : rotate a (!₂[0, ρ, q 2] : EuclideanSpace ℝ (Fin 3)) = q := by
    have h : (a : ℂ) * ⟨(0 : ℝ), ρ⟩ = ⟨q 0, q 1⟩ := by
      rw [show (⟨(0 : ℝ), ρ⟩ : ℂ) = Complex.I * ρ by simp [Complex.ext_iff]]
      exact div_mul_cancel₀ _ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hρ0.ne'))
    ext i
    fin_cases i
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
    · rfl
  have hq' : (!₂[0, ρ, q 2] : EuclideanSpace ℝ (Fin 3)) ∈ Manifold3.smoothHandlebody 1 := by
    rwa [← rotate_mem_smoothHandlebody_iff a, e]
  obtain ⟨-, hu, he⟩ := discCoord_spec (0 : Fin 1) hq'
    (by simp [holeCentre_one, (bandWidth_pos (0 : Fin 1)).le]) hρ0.le
  refine ⟨(⟨_, mem_closedBall_zero_iff.2 hu⟩, a), ?_⟩
  have hw : (discCoord (0 : Fin 1) (!₂[0, ρ, q 2] : EuclideanSpace ℝ (Fin 3))).2 = 0 := by
    simp [discCoord, holeCentre_one]
  rw [hw] at he
  show rotate a (discPoint 0 0 _) = q
  rw [he, e]

/-- **The solid torus is the product of the disc and the circle**, by turning the meridian disc. -/
def solidHomeomorph : closedBall (0 : ℂ) 1 × Circle ≃ₜ Manifold3.smoothHandlebody 1 :=
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let f : closedBall (0 : ℂ) 1 × Circle → Manifold3.smoothHandlebody 1 := fun x =>
    ⟨rotate x.2 (discPoint (0 : Fin 1) 0 x.1),
      rotate_discPoint_mem x.2 (mem_closedBall_zero_iff.1 x.1.2)⟩
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f
    ⟨fun _ _ e => injective_rotate_discPoint (congrArg Subtype.val e),
      fun q => (exists_rotate_discPoint_eq q.2).imp fun _ e => Subtype.ext e⟩)
    ((continuous_rotate.comp (f := fun x : closedBall (0 : ℂ) 1 × Circle =>
      (x.2, discPoint (0 : Fin 1) 0 x.1)) (continuous_snd.prodMk
        ((continuous_discPoint 0).comp (by fun_prop :
          Continuous fun x : closedBall (0 : ℂ) 1 × Circle => ((x.1 : ℂ), (0 : ℝ)))))).subtype_mk _)

/-- The homeomorphism turns the point of the disc. -/
theorem coe_solidHomeomorph (x : closedBall (0 : ℂ) 1 × Circle) :
    (solidHomeomorph x : EuclideanSpace ℝ (Fin 3)) = rotate x.2 (discPoint (0 : Fin 1) 0 x.1) := rfl

/-- The surface corresponds to the torus over the unit circle. -/
theorem solidHomeomorph_mem_standard_iff (x : closedBall (0 : ℂ) 1 × Circle) :
    (solidHomeomorph x : EuclideanSpace ℝ (Fin 3)) ∈ Surface.standard 1 ↔ ‖(x.1 : ℂ)‖ = 1 := by
  rw [coe_solidHomeomorph, rotate_mem_standard_iff]
  exact discPoint_mem_standard_iff 0 abs_zero_le_bandWidth (mem_closedBall_zero_iff.1 x.1.2)

/-- A small turn of the disc stays to the left of the cut of the surface. -/
theorem rotate_discPoint_zero_lt_level {w : ℝ} (hw : |w| ≤ 1 / 4) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    rotate (Circle.exp w) (discPoint (0 : Fin 1) 0 u) 0 < Surface.StandardCut.level 1 := by
  have hlev := Surface.StandardCut.centre_add_radius_lt_level (0 : Fin 1)
  norm_num at hlev
  obtain ⟨hb, -, -, hh⟩ := chord_ends (0 : Fin 1) abs_zero_le_bandWidth
  have hre := abs_le.1 ((Complex.abs_re_le_norm u).trans hu)
  have hY0 := chordBottom_le_discY (0 : Fin 1) abs_zero_le_bandWidth hre.1
  have hY1 : discY (0 : Fin 1) 0 u.re ≤ 1 := by
    have ht : chordTop (0 : Fin 1) 0 ≤ 1 := Real.sqrt_le_one.2 (by simp [holeCentre_one])
    unfold discY chordMid chordHalf at *
    nlinarith
  have hx : rotate (Circle.exp w) (discPoint (0 : Fin 1) 0 u) 0 =
      -(Real.sin w * discY (0 : Fin 1) 0 u.re) := by
    refine (congrArg Complex.re (rotate_discPoint_horizontal (Circle.exp w) u)).trans ?_
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rw [hx]
  have hs : |Real.sin w| ≤ 1 / 4 := Real.abs_sin_le_abs.trans hw
  rw [abs_le] at hs
  nlinarith

/-- The turned meridians lie on the cut surface. -/
theorem rotate_meridianPoint_mem (t : ℝ) {w : ℝ} (hw : |w| ≤ 1 / 4) :
    rotate (Circle.exp w) (meridianPoint (0 : Fin 1) t 0) ∈ Surface.StandardCut.carrier 1 :=
  ⟨(rotate_mem_standard_iff _ _).2 ((discPoint_mem_standard_iff 0 abs_zero_le_bandWidth
    (Circle.norm_coe _).le).2 (Circle.norm_coe _)),
    (rotate_discPoint_zero_lt_level hw (Circle.norm_coe _).le).le⟩

end FarTopology.Rank.Base

end
