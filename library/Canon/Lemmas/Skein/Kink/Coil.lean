/-
Closed curves with a transverse field: from the circle with a turning field to a curl.
-/
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Knot.StandardCurves

/-!
# From the circle with a turning field to a curl

A thin band along a closed curve `c` in the direction of a field `v` which is nowhere tangent
sweeps out the ribbon `Skein.Kink.curveRibbon c v w`; a deformation of the curve and of the
field through such pairs gives an isotopy of the framed knots which the ribbons are
(`Skein.Kink.exists_pos_forall_isotopic_curveRibbon`).

This file also gives three explicit deformations, which together join the horizontal circle of
radius `2` with the field turning once about it to a curl around the third axis with the
horizontal field pointing to the axis:

* `Skein.Kink.coilCurve`, `Skein.Kink.turnField`: the circle is pushed along the tori around it
  to the curve `θ ↦ (2 e^{iθ} - 8 e^{2iθ}, 16 sin θ)`, which goes twice around the third axis;
  the field `cos θ e_ρ - sin θ e_z` is normal to these tori and stays transverse;
* `Skein.Kink.switchField`: on the last curve the field is turned to the horizontal field
  pointing to the third axis;
* `Skein.Kink.straightCurve`, `Skein.Kink.straightField`: the curve is moved, at fixed heights,
  to the curve at distance `8 - 2 cos θ` from the third axis and polar angle `2θ + π`, the field
  pointing to the axis throughout.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.Kink

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The ribbon of half-width `w` along the curve `c` in the direction of the field `v`: the
points `c θ + a • v θ` with `|a| ≤ w`. -/
def curveRibbon (c v : ℝ → F) (w : ℝ) : Set F :=
  {x | ∃ θ a : ℝ, |a| ≤ w ∧ c θ + a • v θ = x}

/-- The band of half-width `w > 0` along one curve with a field sweeps out the ribbon. -/
theorem bandSet_curveBand_eq_curveRibbon (c v : ℝ → F) {w : ℝ} (hw : 0 < w) :
    bandSet (curveBand (fun _ : Fin 1 => c) (fun _ => v) w) = curveRibbon c v w := by
  rw [bandSet_curveBand _ _ hw]
  ext x
  constructor
  · rintro ⟨-, θ, a, ha, rfl⟩
    exact ⟨θ, a, ha, rfl⟩
  · rintro ⟨θ, a, ha, rfl⟩
    exact ⟨0, θ, a, ha, rfl⟩

/-- The ribbon does not change when the field is replaced by its opposite. -/
theorem curveRibbon_neg (c v : ℝ → F) (w : ℝ) :
    curveRibbon c (fun θ => -v θ) w = curveRibbon c v w := by
  ext x
  constructor
  · rintro ⟨θ, a, ha, rfl⟩
    exact ⟨θ, -a, by rwa [abs_neg], by simp⟩
  · rintro ⟨θ, a, ha, rfl⟩
    exact ⟨θ, -a, by rwa [abs_neg], by simp⟩

/-- **Deforming a closed curve with a transverse field.**  Let `C u`, `V u` be a closed curve
and a field of period `2π` depending smoothly on a parameter `u`, such that for every
`u ∈ [0, 1]` the curve is injective modulo the period and the field is nowhere tangent.  Then for
every small enough `w > 0` the bands of half-width `w` at `u = 0` and at `u = 1` are embedded
annuli, and framed links which are the ribbons of half-width `w` at `u = 0` and at `u = 1` are
isotopic. -/
theorem exists_pos_forall_isotopic_curveRibbon {C V : ℝ → ℝ → F}
    (hC : ContDiff ℝ ∞ fun p : ℝ × ℝ => C p.1 p.2)
    (hV : ContDiff ℝ ∞ fun p : ℝ × ℝ => V p.1 p.2)
    (hCp : ∀ u, Function.Periodic (C u) (2 * π)) (hVp : ∀ u, Function.Periodic (V u) (2 * π))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, C u s = C u t → ∃ k : ℤ, s - t = k * (2 * π))
    (hind : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, LinearIndependent ℝ ![deriv (C u) t, V u t]) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      IsBandFamily 𝓘(ℝ, F) (curveBand (fun _ : Fin 1 => C 0) (fun _ => V 0) w) ∧
      IsBandFamily 𝓘(ℝ, F) (curveBand (fun _ : Fin 1 => C 1) (fun _ => V 1) w) ∧
      ∀ K K' : FramedLink 𝓘(ℝ, F) F, (K : Set F) = curveRibbon (C 0) (V 0) w →
        (K' : Set F) = curveRibbon (C 1) (V 1) w → K.IsotopicB K' := by
  have hC1 : ∀ _ : Fin 1, ContDiff ℝ ∞ fun p : ℝ × ℝ => C p.1 p.2 := fun _ => hC
  have hV1 : ∀ _ : Fin 1, ContDiff ℝ ∞ fun p : ℝ × ℝ => V p.1 p.2 := fun _ => hV
  obtain ⟨ε, hε, hband⟩ := NormalBand.exists_pos_band_family
    (c := fun u (_ : Fin 1) => C u) (v := fun u (_ : Fin 1) => V u) Real.two_pi_pos
    (fun i => (hC1 i).of_le (by exact_mod_cast le_top))
    (fun i => (hV1 i).of_le (by exact_mod_cast le_top)) (fun u _ => hCp u) (fun u _ => hVp u)
    (fun u hu i j s t h => ⟨Subsingleton.elim i j, hinj u hu s t h⟩) (fun u hu _ t => hind u hu t)
  have hCu : ∀ u, ContDiff ℝ ∞ (C u) := fun u => hC.comp (contDiff_const.prodMk contDiff_id)
  have hVu : ∀ u, ContDiff ℝ ∞ (V u) := fun u => hV.comp (contDiff_const.prodMk contDiff_id)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨ε, hε, fun w hw hwε => ⟨?_, ?_, fun K K' hK hK' => ?_⟩⟩
  · exact isBandFamily_curveBand (fun _ => hCu 0) (fun _ => hVu 0) (fun _ => hCp 0)
      (fun _ => hVp 0) hw hwε (hband 0 h0).1 (hband 0 h0).2
  · exact isBandFamily_curveBand (fun _ => hCu 1) (fun _ => hVu 1) (fun _ => hCp 1)
      (fun _ => hVp 1) hw hwε (hband 1 h1).1 (hband 1 h1).2
  · exact (FramedLink.bandIsotopic_curveBand_family (C := fun u (_ : Fin 1) => C u)
      (V := fun u (_ : Fin 1) => V u) hC1 hV1 (fun u _ => hCp u) (fun u _ => hVp u) hw hwε hband
      (hK.trans (bandSet_curveBand_eq_curveRibbon (C 0) (V 0) hw).symm)
      (hK'.trans (bandSet_curveBand_eq_curveRibbon (C 1) (V 1) hw).symm)).isotopic

/-! ### The torus family -/

/-- The curve of the torus family: for `u = 0` the circle of radius `2` in the plane of the
first two coordinates, for `u > 0` a closed curve on the torus of tube radius `16 u` around this
circle which goes once around the torus in both directions, translated by `(-8 u, 0, 0)`.  In
complex notation its first two coordinates are `2 e^{iθ} - 8 u e^{2iθ}` and its height is
`16 u sin θ`. -/
def coilCurve (u θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * cos θ - 8 * u * cos (2 * θ), 2 * sin θ - 8 * u * sin (2 * θ), 16 * u * sin θ]

/-- The field along the curves of the torus family: at the parameter `θ` it is the unit vector
`cos θ e_ρ - sin θ e_z`, where `e_ρ = (cos θ, sin θ, 0)`; it makes one full turn about the circle
of radius `2` when the circle is run through once. -/
def turnField (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos θ * cos θ, cos θ * sin θ, -sin θ]

/-- The curves of the torus family depend smoothly on both parameters. -/
theorem contDiff_coilCurve : ContDiff ℝ ∞ fun p : ℝ × ℝ => coilCurve p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * cos p.2 - 8 * p.1 * cos (2 * p.2)
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * sin p.2 - 8 * p.1 * sin (2 * p.2)
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => 16 * p.1 * sin p.2
    fun_prop

/-- The field of the torus family is smooth. -/
theorem contDiff_turnField : ContDiff ℝ ∞ turnField := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun θ : ℝ => cos θ * cos θ
    fun_prop
  · show ContDiff ℝ ∞ fun θ : ℝ => cos θ * sin θ
    fun_prop
  · show ContDiff ℝ ∞ fun θ : ℝ => -sin θ
    fun_prop

/-- The curves of the torus family have period `2π`. -/
theorem coilCurve_periodic (u : ℝ) : Function.Periodic (coilCurve u) (2 * π) := by
  intro θ
  have h : 2 * (θ + 2 * π) = 2 * θ + 2 * π + 2 * π := by ring
  simp only [coilCurve, h, cos_add_two_pi, sin_add_two_pi]

/-- The field of the torus family has period `2π`. -/
theorem turnField_periodic : Function.Periodic turnField (2 * π) := by
  intro θ
  simp only [turnField, cos_add_two_pi, sin_add_two_pi]

/-- The velocity of a curve of the torus family. -/
theorem hasDerivAt_coilCurve (u θ : ℝ) :
    HasDerivAt (coilCurve u)
      (!₂[-(2 * sin θ) + 16 * u * sin (2 * θ), 2 * cos θ - 16 * u * cos (2 * θ),
        16 * u * cos θ] : EuclideanSpace ℝ (Fin 3)) θ := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · show HasDerivAt (fun s : ℝ => 2 * cos s - 8 * u * cos (2 * s))
      (-(2 * sin θ) + 16 * u * sin (2 * θ)) θ
    exact (((hasDerivAt_cos θ).const_mul 2).sub
      ((Knot.hasDerivAt_cos_mul 2 θ).const_mul (8 * u))).congr_deriv (by ring)
  · show HasDerivAt (fun s : ℝ => 2 * sin s - 8 * u * sin (2 * s))
      (2 * cos θ - 16 * u * cos (2 * θ)) θ
    exact (((hasDerivAt_sin θ).const_mul 2).sub
      ((Knot.hasDerivAt_sin_mul 2 θ).const_mul (8 * u))).congr_deriv (by ring)
  · have h := (hasDerivAt_sin θ).const_mul (16 * u)
    exact h

/-- The curves of the torus family are injective modulo `2π`. -/
theorem coilCurve_injective {u : ℝ} (hu : 0 ≤ u) {s t : ℝ} (h : coilCurve u s = coilCurve u t) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  have e0 := congrFun (congrArg WithLp.ofLp h) 0
  have e1 := congrFun (congrArg WithLp.ofLp h) 1
  have e2 := congrFun (congrArg WithLp.ofLp h) 2
  simp only [coilCurve, cos_two_mul, sin_two_mul] at e0 e1 e2
  simp at e0 e1 e2
  have hs := sin_sq_add_cos_sq s
  have ht := sin_sq_add_cos_sq t
  rcases hu.eq_or_lt with rfl | hu
  · exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) (by linarith)
  have hsin : sin s = sin t := by
    rcases e2 with h | h
    · exact h
    · linarith
  have hcos : cos s = cos t := by
    by_contra hne
    have h1 : sin s * (cos s - cos t) = 0 := by
      have : 16 * u * (sin s * (cos s - cos t)) = 0 := by
        rw [← hsin] at e1
        linear_combination -e1
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    have hs0 : sin s = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd (sub_eq_zero.1 h) hne
    have hsum : cos s + cos t = 0 := by
      have h2 : (cos s - cos t) * (cos s + cos t) = 0 := by
        rw [← hsin] at ht
        nlinarith
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd (sub_eq_zero.1 h) hne
      · exact h
    have : cos s - cos t = 0 := by
      have hct : cos t = -cos s := by linarith
      rw [hct] at e0
      nlinarith
    exact hne (sub_eq_zero.1 this)
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq hcos hsin

/-- The field of the torus family is nowhere tangent to the curves of the family. -/
theorem linearIndependent_coilCurve (u θ : ℝ) :
    LinearIndependent ℝ ![deriv (coilCurve u) θ, turnField θ] := by
  rw [(hasDerivAt_coilCurve u θ).deriv]
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  have e0 := congrFun (congrArg WithLp.ofLp h) 0
  have e1 := congrFun (congrArg WithLp.ofLp h) 1
  have e2 := congrFun (congrArg WithLp.ofLp h) 2
  simp only [turnField, cos_two_mul, sin_two_mul] at e0 e1 e2
  simp at e0 e1 e2
  have hsc := sin_sq_add_cos_sq θ
  have hb : b = 0 := by
    linear_combination cos θ ^ 2 * e0 + cos θ * sin θ * e1 - sin θ * e2 -
      b * (1 + cos θ ^ 2) * hsc
  subst hb
  refine ⟨?_, rfl⟩
  have : 2 * a = 0 := by
    linear_combination (-sin θ) * e0 + cos θ * e1 + e2 - a * (2 - 32 * u * cos θ) * hsc
  linarith

/-! ### Turning the field to the radial direction -/

/-- The field along the last curve of the torus family which is turned from the field of the
torus family, for `β = 0`, to the horizontal field pointing to the third axis, for `β = 1`. -/
def switchField (β θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 - β) * (cos θ * cos θ) - β * (2 * cos θ - 8 * cos (2 * θ)),
    (1 - β) * (cos θ * sin θ) - β * (2 * sin θ - 8 * sin (2 * θ)), -((1 - β) * sin θ)]

/-- The field which is turned to the radial direction depends smoothly on both parameters. -/
theorem contDiff_switchField : ContDiff ℝ ∞ fun p : ℝ × ℝ => switchField p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (1 - p.1) * (cos p.2 * cos p.2) - p.1 * (2 * cos p.2 - 8 * cos (2 * p.2))
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (1 - p.1) * (cos p.2 * sin p.2) - p.1 * (2 * sin p.2 - 8 * sin (2 * p.2))
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => -((1 - p.1) * sin p.2)
    fun_prop

/-- The field which is turned to the radial direction has period `2π`. -/
theorem switchField_periodic (β : ℝ) : Function.Periodic (switchField β) (2 * π) := by
  intro θ
  have h : 2 * (θ + 2 * π) = 2 * θ + 2 * π + 2 * π := by ring
  simp only [switchField, h, cos_add_two_pi, sin_add_two_pi]

/-- The field which is turned to the radial direction starts at the field of the torus family. -/
theorem switchField_zero : switchField 0 = turnField := by
  funext θ
  ext i
  fin_cases i <;> simp [switchField, turnField]

/-- The field which is turned to the radial direction is nowhere tangent to the last curve of
the torus family. -/
theorem linearIndependent_switchField {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    LinearIndependent ℝ ![deriv (coilCurve 1) θ, switchField β θ] := by
  rw [(hasDerivAt_coilCurve 1 θ).deriv]
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  have e0 := congrFun (congrArg WithLp.ofLp h) 0
  have e1 := congrFun (congrArg WithLp.ofLp h) 1
  have e2 := congrFun (congrArg WithLp.ofLp h) 2
  simp only [switchField, cos_two_mul, sin_two_mul] at e0 e1 e2
  simp at e0 e1 e2
  have hsc := sin_sq_add_cos_sq θ
  have hc1 := cos_le_one θ
  have ha' : a * (132 - 48 * cos θ + 128 * cos θ ^ 2) = 0 := by
    linear_combination (2 * cos θ - 8 * (2 * cos θ ^ 2 - 1)) * e1 -
      (2 * sin θ - 16 * sin θ * cos θ) * e0 + 8 * cos θ * e2 -
      a * (4 - 96 * cos θ + 512 * cos θ ^ 2) * hsc
  have ha : a = 0 := by
    rcases mul_eq_zero.1 ha' with h | h
    · exact h
    · nlinarith [sq_nonneg (cos θ - 3 / 16)]
  subst ha
  refine ⟨rfl, ?_⟩
  by_contra hb
  have v0 : (1 - β) * (cos θ * cos θ) - β * (2 * cos θ - 8 * (2 * cos θ ^ 2 - 1)) = 0 := by
    have : b * ((1 - β) * (cos θ * cos θ) - β * (2 * cos θ - 8 * (2 * cos θ ^ 2 - 1))) = 0 := by
      linear_combination e0
    exact (mul_eq_zero.1 this).resolve_left hb
  have v1 : (1 - β) * (cos θ * sin θ) - β * (2 * sin θ - 8 * (2 * sin θ * cos θ)) = 0 := by
    have : b * ((1 - β) * (cos θ * sin θ) - β * (2 * sin θ - 8 * (2 * sin θ * cos θ))) = 0 := by
      linear_combination e1
    exact (mul_eq_zero.1 this).resolve_left hb
  have v2 : (1 - β) * sin θ = 0 := by
    have : b * ((1 - β) * sin θ) = 0 := by linear_combination -e2
    exact (mul_eq_zero.1 this).resolve_left hb
  rcases mul_eq_zero.1 v2 with h | h
  · have hβ1 : β = 1 := by linarith
    subst hβ1
    have : 68 - 32 * cos θ = 0 := by
      linear_combination (-(2 * cos θ - 8 * (2 * cos θ ^ 2 - 1))) * v0 +
        (-(2 * sin θ - 8 * (2 * sin θ * cos θ))) * v1 - (16 * cos θ - 2) ^ 2 * hsc
    linarith
  · have hc2 : cos θ ^ 2 = 1 := by
      rw [h] at hsc
      linarith
    have : (1 - β) + β * (8 - 2 * cos θ) = 0 := by
      linear_combination v0 + (-(1 - β) - 16 * β) * hc2
    nlinarith [hβ.1, hβ.2]

/-! ### Straightening the polar angle -/

/-- The curves which join the last curve of the torus family, for `ν = 0`, to the curve with
the same heights whose polar angle about the third axis is `2θ + π` and whose distance from this
axis is `8 - 2 cos θ`, for `ν = 1`.  In complex notation the first two coordinates are
`-e^{2iθ} (8 - 2 cos θ + 2 (1 - ν) i sin θ)`. -/
def straightCurve (ν θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-((8 - 2 * cos θ) * cos (2 * θ) - 2 * (1 - ν) * sin θ * sin (2 * θ)),
    -((8 - 2 * cos θ) * sin (2 * θ) + 2 * (1 - ν) * sin θ * cos (2 * θ)), 16 * sin θ]

/-- The horizontal field along the curves `Skein.Kink.straightCurve ν` which points to the third
axis: the opposite of the horizontal part of the position. -/
def straightField (ν θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(8 - 2 * cos θ) * cos (2 * θ) - 2 * (1 - ν) * sin θ * sin (2 * θ),
    (8 - 2 * cos θ) * sin (2 * θ) + 2 * (1 - ν) * sin θ * cos (2 * θ), 0]

/-- The straightening curves depend smoothly on both parameters. -/
theorem contDiff_straightCurve : ContDiff ℝ ∞ fun p : ℝ × ℝ => straightCurve p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      -((8 - 2 * cos p.2) * cos (2 * p.2) - 2 * (1 - p.1) * sin p.2 * sin (2 * p.2))
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      -((8 - 2 * cos p.2) * sin (2 * p.2) + 2 * (1 - p.1) * sin p.2 * cos (2 * p.2))
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => 16 * sin p.2
    fun_prop

/-- The radial fields along the straightening curves depend smoothly on both parameters. -/
theorem contDiff_straightField : ContDiff ℝ ∞ fun p : ℝ × ℝ => straightField p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (8 - 2 * cos p.2) * cos (2 * p.2) - 2 * (1 - p.1) * sin p.2 * sin (2 * p.2)
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (8 - 2 * cos p.2) * sin (2 * p.2) + 2 * (1 - p.1) * sin p.2 * cos (2 * p.2)
    fun_prop
  · show ContDiff ℝ ∞ fun _ : ℝ × ℝ => (0 : ℝ)
    fun_prop

/-- The straightening curves have period `2π`. -/
theorem straightCurve_periodic (ν : ℝ) : Function.Periodic (straightCurve ν) (2 * π) := by
  intro θ
  have h : 2 * (θ + 2 * π) = 2 * θ + 2 * π + 2 * π := by ring
  simp only [straightCurve, h, cos_add_two_pi, sin_add_two_pi]

/-- The radial fields along the straightening curves have period `2π`. -/
theorem straightField_periodic (ν : ℝ) : Function.Periodic (straightField ν) (2 * π) := by
  intro θ
  have h : 2 * (θ + 2 * π) = 2 * θ + 2 * π + 2 * π := by ring
  simp only [straightField, h, cos_add_two_pi, sin_add_two_pi]

/-- The straightening curves start at the last curve of the torus family. -/
theorem straightCurve_zero : straightCurve 0 = coilCurve 1 := by
  funext θ
  have hsc := sin_sq_add_cos_sq θ
  ext i
  fin_cases i
  · simp only [straightCurve, coilCurve, cos_two_mul, sin_two_mul]
    simp
    linear_combination (4 * cos θ) * hsc
  · simp only [straightCurve, coilCurve, cos_two_mul, sin_two_mul]
    simp
    ring
  · simp [straightCurve, coilCurve]

/-- The radial fields start at the end of the field which is turned to the radial direction. -/
theorem straightField_zero : straightField 0 = switchField 1 := by
  funext θ
  have hsc := sin_sq_add_cos_sq θ
  ext i
  fin_cases i
  · simp only [straightField, switchField, cos_two_mul, sin_two_mul]
    simp
    linear_combination (-(4 * cos θ)) * hsc
  · simp only [straightField, switchField, cos_two_mul, sin_two_mul]
    simp
    ring
  · simp [straightField, switchField]

/-- The velocity of a straightening curve. -/
theorem hasDerivAt_straightCurve (ν θ : ℝ) :
    HasDerivAt (straightCurve ν)
      (!₂[-(2 * sin θ * cos (2 * θ) - 2 * (8 - 2 * cos θ) * sin (2 * θ)) +
          2 * (1 - ν) * (cos θ * sin (2 * θ) + 2 * sin θ * cos (2 * θ)),
        -(2 * sin θ * sin (2 * θ) + 2 * (8 - 2 * cos θ) * cos (2 * θ)) -
          2 * (1 - ν) * (cos θ * cos (2 * θ) - 2 * sin θ * sin (2 * θ)),
        16 * cos θ] : EuclideanSpace ℝ (Fin 3)) θ := by
  have hc := hasDerivAt_cos θ
  have hs := hasDerivAt_sin θ
  have hc2 := Knot.hasDerivAt_cos_mul 2 θ
  have hs2 := Knot.hasDerivAt_sin_mul 2 θ
  have h1 : HasDerivAt (fun t : ℝ => 8 - 2 * cos t) (-(2 * -sin θ)) θ :=
    (hc.const_mul 2).const_sub 8
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · show HasDerivAt (fun t : ℝ =>
        -((8 - 2 * cos t) * cos (2 * t) - 2 * (1 - ν) * sin t * sin (2 * t)))
      (-(2 * sin θ * cos (2 * θ) - 2 * (8 - 2 * cos θ) * sin (2 * θ)) +
          2 * (1 - ν) * (cos θ * sin (2 * θ) + 2 * sin θ * cos (2 * θ))) θ
    exact (((h1.mul hc2).sub ((hs.const_mul (2 * (1 - ν))).mul hs2)).neg).congr_deriv (by ring)
  · show HasDerivAt (fun t : ℝ =>
        -((8 - 2 * cos t) * sin (2 * t) + 2 * (1 - ν) * sin t * cos (2 * t)))
      (-(2 * sin θ * sin (2 * θ) + 2 * (8 - 2 * cos θ) * cos (2 * θ)) -
          2 * (1 - ν) * (cos θ * cos (2 * θ) - 2 * sin θ * sin (2 * θ))) θ
    exact (((h1.mul hs2).add ((hs.const_mul (2 * (1 - ν))).mul hc2)).neg).congr_deriv (by ring)
  · exact hs.const_mul 16

/-- The square of the distance of a point of a straightening curve from the third axis. -/
theorem straightField_sq (ν θ : ℝ) :
    ((8 - 2 * cos θ) * cos (2 * θ) - 2 * (1 - ν) * sin θ * sin (2 * θ)) ^ 2 +
      ((8 - 2 * cos θ) * sin (2 * θ) + 2 * (1 - ν) * sin θ * cos (2 * θ)) ^ 2 =
      (8 - 2 * cos θ) ^ 2 + (2 * (1 - ν) * sin θ) ^ 2 := by
  linear_combination ((8 - 2 * cos θ) ^ 2 + (2 * (1 - ν) * sin θ) ^ 2) * cos_sq_add_sin_sq (2 * θ)

/-- The straightening curves are injective modulo `2π`. -/
theorem straightCurve_injective (ν : ℝ) {s t : ℝ} (h : straightCurve ν s = straightCurve ν t) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  have e0 := congrFun (congrArg WithLp.ofLp h) 0
  have e1 := congrFun (congrArg WithLp.ofLp h) 1
  have e2 := congrFun (congrArg WithLp.ofLp h) 2
  simp [straightCurve] at e0 e1 e2
  have hsin : sin s = sin t := e2
  have hsq := straightField_sq ν s
  have htq := straightField_sq ν t
  have h2 : (cos s - cos t) * (16 - 2 * cos s - 2 * cos t) = 0 := by
    linear_combination (1 / 2 : ℝ) * hsq - (1 / 2 : ℝ) * htq +
      (1 / 2 : ℝ) * ((8 - 2 * cos s) * cos (2 * s) - 2 * (1 - ν) * sin s * sin (2 * s) +
        ((8 - 2 * cos t) * cos (2 * t) - 2 * (1 - ν) * sin t * sin (2 * t))) * e0 +
      (1 / 2 : ℝ) * ((8 - 2 * cos s) * sin (2 * s) + 2 * (1 - ν) * sin s * cos (2 * s) +
        ((8 - 2 * cos t) * sin (2 * t) + 2 * (1 - ν) * sin t * cos (2 * t))) * e1 +
      (1 / 2 : ℝ) * (2 * (1 - ν)) ^ 2 * (sin s + sin t) * hsin
  have hcos : cos s = cos t := by
    rcases mul_eq_zero.1 h2 with h | h
    · linarith
    · linarith [cos_le_one s, cos_le_one t]
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq hcos hsin

/-- The radial field is nowhere tangent to the straightening curves. -/
theorem linearIndependent_straightCurve (ν θ : ℝ) :
    LinearIndependent ℝ ![deriv (straightCurve ν) θ, straightField ν θ] := by
  rw [(hasDerivAt_straightCurve ν θ).deriv]
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  have e0 := congrFun (congrArg WithLp.ofLp h) 0
  have e1 := congrFun (congrArg WithLp.ofLp h) 1
  have e2 := congrFun (congrArg WithLp.ofLp h) 2
  simp [straightField] at e0 e1 e2
  have hsc := sin_sq_add_cos_sq θ
  have ha : a = 0 := by
    rcases e2 with h | h
    · exact h
    · have hC2 : cos (2 * θ) = -1 := by rw [cos_two_mul, h]; ring
      have hS2 : sin (2 * θ) = 0 := by rw [sin_two_mul, h]; ring
      have hs2 : sin θ ^ 2 = 1 := by rw [h] at hsc; linarith
      rw [h, hC2, hS2] at e0 e1
      have : a * (128 - 4 * (1 - ν) + 8 * (1 - ν) ^ 2) = 0 := by
        linear_combination 8 * e1 - 2 * (1 - ν) * sin θ * e0 +
          a * (4 * (1 - ν) - 8 * (1 - ν) ^ 2) * hs2
      rcases mul_eq_zero.1 this with h' | h'
      · exact h'
      · nlinarith [sq_nonneg ((1 - ν) - 1 / 4)]
  subst ha
  refine ⟨rfl, ?_⟩
  have hq := straightField_sq ν θ
  have : b ^ 2 * ((8 - 2 * cos θ) ^ 2 + (2 * (1 - ν) * sin θ) ^ 2) = 0 := by
    rw [← hq]
    have e0' : b * ((8 - 2 * cos θ) * cos (2 * θ) - 2 * (1 - ν) * sin θ * sin (2 * θ)) = 0 := by
      linear_combination e0
    have e1' : b * ((8 - 2 * cos θ) * sin (2 * θ) + 2 * (1 - ν) * sin θ * cos (2 * θ)) = 0 := by
      linear_combination e1
    linear_combination
      (b * ((8 - 2 * cos θ) * cos (2 * θ) - 2 * (1 - ν) * sin θ * sin (2 * θ))) * e0' +
      (b * ((8 - 2 * cos θ) * sin (2 * θ) + 2 * (1 - ν) * sin θ * cos (2 * θ))) * e1'
  have hpos : 0 < (8 - 2 * cos θ) ^ 2 + (2 * (1 - ν) * sin θ) ^ 2 := by
    have := cos_le_one θ
    nlinarith [sq_nonneg (2 * (1 - ν) * sin θ)]
  rcases mul_eq_zero.1 this with h | h
  · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
  · linarith

end Skein.Kink
