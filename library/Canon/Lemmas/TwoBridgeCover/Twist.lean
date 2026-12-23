/-
A half twist of the plane is, up to isotopy, a shear of the pillowcase.
-/
import Canon.Lemmas.TwoBridgeCover.Isotopy

/-!
# Half twists are shears of the pillowcase

The plane is the sphere less the north pole, the four points `(± 1, ± 1)` being the corners of the
pillowcase.  A power of the half twist about the centre `(0, -1)`, cut off outside the disc of
radius `√2`, is joined to the torus map of a shear by three isotopies that keep the corners:

* in the sphere normalised at the two points `(± 1, -1)` the twist turns about a vertical axis,
  and this axis is tilted by an eighth of a turn, which makes it the axis of the two pairs;
* the latitude circles of that axis are deformed into the levels of the second torus coordinate
  through the quadrics `a² + d² / (1 - t τ²) = (b / τ)²`;
* the angle of rotation on these levels is straightened to a linear function.

## Main result

* `Knot.TwoBridgeCover.exists_isEndIsotopic_turn`
-/

open Metric Set Function

noncomputable section

namespace Knot.TwoBridgeCover

/-- The coordinates on the two-sphere are continuous. -/
@[fun_prop]
theorem continuous_coord_sphere (i : Fin 3) :
    Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => p.1 i :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_subtype_val

/-- The squares of the coordinates on the two-sphere add up to one. -/
theorem sum_sq_sphere (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
  rw [← norm_sq_eq, mem_sphere_zero_iff_norm.1 p.2, one_pow]

/-- The point of the sphere with the coordinates `u`, `v`, `m`. -/
def spherePt (u v m : ℝ) (h : u ^ 2 + v ^ 2 + m ^ 2 = 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨vec u v m, by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_eq]
    simpa using h⟩

/-- Points of the two-sphere with equal coordinates are equal. -/
theorem sphere_eq {p q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (h0 : p.1 0 = q.1 0)
    (h1 : p.1 1 = q.1 1) (h2 : p.1 2 = q.1 2) : p = q := by
  refine Subtype.ext ?_
  rw [eq_vec p.1, eq_vec q.1, h0, h1, h2]

/-! ### The sphere normalised at two corners -/

/-- The denominator of the change to polar form is positive. -/
theorem polarDen_pos (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : 0 < 2 + √2 * p.1 1 := by
  have h := sum_sq_sphere p
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsq : (√2 * p.1 1) ^ 2 ≤ 2 := by
    rw [mul_pow, h2]
    nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 2)]
  nlinarith

/-- The conformal map of the sphere that makes the corners `(± 1, -1)` antipodal. -/
def polar (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  spherePt (√2 * p.1 0 / (2 + √2 * p.1 1)) ((√2 * p.1 1 + 1 - p.1 2) / (2 + √2 * p.1 1))
    ((1 + p.1 2 + √2 * p.1 1) / (2 + √2 * p.1 1)) (by
      have h := sum_sq_sphere p
      have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      have hd := (polarDen_pos p).ne'
      field_simp
      nlinarith)

/-- The change to polar form is continuous. -/
theorem continuous_polar : Continuous polar :=
  Continuous.subtype_mk (continuous_vec
    ((by fun_prop : Continuous _).div (by fun_prop) fun p => (polarDen_pos p).ne')
    ((by fun_prop : Continuous _).div (by fun_prop) fun p => (polarDen_pos p).ne')
    ((by fun_prop : Continuous _).div (by fun_prop) fun p => (polarDen_pos p).ne')) _

/-- The denominator of the inverse change is positive. -/
theorem unpolarDen_pos (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    0 < 2 - p.1 1 - p.1 2 := by
  nlinarith [sum_sq_sphere p, sq_nonneg (p.1 0), sq_nonneg (p.1 1 - p.1 2)]

/-- The inverse of `polar`. -/
def unpolar (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  spherePt (√2 * p.1 0 / (2 - p.1 1 - p.1 2))
    (√2 * (p.1 1 + p.1 2 - 1) / (2 - p.1 1 - p.1 2))
    ((p.1 2 - p.1 1) / (2 - p.1 1 - p.1 2)) (by
      have h := sum_sq_sphere p
      have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      have hd := (unpolarDen_pos p).ne'
      field_simp
      nlinarith)

/-- The inverse change is continuous. -/
theorem continuous_unpolar : Continuous unpolar :=
  Continuous.subtype_mk (continuous_vec
    ((by fun_prop : Continuous _).div (by fun_prop) fun p => (unpolarDen_pos p).ne')
    ((by fun_prop : Continuous _).div (by fun_prop) fun p => (unpolarDen_pos p).ne')
    ((by fun_prop : Continuous _).div (by fun_prop) fun p => (unpolarDen_pos p).ne')) _

/-- The inverse change undoes the change to polar form. -/
theorem unpolar_polar (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : unpolar (polar p) = p := by
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hd := polarDen_pos p
  have hden : 2 - (polar p).1 1 - (polar p).1 2 = 2 / (2 + √2 * p.1 1) := by
    simp only [polar, spherePt, vec_apply_one, vec_apply_two]
    field_simp
    ring
  refine sphere_eq ?_ ?_ ?_ <;>
    simp only [unpolar, spherePt, vec_apply_zero, vec_apply_one, vec_apply_two] <;> rw [hden] <;>
    simp only [polar, spherePt, vec_apply_zero, vec_apply_one, vec_apply_two] <;> field_simp
  · linear_combination p.1 0 * h2
  · linear_combination p.1 1 * h2
  · ring

/-- The change to polar form undoes the inverse change. -/
theorem polar_unpolar (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : polar (unpolar p) = p := by
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hd := unpolarDen_pos p
  have hden : 2 + √2 * (unpolar p).1 1 = 2 / (2 - p.1 1 - p.1 2) := by
    simp only [unpolar, spherePt, vec_apply_one]
    field_simp
    linear_combination (p.1 1 + p.1 2 - 1) * h2
  refine sphere_eq ?_ ?_ ?_ <;>
    simp only [polar, spherePt, vec_apply_zero, vec_apply_one, vec_apply_two] <;> rw [hden] <;>
    simp only [unpolar, spherePt, vec_apply_zero, vec_apply_one, vec_apply_two] <;> field_simp
  · linear_combination p.1 0 * h2
  · linear_combination (p.1 1 + p.1 2 - 1) * h2
  · linear_combination (p.1 1 + p.1 2 - 1) * h2

/-! ### Turns about a tilted axis -/

/-- The height along the axis `(0, sin α, cos α)`. -/
def tiltHeight (α : ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  Real.sin α * p.1 1 + Real.cos α * p.1 2

/-- The turn about the axis `(0, sin α, cos α)` through the angle `ψ` of the height. -/
def tiltTurn (α : ℝ) (ψ : ℝ → ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  spherePt
    (p.1 0 * Real.cos (ψ (tiltHeight α p)) -
      (Real.cos α * p.1 1 - Real.sin α * p.1 2) * Real.sin (ψ (tiltHeight α p)))
    (Real.cos α * (p.1 0 * Real.sin (ψ (tiltHeight α p)) +
      (Real.cos α * p.1 1 - Real.sin α * p.1 2) * Real.cos (ψ (tiltHeight α p))) +
        Real.sin α * tiltHeight α p)
    (-Real.sin α * (p.1 0 * Real.sin (ψ (tiltHeight α p)) +
      (Real.cos α * p.1 1 - Real.sin α * p.1 2) * Real.cos (ψ (tiltHeight α p))) +
        Real.cos α * tiltHeight α p) (by
      have h := sum_sq_sphere p
      have hc := Real.sin_sq_add_cos_sq α
      have hp := Real.sin_sq_add_cos_sq (ψ (tiltHeight α p))
      simp only [tiltHeight] at hp ⊢
      set s := Real.sin α
      set c := Real.cos α
      set S := Real.sin (ψ (s * p.1 1 + c * p.1 2))
      set C := Real.cos (ψ (s * p.1 1 + c * p.1 2))
      linear_combination (p.1 0 ^ 2 + (c * p.1 1 - s * p.1 2) ^ 2) * hp +
        ((p.1 0 * S + (c * p.1 1 - s * p.1 2) * C) ^ 2 +
          (s * p.1 1 + c * p.1 2) ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2) * hc + h)

/-- A tilted turn keeps the tilted height. -/
theorem tiltHeight_tiltTurn (α : ℝ) (ψ : ℝ → ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    tiltHeight α (tiltTurn α ψ p) = tiltHeight α p := by
  have hc := Real.sin_sq_add_cos_sq α
  simp only [tiltTurn, tiltHeight, spherePt, vec_apply_one, vec_apply_two]
  linear_combination (Real.sin α * p.1 1 + Real.cos α * p.1 2) * hc

/-- The opposite tilted turn undoes a tilted turn. -/
theorem tiltTurn_neg (α : ℝ) (ψ : ℝ → ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    tiltTurn α (-ψ) (tiltTurn α ψ p) = p := by
  have hh := tiltHeight_tiltTurn α ψ p
  have hc := Real.sin_sq_add_cos_sq α
  have hp := Real.sin_sq_add_cos_sq (ψ (tiltHeight α p))
  set z := tiltHeight α p with hz
  have hY : Real.cos α * (tiltTurn α ψ p).1 1 - Real.sin α * (tiltTurn α ψ p).1 2 =
      p.1 0 * Real.sin (ψ z) + (Real.cos α * p.1 1 - Real.sin α * p.1 2) * Real.cos (ψ z) := by
    simp only [tiltTurn, spherePt, vec_apply_one, vec_apply_two, ← hz]
    linear_combination
      (p.1 0 * Real.sin (ψ z) + (Real.cos α * p.1 1 - Real.sin α * p.1 2) * Real.cos (ψ z)) * hc
  have hX : (tiltTurn α ψ p).1 0 =
      p.1 0 * Real.cos (ψ z) - (Real.cos α * p.1 1 - Real.sin α * p.1 2) * Real.sin (ψ z) := rfl
  generalize tiltTurn α ψ p = q at hh hY hX
  refine sphere_eq ?_ ?_ ?_ <;>
    simp only [tiltTurn, spherePt, vec_apply_zero, vec_apply_one, vec_apply_two, hh, Pi.neg_apply,
      Real.cos_neg, Real.sin_neg, hY, hX] <;> rw [hz, tiltHeight] at hp ⊢
  · linear_combination p.1 0 * hp
  · linear_combination (Real.cos α * (Real.cos α * p.1 1 - Real.sin α * p.1 2)) * hp +
      p.1 1 * hc
  · linear_combination (-Real.sin α * (Real.cos α * p.1 1 - Real.sin α * p.1 2)) * hp +
      p.1 2 * hc

/-- A tilted turn is bijective. -/
theorem bijective_tiltTurn (α : ℝ) (ψ : ℝ → ℝ) : Bijective (tiltTurn α ψ) :=
  ⟨LeftInverse.injective (g := tiltTurn α (-ψ)) (tiltTurn_neg α ψ),
    fun p => ⟨tiltTurn α (-ψ) p, by simpa using tiltTurn_neg α (-ψ) p⟩⟩

/-- The turn conjugated to the pillow sphere. -/
def polarTurn (α : ℝ) (ψ : ℝ → ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  unpolar (tiltTurn α ψ (polar p))

/-- A turn in polar form is bijective. -/
theorem bijective_polarTurn (α : ℝ) (ψ : ℝ → ℝ) : Bijective (polarTurn α ψ) :=
  have h1 : Bijective unpolar :=
    ⟨LeftInverse.injective (g := polar) polar_unpolar, fun p => ⟨_, unpolar_polar p⟩⟩
  have h2 : Bijective polar :=
    ⟨LeftInverse.injective (g := unpolar) unpolar_polar, fun p => ⟨_, polar_unpolar p⟩⟩
  (h1.comp (bijective_tiltTurn α ψ)).comp h2

/-- A continuous family of parameters gives a continuous family of turns in polar form. -/
theorem continuous_polarTurn {α : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} (hα : Continuous α)
    (hψ : Continuous (uncurry ψ)) :
    Continuous fun x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      polarTurn (α x.1) (ψ x.1) x.2 := by
  refine continuous_unpolar.comp ?_
  have hp : Continuous fun x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => polar x.2 :=
    continuous_polar.comp continuous_snd
  have hc : ∀ i, Continuous fun x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (polar x.2).1 i := fun i => (continuous_coord_sphere i).comp hp
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have hs : Continuous fun x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => Real.sin (α x.1) :=
    Real.continuous_sin.comp (hα.comp continuous_fst)
  have hco : Continuous fun x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => Real.cos (α x.1) :=
    Real.continuous_cos.comp (hα.comp continuous_fst)
  have hh : Continuous fun x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      tiltHeight (α x.1) (polar x.2) := (hs.mul h1).add (hco.mul h2)
  have hps : Continuous fun x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      ψ x.1 (tiltHeight (α x.1) (polar x.2)) := hψ.comp (continuous_fst.prodMk hh)
  have hS := Real.continuous_sin.comp hps
  have hC := Real.continuous_cos.comp hps
  have hY := (hco.mul h1).sub (hs.mul h2)
  have hR := (h0.mul hS).add (hY.mul hC)
  exact Continuous.subtype_mk (continuous_vec ((h0.mul hC).sub (hY.mul hS))
    ((hco.mul hR).add (hs.mul hh)) ((hs.neg.mul hR).add (hco.mul hh))) _

/-- The values of the turn at the corners depend only on the angles at two heights. -/
theorem polarTurn_corner {α : ℝ} {ψ ψ' : ℝ → ℝ} {α' : ℝ} {k : ℤ}
    (hα : α ∈ Icc 0 (Real.pi / 4)) (hα' : α' ∈ Icc 0 (Real.pi / 4))
    (h0 : ψ 0 = k * Real.pi) (h0' : ψ' 0 = k * Real.pi)
    (h1 : ∀ z, 2 / 3 ≤ z → z ≤ 1 → ψ z = 0) (h1' : ∀ z, 2 / 3 ≤ z → z ≤ 1 → ψ' z = 0)
    {e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (he : e ∈ corners) :
    polarTurn α ψ e = polarTurn α' ψ' e := by
  obtain ⟨h2, ha, hb⟩ := he
  have hs2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hb' : (√2 * e.1 1) ^ 2 = 1 := by rw [mul_pow, hs2, hb]; norm_num
  refine congrArg unpolar ?_
  rcases sq_eq_one_iff.1 hb' with hb'' | hb''
  · -- a corner of the far pair stays
    have e1 : (polar e).1 1 = 2 / 3 := by
      simp only [polar, spherePt, vec_apply_one, h2, hb'']; norm_num
    have e2 : (polar e).1 2 = 2 / 3 := by
      simp only [polar, spherePt, vec_apply_two, h2, hb'']; norm_num
    have key : ∀ (β : ℝ) (χ : ℝ → ℝ), β ∈ Icc 0 (Real.pi / 4) →
        (∀ z, 2 / 3 ≤ z → z ≤ 1 → χ z = 0) → tiltTurn β χ (polar e) = polar e := by
      intro β χ hβ hχ
      have hπ := Real.pi_pos
      have hs0 : 0 ≤ Real.sin β :=
        Real.sin_nonneg_of_nonneg_of_le_pi hβ.1 (by linarith [hβ.2])
      have hc0 : 0 ≤ Real.cos β :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
      have hsc := Real.sin_sq_add_cos_sq β
      have hz : χ (tiltHeight β (polar e)) = 0 := by
        have hsum : 1 ≤ Real.sin β + Real.cos β := by nlinarith
        have hsum' : Real.sin β + Real.cos β ≤ 3 / 2 := by
          nlinarith [sq_nonneg (Real.sin β - Real.cos β)]
        refine hχ _ ?_ ?_ <;> · rw [tiltHeight, e1, e2]; nlinarith
      refine sphere_eq ?_ ?_ ?_ <;>
        simp only [tiltTurn, spherePt, vec_apply_zero, vec_apply_one, vec_apply_two, hz,
          Real.cos_zero, Real.sin_zero] <;> (try simp only [tiltHeight])
      · ring
      · linear_combination (polar e).1 1 * hsc
      · linear_combination (polar e).1 2 * hsc
    rw [key α ψ hα h1, key α' ψ' hα' h1']
  · -- a corner of the near pair is turned
    have e1 : (polar e).1 1 = 0 := by
      simp only [polar, spherePt, vec_apply_one, h2, hb'']; norm_num
    have e2 : (polar e).1 2 = 0 := by
      simp only [polar, spherePt, vec_apply_two, h2, hb'']; norm_num
    refine sphere_eq ?_ ?_ ?_ <;>
      simp [tiltTurn, spherePt, tiltHeight, e1, e2, h0, h0', Real.sin_int_mul_pi]

/-- Two turns with prescribed angles at the corner heights are end isotopic. -/
theorem isEndIsotopic_polarTurn {α α' : ℝ} {ψ ψ' : ℝ → ℝ} {k : ℤ}
    (hα : α ∈ Icc 0 (Real.pi / 4)) (hα' : α' ∈ Icc 0 (Real.pi / 4))
    (hψ : Continuous ψ) (hψ' : Continuous ψ')
    (h0 : ψ 0 = k * Real.pi) (h0' : ψ' 0 = k * Real.pi)
    (h1 : ∀ z, 2 / 3 ≤ z → z ≤ 1 → ψ z = 0) (h1' : ∀ z, 2 / 3 ≤ z → z ≤ 1 → ψ' z = 0) :
    IsEndIsotopic (polarTurn α ψ) (polarTurn α' ψ') := by
  let cl : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hcl : ∀ t, cl t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcl0 : cl 0 = 0 := by simp [cl]
  have hcl1 : cl 1 = 1 := by simp [cl]
  let A : ℝ → ℝ := fun t => (1 - cl t) * α + cl t * α'
  let Ψ : ℝ → ℝ → ℝ := fun t z => (1 - cl t) * ψ z + cl t * ψ' z
  have hA : ∀ t, A t ∈ Icc 0 (Real.pi / 4) := fun t => by
    obtain ⟨a, b⟩ := hcl t
    constructor <;> nlinarith [hα.1, hα.2, hα'.1, hα'.2]
  have hcc : Continuous cl := by fun_prop
  have hAc : Continuous A := ((continuous_const.sub hcc).mul continuous_const).add
    (hcc.mul continuous_const)
  have hΨc : Continuous (uncurry Ψ) :=
    ((continuous_const.sub (hcc.comp continuous_fst)).mul (hψ.comp continuous_snd)).add
      ((hcc.comp continuous_fst).mul (hψ'.comp continuous_snd))
  refine ⟨fun t => polarTurn (A t) (Ψ t), continuous_polarTurn hAc hΨc,
    fun t => bijective_polarTurn _ _, ?_, ?_, fun t e he => ?_⟩
  · simp [A, Ψ, hcl0]
  · simp [A, Ψ, hcl1]
  · refine polarTurn_corner (hA t) hα (k := k) ?_ h0 (fun z hz hz' => ?_) h1 he
    · simp only [Ψ, h0, h0']; ring
    · simp only [Ψ, h1 z hz hz', h1' z hz hz']; ring

/-- At the tilt of an eighth of a turn two profiles give end isotopic turns as soon as they agree
at the two heights of the corners. -/
theorem isEndIsotopic_polarTurn_eighth {ψ ψ' : ℝ → ℝ} (hψ : Continuous ψ) (hψ' : Continuous ψ')
    (h0 : ψ 0 = ψ' 0) (h1 : ψ (2 * √2 / 3) = ψ' (2 * √2 / 3)) :
    IsEndIsotopic (polarTurn (Real.pi / 4) ψ) (polarTurn (Real.pi / 4) ψ') := by
  let cl : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hcl : Continuous cl := by fun_prop
  let Ψ : ℝ → ℝ → ℝ := fun t z => (1 - cl t) * ψ z + cl t * ψ' z
  have hΨ : Continuous (uncurry Ψ) :=
    (((continuous_const.sub (hcl.comp continuous_fst)).mul (hψ.comp continuous_snd)).add
      ((hcl.comp continuous_fst).mul (hψ'.comp continuous_snd)))
  refine ⟨fun t => polarTurn (Real.pi / 4) (Ψ t), continuous_polarTurn
    (α := fun _ => Real.pi / 4) (ψ := Ψ) continuous_const hΨ,
    fun t => bijective_polarTurn _ _, congrArg (polarTurn _) (funext fun z => by simp [Ψ, cl]),
    congrArg (polarTurn _) (funext fun z => by simp [Ψ, cl]), fun t e he => ?_⟩
  obtain ⟨h2, ha, hb⟩ := he
  have hs2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hb' : (√2 * e.1 1) ^ 2 = 1 := by rw [mul_pow, hs2, hb]; norm_num
  refine congrArg unpolar ?_
  have hz : tiltHeight (Real.pi / 4) (polar e) = 0 ∨
      tiltHeight (Real.pi / 4) (polar e) = 2 * √2 / 3 := by
    simp only [tiltHeight, Real.sin_pi_div_four, Real.cos_pi_div_four, polar, spherePt,
      vec_apply_one, vec_apply_two, h2]
    rcases sq_eq_one_iff.1 hb' with h | h <;> rw [h]
    · right; ring
    · left; norm_num
  have hval : Ψ t (tiltHeight (Real.pi / 4) (polar e)) =
      ψ (tiltHeight (Real.pi / 4) (polar e)) := by
    rcases hz with h | h <;> rw [h]
    · simp only [Ψ, h0]; ring
    · simp only [Ψ, h1]; ring
  refine sphere_eq ?_ ?_ ?_ <;>
    simp only [tiltTurn, spherePt, vec_apply_zero, vec_apply_one, vec_apply_two, hval]

/-! ### Turns along the levels of quadrics -/

/-- The level of a point for the parameter `t`: for `t = 0` the second coordinate, for `t = 1`
on the point `(a, b)` of the pillow `re b / √(1 + (re b)²)`. -/
def level (t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  v 1 * √2 / √(v 0 ^ 2 + v 2 ^ 2 + t * v 1 ^ 2 +
    √((v 0 ^ 2 + v 2 ^ 2 + t * v 1 ^ 2) ^ 2 - 4 * t * v 0 ^ 2 * v 1 ^ 2) + 2 * v 1 ^ 2)

/-- The flattening of the quadric at a level. -/
def flat (t η : ℝ) : ℝ := √(1 - t * (min (η ^ 2) (1 / 3) / (1 - min (η ^ 2) (1 / 3))))

/-- For times in the unit interval the flattening factor is at least one half. -/
theorem flat_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (η : ℝ) :
    1 / 2 ≤ 1 - t * (min (η ^ 2) (1 / 3) / (1 - min (η ^ 2) (1 / 3))) := by
  have h1 : 0 ≤ min (η ^ 2) (1 / 3 : ℝ) := le_min (sq_nonneg _) (by norm_num)
  have h2 : min (η ^ 2) (1 / 3 : ℝ) ≤ 1 / 3 := min_le_right _ _
  have h3 : min (η ^ 2) (1 / 3 : ℝ) / (1 - min (η ^ 2) (1 / 3)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h4 : 0 ≤ min (η ^ 2) (1 / 3 : ℝ) / (1 - min (η ^ 2) (1 / 3)) :=
    div_nonneg h1 (by linarith)
  nlinarith [ht.1, ht.2]

/-- For times in the unit interval the flattening is positive. -/
theorem flat_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (η : ℝ) : 0 < flat t η :=
  Real.sqrt_pos.2 (by linarith [flat_bounds ht η])

/-- The radicand of the level is positive off the origin. -/
theorem level_radicand_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ≠ 0) : 0 < v 0 ^ 2 + v 2 ^ 2 + t * v 1 ^ 2 +
      √((v 0 ^ 2 + v 2 ^ 2 + t * v 1 ^ 2) ^ 2 - 4 * t * v 0 ^ 2 * v 1 ^ 2) + 2 * v 1 ^ 2 := by
  have := norm_pos_iff.2 hv
  have h : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [← norm_sq_eq]
    positivity
  have := mul_nonneg ht.1 (sq_nonneg (v 1))
  have := Real.sqrt_nonneg ((v 0 ^ 2 + v 2 ^ 2 + t * v 1 ^ 2) ^ 2 - 4 * t * v 0 ^ 2 * v 1 ^ 2)
  nlinarith [sq_nonneg (v 1)]

/-- The level is positively homogeneous of degree zero. -/
theorem level_smul (t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) {c : ℝ} (hc : 0 < c) :
    level t (c • v) = level t v := by
  simp only [level, PiLp.smul_apply, smul_eq_mul]
  rw [show ((c * v 0) ^ 2 + (c * v 2) ^ 2 + t * (c * v 1) ^ 2) ^ 2 -
      4 * t * (c * v 0) ^ 2 * (c * v 1) ^ 2 = (c ^ 2) ^ 2 *
      ((v 0 ^ 2 + v 2 ^ 2 + t * v 1 ^ 2) ^ 2 - 4 * t * v 0 ^ 2 * v 1 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
  rw [show (c * v 0) ^ 2 + (c * v 2) ^ 2 + t * (c * v 1) ^ 2 +
      c ^ 2 * √((v 0 ^ 2 + v 2 ^ 2 + t * v 1 ^ 2) ^ 2 - 4 * t * v 0 ^ 2 * v 1 ^ 2) +
      2 * (c * v 1) ^ 2 = c ^ 2 * (v 0 ^ 2 + v 2 ^ 2 + t * v 1 ^ 2 +
      √((v 0 ^ 2 + v 2 ^ 2 + t * v 1 ^ 2) ^ 2 - 4 * t * v 0 ^ 2 * v 1 ^ 2) + 2 * v 1 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le]
  rw [show c * v 1 * √2 = c * (v 1 * √2) by ring, mul_div_mul_left _ _ hc.ne']

/-- A point on the quadric of the parameter `σ` has the level of `σ`. -/
theorem level_eq_of_quadric {t σ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hσ : σ ∈ Icc (0 : ℝ) (1 / 2))
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0)
    (h : σ * (v 0 ^ 2 * (1 - t * σ) + v 2 ^ 2) = v 1 ^ 2 * (1 - t * σ)) :
    level t v ^ 2 = σ / (1 + σ) := by
  have htσ : t * σ ≤ 1 / 2 := by nlinarith [ht.1, ht.2, hσ.1, hσ.2]
  set S := v 0 ^ 2 + v 2 ^ 2 + t * v 1 ^ 2 with hS
  have hroot : S * σ - t * v 0 ^ 2 * σ ^ 2 = v 1 ^ 2 := by rw [hS]; linear_combination h
  have hnn : 0 ≤ S - 2 * t * v 0 ^ 2 * σ := by
    rw [hS]
    nlinarith [mul_le_mul_of_nonneg_right htσ (sq_nonneg (v 0)), sq_nonneg (v 2),
      mul_nonneg ht.1 (sq_nonneg (v 1))]
  have hsq : √(S ^ 2 - 4 * t * v 0 ^ 2 * v 1 ^ 2) = S - 2 * t * v 0 ^ 2 * σ := by
    rw [show S ^ 2 - 4 * t * v 0 ^ 2 * v 1 ^ 2 = (S - 2 * t * v 0 ^ 2 * σ) ^ 2 by
      rw [← hroot]; ring, Real.sqrt_sq hnn]
  have hden := level_radicand_pos ht hv
  rw [← hS, hsq] at hden
  rw [level, ← hS, hsq, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt hden.le, div_eq_div_iff hden.ne' (by linarith [hσ.1])]
  linear_combination (2 : ℝ) * hroot * (-1)

/-- Below the cap a point lies on the quadric of its level. -/
theorem quadric_of_level {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ≠ 0) {η : ℝ} (hη : level t v = η) (hband : η ^ 2 ≤ 1 / 3) :
    η ^ 2 / (1 - η ^ 2) * (v 0 ^ 2 * (1 - t * (η ^ 2 / (1 - η ^ 2))) + v 2 ^ 2) =
      v 1 ^ 2 * (1 - t * (η ^ 2 / (1 - η ^ 2))) := by
  set S := v 0 ^ 2 + v 2 ^ 2 + t * v 1 ^ 2 with hS
  set W := √(S ^ 2 - 4 * t * v 0 ^ 2 * v 1 ^ 2) with hW
  have hW2 : W ^ 2 = S ^ 2 - 4 * t * v 0 ^ 2 * v 1 ^ 2 := by
    refine Real.sq_sqrt ?_
    rw [hS]
    nlinarith [sq_nonneg (v 0 ^ 2 - t * v 1 ^ 2), sq_nonneg (v 2),
      mul_nonneg (sq_nonneg (v 2)) (mul_nonneg ht.1 (sq_nonneg (v 1))),
      mul_nonneg (sq_nonneg (v 2)) (sq_nonneg (v 0))]
  have hden := level_radicand_pos ht hv
  rw [← hS, ← hW] at hden
  have hη2 : η ^ 2 = 2 * v 1 ^ 2 / (S + W + 2 * v 1 ^ 2) := by
    rw [← hη, level, ← hS, ← hW, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt hden.le]
    ring
  have hSW : S + W ≠ 0 := by
    intro h0
    rw [h0, zero_add, div_self (by intro h; rw [h0, h, add_zero] at hden; linarith)] at hη2
    linarith
  have hτ : η ^ 2 / (1 - η ^ 2) = 2 * v 1 ^ 2 / (S + W) := by
    have h1m : 1 - η ^ 2 = (S + W) / (S + W + 2 * v 1 ^ 2) := by
      rw [hη2, one_sub_div hden.ne', add_sub_cancel_right]
    rw [h1m, hη2, div_div_div_cancel_right₀ hden.ne']
  rw [hτ]
  field_simp
  rw [hS] at hW2 ⊢
  linear_combination (-(v 1 ^ 2)) * hW2

/-- The turn along the quadric levels of the parameter `t`, before normalisation. -/
def quadricVec (t : ℝ) (χ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  vec (v 0 * Real.cos (χ (level t v)) - v 2 / flat t (level t v) * Real.sin (χ (level t v))) (v 1)
    (flat t (level t v) * v 0 * Real.sin (χ (level t v)) + v 2 * Real.cos (χ (level t v)))

variable {t : ℝ} {χ : ℝ → ℝ}

/-- The turn along the levels keeps the level. -/
theorem level_quadricVec (ht : t ∈ Icc (0 : ℝ) 1)
    (hχ : ∀ η : ℝ, 1 / 3 ≤ η ^ 2 → Real.sin (χ η) = 0) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ≠ 0) : quadricVec t χ v ≠ 0 ∧ level t (quadricVec t χ v) = level t v := by
  set η := level t v with hη
  have hs := flat_pos ht η
  set s := flat t η with hsdef
  have hcs := Real.sin_sq_add_cos_sq (χ η)
  have hinv : (quadricVec t χ v 0) ^ 2 * s ^ 2 + (quadricVec t χ v 2) ^ 2 =
      v 0 ^ 2 * s ^ 2 + v 2 ^ 2 := by
    simp only [quadricVec, vec_apply_zero, vec_apply_two, ← hη, ← hsdef]
    field_simp
    linear_combination (v 0 ^ 2 * s ^ 2 + v 2 ^ 2) * hcs
  have hne : quadricVec t χ v ≠ 0 := by
    intro h0
    have h1 : v 1 = 0 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h0
      simpa [quadricVec] using this
    rw [h0] at hinv
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, add_zero] at hinv
    have h2 : v 2 = 0 := by
      have : v 2 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0 * s)]
      simpa using this
    have h0' : v 0 = 0 := by
      have : v 0 ^ 2 * s ^ 2 = 0 := by rw [h2] at hinv; linarith
      simpa [hs.ne'] using this
    exact hv (by rw [eq_vec v, h0', h1, h2]; ext i; fin_cases i <;> rfl)
  refine ⟨hne, ?_⟩
  by_cases hband : η ^ 2 ≤ 1 / 3
  · have hq := quadric_of_level ht hv rfl hband
    set σ := η ^ 2 / (1 - η ^ 2) with hσdef
    have hσ : σ ∈ Icc (0 : ℝ) (1 / 2) := by
      refine ⟨div_nonneg (sq_nonneg _) (by linarith), ?_⟩
      rw [hσdef, div_le_iff₀ (by linarith)]
      linarith
    have hs2 : s ^ 2 = 1 - t * σ := by
      rw [hsdef, flat, Real.sq_sqrt (by linarith [flat_bounds ht η]), min_eq_left hband]
    have h2 := level_eq_of_quadric ht hσ hne (by
      rw [← hs2] at hq ⊢
      change σ * (_ + _) = v 1 ^ 2 * s ^ 2
      rw [hinv]
      exact hq)
    have h1 := level_eq_of_quadric ht hσ hv hq
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h2.trans h1.symm) with h | h
    · exact h
    -- the two levels have the sign of the common second coordinate
    have hsame : 0 ≤ level t (quadricVec t χ v) * η := by
      rw [hη]
      simp only [level]
      rw [show (quadricVec t χ v) 1 = v 1 from rfl, div_mul_div_comm]
      refine div_nonneg ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      nlinarith [mul_self_nonneg (v 1 * √2)]
    rw [h] at hsame ⊢
    have : η = 0 := by nlinarith
    rw [← hη, this, neg_zero]
  · have hsin := hχ η (le_of_lt (not_le.1 hband))
    have hcos : Real.cos (χ η) ^ 2 = 1 := by rw [hsin] at hcs; linarith
    have e0 : quadricVec t χ v 0 ^ 2 = v 0 ^ 2 := by
      simp [quadricVec, ← hη, hsin, mul_pow, hcos]
    have e2 : quadricVec t χ v 2 ^ 2 = v 2 ^ 2 := by
      simp [quadricVec, ← hη, hsin, mul_pow, hcos]
    have e1 : quadricVec t χ v 1 = v 1 := rfl
    rw [hη]
    simp only [level, e0, e1, e2]

/-- The quadric turn of vectors commutes with positive scaling. -/
theorem quadricVec_smul (t : ℝ) (χ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 3)) {c : ℝ} (hc : 0 < c) :
    quadricVec t χ (c • v) = c • quadricVec t χ v := by
  ext i
  fin_cases i <;> simp [quadricVec, level_smul t v hc] <;> ring

/-- The opposite quadric turn undoes the turn off the origin. -/
theorem quadricVec_neg (ht : t ∈ Icc (0 : ℝ) 1)
    (hχ : ∀ η : ℝ, 1 / 3 ≤ η ^ 2 → Real.sin (χ η) = 0) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ≠ 0) : quadricVec t (-χ) (quadricVec t χ v) = v := by
  obtain ⟨-, hl⟩ := level_quadricVec ht hχ hv
  have hs := (flat_pos ht (level t v)).ne'
  have hcs := Real.sin_sq_add_cos_sq (χ (level t v))
  conv_rhs => rw [eq_vec v]
  refine vec_eq_iff.2 ⟨?_, rfl, ?_⟩ <;>
    simp only [hl, Pi.neg_apply, Real.cos_neg, Real.sin_neg] <;>
    simp only [quadricVec, vec_apply_zero, vec_apply_two] <;> field_simp
  · linear_combination v 0 * flat t (level t v) * hcs
  · linear_combination v 2 * hcs

/-- The normalisation of a vector, with an arbitrary value at zero. -/
def toSphere (v : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  if h : v = 0 then pillow (1, 1) else
    ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

/-- The point of the sphere of a non-zero vector is its normalisation. -/
theorem coe_toSphere {v : EuclideanSpace ℝ (Fin 3)} (h : v ≠ 0) :
    (toSphere v : EuclideanSpace ℝ (Fin 3)) = ‖v‖⁻¹ • v := by
  rw [toSphere, dif_neg h]

/-- Positive multiples give one point of the sphere. -/
theorem toSphere_smul (v : EuclideanSpace ℝ (Fin 3)) {c : ℝ} (hc : 0 < c) :
    toSphere (c • v) = toSphere v := by
  by_cases h : v = 0
  · simp [h]
  refine Subtype.ext ?_
  rw [coe_toSphere h, coe_toSphere (smul_ne_zero hc.ne' h), norm_smul, Real.norm_of_nonneg hc.le,
    smul_smul]
  congr 1
  field_simp

/-- The point of a unit vector is itself. -/
theorem toSphere_coe (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : toSphere p.1 = p := by
  refine Subtype.ext ?_
  rw [coe_toSphere (ne_zero_of_mem_unit_sphere p), mem_sphere_zero_iff_norm.1 p.2, inv_one,
    one_smul]

/-- The turn of the sphere along the quadric levels. -/
def quadricTurn (t : ℝ) (χ : ℝ → ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  toSphere (quadricVec t χ p.1)

/-- The opposite quadric turn undoes a quadric turn. -/
theorem quadricTurn_neg (ht : t ∈ Icc (0 : ℝ) 1)
    (hχ : ∀ η : ℝ, 1 / 3 ≤ η ^ 2 → Real.sin (χ η) = 0)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    quadricTurn t (-χ) (quadricTurn t χ p) = p := by
  have hp : p.1 ≠ 0 := ne_zero_of_mem_unit_sphere p
  obtain ⟨hne, -⟩ := level_quadricVec ht hχ hp
  have hn : 0 < ‖quadricVec t χ p.1‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hne)
  rw [quadricTurn, quadricTurn, coe_toSphere hne, quadricVec_smul _ _ _ hn,
    quadricVec_neg ht hχ hp, toSphere_smul _ hn, toSphere_coe]

/-- A quadric turn is bijective. -/
theorem bijective_quadricTurn (ht : t ∈ Icc (0 : ℝ) 1)
    (hχ : ∀ η : ℝ, 1 / 3 ≤ η ^ 2 → Real.sin (χ η) = 0) : Bijective (quadricTurn t χ) :=
  ⟨LeftInverse.injective (g := quadricTurn t (-χ)) (quadricTurn_neg ht hχ), fun p =>
    ⟨quadricTurn t (-χ) p, by
      have := quadricTurn_neg (χ := -χ) ht (fun η h => by simp [hχ η h]) p
      simpa using this⟩⟩

/-- The turns along the levels of all parameters are end isotopic. -/
theorem isEndIsotopic_quadricTurn (hχc : Continuous χ) {j : ℤ}
    (hlo : ∀ η : ℝ, η ≤ -(1 / 2) → χ η = j * Real.pi) (hhi : ∀ η : ℝ, 1 / 2 ≤ η → χ η = 0) :
    IsEndIsotopic (quadricTurn 0 χ) (quadricTurn 1 χ) := by
  have hχ : ∀ η : ℝ, 1 / 3 ≤ η ^ 2 → Real.sin (χ η) = 0 := by
    intro η hη
    rcases le_total η 0 with h | h
    · rw [hlo η (by nlinarith), Real.sin_int_mul_pi]
    · rw [hhi η (by nlinarith), Real.sin_zero]
  let cl : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hcl : ∀ t, cl t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨fun t => quadricTurn (cl t) χ, ?_, fun t => bijective_quadricTurn (hcl t) hχ,
    by simp [cl], by simp [cl], fun t e he => ?_⟩
  · have hp : ∀ x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, x.2.1 ≠ 0 := fun x =>
      ne_zero_of_mem_unit_sphere x.2
    have hl : Continuous fun x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        level (cl x.1) x.2.1 := by
      unfold level
      exact (by fun_prop : Continuous _).div (by fun_prop) fun x =>
        (Real.sqrt_pos.2 (level_radicand_pos (hcl x.1) (hp x))).ne'
    have hf : Continuous fun x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        flat (cl x.1) (level (cl x.1) x.2.1) := by
      unfold flat
      refine Real.continuous_sqrt.comp (continuous_const.sub ((by fun_prop : Continuous _).mul
        ((by fun_prop : Continuous _).div (by fun_prop) fun x => ?_)))
      have : min (level (cl x.1) x.2.1 ^ 2) (1 / 3 : ℝ) ≤ 1 / 3 := min_le_right _ _
      linarith
    have hψ : Continuous fun x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        χ (level (cl x.1) x.2.1) := hχc.comp hl
    have h2 : Continuous fun x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        x.2.1 2 / flat (cl x.1) (level (cl x.1) x.2.1) :=
      ((continuous_coord_sphere 2).comp continuous_snd).div hf fun x =>
        (flat_pos (hcl x.1) _).ne'
    have hv : Continuous fun x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        quadricVec (cl x.1) χ x.2.1 := by
      unfold quadricVec
      exact continuous_vec (by fun_prop) (by fun_prop) (by fun_prop)
    have hne : ∀ x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        quadricVec (cl x.1) χ x.2.1 ≠ 0 := fun x => (level_quadricVec (hcl x.1) hχ (hp x)).1
    refine continuous_induced_rng.2 ((((continuous_norm.comp hv).inv₀ fun x =>
      norm_ne_zero_iff.2 (hne x)).smul hv).congr fun x => ?_)
    exact (coe_toSphere (hne x)).symm
  · -- the corners have the level of their second coordinate
    obtain ⟨h2, h0, h1⟩ := he
    have hlev : ∀ s ∈ Icc (0 : ℝ) 1, level s e.1 = e.1 1 := by
      intro s hs
      simp only [level, h0, h1, h2]
      rw [show ((1 : ℝ) / 2 + 0 ^ 2 + s * (1 / 2)) ^ 2 - 4 * s * (1 / 2) * (1 / 2) =
        ((1 - s) / 2) ^ 2 by ring, Real.sqrt_sq (by linarith [hs.2]),
        show (1 : ℝ) / 2 + 0 ^ 2 + s * (1 / 2) + (1 - s) / 2 + 2 * (1 / 2) = 2 by ring,
        mul_div_cancel_right₀ _ (Real.sqrt_pos.2 two_pos).ne']
    have hbig : 1 / 3 ≤ e.1 1 ^ 2 := by rw [h1]; norm_num
    have hsin := hχ _ hbig
    simp only [quadricTurn, quadricVec, hlev _ (hcl t), hlev 0 (by simp), h2, hsin, zero_div,
      zero_mul, mul_zero, sub_zero]

/-- At the parameter one the turn along the levels is the shear of the pillow by the angle. -/
theorem quadricTurn_one_pillow
    (hχ : ∀ η : ℝ, 1 / 3 ≤ η ^ 2 → Real.sin (χ η) = 0) (x : Circle × Circle) :
    quadricTurn 1 χ (pillow x) =
      pillow (x.1 * twistFactor (fun _ u => χ (u / √(1 + u ^ 2))) 0 x.2, x.2) := by
  have hc : 0 < ‖pillowVec x.1 x.2‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (pillowVec_ne_zero _ _))
  rw [quadricTurn, coe_pillow, quadricVec_smul _ _ _ hc, toSphere_smul _ hc]
  set A := (x.1 : ℂ).re with hA
  set B := (x.2 : ℂ).re with hB
  have ha := circle_re_sq_add_im_sq x.1
  have hb := circle_re_sq_add_im_sq x.2
  have hlev : level 1 (pillowVec x.1 x.2) = B / √(1 + B ^ 2) := by
    have hA1 : A ^ 2 ≤ 1 := by nlinarith
    have hB1 : B ^ 2 ≤ 1 := by nlinarith
    simp only [level, pillowVec, vec_apply_zero, vec_apply_one, vec_apply_two, one_mul, mul_one,
      mul_pow, ← hA, ← hB]
    have hm : (x.1 : ℂ).im ^ 2 * (x.2 : ℂ).im ^ 2 = (1 - A ^ 2) * (1 - B ^ 2) := by
      rw [show (x.1 : ℂ).im ^ 2 = 1 - A ^ 2 by linarith,
        show (x.2 : ℂ).im ^ 2 = 1 - B ^ 2 by linarith]
    rw [hm, show A ^ 2 + (1 - A ^ 2) * (1 - B ^ 2) + B ^ 2 = 1 + A ^ 2 * B ^ 2 by ring,
      show (1 + A ^ 2 * B ^ 2) ^ 2 - 4 * A ^ 2 * B ^ 2 = (1 - A ^ 2 * B ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by nlinarith [mul_nonneg (sq_nonneg A) (sq_nonneg B)]),
      show 1 + A ^ 2 * B ^ 2 + (1 - A ^ 2 * B ^ 2) + 2 * B ^ 2 = 2 * (1 + B ^ 2) by ring,
      Real.sqrt_mul (by norm_num), mul_comm B, mul_div_mul_left _ _ (Real.sqrt_pos.2 two_pos).ne']
  set η := B / √(1 + B ^ 2) with hη
  have hη2 : η ^ 2 = B ^ 2 / (1 + B ^ 2) := by
    rw [hη, div_pow, Real.sq_sqrt (by positivity)]
  set φ := χ η with hφ
  -- the factor of the shear, and the rotated first coordinate
  set e : ℝ := if 0 ≤ (x.2 : ℂ).im then 1 else -1 with he
  have hfac : twistFactor (fun _ u => χ (u / √(1 + u ^ 2))) 0 x.2 = Circle.exp (e * φ) := by
    simp only [twistFactor, ← hB, ← hη, ← hφ, he]
    split_ifs <;> simp
  have he1 : e = 1 ∨ e = -1 := by rw [he]; split_ifs <;> simp
  have hre : ((x.1 * Circle.exp (e * φ) : Circle) : ℂ).re =
      A * Real.cos φ - e * (x.1 : ℂ).im * Real.sin φ := by
    rw [Circle.coe_mul, Complex.mul_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, ← hA]
    rcases he1 with h | h <;> rw [h] <;> simp
  have him : ((x.1 * Circle.exp (e * φ) : Circle) : ℂ).im =
      (x.1 : ℂ).im * Real.cos φ + e * A * Real.sin φ := by
    rw [Circle.coe_mul, Complex.mul_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, ← hA]
    rcases he1 with h | h <;> rw [h] <;> simp <;> ring
  rw [hfac]
  have hvec : quadricVec 1 χ (pillowVec x.1 x.2) =
      pillowVec (x.1 * Circle.exp (e * φ)) x.2 := by
    rw [quadricVec, hlev, ← hφ, pillowVec, pillowVec, hre, him]
    simp only [vec_apply_zero, vec_apply_one, vec_apply_two, ← hA, ← hB]
    by_cases hband : η ^ 2 ≤ 1 / 3
    · have hflat : flat 1 η = |(x.2 : ℂ).im| := by
        rw [flat, min_eq_left hband, hη2]
        have : (1 : ℝ) + B ^ 2 ≠ 0 := by positivity
        rw [← Real.sqrt_sq_eq_abs]
        congr 1
        field_simp
        nlinarith
      have hne : (x.2 : ℂ).im ≠ 0 := by
        intro h0
        have h1 : B ^ 2 = 1 := by rw [h0] at hb; linarith
        rw [hη2, h1] at hband
        norm_num at hband
      rw [hflat]
      have habs : |(x.2 : ℂ).im| = e * (x.2 : ℂ).im := by
        rw [he]
        split_ifs with h
        · rw [abs_of_nonneg h, one_mul]
        · rw [abs_of_neg (not_le.1 h)]; ring
      have he2 : e * e = 1 := by rw [he]; split_ifs <;> norm_num
      rw [habs]
      have he0 : e ≠ 0 := by intro h; rw [h] at he2; norm_num at he2
      refine vec_eq_iff.2 ⟨?_, rfl, by ring⟩
      field_simp
      linear_combination ((x.1 : ℂ).im * Real.sin φ) * he2
    · have hsin : Real.sin φ = 0 := hχ η (le_of_lt (not_le.1 hband))
      refine vec_eq_iff.2 ⟨?_, rfl, ?_⟩ <;> rw [hsin] <;> ring
  rw [hvec]
  refine Subtype.ext ?_
  rw [coe_toSphere (pillowVec_ne_zero _ _), coe_pillow]

/-! ### The half twist -/

/-- The point of the sphere over a point of the plane. -/
def planePt (x : ℝ × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  spherePt (2 * √2 * x.1 / (x.1 ^ 2 + x.2 ^ 2 + 2)) (2 * √2 * x.2 / (x.1 ^ 2 + x.2 ^ 2 + 2))
    ((x.1 ^ 2 + x.2 ^ 2 - 2) / (x.1 ^ 2 + x.2 ^ 2 + 2)) (by
      have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      have : x.1 ^ 2 + x.2 ^ 2 + 2 ≠ 0 := by positivity
      field_simp
      linear_combination (4 * x.1 ^ 2 + 4 * x.2 ^ 2) * h2)

/-- The north pole of the sphere, the point at infinity of the plane. -/
def northPole : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := spherePt 0 0 1 (by ring)

/-- The polar form of a point of the plane in coordinates. -/
theorem polar_planePt (x : ℝ × ℝ) :
    polar (planePt x) = spherePt (2 * x.1 / (x.1 ^ 2 + (x.2 + 1) ^ 2 + 1))
      (2 * (x.2 + 1) / (x.1 ^ 2 + (x.2 + 1) ^ 2 + 1))
      ((x.1 ^ 2 + (x.2 + 1) ^ 2 - 1) / (x.1 ^ 2 + (x.2 + 1) ^ 2 + 1)) (by
        have : x.1 ^ 2 + (x.2 + 1) ^ 2 + 1 ≠ 0 := by positivity
        field_simp
        ring) := by
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hd : x.1 ^ 2 + x.2 ^ 2 + 2 ≠ 0 := by positivity
  have hden : 2 + √2 * (planePt x).1 1 =
      2 * (x.1 ^ 2 + (x.2 + 1) ^ 2 + 1) / (x.1 ^ 2 + x.2 ^ 2 + 2) := by
    simp only [planePt, spherePt, vec_apply_one]
    field_simp
    linear_combination x.2 * h2
  have hd' : x.1 ^ 2 + (x.2 + 1) ^ 2 + 1 ≠ 0 := by positivity
  refine sphere_eq ?_ ?_ ?_ <;>
    simp only [polar, spherePt, vec_apply_zero, vec_apply_one, vec_apply_two] <;> rw [hden] <;>
    simp only [planePt, spherePt, vec_apply_zero, vec_apply_one, vec_apply_two] <;> field_simp
  · linear_combination x.1 * h2
  · linear_combination 2 * x.2 * h2
  · linear_combination 2 * x.2 * h2

/-- A turn about the vertical axis is joined to the identity by bijective maps. -/
theorem exists_family_polarTurn {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    ∃ H : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Continuous (uncurry H) ∧ (∀ t, Bijective (H t)) ∧ H 0 = id ∧ H 1 = polarTurn 0 ψ := by
  refine ⟨fun t => polarTurn 0 fun z => t * ψ z,
    continuous_polarTurn (α := fun _ => 0) (ψ := fun t z => t * ψ z) continuous_const
      (continuous_fst.mul (hψ.comp continuous_snd)), fun t => bijective_polarTurn _ _, ?_, ?_⟩
  · funext p
    refine (congrArg unpolar ?_).trans (unpolar_polar p)
    refine sphere_eq ?_ ?_ ?_ <;> simp [tiltTurn, tiltHeight, spherePt]
  · funext p
    simp only [one_mul]

/-- Let `c` be a continuous cut-off with `c 1 = 1` and `c s = 0` for `s ≥ 2`.  The turn of the
plane about `(0, -1)` through `k π c (r²)`, `r` the distance to the centre, extends to a map of the
sphere that is end isotopic to the torus map of the shear `(1, -k; 0, 1)`, and is joined to the
identity by bijective maps. -/
theorem exists_isEndIsotopic_turn (c : ℝ → ℝ) (hc : Continuous c) (hc1 : c 1 = 1)
    (hc2 : ∀ s, 2 ≤ s → c s = 0) (k : ℤ) :
    ∃ f g, IsEndIsotopic f g ∧ IsTorusMap g 1 (-k) 0 1 ∧ f northPole = northPole ∧
      (∃ H : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Continuous (uncurry H) ∧ (∀ t, Bijective (H t)) ∧ H 0 = id ∧ H 1 = f) ∧
      ∀ x : ℝ × ℝ, f (planePt x) = planePt
        (0 + (Real.cos (k * Real.pi * c ((x.1 - 0) ^ 2 + (x.2 - -1) ^ 2)) * (x.1 - 0) -
            Real.sin (k * Real.pi * c ((x.1 - 0) ^ 2 + (x.2 - -1) ^ 2)) * (x.2 - -1)),
          -1 + (Real.sin (k * Real.pi * c ((x.1 - 0) ^ 2 + (x.2 - -1) ^ 2)) * (x.1 - 0) +
            Real.cos (k * Real.pi * c ((x.1 - 0) ^ 2 + (x.2 - -1) ^ 2)) * (x.2 - -1))) := by
  let ψ₀ : ℝ → ℝ := fun z => k * Real.pi * c ((1 + min z (1 / 2)) / (1 - min z (1 / 2)))
  let χ : ℝ → ℝ := fun η => -k * Real.pi * max 0 (min 1 (1 / 2 - η))
  let ψ₁ : ℝ → ℝ := fun z =>
    -χ ((2 * max (-1) (min 1 z) - √2) / (2 - √2 * max (-1) (min 1 z)))
  have hs2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 two_pos
  have hsle : √(2 : ℝ) ≤ 3 / 2 := by nlinarith
  have hsge : (7 : ℝ) / 5 ≤ √2 := by nlinarith
  have hden : ∀ z : ℝ, 0 < 2 - √2 * max (-1) (min 1 z) := fun z => by
    have : max (-1 : ℝ) (min 1 z) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    nlinarith
  have hψ₀ : Continuous ψ₀ := by
    refine continuous_const.mul
      (hc.comp ((by fun_prop : Continuous _).div (by fun_prop) fun z => ?_))
    have : min z (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
    linarith
  have hχ : Continuous χ := by fun_prop
  have hψ₁ : Continuous ψ₁ :=
    (hχ.comp ((by fun_prop : Continuous _).div (by fun_prop) fun z => (hden z).ne')).neg
  have h00 : ψ₀ 0 = k * Real.pi := by simp [ψ₀, hc1]
  have h10 : ψ₁ 0 = k * Real.pi := by
    simp only [ψ₁, χ, min_eq_right zero_le_one, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
    rw [show (2 * 0 - √2) / (2 - √2 * 0) = -(√2 / 2) by ring,
      min_eq_left (by linarith), max_eq_right zero_le_one]
    ring
  have h01 : ∀ z : ℝ, 2 / 3 ≤ z → z ≤ 1 → ψ₀ z = 0 := fun z h _ => by
    simp only [ψ₀, min_eq_right (by linarith : (1 / 2 : ℝ) ≤ z)]
    rw [hc2 _ (by norm_num), mul_zero]
  -- a profile that is already turned off at the heights of the far corners, at every tilt
  let ψ₂ : ℝ → ℝ := fun z => k * Real.pi * max 0 (min 1 (1 - 3 * z))
  have hψ₂ : Continuous ψ₂ := by fun_prop
  have h20 : ψ₂ 0 = k * Real.pi := by simp [ψ₂]
  have h21 : ∀ z : ℝ, 2 / 3 ≤ z → z ≤ 1 → ψ₂ z = 0 := fun z h _ => by
    simp only [ψ₂, max_eq_left ((min_le_right _ _).trans (by linarith : (1 : ℝ) - 3 * z ≤ 0)),
      mul_zero]
  have hπ : Real.pi / 4 ∈ Icc 0 (Real.pi / 4) := ⟨by positivity, le_rfl⟩
  have h0π : (0 : ℝ) ∈ Icc 0 (Real.pi / 4) := ⟨le_rfl, by positivity⟩
  have step1 := (isEndIsotopic_polarTurn h0π h0π hψ₀ hψ₂ h00 h20 h01 h21).trans
    (isEndIsotopic_polarTurn h0π hπ hψ₂ hψ₂ h20 h20 h21 h21)
  -- at the final tilt only two heights matter
  have step2 := isEndIsotopic_polarTurn_eighth hψ₂ hψ₁ (h20.trans h10.symm) (by
    rw [h21 _ (by linarith) (by linarith)]
    simp only [ψ₁, χ, min_eq_right (by linarith : 2 * √2 / 3 ≤ (1 : ℝ)),
      max_eq_right (by linarith : (-1 : ℝ) ≤ 2 * √2 / 3)]
    have hη : (2 * (2 * √2 / 3) - √2) / (2 - √2 * (2 * √2 / 3)) = √2 / 2 := by
      rw [show √2 * (2 * √2 / 3) = 4 / 3 by linear_combination (2 / 3 : ℝ) * hs2]
      ring
    rw [hη, max_eq_left ((min_le_right _ _).trans (by linarith : (1 : ℝ) / 2 - √2 / 2 ≤ 0))]
    ring)
  -- the latitude turn
  have step3 : polarTurn (Real.pi / 4) ψ₁ = quadricTurn 0 χ := by
    funext p
    have hlev : level 0 p.1 = p.1 1 := by
      have hsum := sum_sq_sphere p
      simp only [level, zero_mul, add_zero, mul_zero, sub_zero]
      rw [Real.sqrt_sq (by positivity),
        show p.1 0 ^ 2 + p.1 2 ^ 2 + (p.1 0 ^ 2 + p.1 2 ^ 2) + 2 * p.1 1 ^ 2 = 2 by linarith,
        mul_div_cancel_right₀ _ hs0.ne']
    have hflat : flat 0 (p.1 1) = 1 := by simp [flat]
    have hd := polarDen_pos p
    have hd' : (0 : ℝ) < 2 + √2 * p.1 1 := hd
    have hb1 : p.1 1 ^ 2 ≤ 1 := by nlinarith [sum_sq_sphere p]
    have hh : ψ₁ (tiltHeight (Real.pi / 4) (polar p)) = -χ (p.1 1) := by
      have hz : tiltHeight (Real.pi / 4) (polar p) =
          (√2 + 2 * p.1 1) / (2 + √2 * p.1 1) := by
        simp only [tiltHeight, Real.sin_pi_div_four, Real.cos_pi_div_four, polar, spherePt,
          vec_apply_one, vec_apply_two]
        field_simp
        linear_combination (2 * p.1 1) * hs2
      have h1 : (√2 + 2 * p.1 1) / (2 + √2 * p.1 1) ≤ 1 := by
        rw [div_le_one hd']
        nlinarith
      have h2 : (-1 : ℝ) ≤ (√2 + 2 * p.1 1) / (2 + √2 * p.1 1) := by
        rw [le_div_iff₀ hd']
        nlinarith
      simp only [ψ₁, hz, min_eq_right h1, max_eq_right h2]
      congr 2
      field_simp
      rw [div_eq_iff (by nlinarith)]
      ring
    rw [quadricTurn, quadricVec, hlev, hflat]
    set φ := χ (p.1 1)
    have hnorm : ‖vec (p.1 0 * Real.cos φ - p.1 2 / 1 * Real.sin φ) (p.1 1)
        (1 * p.1 0 * Real.sin φ + p.1 2 * Real.cos φ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_eq]
      simp only [vec_apply_zero, vec_apply_one, vec_apply_two]
      linear_combination (p.1 0 ^ 2 + p.1 2 ^ 2) * Real.sin_sq_add_cos_sq φ + sum_sq_sphere p
    rw [toSphere, dif_neg (by intro h; rw [h, norm_zero] at hnorm; exact zero_ne_one hnorm)]
    refine Subtype.ext ?_
    simp only [hnorm, inv_one, one_smul]
    refine (congrArg Subtype.val ((congrArg unpolar ?_).trans (unpolar_polar (spherePt _ _ _ ?_))))
    · refine sphere_eq ?_ ?_ ?_ <;>
        simp only [tiltTurn, spherePt, vec_apply_zero, vec_apply_one, vec_apply_two, hh,
          Real.cos_neg, Real.sin_neg] <;>
        simp only [tiltHeight, Real.sin_pi_div_four, Real.cos_pi_div_four, polar, spherePt,
          vec_apply_zero, vec_apply_one, vec_apply_two] <;> field_simp <;> ring_nf <;>
        simp only [hs2, show √2 ^ 3 = 2 * √2 by rw [pow_succ, hs2]] <;> ring
    · linear_combination (p.1 0 ^ 2 + p.1 2 ^ 2) * Real.sin_sq_add_cos_sq φ + sum_sq_sphere p
  have hlo : ∀ η : ℝ, η ≤ -(1 / 2) → χ η = ((-k : ℤ) : ℝ) * Real.pi := fun η h => by
    simp only [χ, min_eq_left (by linarith : (1 : ℝ) ≤ 1 / 2 - η), max_eq_right zero_le_one]
    push_cast
    ring
  have hhi : ∀ η : ℝ, 1 / 2 ≤ η → χ η = 0 := fun η h => by
    simp only [χ, max_eq_left ((min_le_right _ _).trans (by linarith : (1 : ℝ) / 2 - η ≤ 0)),
      mul_zero]
  have step4 := isEndIsotopic_quadricTurn hχ hlo hhi
  -- straighten the angle
  let F : ℝ → ℝ → ℝ := fun t u => (1 - max 0 (min 1 t)) * χ (u / √(1 + u ^ 2)) +
    max 0 (min 1 t) * (((-k : ℤ) : ℝ) * Real.arccos u)
  have hFc : Continuous (uncurry F) := by
    have : Continuous fun u : ℝ => u / √(1 + u ^ 2) :=
      continuous_id.div (by fun_prop) fun u => by positivity
    exact ((by fun_prop : Continuous _).mul ((hχ.comp this).comp continuous_snd)).add
      ((by fun_prop : Continuous _).mul
        (continuous_const.mul (Real.continuous_arccos.comp continuous_snd)))
  obtain ⟨f', g', hfg, hf', hg'⟩ := exists_isEndIsotopic_twistFactor F (-k) hFc
    (fun t => by
      have : (1 : ℝ) / √(1 + 1 ^ 2) = √2 / 2 := by
        rw [show (1 : ℝ) + 1 ^ 2 = 2 by norm_num, div_eq_div_iff hs0.ne' two_ne_zero]
        linarith
      simp only [F, this, hhi _ (by linarith : (1 : ℝ) / 2 ≤ √2 / 2), Real.arccos_one]
      ring)
    (fun t => by
      have : (-1 : ℝ) / √(1 + (-1) ^ 2) = -(√2 / 2) := by
        rw [show (1 : ℝ) + (-1) ^ 2 = 2 by norm_num, ← neg_div, div_eq_div_iff hs0.ne' two_ne_zero]
        linarith
      simp only [F, this, hlo _ (by linarith : -(√2 / 2) ≤ -((1 : ℝ) / 2)), Real.arccos_neg_one]
      ring)
  have hjoin : quadricTurn 1 χ = f' := by
    funext p
    obtain ⟨x, rfl⟩ := pillow_surjective p
    rw [hf', quadricTurn_one_pillow (fun η hη => ?_)]
    · simp [twistFactor, F]
    · rcases le_total η 0 with h | h
      · rw [hlo η (by nlinarith), Real.sin_int_mul_pi]
      · rw [hhi η (by nlinarith), Real.sin_zero]
  refine ⟨polarTurn 0 ψ₀, g', (step1.trans step2).trans (step3 ▸ step4.trans (hjoin ▸ hfg)),
    ⟨by ring, 1, 1, one_pow 2, one_pow 2, fun x => ?_⟩, ?_,
    exists_family_polarTurn hψ₀, fun x => ?_⟩
  · rw [hg', twistFactor_arccos F 1 (-k) (fun u => by simp [F]) x.2]
    simp [torusFun]
  · have hp : polar northPole = northPole := by
      refine sphere_eq ?_ ?_ ?_ <;> simp [polar, northPole, spherePt]
    have ht : tiltTurn 0 ψ₀ northPole = northPole := by
      refine sphere_eq ?_ ?_ ?_ <;> simp [tiltTurn, tiltHeight, northPole, spherePt]
    rw [polarTurn, hp, ht]
    conv_rhs => rw [← unpolar_polar northPole, hp]
  · set R := (x.1 - 0) ^ 2 + (x.2 - -1) ^ 2 with hR
    have hR' : x.1 ^ 2 + (x.2 + 1) ^ 2 = R := by rw [hR]; ring
    have hR0 : 0 ≤ R := by rw [hR]; positivity
    set a := k * Real.pi * c R with ha
    have hz : ψ₀ (tiltHeight 0 (polar (planePt x))) = a := by
      simp only [polar_planePt, tiltHeight, spherePt, vec_apply_one, vec_apply_two, Real.sin_zero,
        Real.cos_zero, zero_mul, one_mul, zero_add, hR', ψ₀, ha]
      congr 1
      by_cases h : (R - 1) / (R + 1) ≤ 1 / 2
      · rw [min_eq_left h]
        congr 1
        field_simp
        ring
      · rw [min_eq_right (le_of_lt (not_le.1 h))]
        rw [not_le, lt_div_iff₀ (by linarith)] at h
        rw [hc2 _ (by norm_num), hc2 R (by linarith)]
    rw [polarTurn]
    conv_rhs => rw [← unpolar_polar (planePt _)]
    congr 1
    have hnew : (0 + (Real.cos a * (x.1 - 0) - Real.sin a * (x.2 - -1))) ^ 2 +
        (-1 + (Real.sin a * (x.1 - 0) + Real.cos a * (x.2 - -1)) + 1) ^ 2 = R := by
      rw [hR]
      linear_combination ((x.1 - 0) ^ 2 + (x.2 - -1) ^ 2) * Real.sin_sq_add_cos_sq a
    simp only [tiltTurn, hz]
    refine sphere_eq ?_ ?_ ?_ <;>
      simp only [polar_planePt, tiltHeight, spherePt, vec_apply_zero, vec_apply_one, vec_apply_two,
        hnew, hR', Real.sin_zero, Real.cos_zero] <;> field_simp <;> ring

end Knot.TwoBridgeCover
