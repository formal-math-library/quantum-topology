/-
A closed band of the thickened plane along the unit circle whose framing makes one full turn.
-/
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.VerticalTangle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The band along the unit circle with a turning framing

The band of half-width `1 / 2` along the unit circle at height `0` whose field makes one full
turn about the circle, as a band family and as a stated tangle of the thickened plane, with the
points of it over the two rays of the first axis and over the diagonal ray.

## Main definitions and results

* `Skein.MixedBand.ribbon`: the band and the band turned over.
* `Skein.MixedBand.tangle`: the band as a stated tangle of the plane.
* `Skein.MixedBand.ray`: the two open rays of the first axis.
* `Skein.MixedBand.sin_cos_of_mem_diagonal`: the angle of a point of the band over the diagonal.
-/

open scoped Manifold ContDiff Topology
open Set Real

noncomputable section

namespace Skein.MixedBand

/-- The unit circle of the plane at the height `0`. -/
def core (θ : ℝ) : (ℝ × ℝ) × ℝ :=
  ((cos θ, sin θ), 0)

/-- A field along the unit circle that turns once about it: at the angle `θ` it is the vertical
unit vector turned by `θ` towards the outward radius. -/
def field (θ : ℝ) : (ℝ × ℝ) × ℝ :=
  ((sin θ * cos θ, sin θ * sin θ), cos θ)

/-- The band of half-width `1 / 2` along the unit circle in the direction of `ε` times the
turning field. -/
def ribbon (ε : ℝ) : Fin 1 → ℝ × ℝ → (ℝ × ℝ) × ℝ :=
  curveBand (fun _ => core) (fun _ => ε • field) (1 / 2)

/-- The coordinates of a point of the band. -/
theorem ribbon_apply (ε : ℝ) (i : Fin 1) (t s : ℝ) :
    ribbon ε i (t, s) =
      (((1 + ε * s / 2 * sin (2 * π * t)) * cos (2 * π * t),
        (1 + ε * s / 2 * sin (2 * π * t)) * sin (2 * π * t)), ε * s / 2 * cos (2 * π * t)) := by
  simp only [ribbon, curveBand_apply, core, field, Pi.smul_apply, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul, zero_add, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> ring

/-- The circle is a smooth curve. -/
theorem contDiff_core : ContDiff ℝ ∞ core := by
  unfold core
  fun_prop

/-- The turning field is smooth. -/
theorem contDiff_field : ContDiff ℝ ∞ field := by
  unfold field
  fun_prop

/-- The circle has period `2π`. -/
theorem periodic_core : Function.Periodic core (2 * π) := fun θ => by
  simp [core]

/-- The turning field has period `2π`. -/
theorem periodic_field : Function.Periodic field (2 * π) := fun θ => by
  simp [field]

/-- The velocity of the circle. -/
theorem hasDerivAt_core (θ : ℝ) : HasDerivAt core ((-sin θ, cos θ), 0) θ :=
  ((hasDerivAt_cos θ).prodMk (hasDerivAt_sin θ)).prodMk (hasDerivAt_const θ (0 : ℝ))

/-- The derivative of the turning field. -/
theorem hasDerivAt_field (θ : ℝ) :
    HasDerivAt field
      ((cos θ * cos θ + sin θ * -sin θ, cos θ * sin θ + sin θ * cos θ), -sin θ) θ :=
  ((((hasDerivAt_sin θ).mul (hasDerivAt_cos θ)).prodMk
    ((hasDerivAt_sin θ).mul (hasDerivAt_sin θ))).prodMk (hasDerivAt_cos θ))

/-- The points of the annuli along the unit circle in the direction of the turning field are
distinct as long as the distance to the circle is at most `1 / 2`. -/
theorem eq_of_core_add_smul_field {s t a b : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2)
    (h : core s + a • field s = core t + b • field t) :
    a = b ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  simp only [core, field, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, zero_add,
    Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hs := sin_sq_add_cos_sq s
  have ht := sin_sq_add_cos_sq t
  have hss := abs_le.1 (abs_sin_le_one s)
  have hst := abs_le.1 (abs_sin_le_one t)
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have hA : 0 < 1 + a * sin s := by nlinarith
  have hB : 0 < 1 + b * sin t := by nlinarith
  have hAB : 1 + a * sin s = 1 + b * sin t := by
    have h4 : (1 + a * sin s) ^ 2 = (1 + b * sin t) ^ 2 := by
      have e1 : (1 + a * sin s) ^ 2 =
          (cos s + a * (sin s * cos s)) ^ 2 + (sin s + a * (sin s * sin s)) ^ 2 := by
        linear_combination (-(1 + a * sin s) ^ 2) * hs
      have e2 : (1 + b * sin t) ^ 2 =
          (cos t + b * (sin t * cos t)) ^ 2 + (sin t + b * (sin t * sin t)) ^ 2 := by
        linear_combination (-(1 + b * sin t) ^ 2) * ht
      rw [e1, e2, h1, h2]
    nlinarith
  have hc : cos s = cos t := by
    have : (1 + a * sin s) * cos s = (1 + a * sin s) * cos t := by
      linear_combination h1 - cos t * hAB
    exact mul_left_cancel₀ hA.ne' this
  have hsn : sin s = sin t := by
    have : (1 + a * sin s) * sin s = (1 + a * sin s) * sin t := by
      linear_combination h2 - sin t * hAB
    exact mul_left_cancel₀ hA.ne' this
  refine ⟨?_, ?_⟩
  · have e1 : (a - b) * sin t = 0 := by rw [hsn] at hAB; linear_combination hAB
    have e2 : (a - b) * cos t = 0 := by rw [hc] at h3; linear_combination h3
    have : (a - b) ^ 2 = 0 := by
      linear_combination (a - b) ^ 2 * (-ht) + (a - b) * sin t * e1 + (a - b) * cos t * e2
    nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
  · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hsn)
    exact ⟨k, by rw [hk]; ring⟩

/-- The two partial derivatives of the map `(θ, a) ↦ core θ + a • field θ` are linearly
independent as long as `|a| ≤ 1 / 2`. -/
theorem eq_zero_of_smul_add_smul_eq_zero {θ a x y : ℝ} (ha : |a| ≤ 1 / 2)
    (h : x • (((-sin θ, cos θ), 0) + a •
        ((cos θ * cos θ + sin θ * -sin θ, cos θ * sin θ + sin θ * cos θ), -sin θ) :
          (ℝ × ℝ) × ℝ) + y • field θ = 0) : x = 0 ∧ y = 0 := by
  simp only [field, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, zero_add, Prod.mk_eq_zero] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hs := sin_sq_add_cos_sq θ
  have hss := abs_le.1 (abs_sin_le_one θ)
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  have hA : 0 < 1 + a * sin θ := by nlinarith
  have hx : x * (1 + a * sin θ) = 0 := by
    linear_combination (-sin θ) * h1 + cos θ * h2 + (-x * (1 + a * sin θ)) * hs
  have hx0 : x = 0 := by
    rcases mul_eq_zero.1 hx with h | h
    · exact h
    · exact absurd h hA.ne'
  subst hx0
  refine ⟨rfl, ?_⟩
  have e2 : y * (sin θ * sin θ) = 0 := by linear_combination h2
  have e3 : y * cos θ = 0 := by linear_combination h3
  linear_combination (-y) * hs + e2 + cos θ * e3

/-- The band along the unit circle in the direction of the turning field, or of its opposite,
is an embedded annulus of the normed space `(ℝ × ℝ) × ℝ`. -/
theorem isBandFamily_ribbon_self {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    IsBandFamily 𝓘(ℝ, (ℝ × ℝ) × ℝ) (ribbon ε) := by
  have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have habs : ∀ a : ℝ, |a| ≤ 1 / 2 → |a * ε| ≤ 1 / 2 := fun a ha => by
    rwa [abs_mul, hε1, mul_one]
  refine isBandFamily_curveBand (ε := 1 / 2) (fun _ => contDiff_core)
    (fun _ => contDiff_field.const_smul ε) (fun _ => periodic_core)
    (fun _ θ => by simp only [periodic_field θ])
    (by norm_num) le_rfl (fun i j s t a b ha hb h => ?_) (fun i t a ha => ?_)
  · have h' : core s + (a * ε) • field s = core t + (b * ε) • field t := by
      rw [mul_smul, mul_smul]
      exact h
    obtain ⟨hab, hk⟩ := eq_of_core_add_smul_field (habs a ha) (habs b hb) h'
    exact ⟨Subsingleton.elim i j, mul_right_cancel₀ hε0 hab, hk⟩
  · have hd : deriv (fun y => ε • field y) t =
        ε • (((cos t * cos t + sin t * -sin t, cos t * sin t + sin t * cos t), -sin t) :
          (ℝ × ℝ) × ℝ) := ((hasDerivAt_field t).const_smul ε).deriv
    rw [(hasDerivAt_core t).deriv, hd, LinearIndependent.pair_iff]
    intro x y hxy
    have h2 : x • (((-sin t, cos t), 0) + (a * ε) •
        ((cos t * cos t + sin t * -sin t, cos t * sin t + sin t * cos t), -sin t) :
          (ℝ × ℝ) × ℝ) + (y * ε) • field t = 0 := by
      rw [mul_smul, mul_smul]
      exact hxy
    obtain ⟨hx, hy⟩ := eq_zero_of_smul_add_smul_eq_zero (habs a ha) h2
    exact ⟨hx, (mul_eq_zero.1 hy).resolve_right hε0⟩

/-- The band along the unit circle in the direction of the turning field, or of its opposite,
is an embedded annulus of the thickened plane. -/
theorem isBandFamily_ribbon {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    IsBandFamily (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (ribbon ε) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact isBandFamily_ribbon_self hε

/-- The set swept out by the band: the points at distance at most `1 / 2` from the unit circle
along the turning field.  The band in the direction of the opposite field sweeps out the same
set. -/
theorem bandSet_ribbon {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    bandSet (ribbon ε) = {x | ∃ θ a : ℝ, |a| ≤ 1 / 2 ∧ core θ + a • field θ = x} := by
  have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [ribbon, bandSet_curveBand _ _ (by norm_num)]
  ext x
  constructor
  · rintro ⟨-, θ, a, ha, rfl⟩
    exact ⟨θ, a * ε, by rwa [abs_mul, hε1, mul_one], by rw [mul_smul]; rfl⟩
  · rintro ⟨θ, a, ha, rfl⟩
    refine ⟨0, θ, a * ε, by rwa [abs_mul, hε1, mul_one], ?_⟩
    simp only [Pi.smul_apply, smul_smul, mul_assoc, hεε, mul_one]

/-- The open ray of the first axis of the plane on the side of the sign `δ`. -/
def ray (δ : ℝ) : Set (ℝ × ℝ) :=
  {z | z.2 = 0 ∧ 0 < δ * z.1}

/-- The point `(δ, 0)` lies on the ray of sign `δ`. -/
theorem mem_ray_self {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) : ((δ, 0) : ℝ × ℝ) ∈ ray δ := by
  rcases hδ with rfl | rfl <;> simp [ray]

/-- Over a point `core θ + a • field θ` of the band that lies over the ray of sign `δ`, the angle
`θ` is that of the point `(δ, 0)`. -/
theorem sin_cos_of_mem_ray {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) {θ a : ℝ} (ha : |a| ≤ 1 / 2)
    (h : (core θ + a • field θ).1 ∈ ray δ) : sin θ = 0 ∧ cos θ = δ := by
  simp only [core, field, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, ray, mem_ofPred_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hs := sin_sq_add_cos_sq θ
  have hss := abs_le.1 (abs_sin_le_one θ)
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  have hA : 0 < 1 + a * sin θ := by nlinarith
  have h0 : sin θ = 0 := by
    have : (1 + a * sin θ) * sin θ = 0 := by linear_combination h1
    exact (mul_eq_zero.1 this).resolve_left hA.ne'
  refine ⟨h0, ?_⟩
  rw [h0] at hs h2
  have hc : cos θ = 1 ∨ cos θ = -1 := by
    have : (cos θ - 1) * (cos θ + 1) = 0 := by linear_combination hs
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hδ with rfl | rfl <;> rcases hc with hc | hc <;> rw [hc] at h2 ⊢ <;>
    first | rfl | norm_num at h2

/-- The points of the band over the ray of sign `δ` lie over the point `(δ, 0)`, at heights
between `-1 / 2` and `1 / 2`. -/
theorem eq_of_mem_bandSet_of_mem_ray {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ bandSet (ribbon 1)) (hxr : x.1 ∈ ray δ) : x.1 = (δ, 0) ∧ |x.2| ≤ 1 / 2 := by
  rw [bandSet_ribbon (Or.inl rfl)] at hx
  obtain ⟨θ, a, ha, rfl⟩ := hx
  obtain ⟨h0, hc⟩ := sin_cos_of_mem_ray hδ ha hxr
  have hδ1 : |δ| = 1 := by rcases hδ with rfl | rfl <;> simp
  simp only [core, field, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, h0, hc, zero_add,
    Prod.mk.injEq]
  refine ⟨⟨by ring, by ring⟩, ?_⟩
  rwa [abs_mul, hδ1, mul_one]

/-- A point of the band, written in the coordinates of the circle and of the field. -/
theorem ribbon_eq_core_add (ε : ℝ) (i : Fin 1) (t s : ℝ) :
    ribbon ε i (t, s) = core (2 * π * t) + (1 / 2 * s * ε) • field (2 * π * t) := by
  rw [ribbon, curveBand_apply, Pi.smul_apply, smul_smul]

/-- A point of the band over the ray of sign `δ` has the angle of the point `(δ, 0)`. -/
theorem sin_cos_of_ribbon_mem_ray {ε δ : ℝ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    {i : Fin 1} {t s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (h : (ribbon ε i (t, s)).1 ∈ ray δ) :
    sin (2 * π * t) = 0 ∧ cos (2 * π * t) = δ := by
  have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  rw [ribbon_eq_core_add] at h
  refine sin_cos_of_mem_ray hδ ?_ h
  rw [abs_mul, abs_mul, hε1, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have := abs_le.2 hs
  linarith

/-- The band along the unit circle with the turning field, as a stated tangle of the plane; it
has no ends. -/
def tangle : StatedSurfaceTangle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  linkTangle (𝓘(ℝ, ℝ × ℝ).boundary (ℝ × ℝ)) ℤˣ (isBandFamily_ribbon (Or.inl rfl))

/-- The points of the tangle are those of the band. -/
theorem tangle_fst : tangle.1.1 = bandSet (ribbon 1) :=
  rfl

/-- A point `core θ + a • field θ` of the band over the open diagonal ray has an angle `θ` whose
sine and cosine are equal and positive. -/
theorem sin_cos_of_mem_diagonal {θ a : ℝ} (ha : |a| ≤ 1 / 2)
    (h : (core θ + a • field θ).1.1 = (core θ + a • field θ).1.2)
    (hpos : 0 < (core θ + a • field θ).1.1) :
    sin θ = cos θ ∧ 0 < cos θ ∧ cos θ ^ 2 = 1 / 2 := by
  simp only [core, field, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h hpos
  have hss := abs_le.1 (abs_sin_le_one θ)
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  have hA : 0 < 1 + a * sin θ := by nlinarith
  have he : sin θ = cos θ :=
    (mul_left_cancel₀ hA.ne' (by linear_combination h : (1 + a * sin θ) * cos θ =
      (1 + a * sin θ) * sin θ)).symm
  refine ⟨he, ?_, ?_⟩
  · nlinarith
  · have := sin_sq_add_cos_sq θ
    rw [he] at this
    linarith

/-- The points of the band over the open diagonal ray are determined by their heights. -/
theorem eq_of_mem_diagonal {x y : (ℝ × ℝ) × ℝ} (hx : x ∈ bandSet (ribbon 1))
    (hy : y ∈ bandSet (ribbon 1)) (hxd : x.1.1 = x.1.2 ∧ 0 < x.1.1)
    (hyd : y.1.1 = y.1.2 ∧ 0 < y.1.1) (h : x.2 = y.2) : x = y := by
  rw [bandSet_ribbon (Or.inl rfl)] at hx hy
  obtain ⟨θ, a, ha, rfl⟩ := hx
  obtain ⟨θ', a', ha', rfl⟩ := hy
  obtain ⟨hs, hc, hc2⟩ := sin_cos_of_mem_diagonal ha hxd.1 hxd.2
  obtain ⟨hs', hc', hc2'⟩ := sin_cos_of_mem_diagonal ha' hyd.1 hyd.2
  have hcc : cos θ = cos θ' := by nlinarith
  simp only [core, field, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, zero_add] at h
  rw [hcc] at h
  have haa : a = a' := mul_right_cancel₀ hc'.ne' h
  simp only [core, field, hs, hs', hcc, haa]

/-- The point of the circle on the diagonal is a point of the band, and the band has no other
point over it. -/
theorem mem_bandSet_diagonal :
    ((((√2 / 2, √2 / 2) : ℝ × ℝ), 0) : (ℝ × ℝ) × ℝ) ∈ bandSet (ribbon 1) ∧
      ∀ h : ℝ, (((√2 / 2, √2 / 2) : ℝ × ℝ), h) ∈ bandSet (ribbon 1) → h = 0 := by
  rw [bandSet_ribbon (Or.inl rfl)]
  refine ⟨⟨π / 4, 0, by norm_num, by simp [core]⟩, ?_⟩
  rintro h ⟨θ, a, ha, he⟩
  have hpos : (0 : ℝ) < √2 / 2 := by positivity
  obtain ⟨hs, hc, hc2⟩ := sin_cos_of_mem_diagonal ha (by rw [he]) (by rw [he]; exact hpos)
  simp only [core, field, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, zero_add,
    Prod.mk.injEq] at he
  obtain ⟨⟨h1, -⟩, h3⟩ := he
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hct : cos θ = √2 / 2 := by nlinarith
  rw [hs, hct] at h1
  have ha0 : a * (√2 / 2 * (√2 / 2)) = 0 := by linarith
  have : a = 0 := by nlinarith
  rw [this, zero_mul] at h3
  exact h3.symm

end Skein.MixedBand
