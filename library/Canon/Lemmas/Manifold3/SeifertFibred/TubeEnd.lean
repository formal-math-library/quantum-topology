import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Manifold3.SeifertFibred.Base

/-!
# The ends of a linear gluing of two fibred tubes

A point of a tube of type `(p, q)` off the core has two angles, `d ^ q * w ^ (-p)` below and,
for `q * β + p * α = ± 1`, the vertical `d ^ α * w ^ β`.  If a pair `(x, y)` of circle coordinates
on `ℂ × ℂ` gives the first as `x ^ q * y ^ (-q')` and the second as `x ^ α * y ^ α'`, then the
point is `(x * y ^ k, y ^ m)` for the exponents `m = ε * (q * α' + q' * α)` and
`k = ε * (p * α' - β * q')`, and this map extends over `x = 0` onto the core.

## Main results

* `Manifold3.SeifertFibration.IsTube.exists_end`: the map near the core.
* `Manifold3.SeifertFibration.IsTube.exists_vertical`: the vertical angle on a collar of fibres
  in the tube.
-/

open Set Function Topology
open Jordan (dir)

namespace Manifold3

section Group

variable {G : Type*} [CommGroup G]

/-- Powers of two monomials combine to a monomial. -/
theorem mul_zpow_mul_zpow (x y : G) (a b a' b' c c' : ℤ) :
    (x ^ a * y ^ b) ^ c * (x ^ a' * y ^ b') ^ c' =
      x ^ (a * c + a' * c') * y ^ (b * c + b' * c') := by
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
    ← zpow_add, ← zpow_add]

/-- For coprime exponents, `x ^ b = y ^ a` makes `x` and `y` the `a`-th and `b`-th power of one
element. -/
theorem exists_eq_zpow_and_eq_zpow {a b : ℤ} (h : IsCoprime a b) {x y : G}
    (hxy : x ^ b = y ^ a) : ∃ θ, x = θ ^ a ∧ y = θ ^ b := by
  obtain ⟨A, B, hAB⟩ := h
  refine ⟨x ^ A * y ^ B, ?_, ?_⟩
  · rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm B a, zpow_mul y a, ← hxy, ← zpow_mul,
      ← zpow_add, show A * a + b * B = 1 by linear_combination hAB, zpow_one]
  · rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm A b, zpow_mul x b, hxy, ← zpow_mul,
      ← zpow_add, show a * A + B * b = 1 by linear_combination hAB, zpow_one]

variable {q p α β ε : ℤ}

/-- A unimodular pair of monomials determines its arguments. -/
theorem eq_of_unimodular (hdet : q * β + p * α = ε) (hε : ε * ε = 1) (d w : G) :
    d = ((d ^ q * w ^ (-p)) ^ β * (d ^ α * w ^ β) ^ p) ^ ε ∧
      w = ((d ^ q * w ^ (-p)) ^ (-α) * (d ^ α * w ^ β) ^ q) ^ ε := by
  constructor
  · rw [mul_zpow_mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul,
      show (q * β + α * p) * ε = 1 by linear_combination ε * hdet + hε,
      show (-p * β + β * p) * ε = 0 by ring, zpow_one, zpow_zero, mul_one]
  · rw [mul_zpow_mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul,
      show (q * -α + α * q) * ε = 0 by ring,
      show (-p * -α + β * q) * ε = 1 by linear_combination ε * hdet + hε, zpow_one, zpow_zero,
      one_mul]

variable {q' α' m k : ℤ}

/-- The substitution `(x * y ^ k, y ^ m)` in the two monomials. -/
theorem monomials_end (hdet : q * β + p * α = ε) (hε : ε * ε = 1)
    (hm : m = ε * (q * α' + q' * α)) (hk : k = ε * (p * α' - β * q')) (x y : G) :
    (x * y ^ k) ^ q * (y ^ m) ^ (-p) = x ^ q * y ^ (-q') ∧
      (x * y ^ k) ^ α * (y ^ m) ^ β = x ^ α * y ^ α' := by
  subst hm hk
  constructor
  · rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_assoc, ← zpow_add]
    congr 2
    linear_combination (-q') * ε * hdet - q' * hε
  · rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_assoc, ← zpow_add]
    congr 2
    linear_combination α' * ε * hdet + α' * hε

/-- The common kernel of the two monomials is `(η ^ (-k), η)` with `η ^ m = 1`. -/
theorem monomials_eq_one_iff (hdet : q * β + p * α = ε) (hε : ε * ε = 1)
    (hm : m = ε * (q * α' + q' * α)) (hk : k = ε * (p * α' - β * q')) (x y : G) :
    x ^ q * y ^ (-q') = 1 ∧ x ^ α * y ^ α' = 1 ↔ y ^ m = 1 ∧ x = y ^ (-k) := by
  obtain ⟨h₁, h₂⟩ := monomials_end hdet hε hm hk x y
  rw [← h₁, ← h₂, zpow_neg y k]
  constructor
  · rintro ⟨e₁, e₂⟩
    obtain ⟨f₁, f₂⟩ := eq_of_unimodular hdet hε (x * y ^ k) (y ^ m)
    rw [e₁, e₂] at f₁ f₂
    simp only [one_zpow, mul_one] at f₁ f₂
    exact ⟨f₂, eq_inv_of_mul_eq_one_left f₁⟩
  · rintro ⟨e₁, e₂⟩
    simp [e₁, e₂]

end Group

/-- The direction of a rotated point. -/
theorem dir_circle_mul (θ : Circle) {z : ℂ} (hz : z ≠ 0) : dir ((θ : ℂ) * z) = θ * dir z := by
  refine Circle.ext ?_
  rw [Jordan.coe_dir (mul_ne_zero (Circle.coe_ne_zero θ) hz), Circle.coe_mul, Jordan.coe_dir hz,
    norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]

/-- Points of one norm differ by the quotient of their directions. -/
theorem eq_dir_div_mul {z z' : ℂ} (hz : z ≠ 0) (h : ‖z'‖ = ‖z‖) :
    z' = ((dir z' / dir z : Circle) : ℂ) * z := by
  have hz' : z' ≠ 0 := norm_ne_zero_iff.1 (h ▸ norm_ne_zero_iff.2 hz)
  have e := Jordan.norm_mul_dir hz
  have e' := Jordan.norm_mul_dir hz'
  rw [h] at e'
  rw [Circle.coe_div, div_mul_eq_mul_div, eq_div_iff (Circle.coe_ne_zero _)]
  linear_combination (dir z' : ℂ) * e - (dir z : ℂ) * e'

/-- Points of the unit sphere with one ratio of norms of the coordinates have the same norms. -/
theorem norm_eq_of_ratio_eq {z z' : ℂ × ℂ} (hn : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1)
    (hn' : ‖z'.1‖ ^ 2 + ‖z'.2‖ ^ 2 = 1) (h : z.2 ≠ 0) (h' : z'.2 ≠ 0)
    (hr : ‖z'.1‖ / ‖z'.2‖ = ‖z.1‖ / ‖z.2‖) : ‖z'.1‖ = ‖z.1‖ ∧ ‖z'.2‖ = ‖z.2‖ := by
  have h2 : ‖z'.2‖ = ‖z.2‖ := by
    rw [div_eq_div_iff (norm_ne_zero_iff.2 h') (norm_ne_zero_iff.2 h)] at hr
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    linear_combination ‖z.2‖ ^ 2 * hn' - ‖z'.2‖ ^ 2 * hn -
      (‖z'.1‖ * ‖z.2‖ + ‖z.1‖ * ‖z'.2‖) * hr
  rw [h2] at hr
  exact ⟨(div_left_inj' (norm_ne_zero_iff.2 h)).1 hr, h2⟩

variable {p : ℤ} {q : ℕ}

/-- The model projection in polar coordinates. -/
theorem tubeProj_eq_polar {a : ℂ × Circle} (ha : a.1 ≠ 0) :
    tubeProj p q a = ((‖a.1‖ ^ q : ℝ) : ℂ) * ((dir a.1 ^ (q : ℤ) * a.2 ^ (-p) : Circle) : ℂ) := by
  rw [tubeProj, Circle.coe_mul, zpow_natCast, Circle.coe_pow, ← mul_assoc, Complex.ofReal_pow,
    ← mul_pow, Jordan.norm_mul_dir ha]

/-- Points off the core with one projection have one angle below. -/
theorem angle_eq_of_tubeProj_eq {a b : ℂ × Circle} (ha : a.1 ≠ 0) (hb : b.1 ≠ 0)
    (h : tubeProj p q a = tubeProj p q b) :
    ‖a.1‖ ^ q = ‖b.1‖ ^ q ∧ dir a.1 ^ (q : ℤ) * a.2 ^ (-p) = dir b.1 ^ (q : ℤ) * b.2 ^ (-p) := by
  have hn : ‖a.1‖ ^ q = ‖b.1‖ ^ q := by
    rw [← norm_tubeProj (p := p), ← norm_tubeProj (p := p), h]
  rw [tubeProj_eq_polar ha, tubeProj_eq_polar hb, hn] at h
  refine ⟨hn, Circle.coe_injective (mul_left_cancel₀ ?_ h)⟩
  exact_mod_cast pow_ne_zero q (norm_ne_zero_iff.2 hb)

/-- Two points off the core with one projection and one vertical angle are equal. -/
theorem eq_of_tubeProj_eq_of_vertical {α β ε : ℤ} (hq : q ≠ 0) (hdet : q * β + p * α = ε)
    (hε : ε * ε = 1) {a b : ℂ × Circle} (ha : a.1 ≠ 0) (hb : b.1 ≠ 0)
    (h : tubeProj p q a = tubeProj p q b)
    (hv : dir a.1 ^ α * a.2 ^ β = dir b.1 ^ α * b.2 ^ β) : a = b := by
  obtain ⟨hn, hu⟩ := angle_eq_of_tubeProj_eq ha hb h
  obtain ⟨hda, hwa⟩ := eq_of_unimodular hdet hε (dir a.1) a.2
  obtain ⟨hdb, hwb⟩ := eq_of_unimodular hdet hε (dir b.1) b.2
  rw [hu, hv] at hda hwa
  refine Prod.ext ?_ (hwa.trans hwb.symm)
  rw [← Jordan.norm_mul_dir ha, ← Jordan.norm_mul_dir hb, hda.trans hdb.symm,
    (pow_left_inj₀ (norm_nonneg a.1) (norm_nonneg b.1) hq).1 hn]

/-- The positive function `s ↦ s / √(ρ ^ 2 - s ^ 2)` inverts the radial part of the disc map. -/
theorem radial_inverse {ρ : ℝ} (hρ : 0 < ρ) (R : ℝ) :
    ρ * R / √(1 + R ^ 2) < ρ ∧
      ρ * R / √(1 + R ^ 2) / √(ρ ^ 2 - (ρ * R / √(1 + R ^ 2)) ^ 2) = R := by
  have h1 : 0 < √(1 + R ^ 2) := by positivity
  have h2 : √(1 + R ^ 2) ^ 2 = 1 + R ^ 2 := Real.sq_sqrt (by positivity)
  have h3 : R < √(1 + R ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
  have h4 : ρ ^ 2 - (ρ * R / √(1 + R ^ 2)) ^ 2 = (ρ / √(1 + R ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, h2]
    field_simp
    ring
  refine ⟨by rw [div_lt_iff₀ h1]; exact mul_lt_mul_of_pos_left h3 hρ, ?_⟩
  rw [h4, Real.sqrt_sq (by positivity)]
  field_simp

/-- The disc map in polar coordinates. -/
theorem discMap_ofReal_mul {ρ R : ℝ} (hR : 0 ≤ R) (u : Circle) :
    discMap 0 ρ ((R : ℂ) * u) = ((ρ * R / √(1 + R ^ 2) : ℝ) : ℂ) * u := by
  rw [discMap, zero_add, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hR]
  push_cast
  ring

/-- The radius in a tube over the radius `s` of the disc of radius `ρ`. -/
theorem discMap_tubeProj_eq {ρ s : ℝ} (hs : 0 ≤ s) (hsρ : s < ρ) (hq : q ≠ 0) (d w : Circle) :
    discMap 0 ρ (tubeProj p q (((((s / √(ρ ^ 2 - s ^ 2)) ^ (q : ℝ)⁻¹ : ℝ) : ℂ) * (d : ℂ), w))) =
      (s : ℂ) * ((d ^ (q : ℤ) * w ^ (-p) : Circle) : ℂ) := by
  set R := s / √(ρ ^ 2 - s ^ 2) with hR
  have h0 : 0 < ρ ^ 2 - s ^ 2 := by nlinarith
  have hR0 : 0 ≤ R := by positivity
  have h1 : √(1 + R ^ 2) = ρ / √(ρ ^ 2 - s ^ 2) := by
    rw [hR, div_pow, Real.sq_sqrt h0.le, one_add_div h0.ne', sub_add_cancel,
      Real.sqrt_div (sq_nonneg ρ), Real.sqrt_sq (hs.trans hsρ.le)]
  have h2 : tubeProj p q (((R ^ (q : ℝ)⁻¹ : ℝ) : ℂ) * (d : ℂ), w) =
      (R : ℂ) * ((d ^ (q : ℤ) * w ^ (-p) : Circle) : ℂ) := by
    rw [tubeProj, mul_pow, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow hR0 hq, Circle.coe_mul,
      zpow_natCast, Circle.coe_pow, mul_assoc]
  rw [h2, discMap_ofReal_mul hR0, h1, hR]
  congr 2
  have hρ : ρ ≠ 0 := (hs.trans_lt hsρ).ne'
  have h3 : √(ρ ^ 2 - s ^ 2) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  field_simp

namespace SeifertFibration

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} {φ : ℂ × Circle → M} {ρ : ℝ}
  {j : ℂ → Quotient S.fibres}

/-- A point over the disc of an adapted tube lies in the tube. -/
theorem IsTube.exists_eq_of_fibreMk_eq (h : S.IsTube p q φ) (hρ : 0 < ρ)
    (hφ : ∀ a, S.fibreMk (φ a) = j (discMap 0 ρ (tubeProj p q a))) {x : M} {v : ℂ}
    (hv : ‖v‖ < ρ) (hx : S.fibreMk x = j v) :
    ∃ a, φ a = x ∧ discMap 0 ρ (tubeProj p q a) = v := by
  have hr : v ∈ range (discMap 0 ρ) := by
    rw [discMap_eq_univBall 0 hρ, ← image_univ,
      ← OpenPartialHomeomorph.univBall_source (0 : ℂ) ρ,
      OpenPartialHomeomorph.image_source_eq_target,
      OpenPartialHomeomorph.univBall_target 0 hρ]
    exact mem_ball_zero_iff.2 hv
  obtain ⟨w, rfl⟩ := hr
  obtain ⟨a, rfl⟩ := tubeProj_surjective (p := p) h.ne_zero w
  obtain ⟨θ, hθ⟩ := (h.rel_iff a x).mp (S.fibreMk_eq_iff.mp ((hφ a).trans hx.symm))
  exact ⟨tubeAct p q θ a, hθ.symm, by rw [tubeProj_tubeAct]⟩

variable {q' m k : ℤ} {s₀ : ℝ}

/-- **The end of a linear gluing.**  On the pairs `(z₁, z₂)` with `‖z₁‖ ≤ s₀ * ‖z₂‖` the map
`(ζ₁ * ζ₂ ^ k, ζ₂ ^ m)` into an adapted tube, radial along the first coordinate, lies over
`s * ζ₁ ^ q * ζ₂ ^ (-q')`, meets every point over the disc of radius `s₀`, and identifies two
points of the unit sphere exactly if they differ by `(η ^ (-k), η)` with `η ^ m = 1`. -/
theorem IsTube.exists_end (h : S.IsTube p q φ) (hρ : 0 < ρ)
    (hφ : ∀ a, S.fibreMk (φ a) = j (discMap 0 ρ (tubeProj p q a))) (hs : 0 ≤ s₀) (hsρ : s₀ < ρ)
    (hmk : (q : ℤ) * k - p * m = -q') (hm : m ≠ 0) :
    ∃ E : ℂ × ℂ → M, ContinuousOn E {z | z.2 ≠ 0 ∧ ‖z.1‖ ≤ s₀ * ‖z.2‖} ∧
      (∀ z, z.2 ≠ 0 → ‖z.1‖ ≤ s₀ * ‖z.2‖ → S.fibreMk (E z) =
        j (((‖z.1‖ / ‖z.2‖ : ℝ) : ℂ) * ((dir z.1 ^ (q : ℤ) * dir z.2 ^ (-q') : Circle) : ℂ))) ∧
      (∀ x v, ‖v‖ ≤ s₀ → S.fibreMk x = j v → ∃ z, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1 ∧ z.2 ≠ 0 ∧
        ‖z.1‖ ≤ s₀ * ‖z.2‖ ∧ E z = x) ∧
      (∀ z z', ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1 → ‖z'.1‖ ^ 2 + ‖z'.2‖ ^ 2 = 1 →
        z.2 ≠ 0 → ‖z.1‖ ≤ s₀ * ‖z.2‖ → z'.2 ≠ 0 → ‖z'.1‖ ≤ s₀ * ‖z'.2‖ →
        (E z = E z' ↔ ∃ η : Circle, η ^ m = 1 ∧
          z'.1 = ((η ^ (-k) : Circle) : ℂ) * z.1 ∧ z'.2 = (η : ℂ) * z.2)) ∧
      ∀ z, z.1 ≠ 0 → z.2 ≠ 0 → ‖z.1‖ ≤ s₀ * ‖z.2‖ → ∃ a, E z = φ a ∧ a.1 ≠ 0 ∧
        dir a.1 = dir z.1 * dir z.2 ^ k ∧ a.2 = dir z.2 ^ m := by
  let Λ : ℝ → ℝ := fun s => (s / √(ρ ^ 2 - s ^ 2)) ^ (q : ℝ)⁻¹
  let a : ℂ × ℂ → ℂ × Circle := fun z =>
    (((Λ (‖z.1‖ / ‖z.2‖) : ℝ) : ℂ) * ((dir z.1 * dir z.2 ^ k : Circle) : ℂ), dir z.2 ^ m)
  have hqinv : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero h.ne_zero))
  have hsne : ∀ s, 0 ≤ s → s ≤ s₀ → √(ρ ^ 2 - s ^ 2) ≠ 0 := fun s h1 h2 =>
    (Real.sqrt_pos.2 (by nlinarith)).ne'
  have hΛ0 : ∀ s, 0 ≤ s → 0 ≤ Λ s := fun s h1 => Real.rpow_nonneg (by positivity) _
  have hΛpos : ∀ s, 0 < s → s ≤ s₀ → 0 < Λ s := fun s h1 h2 =>
    Real.rpow_pos_of_pos (div_pos h1 ((Real.sqrt_nonneg _).lt_of_ne' (hsne s h1.le h2))) _
  have hratio : ∀ z : ℂ × ℂ, z.2 ≠ 0 → ‖z.1‖ ≤ s₀ * ‖z.2‖ →
      0 ≤ ‖z.1‖ / ‖z.2‖ ∧ ‖z.1‖ / ‖z.2‖ ≤ s₀ := fun z h1 h2 =>
    ⟨by positivity, (div_le_iff₀ (norm_pos_iff.2 h1)).2 h2⟩
  have hproj : ∀ z : ℂ × ℂ, z.2 ≠ 0 → ‖z.1‖ ≤ s₀ * ‖z.2‖ → discMap 0 ρ (tubeProj p q (a z)) =
      ((‖z.1‖ / ‖z.2‖ : ℝ) : ℂ) * ((dir z.1 ^ (q : ℤ) * dir z.2 ^ (-q') : Circle) : ℂ) := by
    intro z h1 h2
    obtain ⟨hr0, hr⟩ := hratio z h1 h2
    rw [show a z = _ from rfl, discMap_tubeProj_eq hr0 (hr.trans_lt hsρ) h.ne_zero, mul_zpow,
      ← zpow_mul, ← zpow_mul, mul_assoc (dir z.1 ^ (q : ℤ)), ← zpow_add,
      show k * q + m * -p = -q' by linear_combination hmk]
  refine ⟨fun z => φ (a z), ?_, fun z h1 h2 => by rw [hφ, hproj z h1 h2], ?_, ?_, ?_⟩
  · refine h.isOpenEmbedding.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
    · intro z hz
      have hd2 : ContinuousWithinAt (fun w : ℂ × ℂ => dir w.2)
          {z | z.2 ≠ 0 ∧ ‖z.1‖ ≤ s₀ * ‖z.2‖} z :=
        (Jordan.continuousOn_dir.comp continuous_snd.continuousOn fun w hw => hw.1) z hz
      have hr : ContinuousWithinAt (fun w : ℂ × ℂ => ‖w.1‖ / ‖w.2‖)
          {z | z.2 ≠ 0 ∧ ‖z.1‖ ≤ s₀ * ‖z.2‖} z :=
        (continuous_fst.norm.continuousWithinAt).div continuous_snd.norm.continuousWithinAt
          (norm_ne_zero_iff.2 hz.1)
      have hroot : Continuous fun s : ℝ => √(ρ ^ 2 - s ^ 2) := by fun_prop
      have hΛc : ContinuousWithinAt (fun w : ℂ × ℂ => Λ (‖w.1‖ / ‖w.2‖))
          {z | z.2 ≠ 0 ∧ ‖z.1‖ ≤ s₀ * ‖z.2‖} z :=
        (hr.div (hroot.continuousAt.comp_continuousWithinAt hr)
          (hsne _ (hratio z hz.1 hz.2).1 (hratio z hz.1 hz.2).2)).rpow_const (Or.inr hqinv.le)
      by_cases hz1 : z.1 = 0
      · have h0 : ((Λ (‖z.1‖ / ‖z.2‖) : ℝ) : ℂ) *
            ((dir z.1 * dir z.2 ^ k : Circle) : ℂ) = 0 := by
          simp [Λ, hz1, Real.zero_rpow hqinv.ne']
        rw [ContinuousWithinAt, h0, tendsto_zero_iff_norm_tendsto_zero]
        have := hΛc.norm
        rw [ContinuousWithinAt, show ‖Λ (‖z.1‖ / ‖z.2‖)‖ = 0 by
          simp [Λ, hz1, Real.zero_rpow hqinv.ne']] at this
        exact this.congr fun w => by
          rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
      · have hd1 : ContinuousWithinAt (fun w : ℂ × ℂ => dir w.1)
            {z | z.2 ≠ 0 ∧ ‖z.1‖ ≤ s₀ * ‖z.2‖} z :=
          ((Jordan.continuousOn_dir.continuousAt
            (isOpen_compl_singleton.mem_nhds hz1)).comp
              continuous_fst.continuousAt).continuousWithinAt
        exact (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hΛc).mul
          (continuous_circleCoe.continuousAt.comp_continuousWithinAt (hd1.mul (hd2.zpow k)))
    · exact (continuous_zpow m).comp_continuousOn
        (Jordan.continuousOn_dir.comp continuous_snd.continuousOn fun w hw => hw.1)
  · intro x v hv hx
    obtain ⟨b, rfl, hb⟩ := h.exists_eq_of_fibreMk_eq hρ hφ (hv.trans_lt hsρ) hx
    obtain ⟨ζ, hζ⟩ := exists_zpow_eq hm b.2
    set s := ‖v‖ with hs'
    have hs0 : 0 ≤ s := norm_nonneg v
    have hc : 0 < (√(1 + s ^ 2))⁻¹ := by positivity
    refine ⟨(((s * (√(1 + s ^ 2))⁻¹ : ℝ) : ℂ) * ((dir b.1 * ζ ^ (-k) : Circle) : ℂ),
      (((√(1 + s ^ 2))⁻¹ : ℝ) : ℂ) * (ζ : ℂ)), ?_, ?_, ?_, congrArg φ ?_⟩
    · simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg hs0 hc.le), Real.norm_of_nonneg hc.le]
      rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
      field_simp
      ring
    · exact mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (Circle.coe_ne_zero _)
    · simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg hs0 hc.le), Real.norm_of_nonneg hc.le]
      exact mul_le_mul_of_nonneg_right hv hc.le
    · have hr : ‖((s * (√(1 + s ^ 2))⁻¹ : ℝ) : ℂ) * ((dir b.1 * ζ ^ (-k) : Circle) : ℂ)‖ /
          ‖(((√(1 + s ^ 2))⁻¹ : ℝ) : ℂ) * (ζ : ℂ)‖ = s := by
        simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg hs0 hc.le), Real.norm_of_nonneg hc.le]
        exact mul_div_cancel_right₀ _ hc.ne'
      have hsR : Λ s = ‖b.1‖ := by
        have hR : ρ * ‖b.1‖ ^ q / √(1 + (‖b.1‖ ^ q) ^ 2) = s := by
          rw [hs', ← hb, discMap, zero_add, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), norm_tubeProj]
          ring
        simp only [Λ]
        rw [← hR, (radial_inverse hρ _).2,
          Real.pow_rpow_inv_natCast (norm_nonneg _) h.ne_zero]
      simp only [a]
      rw [hr, Jordan.dir_ofReal_mul hc, hsR, hζ]
      refine Prod.ext ?_ rfl
      rcases eq_or_ne b.1 0 with hb0 | hb0
      · simp [hb0]
      · have hs1 : 0 < s := by
          refine hs0.lt_of_ne' fun h0 => hb0 ((tubeProj_eq_zero_iff (p := p) h.ne_zero).1 ?_)
          exact (isOpenEmbedding_discMap 0 hρ).injective
            (by rw [hb, discMap_zero]; exact norm_eq_zero.1 h0)
        rw [Jordan.dir_ofReal_mul (mul_pos hs1 hc), mul_assoc, ← zpow_add, neg_add_cancel,
          zpow_zero, mul_one]
        exact Jordan.norm_mul_dir hb0
  · intro z z' hn hn' h1 h2 h1' h2'
    constructor
    · intro he
      have he' : a z = a z' := h.isOpenEmbedding.injective he
      have hw : dir z.2 ^ m = dir z'.2 ^ m := congrArg Prod.snd he'
      have hp' := hproj z h1 h2
      rw [he', hproj z' h1' h2'] at hp'
      have hratio' : ‖z'.1‖ / ‖z'.2‖ = ‖z.1‖ / ‖z.2‖ := by
        have := congrArg norm hp'
        simpa [Circle.norm_coe, abs_of_nonneg (hratio z h1 h2).1,
          abs_of_nonneg (hratio z' h1' h2').1] using this
      obtain ⟨hz1, hz2⟩ := norm_eq_of_ratio_eq hn hn' h1 h1' hratio'
      refine ⟨dir z'.2 / dir z.2, by rw [div_zpow, ← hw, div_self'], ?_, ?_⟩
      · rcases eq_or_ne z.1 0 with h0 | h0
        · rw [h0, mul_zero, ← norm_eq_zero, hz1, h0, norm_zero]
        · have hd : dir z.1 * dir z.2 ^ k = dir z'.1 * dir z'.2 ^ k := by
            have hpos := hΛpos _ (div_pos (norm_pos_iff.2 h0) (norm_pos_iff.2 h1))
              (hratio z h1 h2).2
            have he1 : (a z).1 = (a z').1 := congrArg Prod.fst he'
            simp only [a, hratio'] at he1
            exact Circle.coe_injective
              (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hpos.ne') he1)
          have hd' : (dir z'.2 / dir z.2) ^ (-k) = dir z'.1 / dir z.1 := by
            rw [zpow_neg, ← inv_zpow, inv_div, div_zpow, div_eq_div_iff_mul_eq_mul, mul_comm, hd]
          rw [hd']
          exact eq_dir_div_mul h0 hz1
      · exact eq_dir_div_mul h1 hz2
    · rintro ⟨η, hη, e1, e2⟩
      refine congrArg φ ?_
      simp only [a]
      rw [e1, e2, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul,
        dir_circle_mul η h1, mul_zpow, mul_zpow, hη, one_mul]
      refine Prod.ext ?_ rfl
      rcases eq_or_ne z.1 0 with h0 | h0
      · simp [h0, Λ, Real.zero_rpow hqinv.ne']
      · rw [dir_circle_mul _ h0, mul_mul_mul_comm, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  · intro z h0 h1 h2
    have hpos := hΛpos _ (div_pos (norm_pos_iff.2 h0) (norm_pos_iff.2 h1)) (hratio z h1 h2).2
    refine ⟨a z, rfl, mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne') (Circle.coe_ne_zero _),
      ?_, rfl⟩
    exact Jordan.dir_ofReal_mul hpos _

variable {α β : ℤ} {A : Set ℝ} {l : ℝ → ℝ} {σ : Circle → Circle}
  {e : (Circle × Circle) × ℝ → M}

/-- **The vertical angle of a tube on a collar of fibres.**  On the levels `A` at which a collar
of fibres lies over circles about the centre of an adapted tube, the angle `d ^ α * w ^ β`, for
`q * β + p * α = 1`, is continuous and bijective on every fibre. -/
theorem IsTube.exists_vertical (h : S.IsTube p q φ) (hρ : 0 < ρ)
    (hφ : ∀ a, S.fibreMk (φ a) = j (discMap 0 ρ (tubeProj p q a)))
    (hdet : (q : ℤ) * β + p * α = 1) (he : Continuous e) (hei : Injective e)
    (hfib : ∀ z x, S.fibreMk x = S.fibreMk (e z) → ∃ v, e ((z.1.1, v), z.2) = x)
    (hl : ∀ t ∈ A, 0 < l t ∧ l t < ρ)
    (hbase : ∀ z, z.2 ∈ A → S.fibreMk (e z) = j ((l z.2 : ℂ) * (σ z.1.1 : ℂ))) :
    ∃ F : (Circle × Circle) × ℝ → Circle, ContinuousOn F {z | z.2 ∈ A} ∧
      (∀ u t, t ∈ A → Bijective fun v => F ((u, v), t)) ∧
      ∀ z, z.2 ∈ A → ∃ a, e z = φ a ∧ a.1 ≠ 0 ∧ dir a.1 ^ (q : ℤ) * a.2 ^ (-p) = σ z.1.1 ∧
        F z = dir a.1 ^ α * a.2 ^ β := by
  have hmem : ∀ z, z.2 ∈ A → ∃ a, φ a = e z ∧
      discMap 0 ρ (tubeProj p q a) = (l z.2 : ℂ) * (σ z.1.1 : ℂ) := fun z hz =>
    h.exists_eq_of_fibreMk_eq hρ hφ (by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hl _ hz).1.le]
      exact (hl _ hz).2) (hbase z hz)
  choose! b hb hbp using hmem
  have hb0 : ∀ z, z.2 ∈ A → (b z).1 ≠ 0 := fun z hz h0 => by
    have h1 := hbp z hz
    rw [(tubeProj_eq_zero_iff h.ne_zero).2 h0, discMap_zero] at h1
    exact (mul_ne_zero (Complex.ofReal_ne_zero.2 (hl _ hz).1.ne') (Circle.coe_ne_zero _)) h1.symm
  have hang : ∀ z, z.2 ∈ A → dir (b z).1 ^ (q : ℤ) * (b z).2 ^ (-p) = σ z.1.1 := by
    intro z hz
    have h1 := hbp z hz
    rw [tubeProj_eq_polar (hb0 z hz), discMap_ofReal_mul (by positivity)] at h1
    have hR : 0 < ‖(b z).1‖ ^ q := pow_pos (norm_pos_iff.2 (hb0 z hz)) q
    have h2 := congrArg dir h1
    rwa [Jordan.dir_ofReal_mul (by positivity), Jordan.dir_ofReal_mul (hl _ hz).1] at h2
  refine ⟨fun z => dir (b z).1 ^ α * (b z).2 ^ β, ?_, fun u t ht => ⟨?_, ?_⟩,
    fun z hz => ⟨b z, (hb z hz).symm, hb0 z hz, hang z hz, rfl⟩⟩
  · have hbc : ContinuousOn b {z | z.2 ∈ A} := by
      rw [h.isOpenEmbedding.isEmbedding.continuousOn_iff]
      exact he.continuousOn.congr fun z hz => hb z hz
    exact (((continuous_zpow α).comp_continuousOn (Jordan.continuousOn_dir.comp
      (continuous_fst.comp_continuousOn hbc) fun z hz => hb0 z hz))).mul
        ((continuous_zpow β).comp_continuousOn (continuous_snd.comp_continuousOn hbc))
  · intro v v' hv
    have hp' : tubeProj p q (b ((u, v), t)) = tubeProj p q (b ((u, v'), t)) :=
      (isOpenEmbedding_discMap 0 hρ).injective (by rw [hbp _ ht, hbp _ ht])
    have := eq_of_tubeProj_eq_of_vertical h.ne_zero hdet (by norm_num) (hb0 ((u, v), t) ht)
      (hb0 ((u, v'), t) ht) hp' hv
    have h2 : e ((u, v), t) = e ((u, v'), t) := by rw [← hb _ ht, ← hb _ ht, this]
    simpa using hei h2
  · intro c
    set b₀ := b ((u, 1), t)
    set D : Circle := σ u ^ β * c ^ p
    set a : ℂ × Circle := ((‖b₀.1‖ : ℂ) * (D : ℂ), σ u ^ (-α) * c ^ (q : ℤ))
    have hn : 0 < ‖b₀.1‖ := norm_pos_iff.2 (hb0 _ ht)
    have ha0 : a.1 ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hn.ne') (Circle.coe_ne_zero _)
    have hda : dir a.1 = D := Jordan.dir_ofReal_mul hn D
    have hproj : tubeProj p q a = tubeProj p q b₀ := by
      rw [tubeProj_eq_polar ha0, tubeProj_eq_polar (hb0 _ ht), hang _ ht]
      congr 2
      · simp [a, b₀, Circle.norm_coe]
      · rw [hda, mul_zpow_mul_zpow, show β * q + -α * -p = 1 by linear_combination hdet,
          show p * q + q * -p = 0 by ring, zpow_one, zpow_zero, mul_one]
    obtain ⟨v, hv⟩ := hfib ((u, 1), t) (φ a) (by rw [hφ, hproj, ← hφ, hb _ ht])
    refine ⟨v, ?_⟩
    have hab : b ((u, v), t) = a := h.isOpenEmbedding.injective (by rw [hb _ ht, hv])
    simp only [hab, hda]
    rw [mul_zpow_mul_zpow, show β * α + -α * β = 0 by ring,
      show p * α + q * β = 1 by linear_combination hdet, zpow_one, zpow_zero, one_mul]

end SeifertFibration

end Manifold3
