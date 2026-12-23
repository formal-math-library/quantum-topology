import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Model

/-!
# The product neighbourhood of a surface in the cable space

The rotation is slowed to given speeds near the outer torus, so that there it slides the lines of
slope `a` as the product neighbourhood of the companion's surface does. The level function keeps
its rate, so a level set of its `c`-th power, `c ≤ 2`, has a product neighbourhood that pushes the
two halves of it to opposite sides.

## Main results

* `Canon.CableSurface.levelMap_slide`
* `Canon.CableSurface.isOpenEmbedding_levelWidth`
-/

noncomputable section

open Set Topology
open scoped Real

namespace Canon.CableSurface

/-- Distinct roots of a point of the circle of order at most two are opposite. -/
theorem eq_mul_exp_pi_of_pow_eq {c : ℕ} (hc : 0 < c) (hc' : c ≤ 2) {v z z' : Circle}
    (hz : z ^ c = v) (hz' : z' ^ c = v) (hne : z ≠ z') : c = 2 ∧ z' = z * Circle.exp π := by
  obtain rfl | rfl : c = 1 ∨ c = 2 := by omega
  · rw [pow_one] at hz hz'
    exact absurd (hz.trans hz'.symm) hne
  · refine ⟨rfl, Circle.ext ?_⟩
    have h : ((z' : ℂ) - z) * ((z' : ℂ) + z) = 0 := by
      have : (z' : ℂ) ^ 2 = (z : ℂ) ^ 2 := by rw [← Circle.coe_pow, ← Circle.coe_pow, hz, hz']
      linear_combination this
    rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, mul_neg, mul_one]
    exact eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.1 h).resolve_left fun h' => hne (Circle.ext (sub_eq_zero.1 h').symm))

/-- An angle less than a full turn that gives `1` is zero. -/
theorem eq_zero_of_exp_eq_one {θ : ℝ} (h : Circle.exp θ = 1) (h1 : |θ| < 2 * π) : θ = 0 := by
  obtain ⟨n, rfl⟩ := Circle.exp_eq_one.1 h
  rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos,
    ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h1
  simp [h1]

/-- Roots pushed to their sides through less than half the way to the next one stay distinct. -/
theorem eq_of_push_eq {c : ℕ} (hc : 0 < c) (hc' : c ≤ 2) {v : Circle} {side : Circle → ℝ}
    (hside : ∀ z, z ^ c = v → side z = 1 ∨ side z = -1)
    (hside' : ∀ z z', z ^ c = v → z' ^ c = v → z ≠ z' → side z = -side z') {z z' : Circle}
    (hz : z ^ c = v) (hz' : z' ^ c = v) {t t' : ℝ} (ht : |t| < 1) (ht' : |t'| < 1)
    (e : Circle.exp (π / c * side z * t) * z = Circle.exp (π / c * side z' * t') * z') :
    z = z' ∧ t = t' := by
  have hσ : |side z| = 1 := by rcases hside z hz with h | h <;> simp [h]
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  by_cases hzz : z = z'
  · refine ⟨hzz, ?_⟩
    rw [← hzz, mul_left_inj, ← div_eq_one, ← Circle.exp_sub] at e
    have h0 := eq_zero_of_exp_eq_one e (by
      rw [← mul_sub, abs_mul, abs_mul, hσ, abs_of_pos (by positivity : (0 : ℝ) < π / c), mul_one]
      calc π / c * |t - t'| ≤ π * |t - t'| :=
            mul_le_mul_of_nonneg_right (div_le_self Real.pi_pos.le hc1) (abs_nonneg _)
        _ < π * 2 := mul_lt_mul_of_pos_left ((abs_sub _ _).trans_lt (by linarith)) Real.pi_pos
        _ = _ := mul_comm _ _)
    rw [← mul_sub, mul_eq_zero, sub_eq_zero] at h0
    refine h0.resolve_left (mul_ne_zero (by positivity) fun h => ?_)
    rw [h, abs_zero] at hσ
    exact zero_ne_one hσ
  · obtain ⟨rfl, rfl⟩ := eq_mul_exp_pi_of_pow_eq hc hc' hz hz' hzz
    have hs := hside' _ _ hz hz' hzz
    rw [show side (z * Circle.exp π) = -side z by rw [hs, neg_neg], mul_comm z, ← mul_assoc,
      mul_left_inj, ← Circle.exp_add, ← div_eq_one, ← Circle.exp_sub] at e
    have hb : |side z * (t + t')| < 2 := by
      rw [abs_mul, hσ, one_mul]
      exact (abs_add_le _ _).trans_lt (by linarith)
    obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
    have h0 := eq_zero_of_exp_eq_one e (by
      push_cast
      rw [abs_lt]
      constructor <;> nlinarith [Real.pi_pos])
    push_cast at h0
    nlinarith [Real.pi_pos]

variable (p : ℤ) (q : ℕ) (a : ℤ) (κ : ℝ)

/-- How much of the outer speeds is used at a point. -/
def slideWeight (x : Circle × ℂ) : ℝ := rise 2 3 ((2 * ‖x.2‖) ^ q)

/-- The speed along the core. -/
def coreSpeed (x : Circle × ℂ) : ℝ := q * (1 - slideWeight q x) + κ * slideWeight q x

/-- The speed around the core. -/
def discSpeed (x : Circle × ℂ) : ℝ :=
  p * (1 - slideWeight q x) + (p - q * a + a * κ) * slideWeight q x

/-- The flow that is the rotation near the pattern and slides the lines near the outer torus. -/
def slide : Flow ℝ (Circle × ℂ) where
  toFun t x := (Circle.exp (coreSpeed q κ x * t) * x.1,
    (Circle.exp (discSpeed p q a κ x * t) : ℂ) * x.2)
  cont' := by unfold Function.uncurry coreSpeed discSpeed slideWeight rise; fun_prop
  map_add' s t x := by
    simp only [coreSpeed, discSpeed, slideWeight, norm_mul, Circle.norm_coe, one_mul, mul_add,
      Circle.exp_add, Circle.coe_mul, mul_assoc]
  map_zero' x := by simp

theorem norm_slide (t : ℝ) (x : Circle × ℂ) : ‖(slide p q a κ t x).2‖ = ‖x.2‖ := by
  simp [slide, -Circle.coe_exp, Circle.norm_coe]

/-- Where the weight is zero the flow is the rotation. -/
theorem slide_of_weight_eq_zero (t : ℝ) {x : Circle × ℂ} (h : slideWeight q x = 0) :
    slide p q a κ t x = rotation p q t x := by
  simp [slide, rotation, coreSpeed, discSpeed, h, -Circle.coe_exp]

/-- Where the weight is one the flow slides the lines. -/
theorem slide_of_weight_eq_one (t : ℝ) {x : Circle × ℂ} (h : slideWeight q x = 1) :
    slide p q a κ t x =
      (Circle.exp (κ * t) * x.1, (Circle.exp ((p - q * a + a * κ) * t) : ℂ) * x.2) := by
  simp [slide, coreSpeed, discSpeed, h]

theorem two_lt_of_slideWeight_ne_zero {x : Circle × ℂ} (h : slideWeight q x ≠ 0) :
    2 < ‖orbitCoord p q x‖ := by
  rw [norm_orbitCoord]
  exact lt_of_not_ge fun h' => h (rise_of_le (by norm_num) h')

theorem slideWeight_of_norm_eq_one (hq : 2 ≤ q) {x : Circle × ℂ} (h : ‖x.2‖ = 1) :
    slideWeight q x = 1 := by
  refine rise_of_ge (by norm_num) ?_
  rw [h, mul_one]
  calc (3 : ℝ) ≤ 2 ^ 2 := by norm_num
    _ ≤ 2 ^ q := pow_le_pow_right₀ one_le_two hq

theorem orbitCoord_slide (t : ℝ) (x : Circle × ℂ) :
    orbitCoord p q (slide p q a κ t x) =
      (Circle.exp ((q * discSpeed p q a κ x - p * coreSpeed q κ x) * t) : ℂ) *
        orbitCoord p q x := by
  show (2 * ((Circle.exp (discSpeed p q a κ x * t) : ℂ) * x.2)) ^ q *
    (((Circle.exp (coreSpeed q κ x * t) * x.1) ^ (-p) : Circle) : ℂ) = _
  have h : Circle.exp (discSpeed p q a κ x * t) ^ q * Circle.exp (coreSpeed q κ x * t) ^ (-p) =
      Circle.exp ((q * discSpeed p q a κ x - p * coreSpeed q κ x) * t) := by
    rw [← Circle.exp_natCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add]
    push_cast
    ring_nf
  rw [← h, mul_zpow, orbitCoord, Circle.coe_mul, Circle.coe_mul, Circle.coe_pow, mul_pow, mul_pow,
    mul_pow]
  ring

theorem isInvariant_space_slide : IsInvariant (slide p q a κ) (space p q) := by
  intro t x hx
  refine ⟨(norm_slide p q a κ t x).trans_le hx.1, ?_⟩
  by_cases h : slideWeight q x = 0
  · rw [slide_of_weight_eq_zero p q a κ t h, orbitCoord_rotation]
    exact hx.2
  · have h2 := two_lt_of_slideWeight_ne_zero p q h
    have h3 := norm_sub_norm_le (orbitCoord p q (slide p q a κ t x)) 1
    rw [norm_one, orbitCoord_slide, norm_mul, Circle.norm_coe, one_mul] at h3
    rw [orbitCoord_slide]
    linarith

/-- The level function turns at the rate `q k`, `k = p - q a`, along the flow. -/
theorem levelMap_slide (t : ℝ) (x : space p q) :
    levelMap p q (p - q * a) 1 ((slide p q a κ).restrict (isInvariant_space_slide p q a κ) t x) =
      Circle.exp ((q * (p - q * a) : ℤ) * t) * levelMap p q (p - q * a) 1 x := by
  by_cases h : slideWeight q x.1 = 0
  · rw [← levelMap_rotation p q (p - q * a) 1 t x]
    exact congrArg _ (Subtype.ext (slide_of_weight_eq_zero p q a κ t h))
  have h2 := two_lt_of_slideWeight_ne_zero p q h
  set s := (q * discSpeed p q a κ x.1 - p * coreSpeed q κ x.1) * t
  have hg : gapAngle p q ((slide p q a κ).restrict (isInvariant_space_slide p q a κ) t x) =
      Circle.exp s * gapAngle p q x := by
    refine Circle.ext ?_
    show gap (orbitCoord p q (slide p q a κ t x.1)) /
        (‖gap (orbitCoord p q (slide p q a κ t x.1))‖ : ℂ) =
      (Circle.exp s : ℂ) * (gap (orbitCoord p q x.1) / (‖gap (orbitCoord p q x.1)‖ : ℂ))
    rw [orbitCoord_slide, gap_of_large h2.le,
      gap_of_large (by rw [norm_mul, Circle.norm_coe, one_mul]; exact h2.le), norm_mul,
      Circle.norm_coe, one_mul, mul_div_assoc]
  show (Circle.exp (coreSpeed q κ x.1 * t) * x.1.1) ^ (p - q * a) * gapAngle p q _ ^ (1 : ℤ) = _
  rw [hg, zpow_one, mul_zpow, ← Circle.exp_intCast_mul, mul_mul_mul_comm, ← Circle.exp_add]
  show _ = Circle.exp _ * (x.1.1 ^ (p - q * a) * gapAngle p q x ^ (1 : ℤ))
  rw [zpow_one]
  congr 2
  simp only [s, coreSpeed, discSpeed]
  push_cast
  ring

/-- The `c`-fold level function is a power. -/
theorem levelMap_mul (k : ℤ) (c : ℕ) (x : space p q) :
    levelMap p q (c * k) c x = levelMap p q k 1 x ^ c := by
  show x.1.1 ^ ((c : ℤ) * k) * gapAngle p q x ^ (c : ℤ) = (x.1.1 ^ k * gapAngle p q x ^ (1 : ℤ)) ^ c
  rw [zpow_one, mul_pow, ← zpow_natCast (x.1.1 ^ k), ← zpow_mul, mul_comm k,
    zpow_natCast (gapAngle p q x)]

variable (c : ℕ) (v : Circle) (side : Circle → ℝ)

/-- The product neighbourhood of a level set: the flow, with the sides. -/
def levelWidth (y : (levelMap p q (c * (p - q * a)) c ⁻¹' {v}) × Ioo (-1 : ℝ) 1) : space p q :=
  (slide p q a κ).restrict (isInvariant_space_slide p q a κ)
    (side (levelMap p q (p - q * a) 1 y.1.1) * (π / (q * c * (p - q * a : ℤ))) * y.2) y.1.1

theorem levelWidth_zero (y : levelMap p q (c * (p - q * a)) c ⁻¹' {v}) :
    levelWidth p q a κ c v side (y, ⟨0, by simp⟩) = y := by
  rw [levelWidth, mul_zero]
  exact Flow.map_zero_apply _ _

variable {p q a κ c v side}

/-- The level function on the product neighbourhood. -/
theorem levelMap_levelWidth (hq : 1 ≤ q) (hk : p - q * a ≠ 0) (hc : 0 < c)
    (y : (levelMap p q (c * (p - q * a)) c ⁻¹' {v}) × Ioo (-1 : ℝ) 1) :
    levelMap p q (p - q * a) 1 (levelWidth p q a κ c v side y) =
      Circle.exp (π / c * side (levelMap p q (p - q * a) 1 y.1.1) * y.2) *
        levelMap p q (p - q * a) 1 y.1.1 := by
  rw [levelWidth, levelMap_slide]
  congr 2
  have : ((p - q * a : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
  have : (q : ℝ) ≠ 0 := by positivity
  have : (c : ℝ) ≠ 0 := by positivity
  push_cast at *
  field_simp

/-- The side is locally constant on the level set. -/
theorem continuous_side (hc : 0 < c) :
    Continuous fun y : levelMap p q (c * (p - q * a)) c ⁻¹' {v} =>
      side (levelMap p q (p - q * a) 1 y.1) := by
  have hfin : {z : Circle | z ^ c = v}.Finite := by
    refine ((Polynomial.X ^ c - Polynomial.C (v : ℂ)).roots.toFinset.finite_toSet.subset
        ?_).of_finite_image
      (f := ((↑) : Circle → ℂ)) fun _ _ _ _ h => Circle.ext h
    rintro _ ⟨z, hz, rfl⟩
    simp [Polynomial.X_pow_sub_C_ne_zero hc, ← Circle.coe_pow, show z ^ c = v from hz]
  have := hfin.to_subtype
  let π₀ : (levelMap p q (c * (p - q * a)) c ⁻¹' {v}) → {z : Circle | z ^ c = v} := fun y =>
    ⟨levelMap p q (p - q * a) 1 y.1, (levelMap_mul p q _ c y.1).symm.trans y.2⟩
  exact (continuous_of_discreteTopology (f := fun z : {z : Circle | z ^ c = v} => side z.1)).comp
    (show Continuous π₀ by fun_prop)

variable (hq : 1 ≤ q) (hk : p - q * a ≠ 0) (hc : 0 < c) (hc' : c ≤ 2)
  (hside : ∀ z, z ^ c = v → side z = 1 ∨ side z = -1)
  (hside' : ∀ z z', z ^ c = v → z' ^ c = v → z ≠ z' → side z = -side z')

include hq hk hc hc' hside hside' in
theorem injective_levelWidth : Function.Injective (levelWidth p q a κ c v side) := by
  rintro ⟨y, t⟩ ⟨y', t'⟩ h
  have hz : ∀ y : levelMap p q (c * (p - q * a)) c ⁻¹' {v},
      levelMap p q (p - q * a) 1 y.1 ^ c = v := fun y => (levelMap_mul p q _ c y.1).symm.trans y.2
  have e := congrArg (levelMap p q (p - q * a) 1) h
  rw [levelMap_levelWidth hq hk hc, levelMap_levelWidth hq hk hc] at e
  obtain ⟨hzz, htt⟩ :=
    eq_of_push_eq hc hc' hside hside' (hz y) (hz y') (abs_lt.2 t.2) (abs_lt.2 t'.2) e
  obtain rfl : t = t' := Subtype.ext htt
  simp only [levelWidth, hzz] at h
  exact Prod.ext (Subtype.ext
    ((((slide p q a κ).restrict (isInvariant_space_slide p q a κ)).toHomeomorph _).injective h)) rfl

include hq hk hc hc' hside hside' in
/-- The product neighbourhood of a level set is open. -/
theorem isOpenEmbedding_levelWidth : IsOpenEmbedding (levelWidth p q a κ c v side) := by
  set φ := (slide p q a κ).restrict (isInvariant_space_slide p q a κ)
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hc0 : (c : ℝ) ≠ 0 := by positivity
  have hk0 : ((p - q * a : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
  have cov := FlowLevel.isCoveringMap_flow (φ := φ) (h := levelMap p q (c * (p - q * a)) c)
    (v := v) (c := (c : ℝ) * ((q * (p - q * a) : ℤ) : ℝ))
    (mul_ne_zero hc0 (by push_cast at *; exact mul_ne_zero hq0 hk0)) (fun t x => by
      rw [levelMap_mul, levelMap_mul, levelMap_slide, mul_pow, ← Circle.exp_natCast_mul, mul_assoc])
  set δ := π / (q * c * (p - q * a : ℤ))
  have hδ : δ ≠ 0 := div_ne_zero Real.pi_ne_zero (mul_ne_zero (mul_ne_zero hq0 hc0) hk0)
  have hs : ∀ y : levelMap p q (c * (p - q * a)) c ⁻¹' {v},
      side (levelMap p q (p - q * a) 1 y.1) ≠ 0 := fun y => by
    rcases hside _ ((levelMap_mul p q _ c y.1).symm.trans y.2) with h | h <;> simp [h]
  let e : (levelMap p q (c * (p - q * a)) c ⁻¹' {v}) × ℝ ≃ₜ
      (levelMap p q (c * (p - q * a)) c ⁻¹' {v}) × ℝ :=
    { toFun := fun y => (y.1, side (levelMap p q (p - q * a) 1 y.1.1) * δ * y.2)
      invFun := fun y => (y.1, y.2 / (side (levelMap p q (p - q * a) 1 y.1.1) * δ))
      left_inv := fun y => by simp [mul_div_cancel_left₀ _ (mul_ne_zero (hs y.1) hδ)]
      right_inv := fun y => by simp [mul_div_cancel₀ _ (mul_ne_zero (hs y.1) hδ)]
      continuous_toFun := continuous_fst.prodMk
        ((((continuous_side hc).comp continuous_fst).mul continuous_const).mul continuous_snd)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.div
        (((continuous_side hc).comp continuous_fst).mul continuous_const)
        fun y => mul_ne_zero (hs y.1) hδ) }
  exact ((cov.isLocalHomeomorph.comp e.isLocalHomeomorph).comp
    (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal).isLocalHomeomorph)
      |>.isOpenEmbedding_of_injective
        (injective_levelWidth hq hk hc hc' hside hside')

end Canon.CableSurface

end
