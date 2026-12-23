/-
The type of a fibred solid torus chart of a map is determined by the map.
-/
import Canon.Lemmas.Topology.CircleMaps
import Canon.Lemmas.Topology.CircleTurns

/-!
# The multiplicity of a fibre is determined by the projection

Let `p : M → B` be a map and `b` a point of `B`. A chart of type `(k, q)` of `p` at `b` consists
of a set `U` containing `b`, a homeomorphism `φ` from `p ⁻¹' U` onto the open solid torus
`ℂ × S¹` and a homeomorphism `ψ` from `U` onto `ℂ` with `ψ b = 0`, such that `ψ ∘ p` is the map
`(z, u) ↦ z ^ q * u ^ (-k)` after `φ`. This file shows that the number `q` of such a chart, for
`q ≠ 0` and `k` prime to `q`, does not depend on the chart: two charts of `p` at `b` have the same
`q`. So the multiplicity of a fibre of a Seifert fibration is determined by the projection.

The proof compares two charts through the degree of self-maps of the circle. In the first chart
the loops `v ↦ (s v ^ k, v ^ q)`, for `s` from `0` to a small `ε`, join the core of the solid
torus, run through `q` times, to a fibre near the core, run through once. Seen in the second
chart, the second coordinate of the first loop has degree `± q`, and that of the last loop has
degree `± q'`, because a fibre of the second chart, run through once, winds `q'` times in the
second coordinate.

## Main result

* `SeifertModel.eq_of_charts`: two charts of a map at a point have the same multiplicity.
-/

open Set Metric unitInterval

namespace SeifertModel

variable {M B : Type*} [TopologicalSpace M] [TopologicalSpace B]

/-- In a commutative group, if `a * k + c * q = 1` then an element `v` is given by `v ^ k` and
`v ^ q`. -/
theorem eq_of_zpow_eq_of_zpow_eq {G : Type*} [CommGroup G] {v w : G} {a c k q : ℤ}
    (h : a * k + c * q = 1) (hk : v ^ k = w ^ k) (hq : v ^ q = w ^ q) : v = w := by
  have h1 : ∀ x : G, x = (x ^ k) ^ a * (x ^ q) ^ c := fun x => by
    rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm k, mul_comm q, h, zpow_one]
  rw [h1 v, h1 w, hk, hq]

/-- Two charts of a map `p` at a point `b`, of types `(k, q)` and `(k', q')` with `q, q' ≠ 0` and
`k` prime to `q`, `k'` prime to `q'`, have `q = q'`. The set `U'` of the second chart is open. -/
theorem eq_of_charts {p : M → B} {b : B} {U U' : Set B} (hU' : IsOpen U') (hb : b ∈ U)
    (hb' : b ∈ U') {k k' : ℤ} {q q' : ℕ} (hq : q ≠ 0) (hq' : q' ≠ 0)
    (hkq : IsCoprime k (q : ℤ)) (hkq' : IsCoprime k' (q' : ℤ))
    (φ : p ⁻¹' U ≃ₜ ℂ × Circle) (ψ : U ≃ₜ ℂ) (h0 : ψ ⟨b, hb⟩ = 0)
    (h : ∀ x : p ⁻¹' U, ψ ⟨p x, x.2⟩ = (φ x).1 ^ q * (((φ x).2 ^ (-k) : Circle) : ℂ))
    (φ' : p ⁻¹' U' ≃ₜ ℂ × Circle) (ψ' : U' ≃ₜ ℂ) (h0' : ψ' ⟨b, hb'⟩ = 0)
    (h' : ∀ x : p ⁻¹' U', ψ' ⟨p x, x.2⟩ = (φ' x).1 ^ q' * (((φ' x).2 ^ (-k') : Circle) : ℂ)) :
    q = q' := by
  -- the projection, read in the first chart
  have hp : ∀ y : ℂ × Circle,
      p (φ.symm y : M) = (ψ.symm (y.1 ^ q * ((y.2 ^ (-k) : Circle) : ℂ)) : B) := by
    intro y
    have h1 := h (φ.symm y)
    rw [φ.apply_symm_apply] at h1
    have h2 : (⟨p (φ.symm y : M), (φ.symm y).2⟩ : U) =
        ψ.symm (y.1 ^ q * ((y.2 ^ (-k) : Circle) : ℂ)) := by
      rw [← h1, ψ.symm_apply_apply]
    exact congrArg Subtype.val h2
  have hψ0 : ψ.symm 0 = ⟨b, hb⟩ := by rw [← h0, ψ.symm_apply_apply]
  -- a radius below which the fibres of the first chart lie over `U'`
  have hW : IsOpen {c : ℂ | (ψ.symm c : B) ∈ U'} :=
    hU'.preimage (continuous_subtype_val.comp ψ.symm.continuous)
  have h0W : (0 : ℂ) ∈ {c : ℂ | (ψ.symm c : B) ∈ U'} := by
    show (ψ.symm 0 : B) ∈ U'
    rw [hψ0]
    exact hb'
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hW 0 h0W
  obtain ⟨ε, hε0, hε1, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε < δ :=
    ⟨min 1 (δ / 2), lt_min one_pos (half_pos hδ), min_le_left _ _,
      (min_le_right _ _).trans_lt (half_lt_self hδ)⟩
  -- the loops `v ↦ (ε t v ^ k, v ^ q)` of the first chart, for `t` in the unit interval
  let X : I × Circle → ℂ × Circle := fun a =>
    (((ε * (a.1 : ℝ) : ℝ) : ℂ) * ((a.2 ^ k : Circle) : ℂ), a.2 ^ q)
  have hX : Continuous X := by
    have h1 : Continuous fun a : I × Circle => ((ε * (a.1 : ℝ) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
    have h2 : Continuous fun a : I × Circle => ((a.2 ^ k : Circle) : ℂ) :=
      continuous_subtype_val.comp
        ((continuous_snd : Continuous (Prod.snd : I × Circle → Circle)).zpow k)
    exact (h1.mul h2).prodMk
      ((continuous_snd : Continuous (Prod.snd : I × Circle → Circle)).pow q)
  have hmodel : ∀ a : I × Circle, (X a).1 ^ q * (((X a).2 ^ (-k) : Circle) : ℂ) =
      (((ε * (a.1 : ℝ)) ^ q : ℝ) : ℂ) := by
    intro a
    have h1 : ((a.2 ^ k) ^ q * (a.2 ^ q) ^ (-k) : Circle) = 1 := by group
    have h2 := congrArg ((↑) : Circle → ℂ) h1
    rw [Circle.coe_mul, Circle.coe_pow, Circle.coe_one] at h2
    show (((ε * (a.1 : ℝ) : ℝ) : ℂ) * ((a.2 ^ k : Circle) : ℂ)) ^ q *
      (((a.2 ^ q) ^ (-k) : Circle) : ℂ) = _
    rw [mul_pow, mul_assoc, h2, mul_one, Complex.ofReal_pow]
  have hmem : ∀ a : I × Circle, p (φ.symm (X a) : M) ∈ U' := by
    intro a
    rw [hp, hmodel]
    apply hball
    have ht0 : 0 ≤ ε * (a.1 : ℝ) := mul_nonneg hε0.le a.1.2.1
    have ht1 : ε * (a.1 : ℝ) ≤ ε := mul_le_of_le_one_right hε0.le a.1.2.2
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ht0 _)]
    exact ((pow_le_of_le_one ht0 (ht1.trans hε1) hq).trans ht1).trans_lt hεδ
  let Y : I × Circle → p ⁻¹' U' := fun a => ⟨(φ.symm (X a) : M), hmem a⟩
  have hY : Continuous Y :=
    (continuous_subtype_val.comp (φ.symm.continuous.comp hX)).subtype_mk _
  -- the second coordinate of the loops in the second chart
  let G : C(I × Circle, Circle) :=
    ⟨fun a => (φ' (Y a)).2, continuous_snd.comp (φ'.continuous.comp hY)⟩
  let G₀ : C(Circle, Circle) := ⟨fun v => G (0, v), G.continuous.comp (by fun_prop)⟩
  let G₁ : C(Circle, Circle) := ⟨fun v => G (1, v), G.continuous.comp (by fun_prop)⟩
  have hdeg : Circle.degree G₀ = Circle.degree G₁ :=
    Circle.degree_eq_of_homotopic ⟨⟨G, fun _ => rfl, fun _ => rfl⟩⟩
  -- a point of the second chart over `b` lies on the core
  have hcore : ∀ x : p ⁻¹' U', p x = b → (φ' x).1 = 0 := by
    intro x hx
    have h1 : (⟨p x, x.2⟩ : U') = ⟨b, hb'⟩ := Subtype.ext hx
    have h2 := h' x
    rw [h1, h0'] at h2
    rcases mul_eq_zero.1 h2.symm with h3 | h3
    · exact pow_eq_zero_iff hq' |>.1 h3
    · exact absurd h3 (Circle.coe_ne_zero _)
  -- the core of the first chart, seen in the second chart
  have hmemH : ∀ w : Circle, p (φ.symm ((0 : ℂ), w) : M) ∈ U' := by
    intro w
    rw [hp, zero_pow hq, zero_mul, hψ0]
    exact hb'
  have hpH : ∀ w : Circle, p (φ.symm ((0 : ℂ), w) : M) = b := by
    intro w
    rw [hp, zero_pow hq, zero_mul, hψ0]
  let H : Circle → Circle := fun w => (φ' ⟨(φ.symm ((0 : ℂ), w) : M), hmemH w⟩).2
  have hH : Continuous H := by
    have h1 : Continuous fun w : Circle => (φ.symm ((0 : ℂ), w) : M) :=
      continuous_subtype_val.comp (φ.symm.continuous.comp (continuous_const.prodMk continuous_id))
    exact continuous_snd.comp (φ'.continuous.comp (h1.subtype_mk _))
  have hHinj : Function.Injective H := by
    intro w w' hw
    have h1 : φ' ⟨(φ.symm ((0 : ℂ), w) : M), hmemH w⟩ =
        φ' ⟨(φ.symm ((0 : ℂ), w') : M), hmemH w'⟩ :=
      Prod.ext ((hcore _ (hpH w)).trans (hcore _ (hpH w')).symm) hw
    have h2 := congrArg Subtype.val (φ'.injective h1)
    have h3 := φ.symm.injective (Subtype.ext h2)
    exact (Prod.ext_iff.1 h3).2
  have hdH := Circle.degree_homeomorph (hH.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective H ⟨hHinj, Circle.surjective_of_continuous_of_injective hH hHinj⟩))
  have hG₀ : Circle.degree G₀ = Circle.degree ((hH.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective H
        ⟨hHinj, Circle.surjective_of_continuous_of_injective hH hHinj⟩) : C(Circle, Circle))) *
      q := by
    rw [← Circle.degree_zpow (q : ℤ), ← Circle.degree_comp]
    congr 1
    ext v
    have h1 : X (0, v) = ((0 : ℂ), v ^ q) := by
      show (((ε * ((0 : I) : ℝ) : ℝ) : ℂ) * ((v ^ k : Circle) : ℂ), v ^ q) = _
      rw [Set.Icc.coe_zero, mul_zero, Complex.ofReal_zero, zero_mul]
    have h2 : Y (0, v) = ⟨(φ.symm ((0 : ℂ), v ^ q) : M), hmemH (v ^ q)⟩ :=
      Subtype.ext (congrArg (fun y => (φ.symm y : M)) h1)
    show ((φ' (Y (0, v))).2 : ℂ) = ((H (v ^ (q : ℤ)) : Circle) : ℂ)
    rw [h2, zpow_natCast]
  -- the fibre of the first chart at radius `ε`, seen in the second chart
  have hbase : ∀ v : Circle, p (φ.symm (X (1, v)) : M) = (ψ.symm (((ε ^ q : ℝ)) : ℂ) : B) := by
    intro v
    rw [hp, hmodel]
    show (ψ.symm (((ε * ((1 : I) : ℝ)) ^ q : ℝ) : ℂ) : B) = _
    rw [Set.Icc.coe_one, mul_one]
  obtain ⟨c', hc'⟩ : ∃ c' : ℂ, ∀ v : Circle,
      (φ' (Y (1, v))).1 ^ q' * (((φ' (Y (1, v))).2 ^ (-k') : Circle) : ℂ) = c' := by
    refine ⟨ψ' ⟨(ψ.symm (((ε ^ q : ℝ)) : ℂ) : B), hbase 1 ▸ hmem (1, 1)⟩, fun v => ?_⟩
    rw [← h' (Y (1, v))]
    exact congrArg ψ' (Subtype.ext (hbase v))
  have hc'0 : c' ≠ 0 := by
    intro hc0
    have h1 := hc' 1
    rw [← h' (Y (1, 1)), hc0, ← h0'] at h1
    have h2 : p (φ.symm (X (1, 1)) : M) = b := congrArg Subtype.val (ψ'.injective h1)
    rw [hbase] at h2
    have h3 : ψ.symm (((ε ^ q : ℝ)) : ℂ) = ψ.symm 0 := by
      rw [hψ0]
      exact Subtype.ext h2
    have h4 := ψ.symm.injective h3
    rw [Complex.ofReal_eq_zero] at h4
    exact (pow_ne_zero q hε0.ne') h4
  have hz0 : ∀ v : Circle, (φ' (Y (1, v))).1 ≠ 0 := by
    intro v hv
    have h1 := hc' v
    rw [hv, zero_pow hq', zero_mul] at h1
    exact hc'0 h1.symm
  have hzc : Continuous fun v : Circle => (φ' (Y (1, v))).1 :=
    continuous_fst.comp (φ'.continuous.comp (hY.comp (by fun_prop)))
  have huc : Continuous fun v : Circle => (φ' (Y (1, v))).2 :=
    continuous_snd.comp (φ'.continuous.comp (hY.comp (by fun_prop)))
  let e : Circle := Circle.direction c' hc'0
  let d : Circle → Circle := fun v => Circle.direction (φ' (Y (1, v))).1 (hz0 v)
  have hd : Continuous d := Circle.continuous_direction hzc hz0
  have hnorm : ∀ v : Circle, ‖(φ' (Y (1, v))).1‖ ^ q' = ‖c'‖ := by
    intro v
    rw [← hc' v, norm_mul, norm_pow, Circle.norm_coe, mul_one]
  -- the direction of the first coordinate, to the power `q'`
  have hE1 : ∀ v : Circle, d v ^ (q' : ℤ) = e * (φ' (Y (1, v))).2 ^ k' := by
    intro v
    apply Circle.ext
    have h1 := hc' v
    rw [zpow_neg, Circle.coe_inv, Circle.coe_zpow] at h1
    have h2 : ((φ' (Y (1, v))).2 : ℂ) ^ k' ≠ 0 := zpow_ne_zero _ (Circle.coe_ne_zero _)
    have h3 : (φ' (Y (1, v))).1 ^ q' = c' * ((φ' (Y (1, v))).2 : ℂ) ^ k' := by
      rw [← h1, mul_assoc, inv_mul_cancel₀ h2, mul_one]
    rw [zpow_natCast, Circle.coe_pow, Circle.coe_mul, Circle.coe_zpow, Circle.coe_direction,
      Circle.coe_direction, div_pow, h3, ← Complex.ofReal_pow, hnorm v]
    ring
  obtain ⟨a, c, hac⟩ := hkq'
  let τ : Circle → Circle := fun v => d v ^ a * (φ' (Y (1, v))).2 ^ c
  have hτ : Continuous τ := (hd.zpow a).mul (huc.zpow c)
  have hE2 : ∀ v : Circle, τ v ^ (q' : ℤ) = e ^ a * (φ' (Y (1, v))).2 := by
    intro v
    show (d v ^ a * (φ' (Y (1, v))).2 ^ c) ^ (q' : ℤ) = _
    rw [mul_zpow, ← zpow_mul, mul_comm a, zpow_mul, hE1 v, mul_zpow, ← zpow_mul, ← zpow_mul,
      mul_assoc, ← zpow_add, mul_comm k' a, hac, zpow_one]
  have hE3 : ∀ v : Circle, τ v ^ k' = d v * e ^ (-c) := by
    intro v
    have h1 : (φ' (Y (1, v))).2 ^ k' = e⁻¹ * d v ^ (q' : ℤ) := by
      rw [hE1 v, inv_mul_cancel_left]
    show (d v ^ a * (φ' (Y (1, v))).2 ^ c) ^ k' = _
    rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm c, zpow_mul _ k' c, h1, mul_zpow,
      ← zpow_mul, inv_zpow', mul_left_comm, ← zpow_add, mul_comm (q' : ℤ), hac, zpow_one,
      mul_comm]
  have hτinj : Function.Injective τ := by
    intro v v' hv
    have h1 : (φ' (Y (1, v))).2 = (φ' (Y (1, v'))).2 := by
      have := (hE2 v).symm.trans ((congrArg (· ^ (q' : ℤ)) hv).trans (hE2 v'))
      exact mul_left_cancel this
    have h2 : d v = d v' := by
      have := (hE3 v).symm.trans ((congrArg (· ^ k') hv).trans (hE3 v'))
      exact mul_right_cancel this
    have h3 : ‖(φ' (Y (1, v))).1‖ = ‖(φ' (Y (1, v'))).1‖ :=
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hq').1 ((hnorm v).trans (hnorm v').symm)
    have h4 : ∀ w : Circle, (φ' (Y (1, w))).1 = ‖(φ' (Y (1, w))).1‖ * (d w : ℂ) := by
      intro w
      rw [Circle.coe_direction, mul_div_cancel₀ _
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hz0 w)))]
    have h5 : φ' (Y (1, v)) = φ' (Y (1, v')) := Prod.ext (by rw [h4 v, h4 v', h3, h2]) h1
    have h5' : (Y (1, v) : M) = Y (1, v') := congrArg Subtype.val (φ'.injective h5)
    have h6 := φ.symm.injective (Subtype.ext h5')
    have h7 : ((ε * ((1 : I) : ℝ) : ℝ) : ℂ) * ((v ^ k : Circle) : ℂ) =
        ((ε * ((1 : I) : ℝ) : ℝ) : ℂ) * ((v' ^ k : Circle) : ℂ) := (Prod.ext_iff.1 h6).1
    have h8 : v ^ q = v' ^ q := (Prod.ext_iff.1 h6).2
    have h9 : v ^ k = v' ^ k := by
      apply Circle.ext
      refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ?_) h7
      rw [Set.Icc.coe_one, mul_one]
      exact hε0.ne'
    obtain ⟨a₀, c₀, hac₀⟩ := hkq
    exact eq_of_zpow_eq_of_zpow_eq hac₀ h9 (by rw [zpow_natCast, zpow_natCast, h8])
  have hdτ := Circle.degree_homeomorph (hτ.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective τ ⟨hτinj, Circle.surjective_of_continuous_of_injective hτ hτinj⟩))
  have hG₁ : Circle.degree G₁ = q' * Circle.degree ((hτ.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective τ
        ⟨hτinj, Circle.surjective_of_continuous_of_injective hτ hτinj⟩) : C(Circle, Circle))) := by
    have h1 := Circle.degree_zpow_mul_zpow (ContinuousMap.const Circle (e ^ (-a)))
      ((hτ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective τ
        ⟨hτinj, Circle.surjective_of_continuous_of_injective hτ hτinj⟩) : C(Circle, Circle)))
      1 q'
    rw [Circle.degree_const, mul_zero, zero_add] at h1
    rw [← h1]
    congr 1
    ext v
    show ((φ' (Y (1, v))).2 : ℂ) = (((e ^ (-a)) ^ (1 : ℤ) * τ v ^ (q' : ℤ) : Circle) : ℂ)
    rw [hE2 v, zpow_one, zpow_neg, inv_mul_cancel_left]
  rw [hG₀, hG₁] at hdeg
  rcases hdH with h1 | h1 <;> rcases hdτ with h2 | h2 <;> rw [h1, h2] at hdeg <;> omega

end SeifertModel
