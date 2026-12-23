/-
The windings of the sheets of a curve in a flat tube.
-/
import Canon.Lemmas.EmbeddedContact.Ends.WritheShift
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartChange
import Canon.Lemmas.EmbeddedContact.SheetedEnd.TurnedChart
import Canon.Lemmas.EmbeddedContact.SheetedEnd.TurningSheets
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetTurns
import Canon.Lemmas.SeibergWitten.SpinorFlow.VortexSet

/-!
# Windings in flat tubes

Near a closed orbit without shear the ends of a holomorphic curve are the zeros of holomorphic
functions, the sheets. If in some chart the ends turn round each other and round the orbit as often
as possible, then so do the sheets.

## Main results

* `SeibergWitten.VortexEnd.exists_hasWinding_of_hasTurningSheets`: the windings round each other.
* `SeibergWitten.VortexEnd.exists_hasWinding_of_hasTurningEnds`: the windings round the orbit.
-/

open Complex EmbeddedContact.Ends FarFloer.Taubes Filter Function Manifold Set Topology
open SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e}
  {Z : Set (ℝ × Y)} {ν r S : ℝ} {ς : ℤˣ} {q : ℕ} {a : Fin q → ℂ → ℂ}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The sheets in the chart of the tube. -/
theorem exists_chart_values {Φ : ℝ × ℝ × ℂ → ℝ × Y} (hr : 0 < r) (hr' : r < T.radius)
    (hΦ : ∀ (s t : ℝ) (z : ℂ), ‖z‖ < 1 →
      Φ (s, t, z) = ((ς : ℤ) * T.period * s, T ((ς : ℤ) * T.period * t, r * z)))
    (h0 : ∀ l, Tendsto (a l) (comap re atTop) (𝓝 0))
    (hi : ∀ b : ℂ, S < b.re → Injective (a · b))
    (hZ : ∀ (s t : ℝ) (z : ℂ), S < s → ‖z‖ < T.radius / 2 →
      (((ς : ℤ) * s, T (t, z)) ∈ Z ↔ ∃ l, exp (-(ν * t * I)) * z = a l ⟨s, (ς : ℤ) * t⟩)) :
    ∃ (S' : ℝ) (w : ℝ × ℝ → Fin q → ℂ), Tendsto w (comap Prod.fst atTop) (𝓝 0) ∧
      (∀ x : ℝ × ℝ, S' < x.1 → Injective (w x) ∧
        {z | ‖z‖ < 1 / 2 ∧ Φ (x.1, x.2, z) ∈ Z} = range (w x)) ∧
      ∀ s t l, w (s / T.period, t) l = (r : ℂ)⁻¹ *
        (exp (((ς : ℤ) * ν * T.period : ℝ) * t * I) * a l (s + T.period * t * I)) := by
  have hς2 : ((ς : ℤ) : ℝ) * ((ς : ℤ) : ℝ) = 1 := by exact_mod_cast Int.units_coe_mul_self ς
  have hτ := T.period_pos
  set τ := T.period with hτ0
  set φ : ℝ := (ς : ℤ) * ν * τ with hφ
  have hr1 : (r : ℂ)⁻¹ ≠ 0 := inv_ne_zero (ofReal_ne_zero.2 hr.ne')
  let w (x : ℝ × ℝ) (l : Fin q) : ℂ :=
    (r : ℂ)⁻¹ * (exp (φ * x.2 * I) * a l ⟨τ * x.1, τ * x.2⟩)
  have hφ1 (t : ℝ) : ‖exp (φ * t * I)‖ = 1 := by exact_mod_cast norm_exp_ofReal_mul_I (φ * t)
  have hwt : Tendsto w (comap Prod.fst atTop) (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun l => ?_
    rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun x : ℝ × ℝ => (⟨τ * x.1, τ * x.2⟩ : ℂ)) (comap Prod.fst atTop)
        (comap re atTop) := tendsto_comap_iff.2 (tendsto_comap.const_mul_atTop hτ)
    have h2 := ((h0 l).comp h1).norm.const_mul ‖(r : ℂ)⁻¹‖
    rw [norm_zero, mul_zero] at h2
    refine h2.congr fun x => ?_
    simp only [w, norm_mul, hφ1, one_mul, Function.comp_apply]
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, ∀ x : ℝ × ℝ, S₁ < x.1 → S < τ * x.1 ∧ ∀ l, ‖w x l‖ < 1 / 2 := by
    have h1 := (tendsto_zero_iff_norm_tendsto_zero.1 hwt).eventually (gt_mem_nhds one_half_pos)
    obtain ⟨S₁, h1⟩ := eventually_atTop.1 ((eventually_comap.1 h1).and
      ((tendsto_id.const_mul_atTop hτ).eventually_gt_atTop S))
    exact ⟨S₁, fun x hx => ⟨(h1 _ hx.le).2, fun l =>
      (norm_le_pi_norm (w x) l).trans_lt ((h1 _ hx.le).1 x rfl)⟩⟩
  refine ⟨S₁, w, hwt, fun x hx => ?_, fun s t l => ?_⟩
  · have hx0 := (hS₁ x hx).1
    refine ⟨fun l l' h => hi ⟨τ * x.1, τ * x.2⟩ hx0
      (mul_left_cancel₀ (exp_ne_zero _) (mul_left_cancel₀ hr1 h)), Set.ext fun z => ?_⟩
    have h1 (hz : ‖z‖ < 1 / 2) : Φ (x.1, x.2, z) ∈ Z ↔ ∃ l,
        exp (-(ν * ((ς : ℤ) * τ * x.2 : ℝ) * I)) * (r * z) = a l ⟨τ * x.1, τ * x.2⟩ := by
      have h2 := hZ (τ * x.1) ((ς : ℤ) * τ * x.2) (r * z) hx0 (by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hr.le]
        nlinarith [norm_nonneg z])
      have h3 : (ς : ℤ) * ((ς : ℤ) * τ * x.2) = τ * x.2 := by
        rw [← mul_assoc, ← mul_assoc, hς2, one_mul]
      rw [hΦ _ _ _ (by linarith), mul_assoc _ τ x.1, h2, h3]
    have h2 : exp (φ * x.2 * I) * exp (-(ν * ((ς : ℤ) * τ * x.2 : ℝ) * I)) = 1 := by
      rw [← exp_add, ← exp_zero]
      congr 1
      rw [hφ]
      push_cast
      ring
    constructor
    · rintro ⟨hz, hzZ⟩
      obtain ⟨l, h3⟩ := (h1 hz).1 hzZ
      refine ⟨l, ?_⟩
      simp only [w, ← h3]
      rw [← mul_assoc (exp _), h2, one_mul, inv_mul_cancel_left₀ (ofReal_ne_zero.2 hr.ne')]
    · rintro ⟨l, rfl⟩
      refine ⟨(hS₁ x hx).2 l, (h1 ((hS₁ x hx).2 l)).2 ⟨l, ?_⟩⟩
      rw [mul_inv_cancel_left₀ (ofReal_ne_zero.2 hr.ne'), ← mul_assoc, mul_comm (exp _), h2,
        one_mul]
  · have h1 : (⟨τ * (s / τ), τ * t⟩ : ℂ) = s + τ * t * I := by
      apply Complex.ext <;> simp [mul_div_cancel₀ s hτ.ne']
    simp only [w, h1]

variable {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {X : Y → ℝ × Space →L[ℝ] ℝ × Space}

theorem pairProduct_const_mul (z : ℂ) (y : Fin q → ℂ) :
    pairProduct (fun i => z * y i) = z ^ (q * q - q) * pairProduct y := by
  classical
  have h1 : Finset.univ.filter (fun p : Fin q × Fin q => p.1 ≠ p.2) = Finset.univ.offDiag := by
    ext
    simp
  have h2 : (Finset.univ.filter fun p : Fin q × Fin q => p.1 ≠ p.2).card = q * q - q := by
    rw [h1, Finset.offDiag_card, Finset.card_fin]
  simp only [pairProduct, ← mul_sub, Finset.prod_mul_distrib, Finset.prod_const]
  congr 2
  rw [← h2]
  congr!

/-- **The windings of sheets** that turn as often as possible. -/
theorem exists_hasWinding_of_hasTurningSheets {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
    {Φ : ℝ × ℝ × ℂ → ℝ × Y} (hr : 0 < r) (hr' : r < T.radius)
    (hΦ : IsFibredChart α X ς T.orbit K Φ)
    (hΦT : ∀ (s t : ℝ) (z : ℂ), ‖z‖ < 1 →
      Φ (s, t, z) = ((ς : ℤ) * T.period * s, T ((ς : ℤ) * T.period * t, r * z)))
    (hθ : HasRotation K ((ς : ℤ) * ν * T.period / (2 * Real.pi)))
    (h0 : ∀ l, Tendsto (a l) (comap re atTop) (𝓝 0))
    (hi : ∀ b : ℂ, S < b.re → Injective (a · b))
    (hZ : ∀ (s t : ℝ) (z : ℂ), S < s → ‖z‖ < T.radius / 2 →
      (((ς : ℤ) * s, T (t, z)) ∈ Z ↔ ∃ l, exp (-(ν * t * I)) * z = a l ⟨s, (ς : ℤ) * t⟩))
    (h : HasTurningSheets α X ς T.orbit Z) : ∃ W : ℤ,
      (∀ᶠ s : ℝ in atTop, HasWinding (fun t => pairProduct fun l =>
        exp (((ς : ℤ) * ν * T.period : ℝ) * t * I) * a l (s + T.period * t * I)) 1 W) ∧
      ∀ (l : ℕ) (b : Fin l → ℕ), (∀ i, 0 < b i) → ∑ i, b i = q →
        writheBound ((ς : ℤ) * ν * T.period / (2 * Real.pi)) b ≤ W := by
  obtain ⟨K', Φ', θ, S₀, n, y, y', W, hΦ', hθ', hy, hyZ, hW⟩ := h
  obtain ⟨S₁, w, hw, hwZ, hwa⟩ := exists_chart_values hr hr' hΦT h0 hi hZ
  obtain ⟨rfl, d, hd, h1⟩ := hΦ'.exists_hasWinding hθ' hΦ hθ hy
    (fun x hx => ⟨(hyZ x hx).1, (hyZ x hx).2.1⟩) one_half_pos hw hwZ
    fun s hs => (hyZ (s, 0) hs).2.2
  refine ⟨W + d * (q * (q - 1)), ?_, fun l b hb hbq => ?_⟩
  · filter_upwards [(tendsto_id.atTop_div_const T.period_pos).eventually h1] with s hs
    have h2 := hs.const_mul (pow_ne_zero (q * q - q) (ofReal_ne_zero.2 hr.ne'))
    refine (congrArg (HasWinding · 1 _) (funext fun t => ?_)).mp h2
    rw [← pairProduct_const_mul]
    refine congrArg pairProduct (funext fun l => ?_)
    exact (congrArg _ (hwa s t l)).trans (mul_inv_cancel_left₀ (ofReal_ne_zero.2 hr.ne') _)
  · have h1 := writheBound_add_intCast θ d b
    rw [← hd, hbq] at h1
    exact h1.trans_le (add_le_add_left (hW l b hb hbq) _)

/-- **The windings of sheets round the orbit** if they turn as often as possible. -/
theorem exists_hasWinding_of_hasTurningEnds {K : ℤˣ → ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
    {Φ : ℤˣ → ℝ × ℝ × ℂ → ℝ × Y} (hr : 0 < r) (hr' : r < T.radius)
    (hΦ : ∀ ς, IsFibredChart α X ς T.orbit (K ς) (Φ ς))
    (hΦT : ∀ (ς : ℤˣ) (s t : ℝ) (z : ℂ), ‖z‖ < 1 →
      Φ ς (s, t, z) = ((ς : ℤ) * T.period * s, T ((ς : ℤ) * T.period * t, r * z)))
    (hθ : ∀ ς, HasRotation (K ς) ((ς : ℤ) * ν * T.period / (2 * Real.pi))) {q : ℤˣ → ℕ}
    {a : (ς : ℤˣ) → Fin (q ς) → ℂ → ℂ} (h0 : ∀ ς l, Tendsto (a ς l) (comap re atTop) (𝓝 0))
    (hi : ∀ (ς : ℤˣ) (b : ℂ), S < b.re → Injective (a ς · b))
    (hZ : ∀ (ς : ℤˣ) (s t : ℝ) (z : ℂ), S < s → ‖z‖ < T.radius / 2 →
      (((ς : ℤ) * s, T (t, z)) ∈ Z ↔ ∃ l, exp (-(ν * t * I)) * z = a ς l ⟨s, (ς : ℤ) * t⟩)) {k : ℕ}
    (h : HasTurningEnds α X T.orbit k Z) : ∃ W : ℤˣ → ℤ,
      (∀ ς : ℤˣ, ∀ᶠ s : ℝ in atTop, HasWinding (fun t => ∏ l,
        exp (((ς : ℤ) * ν * T.period : ℝ) * t * I) * a ς l (s + T.period * t * I)) 1 (W ς)) ∧
      ∀ j : ℕ, 0 < j → j ≤ k →
        ⌊(q 1 + j : ℕ) * (ν * T.period / (2 * Real.pi))⌋ +
            ⌈(q 1 + j : ℕ) * (ν * T.period / (2 * Real.pi))⌉ - 2 * W 1 =
          ⌊(q (-1) + j : ℕ) * (ν * T.period / (2 * Real.pi))⌋ +
            ⌈(q (-1) + j : ℕ) * (ν * T.period / (2 * Real.pi))⌉ + 2 * W (-1) := by
  obtain ⟨K', Φ', θ, S₀, n, n', y, y', w, w', W, W', hΦ', hθ', hy, hw, hyw, hW⟩ := h
  choose S₁ u hu huZ hua using fun ς => exists_chart_values hr hr' (hΦT ς) (h0 ς) (hi ς) (hZ ς)
  obtain ⟨hn, d, hd, h1⟩ := hΦ'.exists_hasWinding_prod hθ' (hΦ 1) (hθ 1) hy
    (fun x hx => ⟨(hyw x hx).1, (hyw x hx).2.2.1⟩) one_half_pos (hu 1) (huZ 1)
    fun s hs => (hyw (s, 0) hs).2.2.2.2.1
  obtain ⟨hn', d', hd', h1'⟩ := hΦ'.turn.1.exists_hasWinding_prod (hΦ'.turn.2.1 _ hθ') (hΦ (-1))
    (hθ (-1)) hw (fun x hx => ⟨(hyw x hx).2.1, (hyw x hx).2.2.2.1⟩) one_half_pos (hu (-1))
    (huZ (-1)) fun s hs => (hyw (s, 0) hs).2.2.2.2.2
  have h2 (ς : ℤˣ) {w : ℤ} (h : ∀ᶠ s in atTop, HasWinding (fun t => ∏ l, u ς (s, t) l) 1 w) :
      ∀ᶠ s : ℝ in atTop, HasWinding (fun t => ∏ l,
        exp (((ς : ℤ) * ν * T.period : ℝ) * t * I) * a ς l (s + T.period * t * I)) 1 w := by
    filter_upwards [(tendsto_id.atTop_div_const T.period_pos).eventually h] with s hs
    have h2 := hs.const_mul (pow_ne_zero (q ς) (ofReal_ne_zero.2 hr.ne'))
    refine (congrArg (HasWinding · 1 _) (funext fun t => ?_)).mp h2
    simp only [id, hua, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ofReal_ne_zero.2 hr.ne'), one_pow, one_mul]
  obtain ⟨V, hV, hV'⟩ : ∃ V : ℤˣ → ℤ, V 1 = W + d * n ∧ V (-1) = W' + d' * n' :=
    ⟨fun ς => if ς = 1 then W + d * n else W' + d' * n', if_pos rfl, if_neg (by decide)⟩
  refine ⟨V, fun ς => ?_, fun j hj hjk => ?_⟩
  · obtain rfl | rfl := Int.units_eq_one_or ς
    · exact h2 1 (hV ▸ h1)
    · exact h2 (-1) (hV' ▸ h1')
  · rw [Units.val_one, Int.cast_one, one_mul] at hd
    obtain rfl : d' = -d := by
      have h3 : -(ν * T.period / (2 * Real.pi)) = -θ + d' := by
        rw [← hd']
        push_cast
        ring
      rw [hd, neg_add, add_right_inj] at h3
      exact_mod_cast h3.symm
    have h3 (m : ℕ) : ⌊m * (θ + d)⌋ = ⌊m * θ⌋ + m * d ∧ ⌈m * (θ + d)⌉ = ⌈m * θ⌉ + m * d := by
      rw [mul_add, ← Int.floor_add_intCast, ← Int.ceil_add_intCast]
      push_cast
      exact ⟨rfl, rfl⟩
    have h4 := hW j hj hjk
    rw [hd, hV, hV', hn, hn', (h3 _).1, (h3 _).2, (h3 _).1, (h3 _).2]
    push_cast at h4 ⊢
    linarith

end SeibergWitten.VortexEnd
