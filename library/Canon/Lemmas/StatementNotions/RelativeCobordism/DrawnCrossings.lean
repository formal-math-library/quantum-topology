/-
The number of crossings of the planar diagram of a drawn Kirby tangle.
-/
import Canon.Lemmas.StatementNotions.KirbyDrawing.Pieces
import Canon.Lemmas.StatementNotions.KirbyDrawing.Ring
import Canon.Lemmas.StatementNotions.KirbyDrawing.SimpleCrossings
import Canon.Lemmas.Tangle.CrossingCount
import Canon.Lemmas.Tangle.RescaleCrossingSign

/-!
# The crossings of a drawn Kirby tangle

The planar diagram of a drawn Kirby tangle has as many crossings as the expression that draws it.

## Main results

* `StatementNotions.Draws.encard_crossings`.
-/

open Kirby Metric Set TangleB

noncomputable section

namespace StatementNotions

variable {a c m p q : ℕ}

namespace KirbyTangle

/-- A rescaling of a Kirby tangle is a rescaling without the dots. -/
theorem isRescalingVia_eraseDots {K K' : KirbyTangle a c m} {f g : ℝ → ℝ}
    (h : K.toTangleB.IsRescalingVia K'.toTangleB f g)
    (hd : ∀ i w, K'.disk i w = (f (K.disk i w).1, (K.disk i w).2.1, g (K.disk i w).2.2)) :
    K.eraseDots.toTangleB.IsRescalingVia K'.eraseDots.toTangleB f g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun j t => ?_⟩
  induction j using Fin.addCases with
  | left j => simpa [eraseDots, withBoundaries] using h8 j t
  | right j => simpa [eraseDots, withBoundaries] using hd j _

end KirbyTangle

theorem mem_carrier_strands {v : List Bool} {k : ℕ} (hk : k < v.length) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) : ((1 / 2 + k, 0, z) : ℝ × ℝ × ℝ) ∈ (strands v).carrier := by
  rw [← image_fst_orientedCarrier]
  refine ⟨((1 / 2 + k, 0, z), (0, 0, if v[k] then -1 else 1)),
    (mem_orientedCarrier_strands v _).2 ⟨k, hk, rfl, rfl, hz, rfl, rfl, ?_⟩, rfl⟩
  cases v[k] <;> simp

/-- Vertical strands cross a dotted unknot around them twice each. -/
theorem encard_crossings_ring (v : List Bool) (s : Bool) :
    (KirbyTangle.ring v s).eraseDots.crossings.encard = (2 * v.length : ℕ) := by
  have hW : (1 : ℝ) ≤ max 1 (v.length : ℝ) := le_max_left _ _
  have hW' : (v.length : ℝ) ≤ max 1 (v.length : ℝ) := le_max_right _ _
  obtain ⟨b, hb, hb', hd⟩ : ∃ b : ℝ, b ≠ 0 ∧ b ^ 2 ≤ 1 / 4 ∧ ∀ w, (KirbyTangle.ring v s).disk 0 w =
      (max 1 (v.length : ℝ) / 2 + (max 1 (v.length : ℝ) / 2 - 1 / 4) * w.re, 2 * b * w.im,
        1 / 2 + b * w.im) :=
    ⟨cond s (1 / 4) (-1 / 4), by cases s <;> norm_num, by cases s <;> norm_num, fun w => by
      rw [KirbyTangle.disk_ring]
      cases s <;> norm_num <;> constructor <;> ring⟩
  have hq {q} := KirbyTangle.mem_orientedCarrier_eraseDots_of_disk (K := KirbyTangle.ring v s)
    (q := q) rfl fun w _ => hd w
  have hd' {w w'} := KirbyTangle.eq_of_proj_disk_eq (s := univ) (w := w) (w' := w') hb
    (fun w _ => hd w) trivial trivial
  generalize max 1 (v.length : ℝ) = W at *
  set R := W / 2 - 1 / 4 with hR
  have hR₀ : 0 < R := by linarith
  -- the strand `k` crosses the unknot over the two points of the circle with the real part `x k`
  let x (k : ℕ) : ℝ := (1 / 2 + k - W / 2) / R
  have hx (k : ℕ) : W / 2 + R * x k = 1 / 2 + k := by
    rw [mul_div_cancel₀ _ hR₀.ne']
    ring
  have hx' {k : ℕ} (hk : k < v.length) : 0 < √(1 - x k ^ 2) := by
    have hk' : (k : ℝ) + 1 ≤ v.length := by exact_mod_cast hk
    have hk₀ : (0 : ℝ) ≤ k := k.cast_nonneg
    have h : |x k| < 1 := by
      rw [abs_div, abs_of_pos hR₀, div_lt_one hR₀, abs_lt]
      constructor <;> linarith
    exact Real.sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 h))
  let y (p : Fin v.length × Bool) : ℝ := cond p.2 (√(1 - x p.1 ^ 2)) (-√(1 - x p.1 ^ 2))
  have hy (p) : x p.1 ^ 2 + y p ^ 2 = 1 := by
    have h := Real.sq_sqrt (Real.sqrt_pos.1 (hx' p.1.2)).le
    have h' : y p ^ 2 = √(1 - x p.1 ^ 2) ^ 2 := by
      obtain ⟨k, _ | _⟩ := p <;> simp [y]
    linarith
  have hy₀ (p) : y p ≠ 0 := by
    obtain ⟨k, _ | _⟩ := p <;> simp [y, (hx' k.2).ne']
  let f (p : Fin v.length × Bool) : ℝ × ℝ := (1 / 2 + (p.1 : ℕ), 1 / 2 + b * y p)
  have hf : Function.Injective f := by
    rintro ⟨k, e⟩ ⟨k', e'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain rfl : k = k' := Fin.ext (by exact_mod_cast add_left_cancel h1)
    have h3 := mul_left_cancel₀ hb (add_left_cancel h2)
    have := hx' k.2
    cases e <;> cases e' <;> simp only [y, cond_true, cond_false] at h3 <;> first | rfl | linarith
  have hc {p q : ℝ × ℝ × ℝ} {n : ℕ} (hn : n < v.length) {w : ℂ} (h : p.1 = 1 / 2 + n) (hw : ‖w‖ = 1)
      (h' : q = (KirbyTangle.ring v s).disk 0 w) (e : proj p = proj q) : proj p ∈ range f := by
    rw [h', hd] at e
    obtain ⟨e1, e2⟩ : p.1 = W / 2 + R * w.re ∧ p.2.2 = 1 / 2 + b * w.im := Prod.ext_iff.1 e
    have h1 : w.re = x n := mul_left_cancel₀ hR₀.ne' (by linarith [hx n])
    have h2 : 1 - x n ^ 2 = w.im ^ 2 := by
      have := Complex.sq_norm w
      rw [hw, Complex.normSq_apply, h1] at this
      linarith
    refine ⟨(⟨n, hn⟩, decide (0 ≤ w.im)), Prod.ext h.symm (.trans ?_ e2.symm)⟩
    simp only [f, y, h2, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 w.im with h0 | h0
    · simp [h0, abs_of_nonneg h0]
    · simp [h0.not_ge, abs_of_neg h0]
  have key : (KirbyTangle.ring v s).eraseDots.crossings = range f := by
    ext z
    rw [mem_crossings_iff_orientedCarrier]
    constructor
    · rintro ⟨q, hq₁, q', hq₂, hne, rfl, e⟩
      obtain ⟨n, hn, h1, h2, -⟩ | ⟨w, hw, h1, -⟩ := hq hq₁ <;>
        obtain ⟨n', hn', h1', h2', -⟩ | ⟨w', hw', h1', -⟩ := hq hq₂
      · exact absurd (show q.1 = q'.1 from Prod.ext (Prod.ext_iff.1 e).1.symm
          (Prod.ext (h2.trans h2'.symm) (Prod.ext_iff.1 e).2.symm)) hne
      · exact hc hn h1 hw' h1' e.symm
      · exact e ▸ hc hn' h1' hw h1 e
      · rw [h1, h1'] at e
        exact absurd (by rw [h1, h1', hd' e]) hne
    · rintro ⟨p, rfl⟩
      have h : ‖(⟨x p.1, y p⟩ : ℂ)‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        linarith [hy p]
      obtain ⟨θ, hθ⟩ : (⟨x p.1, y p⟩ : ℂ) ∈ range (circleMap 0 1) := by
        rw [range_circleMap, mem_sphere_zero_iff_norm, abs_one]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
      have hz : |b * y p| ≤ 1 / 2 := by
        refine abs_le_of_sq_le_sq ?_ (by norm_num)
        nlinarith [hy p, sq_nonneg (x p.1), sq_nonneg b]
      refine (mem_crossings_iff_orientedCarrier _ _).1 ⟨(1 / 2 + (p.1 : ℕ), 0, 1 / 2 + b * y p),
        (mem_carrier_strands p.1.2 ?_).imp id fun h => ?_,
        (KirbyTangle.ring v s).disk 0 ⟨x p.1, y p⟩,
        Or.inr (mem_iUnion.2 ⟨0, θ / (2 * Real.pi), ?_⟩), ?_, rfl, ?_⟩
      · obtain ⟨h1, h2⟩ := abs_le.1 hz
        constructor <;> linarith
      · obtain ⟨i, -⟩ := mem_iUnion.1 h
        exact i.elim0
      · show (KirbyTangle.ring v s).disk 0 _ = _
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hθ]
      · rw [hd]
        intro h
        have := (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1
        simp [hb, hy₀] at this
      · rw [hd]
        exact Prod.ext (hx _) rfl
  rw [key, ← image_univ, hf.encard_image, encard_univ]
  simp [mul_comm]

/-- **The planar diagram of a drawn Kirby tangle has as many crossings as the expression.** -/
theorem Draws.encard_crossings {D : KirbyDiagram p q} {K : KirbyTangle a c m} (h : Draws D K) :
    K.eraseDots.crossings.encard = numCrossings D := by
  have hr {a c : ℕ} {T T' : FramedTangleB a c} (h : T.IsReparam T') : T.crossings = T'.crossings :=
    crossings_eq_of_orientedCarrier_eq h.toTangleB.orientedCarrier_eq.symm
  induction h with
  | id v h => exact (isPiece_strands h).2.2.1
  | crossing o s t h => exact (isPiece_crossing h).2.2.1
  | cup s h => exact (isPiece_cup h).2.2.1
  | cap s h => exact (isPiece_cap h).2.2.1
  | bundleCrossing o p q _ ih =>
    rw [ih, numCrossings_simpleCrossings]
    cases o
    exacts [congrArg _ (mul_comm p q), rfl]
  | ring v s => exact encard_crossings_ring v s
  | comp _ _ h hd _ ih₁ ih₂ =>
    rw [encard_crossings_of_isProduct (KirbyTangle.isProduct_eraseDots h hd).1, ih₁, ih₂, add_comm]
    rfl
  | tensor _ _ h hd _ ih₁ ih₂ =>
    rw [encard_crossings_of_isTensor (KirbyTangle.isTensor_eraseDots h hd).1, ih₁, ih₂]
    rfl
  | planarIsotopy _ h ih =>
    obtain ⟨K₁, T, ⟨f, g, hfg, hd⟩, hT, hΔ, hreg, h₀, hd₀, h₁, hd₁⟩ := h
    rw [← ih, ← hr (KirbyTangle.isReparam_eraseDots_of_isReparam h₁ hd₁),
      ← (KirbyTangle.isSmoothFamily_eraseDots hT hΔ).1.encard_crossings_eq (fun s => (hreg s).1)
        0 1,
      ← hr (KirbyTangle.isReparam_eraseDots_of_isReparam h₀ hd₀),
      (KirbyTangle.isRescalingVia_eraseDots hfg hd).isPlaneMove.crossings_eq]
    refine Function.Injective.encard_image (fun x y e => ?_) _
    exact Prod.ext (hfg.diffeo_fst.strictMono.injective (congrArg Prod.fst e))
      (hfg.diffeo_snd.strictMono.injective (congrArg Prod.snd e))

end StatementNotions

end
