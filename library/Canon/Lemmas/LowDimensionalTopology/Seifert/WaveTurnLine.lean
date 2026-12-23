/-
A straight wave with turns at its ends, closed about its spot, is a polygon of heights.
-/
import Canon.Lemmas.LowDimensionalTopology.Seifert.TurnOrder
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.DoubleStrip
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.LineCrossings
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.WaveEnds

/-!
# The turn line of a straight wave

A straight wave may turn at an end in the strip beside it. Its angle about the spot at an end is
the angle of the straight crossing, or that a half turn on, towards the gap by which it comes
back. As a turn is outside every crossing of its strip and two turns go to different sides of the
spot, the angle of the last end is between that of the first and that a turn more. So closed by
either arc about the spot the wave is homotopic to the polygon of its heights.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsStraightWave.exists_turn_line`
-/

open Set Function Topology Complex
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The coordinates of a point given by its angle and distance. -/
private theorem polar_coords {Q z : ℂ} {r θ : ℝ} (h : turnPoint Q 1 r θ = z) :
    z.re - Q.re = r * Real.cos θ ∧ z.im - Q.im = r * Real.sin θ := by
  obtain ⟨e₁, e₂⟩ := Complex.ext_iff.1 h
  simp only [turnPoint_re, turnPoint_im, Int.cast_one, one_mul] at e₁ e₂
  exact ⟨by linarith, by linarith⟩

/-- The angle of a path that starts beside the line of `Q` on the side `m`, stays there until `x`
and from then on is on the other side: a quarter turn at most, or half a turn towards its
height at `x`. -/
private theorem exists_outward_angle {Q : ℂ} {z : ℝ → ℂ} {u x w : ℝ}
    (hz : ContinuousOn z (Icc u w)) (hne : ∀ t ∈ Icc u w, z t ≠ Q) {m : ℤ} (hm : m = 0 ∨ m = 1)
    (hux : u < x) (hxw : x ≤ w) (hu : 0 < Real.cos (m * π) * ((z u).re - Q.re))
    (hin : ∀ t ∈ Ioo u x, 0 < Real.cos (m * π) * ((z t).re - Q.re))
    (hout : ∀ t ∈ Ioc x w, Real.cos (m * π) * ((z t).re - Q.re) < 0)
    (hx : x < w → (z x).re = Q.re) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc u w) ∧
      (∀ t ∈ Icc u w, turnPoint Q 1 ‖z t - Q‖ (θ t) = z t) ∧ |θ u - m * π| < π / 2 ∧
      (x = w → |θ w - m * π| ≤ π / 2) ∧
      (x < w → ∃ ι : ℤ, (ι = 1 ∨ ι = -1) ∧ 0 < (ι : ℝ) * ((z x).im - Q.im) ∧
        |θ w - ((m + ι * (1 - 2 * m) : ℤ) : ℝ) * π| < π / 2) := by
  obtain ⟨θ₀, hθ₀, hz₀⟩ := exists_angle_near hu
  obtain ⟨θ, hθ, hθu, hpol⟩ := exists_polar (hux.le.trans hxw) hz hne hz₀
  have hpos : ∀ t ∈ Icc u w, 0 < ‖z t - Q‖ := fun t ht =>
    norm_pos_iff.2 (sub_ne_zero.2 (hne t ht))
  have hxI : x ∈ Icc u w := ⟨hux.le, hxw⟩
  have h1 : |θ x - m * π| ≤ π / 2 := abs_sub_le_of_sign (u := u) (w := x)
    (hθ.mono (Icc_subset_Icc_right hxw)) (fun t ht => by
      have htI : t ∈ Icc u w := ⟨ht.1.le, ht.2.le.trans hxw⟩
      have := hin t ht
      rw [(polar_coords (hpol t htI)).1] at this
      nlinarith [hpos t htI]) (by rw [hθu]; exact hθ₀.le) ⟨hux.le, le_rfl⟩
  refine ⟨θ, hθ, hpol, by rwa [hθu], fun e => e ▸ h1, fun hlt => ?_⟩
  obtain ⟨hre, him⟩ := polar_coords (hpol x hxI)
  have hcos : Real.cos (θ x) = 0 := by
    rw [hx hlt, sub_self] at hre
    exact (mul_eq_zero.1 hre.symm).resolve_left (hpos x hxI).ne'
  have hsin : Real.sin (θ x) ≠ 0 := fun h => by
    have := Real.sin_sq_add_cos_sq (θ x)
    rw [h, hcos] at this
    norm_num at this
  obtain ⟨ι, hι, hιs⟩ : ∃ ι : ℤ, (ι = 1 ∨ ι = -1) ∧ 0 < (ι : ℝ) * Real.sin (θ x) := by
    rcases hsin.lt_or_gt with h | h
    · exact ⟨-1, .inr rfl, by push_cast; linarith⟩
    · exact ⟨1, .inl rfl, by push_cast; linarith⟩
  refine ⟨ι, hι, by rw [him]; nlinarith [hpos x hxI], ?_⟩
  have hι' : (ι : ℝ) = 1 ∨ (ι : ℝ) = -1 := by rcases hι with rfl | rfl <;> norm_num
  have hθx := angle_eq_of_cos_eq_zero h1 hcos hι' hιs
  set m' : ℤ := m + ι * (1 - 2 * m) with hm'
  have hc : Real.cos (m * π) = 1 - 2 * (m : ℝ) := by rcases hm with rfl | rfl <;> norm_num
  have hc' : Real.cos (m' * π) = -Real.cos (m * π) := by
    rcases hm with rfl | rfl <;> rcases hι with rfl | rfl <;> norm_num [hm']
  have hsign : ∀ t ∈ Ioc x w, 0 < Real.cos (m' * π) * Real.cos (θ t) := fun t ht => by
    have htI : t ∈ Icc u w := ⟨hux.le.trans ht.1.le, ht.2⟩
    have := hout t ht
    rw [(polar_coords (hpol t htI)).1] at this
    rw [hc']
    nlinarith [hpos t htI]
  have h2 : |θ w - m' * π| ≤ π / 2 := abs_sub_le_of_sign (u := x) (w := w)
    (hθ.mono (Icc_subset_Icc_left hux.le)) (fun t ht => hsign t ⟨ht.1, ht.2.le⟩) (by
      rw [hθx, hc, hm']
      rcases hm with rfl | rfl <;> rcases hι with rfl | rfl <;> push_cast <;>
        rw [abs_le] <;> constructor <;> linarith [Real.pi_pos]) ⟨hlt.le, le_rfl⟩
  refine lt_of_le_of_ne h2 fun e => ?_
  have := hsign w ⟨hlt, le_rfl⟩
  have h0 : Real.cos (θ w - m' * π) = 0 := by rw [← Real.cos_abs, e, Real.cos_pi_div_two]
  rw [cos_sub_int_mul_pi'] at h0
  linarith

/-- The order of two angles of a circle, of the first near `0` or a half turn from it and of the
second near `π`, from the sines. -/
private theorem angle_order {A B : Prop} {U U' : ℤ → Prop} {r φ ψ : ℝ} (hr : 0 < r)
    (hA : A → |φ| ≤ π / 2)
    (hA' : ¬A → ∃ ι : ℤ, (ι = 1 ∨ ι = -1) ∧ U ι ∧ |φ - ι * π| < π / 2)
    (hB : B → |ψ - π| ≤ π / 2)
    (hB' : ¬B → ∃ ι : ℤ, (ι = 1 ∨ ι = -1) ∧ U' ι ∧ |ψ - (1 - ι) * π| < π / 2)
    (hAB' : A → ¬B → ∀ ι : ℤ, (ι = 1 ∨ ι = -1) → U' ι →
      (ι : ℝ) * (r * Real.sin φ) ≤ ι * (r * Real.sin ψ))
    (hA'B : ¬A → B → ∀ ι : ℤ, (ι = 1 ∨ ι = -1) → U ι →
      (ι : ℝ) * (r * Real.sin ψ) ≤ ι * (r * Real.sin φ))
    (hne : ¬A → ¬B → ∀ ι : ℤ, (ι = 1 ∨ ι = -1) → U ι → U' ι → False) :
    φ ≤ ψ ∧ ψ ≤ φ + 2 * π := by
  have hpi := Real.pi_pos
  have mono : ∀ {x y : ℝ}, |x| ≤ π / 2 → |y| ≤ π / 2 → Real.sin x ≤ Real.sin y → x ≤ y :=
    fun hx hy hxy => (Real.strictMonoOn_sin.le_iff_le (abs_le.1 hx) (abs_le.1 hy)).1 hxy
  by_cases hA1 : A <;> by_cases hB1 : B
  · obtain ⟨g1, g1'⟩ := abs_le.1 (hA hA1)
    obtain ⟨g2, g2'⟩ := abs_le.1 (hB hB1)
    constructor <;> linarith
  · have g1 := hA hA1
    obtain ⟨ι, hι, hU, g2⟩ := hB' hB1
    have key := hAB' hA1 hB1 ι hι hU
    rw [abs_lt] at g2
    rcases hι with rfl | rfl <;> push_cast at key g2
    · have := mono (x := φ) (y := ψ) g1 (abs_le.2 ⟨by linarith, by linarith⟩) (by nlinarith)
      constructor <;> linarith [abs_le.1 g1]
    · have := mono (x := ψ - 2 * π) (y := φ) (abs_le.2 ⟨by linarith, by linarith⟩) g1
        (by rw [Real.sin_sub_two_pi]; nlinarith)
      constructor <;> linarith [abs_le.1 g1]
  · obtain ⟨ι, hι, hU, g1⟩ := hA' hA1
    obtain ⟨g2, g2'⟩ := abs_le.1 (hB hB1)
    have key := hA'B hA1 hB1 ι hι hU
    rw [abs_lt] at g1
    rcases hι with rfl | rfl <;> push_cast at key g1
    · have := mono (x := π - ψ) (y := π - φ) (abs_le.2 ⟨by linarith, by linarith⟩)
        (abs_le.2 ⟨by linarith, by linarith⟩) (by simp only [Real.sin_pi_sub]; nlinarith)
      constructor <;> linarith
    · have := mono (x := -π - φ) (y := π - ψ) (abs_le.2 ⟨by linarith, by linarith⟩)
        (abs_le.2 ⟨by linarith, by linarith⟩) (by
          rw [Real.sin_pi_sub, show -π - φ = π - φ - 2 * π by ring, Real.sin_sub_two_pi,
            Real.sin_pi_sub]
          nlinarith)
      constructor <;> linarith
  · obtain ⟨ι, hι, hU, g1⟩ := hA' hA1
    obtain ⟨ι', hι', hU', g2⟩ := hB' hB1
    rw [abs_lt] at g1 g2
    rcases hι with rfl | rfl <;> rcases hι' with rfl | rfl <;> first
      | exact (hne hA1 hB1 _ (by simp) hU hU').elim
      | (push_cast at g1 g2; constructor <;> linarith)

/-- The angle about the far spot along a turn line, from the time `u` of the segment to the time
`w` a period on: it continues that of the segment, turns to that of its start and follows it. -/
private theorem exists_turn_angle {c : ℝ → ℂ} {P α₀ : ℤ} {A : ℂ} {r t₁ t₂ u w φ ψ κ U W : ℝ}
    {θA θB : ℝ → ℝ} (htrim : IsTrimmedSegment P α₀ A r c t₁ t₂)
    (hoff : ∀ t, turnLine c t₁ t₂ A (P + α₀ * I) 1 r φ ψ t ≠ A + (P + α₀ * I))
    (hκ : ∀ Q R θ, turnPoint Q 1 R (θ + κ) = turnPoint Q 1 R θ)
    (hφ : turnPoint A 1 r φ = c t₁) (hψ : turnPoint (A + (P + α₀ * I)) 1 r ψ = c t₂)
    (hθA : ContinuousOn θA (Icc t₁ w))
    (hpolA : ∀ t ∈ Icc t₁ w, turnPoint A 1 ‖c t - A‖ (θA t) = c t) (hφA : φ = θA t₁ + κ)
    (hθB : ContinuousOn θB (Icc u t₂))
    (hpolB : ∀ t ∈ Icc u t₂,
      turnPoint (A + (P + α₀ * I)) 1 ‖c t - (A + (P + α₀ * I))‖ (θB t) = c t)
    (hψB : ψ = θB t₂) (hsU : t₁ + 2 * U * (t₂ - t₁) = u)
    (hsW : t₁ + 2 * (W - 1) * (t₂ - t₁) = w)
    (hU' : U ∈ Ioo (0 : ℝ) (1 / 2)) (hW' : W - 1 ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc U W) ∧
      (∀ t ∈ Icc U W, turnPoint (A + (P + α₀ * I)) 1
        ‖turnLine c t₁ t₂ A (P + α₀ * I) 1 r φ ψ t - (A + (P + α₀ * I))‖ (θ t) =
          turnLine c t₁ t₂ A (P + α₀ * I) 1 r φ ψ t) ∧
      θ U = θB u ∧ θ W = θA w + κ := by
  have hr := htrim.pos
  have hlt := htrim.lt
  set v : ℂ := (P : ℂ) + (α₀ : ℂ) * I with hv
  set g := turnLine c t₁ t₂ A v 1 r φ ψ with hg
  have hgseg : ∀ {z}, z ∈ Icc (0 : ℝ) (1 / 2) → g z = c (t₁ + 2 * z * (t₂ - t₁)) :=
    turnLine_of_mem_segment c t₁ t₂ A v 1 r φ ψ
  have hgc : Continuous g := continuous_turnLine hlt.le htrim.continuousOn hφ hψ
  have hut : U ≤ W := by linarith [hU'.2, hW'.1]
  have hu2 : u ∈ Icc t₁ t₂ := ⟨by nlinarith [hU'.1], by nlinarith [hU'.2]⟩
  obtain ⟨θ, hθ, hθU, hpol⟩ := exists_polar (Q := A + v) (z := g) hut hgc.continuousOn
    (fun t _ => hoff t) (θ₀ := θB u) (by
      rw [hgseg (Ioo_subset_Icc_self hU'), hsU]
      exact hpolB _ ⟨le_rfl, hu2.2⟩)
  have hrpos : ∀ t, ‖g t - (A + v)‖ ≠ 0 := fun t => norm_ne_zero_iff.2 (sub_ne_zero.2 (hoff t))
  have hsub : ∀ {p q}, U ≤ p → q ≤ W → Icc p q ⊆ Icc U W := fun h1 h2 => Icc_subset_Icc h1 h2
  have e1 := angle_eqOn (Q := A + v) (r := fun t => ‖g t - (A + v)‖)
    (θ' := fun t => θB (t₁ + 2 * t * (t₂ - t₁))) (hθ.mono (hsub le_rfl (by linarith [hW'.1])))
    (u := U) (w := 1 / 2)
    (hθB.comp (by fun_prop) fun t ht => ⟨by rw [← hsU]; nlinarith [ht.1], by nlinarith [ht.2]⟩)
    (fun t _ => hrpos t) (fun t ht => by
      rw [hpol t (hsub le_rfl (by linarith [hW'.1]) ht), hgseg ⟨hU'.1.le.trans ht.1, ht.2⟩,
        hpolB _ ⟨by rw [← hsU]; nlinarith [ht.1], by nlinarith [ht.2]⟩])
    (by rw [hθU, hsU]) (right_mem_Icc.2 hU'.2.le)
  simp only [show t₁ + 2 * (1 / 2 : ℝ) * (t₂ - t₁) = t₂ by ring, ← hψB] at e1
  have e2 := angle_eqOn (Q := A + v) (r := fun t => ‖g t - (A + v)‖)
    (θ' := fun t => ψ + (2 * t - 1) * (φ - ψ)) (hθ.mono (hsub hU'.2.le (by linarith [hW'.1])))
    (u := 1 / 2) (w := 1) (by fun_prop) (fun t _ => hrpos t) (fun t ht => by
      rw [hpol t (hsub hU'.2.le (by linarith [hW'.1]) ht),
        show g t = turnPoint (A + v) 1 r (ψ + (2 * t - 1) * (φ - ψ)) from
          turnLine_of_mem_arc hφ hψ ht, norm_turnPoint_one _ hr.le])
    (by rw [e1]; ring) (right_mem_Icc.2 (by norm_num))
  simp only [show ψ + (2 * (1 : ℝ) - 1) * (φ - ψ) = φ by ring] at e2
  have e3 := angle_eqOn (Q := A + v) (r := fun t => ‖g t - (A + v)‖)
    (θ' := fun t => θA (t₁ + 2 * (t - 1) * (t₂ - t₁)) + κ)
    (hθ.mono (hsub (by linarith [hU'.2]) le_rfl)) (u := 1) (w := W)
    ((hθA.comp (by fun_prop) fun t ht =>
      ⟨by nlinarith [ht.1], by rw [← hsW]; nlinarith [ht.2]⟩).add continuousOn_const)
    (fun t _ => hrpos t) (fun t ht => by
      rw [hpol t (hsub (by linarith [hU'.2]) le_rfl ht), hκ,
        show g t = g (t - 1) + v by
          simpa using turnLine_add_int c t₁ t₂ A v 1 r φ ψ (t - 1) 1,
        hgseg ⟨by linarith [ht.1], by linarith [ht.2, hW'.2]⟩, add_sub_add_right_eq_sub,
        turnPoint_add, hpolA _ ⟨by nlinarith [ht.1], by rw [← hsW]; nlinarith [ht.2]⟩])
    (by rw [e2, hφA]; simp) (right_mem_Icc.2 (by linarith [hW'.1]))
  simp only [hsW] at e3
  exact ⟨θ, hθ, hpol, hθU, e3⟩

namespace LevelFrame.IsStraightWave

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)} {a a₁ b₁ b : ℝ} {c : ℝ → ℂ} {k P α₀ : ℤ}
  {s : ℤ → ℝ} {r t₁ t₂ : ℝ}

omit [T2Space M] in
/-- Where a straight wave is at its first and its last sides. -/
private theorem wave_facts (h : F.IsStraightWave γ a a₁ b₁ b c k P α₀ s) (hP : 2 ≤ P) :
    (a₁ < s 1 ∧ s (2 * P - 1) < b₁ ∧ s 1 < s (2 * P - 1) ∧ s 1 < b ∧ a < s (2 * P - 1)) ∧
    ((c b).re = (k : ℝ) / 2 + P ∧ (c a₁).re = (k : ℝ) / 2 ∧ (c (s 1)).re = ((k : ℝ) + 1) / 2 ∧
      (c (s (2 * P - 1))).re = (c b).re - 1 / 2 ∧ (c b₁).re = (c b).re) ∧
    (∀ t ∈ Ioo a₁ (s 1), (c t).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2)) ∧
    (∀ t ∈ Ioo (s (2 * P - 1)) b₁, (c t).re ∈ Ioo ((c b).re - 1 / 2) (c b).re) ∧
    ∀ t ∈ Ioo b₁ b, (c t).re ∈ Ioo (c b).re ((c b).re + 1 / 2) := by
  have hs := h.straight
  have hCre : (c b).re = (k : ℝ) / 2 + P := by rw [h.rise]; simp [h.start_re]
  have hs1 : a₁ < s 1 := by simpa [hs.first] using hs.lt_succ 0 le_rfl (by omega)
  have hsl : s (2 * P - 1) < b₁ := by
    simpa [hs.last] using hs.lt_succ (2 * P - 1) (by omega) (by omega)
  have hs1l : s 1 < s (2 * P - 1) := hs.lt_of_lt (by omega) (by omega) (by omega)
  refine ⟨⟨hs1, hsl, hs1l, hs1l.trans (hsl.trans_le h.right_le),
    h.le_left.trans_lt (hs1.trans hs1l)⟩, ⟨hCre, ?_, ?_, ?_, ?_⟩, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · simpa [hs.first] using hs.re_eq 0 le_rfl (by omega)
  · simpa using hs.re_eq 1 (by omega) (by omega)
  · rw [hs.re_eq _ (by omega) (by omega), hCre]
    push_cast
    ring
  · rw [← hs.last, hs.re_eq _ (by omega) le_rfl, hCre]
    push_cast
    ring
  · simpa using hs.re_mem 0 le_rfl (by omega) t ⟨hs.first.trans_lt ht.1, by simpa using ht.2⟩
  · have := hs.re_mem (2 * P - 1) (by omega) (by omega) t
      ⟨ht.1, by simpa [hs.last] using ht.2⟩
    rw [hCre]
    push_cast at this
    constructor <;> linarith [this.1, this.2]
  · have := h.right_strip t ht
    rw [hCre]
    constructor <;> linarith [this.1, this.2]

omit [T2Space M] in
/-- No point of a wave is the translate of another. -/
private theorem ne_translate (h : F.IsStraightWave γ a a₁ b₁ b c k P α₀ s) (hP : 2 ≤ P)
    (hinj : InjOn γ (Ioo a b)) :
    ∀ t ∈ Ioo a b, ∀ t' ∈ Ioo a b, c t' ≠ c t + (P + α₀ * I) := fun t ht t' ht' e => by
  set v : ℂ := (P : ℂ) + (α₀ : ℂ) * I with hv
  have hvre : v.re = P := by simp [v]
  have hP' : (2 : ℝ) ≤ P := by exact_mod_cast hP
  obtain ⟨hn, hl⟩ := h.isReturn.lift t ht
  obtain ⟨-, hl'⟩ := h.isReturn.lift t' ht'
  have h' : (γ t' : M) = γ t := by rw [← hl', ← hl, e, hv, F.chart_add_lattice hn]
  obtain rfl := hinj ht' ht (Subtype.ext h')
  have := congrArg Complex.re e
  simp [hvre] at this
  linarith

omit [T2Space M] in
/-- Stretches of a wave are apart from translated ones. -/
private theorem disjoint_translate (h : F.IsStraightWave γ a a₁ b₁ b c k P α₀ s) (hP : 2 ≤ P)
    (hinj : InjOn γ (Ioo a b)) :
    ∀ ⦃S S' : Set ℝ⦄, S ⊆ Ioo a b → S' ⊆ Ioo a b →
      Disjoint ((fun t => c t + (P + α₀ * I)) '' S) (c '' S') :=
  fun _ _ hS hS' => disjoint_left.2 fun z hz hz' => by
    obtain ⟨t, ht, rfl⟩ := hz
    obtain ⟨t', ht', e⟩ := hz'
    exact h.ne_translate hP hinj t (hS ht) t' (hS' ht') e

/-- A point of the line of a spot outside the disc about it is more than its radius away. -/
private theorem lt_of_line (htrim : IsTrimmedSegment P α₀ (c a) r c t₁ t₂) :
    ∀ t ∈ Ioo t₁ t₂, ∀ Q ∈ spots, (c t).re = Q.re → ∀ ι : ℝ, (ι = 1 ∨ ι = -1) →
      0 < ι * ((c t).im - Q.im) → r < ι * ((c t).im - Q.im) := fun t ht Q hQ e ι hι h0 => by
  have hfar := htrim.far t ht Q hQ
  have hn : ‖c t - Q‖ = |(c t).im - Q.im| := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (c t - Q)), Complex.sq_norm,
    Complex.normSq_apply, sub_re, e, sub_self, sub_im]
    congr 1
    ring
  rw [hn] at hfar
  rcases hι with rfl | rfl
  · rwa [one_mul, ← abs_of_pos (by linarith : 0 < (c t).im - Q.im)]
  · rw [show (-1 : ℝ) * ((c t).im - Q.im) = |(c t).im - Q.im| by
    rw [abs_of_neg (by linarith)]; ring]
    exact hfar

omit [T2Space M] in
/-- A turn at the end is outside the crossing at the start. -/
private theorem last_turn_outside (h : F.IsStraightWave γ a a₁ b₁ b c k P α₀ s) (hP : 2 ≤ P)
    (hinj : InjOn γ (Ioo a b)) (htrim : IsTrimmedSegment P α₀ (c a) r c t₁ t₂)
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) (hfirst : t₁ < s 1) (hlast' : s (2 * P - 1) < t₂)
    (hA1 : a₁ ≤ t₁) (hB1 : b₁ < t₂) {ι : ℤ} (hι : ι = 1 ∨ ι = -1)
    (hup : 0 < (ι : ℝ) * ((c b₁).im - (c b).im)) :
    (ι : ℝ) * ((c t₁ + (P + α₀ * I)).im - (c b).im) ≤ (ι : ℝ) * ((c t₂).im - (c b).im) := by
  set v : ℂ := (P : ℂ) + (α₀ : ℂ) * I with hv
  have hCb : c b = c a + v := h.rise
  have hvre : v.re = P := by simp [v]
  have hr := htrim.pos
  have hr4 := htrim.small
  have hP' : (2 : ℝ) ≤ P := by exact_mod_cast hP
  obtain ⟨⟨hs1, hsl, hs1l, hs1b, hsla⟩, ⟨hCre, hrea, hre1, hrel, hreb⟩, hA, hB, hA'⟩ :=
    h.wave_facts hP
  have hs := h.straight
  have hPre := h.start_re
  have hseg : ∀ {t}, t ∈ Icc t₁ t₂ → t ∈ Ioo a b := fun ht =>
    ⟨ht₁.1.trans_le ht.1, ht.2.trans_lt ht₂.2⟩
  have h1t : s 1 < t₂ := hs1l.trans hlast'
  have hlt : t₁ < s (2 * P - 1) := hfirst.trans hs1l
  have hnorm_v : ∀ t, ‖c t + v - c b‖ = ‖c t - c a‖ := fun t => by
    rw [hCb, add_sub_add_right_eq_sub]
  have hpair := h.disjoint_translate hP hinj
  have hgapline := lt_of_line htrim
  have hι' : (ι : ℝ) = 1 ∨ (ι : ℝ) = -1 := by rcases hι with rfl | rfl <;> norm_num
  refine (show (ι : ℝ) * ((c t₁ + v).im - (c b).im) ≤
    (ι : ℝ) * ((c (- -t₂)).im - (c b).im) from ?_).trans_eq (by rw [neg_neg])
  exact sign_mul_im_le_of_turn (C := c b) (σ := 1) (ι := ι) (r := r) (Or.inl rfl) hι' hr
    (by linarith) (x := fun t => c (-t)) (u := -t₂) (w := -b₁) (y := fun t => c t + v)
    (u' := t₁) (w' := s 1) (by linarith) hfirst.le
    (h.isReturn.continuousOn.comp continuousOn_neg fun t ht =>
      ⟨by linarith [ht.2, hs1, hsl, hs1l, h.le_left], by linarith [ht.1, ht₂.2]⟩)
    ((h.isReturn.continuousOn.mono (Icc_subset_Icc ht₁.1.le hs1b.le)).add continuousOn_const)
    (fun t ht => by
      rcases ht.2.eq_or_lt with e | e
      · simp [e, hreb]
      · have := hA' (-t) ⟨by linarith, by linarith [ht.1, ht₂.2]⟩
        constructor <;> linarith [this.1, this.2])
    (fun t ht => by
      have g : (c t).re ∈ Icc ((k : ℝ) / 2) ((k + 1) / 2) := by
        rcases (hA1.trans ht.1).eq_or_lt with e | e
        · rw [← e, hrea]; constructor <;> linarith
        rcases ht.2.eq_or_lt with e' | e'
        · rw [e', hre1]; constructor <;> linarith
        · exact Ioo_subset_Icc_self (hA t ⟨e, e'⟩)
      simp only [add_re, hvre, hCre]
      constructor <;> linarith [g.1, g.2])
    (by simpa [hCb, hv] using htrim.right) (by rw [hnorm_v]; exact htrim.left)
    (fun t ht => by
      refine htrim.far (-t) ⟨?_, by linarith [ht.1]⟩ _ (hCb.symm ▸ htrim.mem')
      linarith [ht.2, hlt, hsl])
    (fun t ht => by
      rw [hnorm_v]
      exact htrim.far t ⟨ht.1, ht.2.trans_lt h1t⟩ _ htrim.mem)
    (by simpa using hreb)
    (by
      simpa using hgapline b₁ ⟨hlt.trans hsl, hB1⟩ _ (hCb.symm ▸ htrim.mem') hreb _ hι' hup)
    (by simp [hvre, hre1, hCre]; ring)
    ((hpair (S := Icc t₁ (s 1)) (S' := Icc b₁ t₂)
      (fun t ht => hseg ⟨ht.1, ht.2.trans h1t.le⟩)
      (fun t ht => hseg ⟨by linarith [ht.1], ht.2⟩)).symm.mono_left (by
        rintro _ ⟨t, ht, rfl⟩
        exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩))

omit [T2Space M] in
/-- A turn at the start is outside the crossing at the end. -/
private theorem first_turn_outside (h : F.IsStraightWave γ a a₁ b₁ b c k P α₀ s) (hP : 2 ≤ P)
    (hinj : InjOn γ (Ioo a b)) (htrim : IsTrimmedSegment P α₀ (c a) r c t₁ t₂)
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) (hfirst : t₁ < s 1) (hlast' : s (2 * P - 1) < t₂)
    (hA1 : t₁ < a₁) (hB1 : t₂ ≤ b₁) {ι : ℤ} (hι : ι = 1 ∨ ι = -1)
    (hup : 0 < (ι : ℝ) * ((c a₁).im - (c a).im)) :
    (ι : ℝ) * ((c t₂).im - (c b).im) ≤ (ι : ℝ) * ((c t₁ + (P + α₀ * I)).im - (c b).im) := by
  set v : ℂ := (P : ℂ) + (α₀ : ℂ) * I with hv
  have hCb : c b = c a + v := h.rise
  have hvre : v.re = P := by simp [v]
  have hr := htrim.pos
  have hr4 := htrim.small
  have hP' : (2 : ℝ) ≤ P := by exact_mod_cast hP
  obtain ⟨⟨hs1, hsl, hs1l, hs1b, hsla⟩, ⟨hCre, hrea, hre1, hrel, hreb⟩, hA, hB, hA'⟩ :=
    h.wave_facts hP
  have hs := h.straight
  have hPre := h.start_re
  have hseg : ∀ {t}, t ∈ Icc t₁ t₂ → t ∈ Ioo a b := fun ht =>
    ⟨ht₁.1.trans_le ht.1, ht.2.trans_lt ht₂.2⟩
  have h1t : s 1 < t₂ := hs1l.trans hlast'
  have hlt : t₁ < s (2 * P - 1) := hfirst.trans hs1l
  have hnorm_v : ∀ t, ‖c t + v - c b‖ = ‖c t - c a‖ := fun t => by
    rw [hCb, add_sub_add_right_eq_sub]
  have hpair := h.disjoint_translate hP hinj
  have hgapline := lt_of_line htrim
  have hι' : (ι : ℝ) = 1 ∨ (ι : ℝ) = -1 := by rcases hι with rfl | rfl <;> norm_num
  refine (show (ι : ℝ) * ((c t₂).im - (c b).im) =
    (ι : ℝ) * ((c (- -t₂)).im - (c b).im) by rw [neg_neg]).trans_le ?_
  exact sign_mul_im_le_of_turn (C := c b) (σ := -1) (ι := ι) (r := r) (Or.inr rfl) hι' hr
    (by linarith) (x := fun t => c t + v) (u := t₁) (w := a₁) (y := fun t => c (-t))
    (u' := -t₂) (w' := -s (2 * P - 1)) hA1.le (by linarith)
    ((h.isReturn.continuousOn.mono (Icc_subset_Icc ht₁.1.le (by linarith))).add continuousOn_const)
    (h.isReturn.continuousOn.comp continuousOn_neg fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1, ht₂.2]⟩)
    (fun t ht => by
      simp only [add_re, hvre, hCre]
      rcases ht.2.eq_or_lt with e | e
      · rw [e, hrea]; constructor <;> linarith
      · have := h.left_strip t ⟨ht₁.1.trans_le ht.1, e⟩
        constructor <;> linarith [this.1, this.2])
    (fun t ht => by
      have g : (c (-t)).re ∈ Icc ((c b).re - 1 / 2) (c b).re := by
        rcases (show s (2 * P - 1) ≤ -t by linarith [ht.2]).eq_or_lt with e | e
        · rw [← e, hrel]; constructor <;> linarith
        rcases (show -t ≤ b₁ by linarith [ht.1]).eq_or_lt with e' | e'
        · rw [e', hreb]; constructor <;> linarith
        · exact Ioo_subset_Icc_self (hB (-t) ⟨e, e'⟩)
      constructor <;> linarith [g.1, g.2])
    (by rw [hnorm_v]; exact htrim.left) (by simpa [hCb, hv] using htrim.right)
    (fun t ht => by
      rw [hnorm_v]
      exact htrim.far t ⟨ht.1, by linarith [ht.2]⟩ _ htrim.mem)
    (fun t ht =>
      htrim.far (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ _ (hCb.symm ▸ htrim.mem'))
    (by simp [hvre, hrea, hCre])
    (by
      simpa [hCb] using hgapline a₁ ⟨hA1, by linarith⟩ _ htrim.mem (hrea.trans hPre.symm) _
        hι' hup)
    (by simp [hrel])
    ((hpair (S := Icc t₁ a₁) (S' := Icc (s (2 * P - 1)) t₂)
      (fun t ht => hseg ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht => hseg ⟨by linarith [ht.1], ht.2⟩)).mono_right (by
        rintro _ ⟨t, ht, rfl⟩
        exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩))

/-- The turns at the two ends go to different sides of the spot. -/
private theorem turn_sides_ne (h : F.IsStraightWave γ a a₁ b₁ b c k P α₀ s) (hP : 2 ≤ P)
    (htrim : IsTrimmedSegment P α₀ (c a) r c t₁ t₂)
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) (hfirst : t₁ < s 1) (hlast' : s (2 * P - 1) < t₂)
    (hT : F.IsTautCircle γ) (hA1 : t₁ < a₁) (hB1 : b₁ < t₂) {ι : ℤ} (hι : ι = 1 ∨ ι = -1)
    (hup : 0 < (ι : ℝ) * ((c a₁).im - (c a).im)) (hup' : 0 < (ι : ℝ) * ((c b₁).im - (c b).im)) :
    False := by
  set v : ℂ := (P : ℂ) + (α₀ : ℂ) * I with hv
  have hCb : c b = c a + v := h.rise
  have hvre : v.re = P := by simp [v]
  have hr := htrim.pos
  have hr4 := htrim.small
  have hP' : (2 : ℝ) ≤ P := by exact_mod_cast hP
  obtain ⟨⟨hs1, hsl, hs1l, hs1b, hsla⟩, ⟨hCre, hrea, hre1, hrel, hreb⟩, hA, hB, hA'⟩ :=
    h.wave_facts hP
  have hs := h.straight
  have hPre := h.start_re
  have hseg : ∀ {t}, t ∈ Icc t₁ t₂ → t ∈ Ioo a b := fun ht =>
    ⟨ht₁.1.trans_le ht.1, ht.2.trans_lt ht₂.2⟩
  have h1t : s 1 < t₂ := hs1l.trans hlast'
  have hlt : t₁ < s (2 * P - 1) := hfirst.trans hs1l
  have hpar : stripPart (k + (2 * P - 1)) = stripPart (k - 1) := by
    rw [show k + (2 * P - 1) = k - 1 + 2 * P by ring, stripPart_add_two_mul]
  have hlastc := h.step_mem (j := 2 * P - 1) (by omega) (by omega)
  rw [sub_add_cancel, hs.last] at hlastc
  have hfirstc := h.step_mem (j := 0) le_rfl (by omega)
  rw [zero_add, hs.first, add_zero] at hfirstc
  have hga := isGap_of_notMem_spots (m := k) hrea
    (h.isReturn.lift a₁ (hseg ⟨hA1.le, by linarith⟩)).1
  have hgb := isGap_of_notMem_spots (m := k + 2 * P) (by rw [hreb, hCre]; push_cast; ring)
    (h.isReturn.lift b₁ (hseg ⟨by linarith, hB1.le⟩)).1
  have na : ∀ z : ℤ, (c a₁).im + z ≠ ⌊(c b).im⌋ := fun z e => by
    have e' : (c a₁).im = ((⌊(c b).im⌋ - z : ℤ) : ℝ) := by push_cast; linarith
    simp [IsGap, e'] at hga
  have nb : ∀ z : ℤ, (c b₁).im + z ≠ ⌊(c a).im⌋ := fun z e => by
    have e' : (c b₁).im = ((⌊(c a).im⌋ - z : ℤ) : ℝ) := by push_cast; linarith
    simp [IsGap, e'] at hgb
  have e1 : (c b₁).im + ((-α₀ : ℤ) : ℝ) ∉ uIcc (⌊(c a).im⌋ : ℝ) (c a₁).im :=
    fun g => nb _ (h.avoid_first hT hpar hlastc (-α₀) g)
  have e2 : (c a₁).im + (α₀ : ℝ) ∉ uIcc (⌊(c b).im⌋ : ℝ) (c b₁).im :=
    fun g => na _ (h.avoid_last hT (by rw [stripPart_add_two_mul]) hfirstc α₀ g)
  rw [← h.left_im_eq, mem_uIcc] at e1
  rw [← h.right_im_eq, h.right_im, mem_uIcc] at e2
  rw [h.right_im] at hup'
  push_cast at e1
  rcases hι with rfl | rfl <;> push_cast at hup hup' <;>
    rcases le_total (c b₁).im ((c a₁).im + α₀) with g | g
  · exact e1 (.inl ⟨by linarith, by linarith⟩)
  · exact e2 (.inl ⟨by linarith, g⟩)
  · exact e2 (.inr ⟨g, by linarith⟩)
  · exact e1 (.inr ⟨by linarith, by linarith⟩)

/-- **The angles of the ends.** Continued from the first side and from the last, the angle of
the trimmed end is less than a turn after that of the trimmed start. -/
private theorem exists_wave_angles (h : F.IsStraightWave γ a a₁ b₁ b c k P α₀ s)
    (hT : F.IsTautCircle γ) (hP : 2 ≤ P) (hinj : InjOn γ (Ioo a b))
    (htrim : IsTrimmedSegment P α₀ (c a) r c t₁ t₂) (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) :
    t₁ < s 1 ∧ s (2 * P - 1) < t₂ ∧ ∃ θA θB : ℝ → ℝ, ContinuousOn θA (Icc t₁ (s 1)) ∧
      (∀ t ∈ Icc t₁ (s 1), turnPoint (c a) 1 ‖c t - c a‖ (θA t) = c t) ∧
      |θA (s 1)| < π / 2 ∧ ContinuousOn θB (Icc (s (2 * P - 1)) t₂) ∧
      (∀ t ∈ Icc (s (2 * P - 1)) t₂, turnPoint (c b) 1 ‖c t - c b‖ (θB t) = c t) ∧
      |θB (s (2 * P - 1)) - π| < π / 2 ∧ θA t₁ < θB t₂ ∧ θB t₂ < θA t₁ + 2 * π := by
  set v : ℂ := (P : ℂ) + (α₀ : ℂ) * I with hv
  have hCb : c b = c a + v := h.rise
  have hvre : v.re = P := by simp [v]
  have hr := htrim.pos
  have hr4 := htrim.small
  have hP' : (2 : ℝ) ≤ P := by exact_mod_cast hP
  obtain ⟨⟨hs1, hsl, hs1l, hs1b, hsla⟩, ⟨hCre, hrea, hre1, hrel, hreb⟩, hA, hB, hA'⟩ :=
    h.wave_facts hP
  have hs := h.straight
  have hPre := h.start_re
  -- the trimming is before the first side and after the last
  have hfirst : t₁ < s 1 := by
    by_contra hle
    have h2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans_eq htrim.left)).2
    rw [sub_re, hPre] at h2
    rcases le_or_gt t₁ b₁ with g | g
    · have h1 := hs.le_re (by omega) (j := 1) zero_le_one (by omega) ⟨not_lt.1 hle, g⟩
      push_cast at h1
      linarith
    · have h1 := (hA' t₁ ⟨g, ht₁.2⟩).1
      linarith
  have hlast' : s (2 * P - 1) < t₂ := by
    by_contra hle
    have h2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans_eq htrim.right)).1
    rw [sub_re, ← hv, ← hCb] at h2
    rcases le_or_gt a₁ t₂ with g | g
    · have h1 := hs.re_le (by omega) (j := 2 * P - 1) (by omega) (by omega) ⟨g, not_lt.1 hle⟩
      rw [hCre] at h2
      push_cast at h1
      linarith
    · have h1 := (h.left_strip t₂ ⟨ht₂.1, g⟩).2
      linarith
  have hseg : ∀ {t}, t ∈ Icc t₁ t₂ → t ∈ Ioo a b := fun ht =>
    ⟨ht₁.1.trans_le ht.1, ht.2.trans_lt ht₂.2⟩
  have h1t : s 1 < t₂ := hs1l.trans hlast'
  have hlt : t₁ < s (2 * P - 1) := hfirst.trans hs1l
  -- no point of it is the translate of another
  have hno := h.ne_translate hP hinj
  have hneA : ∀ t ∈ Icc t₁ (s 1), c t ≠ c a := fun t ht e =>
    (h.isReturn.lift t (hseg ⟨ht.1, ht.2.trans h1t.le⟩)).1 (e ▸ htrim.mem)
  have hneB : ∀ t ∈ Icc (s (2 * P - 1)) t₂, c t ≠ c b := fun t ht e =>
    (h.isReturn.lift t (hseg ⟨hlt.le.trans ht.1, ht.2⟩)).1
      (e ▸ hCb.symm ▸ htrim.mem')
  -- the angles
  obtain ⟨θA', hθA', hpolA', hA0, hAin, hAout⟩ := exists_outward_angle (Q := c a)
    (z := fun x => c (-x)) (u := -s 1) (x := -max t₁ a₁) (w := -t₁) (m := 0)
    ((h.isReturn.continuousOn.comp continuousOn_neg fun x hx =>
      ⟨by linarith [hx.2, ht₁.1], by linarith [hx.1, hs1b]⟩))
    (fun x hx => hneA _ ⟨by linarith [hx.2], by linarith [hx.1]⟩) (.inl rfl)
    (neg_lt_neg (max_lt hfirst hs1)) (neg_le_neg (le_max_left _ _))
    (by simp only [neg_neg, hre1, hPre, Int.cast_zero, zero_mul, Real.cos_zero, one_mul]; linarith)
    (fun x hx => by
      have := hA (-x) ⟨by linarith [hx.2, le_max_right t₁ a₁], by linarith [hx.1]⟩
      simp only [hPre, Int.cast_zero, zero_mul, Real.cos_zero, one_mul]
      linarith [this.1])
    (fun x hx => by
      have hxa : -x < a₁ := by
        rcases le_total t₁ a₁ with g | g
        · linarith [hx.1, (max_eq_right g : max t₁ a₁ = a₁)]
        · linarith [hx.1, hx.2, (max_eq_left g : max t₁ a₁ = t₁)]
      have := h.left_strip (-x) ⟨by linarith [hx.2, ht₁.1], hxa⟩
      simp only [hPre, Int.cast_zero, zero_mul, Real.cos_zero, one_mul]
      linarith [this.2])
    (fun hx => by
      rw [neg_lt_neg_iff] at hx
      simp only [neg_neg, max_eq_right (lt_max_iff.1 hx |>.resolve_left (lt_irrefl _)).le, hrea,
        hPre])
  obtain ⟨θB, hθB, hpolB, hB0, hBin, hBout⟩ := exists_outward_angle (Q := c b)
    (z := c) (u := s (2 * P - 1)) (x := min t₂ b₁) (w := t₂) (m := 1)
    (h.isReturn.continuousOn.mono (Icc_subset_Icc hsla.le ht₂.2.le))
    hneB (.inr rfl) (lt_min hlast' hsl) (min_le_left _ _)
    (by simp only [hrel, Int.cast_one, one_mul, Real.cos_pi]; linarith)
    (fun x hx => by
      have := hB x ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
      simp only [Int.cast_one, one_mul, Real.cos_pi]
      linarith [this.2])
    (fun x hx => by
      have hxb : b₁ < x := by
        rcases le_total t₂ b₁ with g | g
        · linarith [hx.1, hx.2, (min_eq_left g : min t₂ b₁ = t₂)]
        · linarith [hx.1, (min_eq_right g : min t₂ b₁ = b₁)]
      have := hA' x ⟨hxb, hx.2.trans_lt ht₂.2⟩
      simp only [Int.cast_one, one_mul, Real.cos_pi]
      linarith [this.1])
    (fun hx => by
      rw [min_eq_right (min_lt_iff.1 hx |>.resolve_left (lt_irrefl _)).le, hreb])
  set φ₀ := θA' (-t₁) with hφ₀
  set ψ := θB t₂ with hψdef
  set θA : ℝ → ℝ := fun t => θA' (-t) with hθAdef
  have hθA : ContinuousOn θA (Icc t₁ (s 1)) := hθA'.comp continuousOn_neg fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hpolA : ∀ t ∈ Icc t₁ (s 1), turnPoint (c a) 1 ‖c t - c a‖ (θA t) = c t := fun t ht => by
    simpa using hpolA' (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hφ : turnPoint (c a) 1 r φ₀ = c t₁ := by
    have := hpolA t₁ ⟨le_rfl, hfirst.le⟩
    rwa [htrim.left] at this
  have hψ : turnPoint (c b) 1 r ψ = c t₂ := by
    have := hpolB t₂ ⟨hlast'.le, le_rfl⟩
    have hr2 : ‖c t₂ - c b‖ = r := by rw [hCb, hv]; exact htrim.right
    rwa [hr2] at this
  obtain ⟨hcφ, hsφ⟩ := polar_coords hφ
  obtain ⟨hcψ, hsψ⟩ := polar_coords hψ
  -- the last angle is between the first and that a turn more
  have hnorm_v : ∀ t, ‖c t + v - c b‖ = ‖c t - c a‖ := fun t => by
    rw [hCb, add_sub_add_right_eq_sub]
  have hsum : (c t₁ + v).im - (c b).im = (c t₁).im - (c a).im := by simp [hCb]
  have hφ₀_le : φ₀ ≤ ψ ∧ ψ ≤ φ₀ + 2 * π := by
    refine angle_order (A := a₁ ≤ t₁) (B := t₂ ≤ b₁)
      (U := fun ι => 0 < (ι : ℝ) * ((c a₁).im - (c a).im))
      (U' := fun ι => 0 < (ι : ℝ) * ((c b₁).im - (c b).im)) hr
      (fun g => by simpa using hAin (by rw [max_eq_left g]))
      (fun g => by
        obtain ⟨ι, hι, hup, g1⟩ :=
          hAout (by rw [max_eq_right (not_le.1 g).le]; linarith [not_le.1 g])
        rw [max_eq_right (not_le.1 g).le, neg_neg] at hup
        exact ⟨ι, hι, hup, by simpa using g1⟩)
      (fun g => by simpa using hBin (min_eq_left g))
      (fun g => by
        obtain ⟨ι, hι, hup, g2⟩ := hBout (by rw [min_eq_right (not_le.1 g).le]; exact not_le.1 g)
        rw [min_eq_right (not_le.1 g).le] at hup
        refine ⟨ι, hι, hup, ?_⟩
        convert g2 using 3
        push_cast
        ring)
      (fun hA1 hB1 ι hι hup => ?_) (fun hA1 hB1 ι hι hup => ?_) fun hA1 hB1 ι hι hup hup' => ?_
    · have := h.last_turn_outside hP hinj htrim ht₁ ht₂ hfirst hlast' hA1 (not_le.1 hB1) hι hup
      rwa [hsum, hsφ, hsψ] at this
    · have := h.first_turn_outside hP hinj htrim ht₁ ht₂ hfirst hlast' (not_le.1 hA1) hB1 hι hup
      rwa [hsum, hsφ, hsψ] at this
    · exact h.turn_sides_ne hP htrim ht₁ ht₂ hfirst hlast' hT (not_le.1 hA1) (not_le.1 hB1)
        hι hup hup'
  have hstrict : φ₀ < ψ ∧ ψ < φ₀ + 2 * π := by
    refine ⟨lt_of_le_of_ne hφ₀_le.1 fun e => ?_, lt_of_le_of_ne hφ₀_le.2 fun e => ?_⟩ <;>
      refine hno t₁ ht₁ t₂ ht₂ ?_
    · rw [← hψ, ← hφ, e, hCb, turnPoint_add]
    · rw [← hψ, ← hφ, e, hCb, turnPoint_add, turnPoint_add_two_pi]
  exact ⟨hfirst, hlast', θA, θB, hθA, hpolA, by simpa [θA] using hA0, hθB, hpolB,
    by simpa using hB0, hstrict.1, hstrict.2⟩

omit [T2Space M] in
/-- Between its last side and, a period on, its first side, a turn line stays in the double strip
at the far spot and, on the line of the spot, in the gaps beside it. -/
private theorem turnLine_near (h : F.IsStraightWave γ a a₁ b₁ b c k P α₀ s) (hP : 2 ≤ P)
    (htrim : IsTrimmedSegment P α₀ (c a) r c t₁ t₂) (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b)
    {φ ψ U W : ℝ} (hφ : turnPoint (c a) 1 r φ = c t₁)
    (hψ : turnPoint (c a + (P + α₀ * I)) 1 r ψ = c t₂)
    (hsU : t₁ + 2 * U * (t₂ - t₁) = s (2 * P - 1)) (hsW : t₁ + 2 * (W - 1) * (t₂ - t₁) = s 1)
    (hU' : U ∈ Ioo (0 : ℝ) (1 / 2)) (hW' : W - 1 ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∀ t ∈ Icc U W,
      |(turnLine c t₁ t₂ (c a) (P + α₀ * I) 1 r φ ψ t).re - (c b).re| ≤ 1 / 2 ∧
        ((turnLine c t₁ t₂ (c a) (P + α₀ * I) 1 r φ ψ t).re = (c b).re →
          |(turnLine c t₁ t₂ (c a) (P + α₀ * I) 1 r φ ψ t).im - (c b).im| < 1) := by
  obtain ⟨⟨hs1, hsl, hs1l, hs1b, hsla⟩, ⟨hCre, hrea, hre1, hrel, hreb⟩, hA, hB, hA'⟩ :=
    h.wave_facts hP
  have hPre := h.start_re
  have hr := htrim.pos
  have hr4 := htrim.small
  have hlt := htrim.lt
  set v : ℂ := (P : ℂ) + (α₀ : ℂ) * I with hv
  have hCb : c b = c a + v := h.rise
  set g := turnLine c t₁ t₂ (c a) v 1 r φ ψ with hg
  have hgseg : ∀ {z}, z ∈ Icc (0 : ℝ) (1 / 2) → g z = c (t₁ + 2 * z * (t₂ - t₁)) :=
    turnLine_of_mem_segment c t₁ t₂ (c a) v 1 r φ ψ
  have hgarc : ∀ {z}, z ∈ Icc (1 / 2 : ℝ) 1 →
      g z = turnPoint (c b) 1 r (ψ + (2 * z - 1) * (φ - ψ)) := fun hz => by
    rw [hCb]
    exact turnLine_of_mem_arc hφ hψ hz
  intro t ht
  rcases le_or_gt t (1 / 2) with g1 | g1
  · rw [hgseg ⟨hU'.1.le.trans ht.1, g1⟩]
    set τ := t₁ + 2 * t * (t₂ - t₁) with hτ
    have hτ1 : s (2 * P - 1) ≤ τ := by
      rw [← hsU]
      nlinarith [ht.1]
    have hτ2 : τ ≤ t₂ := by nlinarith
    rcases lt_trichotomy τ b₁ with g | g | g
    · rcases hτ1.eq_or_lt with e | e
      · rw [← e, hrel]
        norm_num
      · have := hB τ ⟨e, g⟩
        exact ⟨abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩,
          fun e' => absurd e' this.2.ne⟩
    · rw [g, hreb]
      exact ⟨by norm_num, fun _ => h.right_gap⟩
    · have := hA' τ ⟨g, hτ2.trans_lt ht₂.2⟩
      exact ⟨abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩,
        fun e' => absurd e' this.1.ne'⟩
  rcases le_or_gt t 1 with g2 | g2
  · rw [hgarc ⟨g1.le, g2⟩]
    have e := norm_turnPoint_one (c b) hr.le (ψ + (2 * t - 1) * (φ - ψ))
    have e1 := (Complex.abs_re_le_norm _).trans_eq e
    have e2 := (Complex.abs_im_le_norm _).trans_eq e
    rw [sub_re] at e1
    rw [sub_im] at e2
    exact ⟨by linarith, fun _ => by linarith⟩
  rw [show g t = g (t - 1) + v by
      simpa using turnLine_add_int c t₁ t₂ (c a) v 1 r φ ψ (t - 1) 1,
    hgseg ⟨by linarith, by linarith [ht.2, hW'.2]⟩]
  set τ := t₁ + 2 * (t - 1) * (t₂ - t₁) with hτ
  have hτ1 : τ ≤ s 1 := by
    rw [← hsW]
    nlinarith [ht.2]
  have hτ2 : t₁ ≤ τ := by nlinarith
  simp only [add_re, add_im, hCb, add_sub_add_right_eq_sub, add_left_inj, hPre]
  rcases lt_trichotomy τ a₁ with g | g | g
  · have := h.left_strip τ ⟨ht₁.1.trans_le hτ2, g⟩
    exact ⟨abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩, fun e => absurd e this.2.ne⟩
  · rw [g, hrea]
    exact ⟨by norm_num, fun _ => h.left_gap⟩
  · rcases hτ1.eq_or_lt with e | e
    · rw [e, hre1]
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun e' => by linarith⟩
    · have := hA τ ⟨g, e⟩
      exact ⟨abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩,
        fun e' => absurd e' this.1.ne'⟩

/-- **The turn line of a wave.** Trimmed and closed by either arc about its spot, a straight wave
is homotopic off the spots to the polygon of any heights with the integral parts of its own. -/
theorem exists_turn_line (h : F.IsStraightWave γ a a₁ b₁ b c k P α₀ s) (hT : F.IsTautCircle γ)
    (hP : 2 ≤ P) (hinj : InjOn γ (Ioo a b))
    (htrim : IsTrimmedSegment P α₀ (c a) r c t₁ t₂) (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b)
    (below : Bool) {y : ℤ → ℝ} (hy : ∀ m, y (m + 2 * P) = y m + α₀)
    (hyn : ∀ m, ∀ n : ℤ, y m ≠ n)
    (hin : ∀ l, 0 < l → l < 2 * P → ⌊y (k + l)⌋ = ⌊(c (s l)).im⌋)
    (hlast : ⌊y (k + 2 * P)⌋ = ⌊(c b).im⌋ - cond below 1 0) :
    ∃ φ ψ : ℝ, φ ≠ ψ ∧ |φ - ψ| < 2 * π ∧ turnPoint (c a) 1 r φ = c t₁ ∧
      turnPoint (c a + (P + α₀ * I)) 1 r ψ = c t₂ ∧
      (∀ t, turnLine c t₁ t₂ (c a) (P + α₀ * I) 1 r φ ψ t ∉ spots) ∧
      IsPeriodicHomotopy spots (P + α₀ * I) (turnLine c t₁ t₂ (c a) (P + α₀ * I) 1 r φ ψ)
        (heightLine P y) := by
  set v : ℂ := (P : ℂ) + (α₀ : ℂ) * I with hv
  obtain ⟨hfirst, hlast', θA, θB, hθA, hpolA, hA0, hθB, hpolB, hB0, hψ1, hψ2⟩ :=
    h.exists_wave_angles hT hP hinj htrim ht₁ ht₂
  set φ₀ := θA t₁ with hφ₀
  set ψ := θB t₂ with hψdef
  have hstrict : φ₀ < ψ ∧ ψ < φ₀ + 2 * π := ⟨hψ1, hψ2⟩
  obtain ⟨⟨hs1, hsl, hs1l, hs1b, hsla⟩, ⟨hCre, hrea, hre1, hrel, hreb⟩, hA, hB, hA'⟩ :=
    h.wave_facts hP
  have hs := h.straight
  have hPre := h.start_re
  have hr := htrim.pos
  have hr4 := htrim.small
  have hCb : c b = c a + v := h.rise
  have hvre : v.re = P := by simp [v]
  have hφ : turnPoint (c a) 1 r φ₀ = c t₁ := by
    have := hpolA t₁ ⟨le_rfl, hfirst.le⟩
    rwa [htrim.left] at this
  have hψ : turnPoint (c b) 1 r ψ = c t₂ := by
    have := hpolB t₂ ⟨hlast'.le, le_rfl⟩
    have hr2 : ‖c t₂ - c b‖ = r := by rw [hCb, hv]; exact htrim.right
    rwa [hr2] at this
  have hnorm_v : ∀ t, ‖c t + v - c b‖ = ‖c t - c a‖ := fun t => by
    rw [hCb, add_sub_add_right_eq_sub]
  -- the line
  set κ : ℝ := cond below (2 * π) 0 with hκ
  set φ := φ₀ + κ with hφdef
  have hturn : ∀ Q R θ, turnPoint Q 1 R (θ + κ) = turnPoint Q 1 R θ := fun Q R θ => by
    cases below
    exacts [congrArg _ (add_zero θ), turnPoint_add_two_pi _ _ _ _]
  have hφ' : turnPoint (c a) 1 r φ = c t₁ := (hturn _ _ _).trans hφ
  have hψ' : turnPoint (c a + v) 1 r ψ = c t₂ := hCb ▸ hψ
  have hbd : φ ≠ ψ ∧ |φ - ψ| < 2 * π := by
    rw [hφdef, hκ]
    cases below <;> simp only [cond_true, cond_false] <;>
      refine ⟨by linarith [hstrict.1, hstrict.2], abs_lt.2 ⟨?_, ?_⟩⟩ <;>
      linarith [hstrict.1, hstrict.2]
  refine ⟨φ, ψ, hbd.1, hbd.2, hφ', hψ', ?_⟩
  set g := turnLine c t₁ t₂ (c a) v 1 r φ ψ with hg
  have hgoff : ∀ t, g t ∉ spots :=
    htrim.turnLine_notMem (k₀ := k) ⟨htrim.mem, .inl ⟨rfl, hPre⟩⟩ hφ' hψ'
  refine ⟨hgoff, ?_⟩
  have hgc : Continuous g := continuous_turnLine htrim.lt.le htrim.continuousOn hφ' hψ'
  have hgper : ∀ t, g (t + 1) = g t + v := fun t => by
    simpa using turnLine_add_int c t₁ t₂ (c a) v 1 r φ ψ t 1
  have hgseg : ∀ {z}, z ∈ Icc (0 : ℝ) (1 / 2) → g z = c (t₁ + 2 * z * (t₂ - t₁)) :=
    turnLine_of_mem_segment c t₁ t₂ (c a) v 1 r φ ψ
  have hgarc : ∀ {z}, z ∈ Icc (1 / 2 : ℝ) 1 →
      g z = turnPoint (c b) 1 r (ψ + (2 * z - 1) * (φ - ψ)) := fun hz => by
    rw [hCb]
    exact turnLine_of_mem_arc hφ' hψ' hz
  have hΔ : 0 < 2 * (t₂ - t₁) := by linarith [htrim.lt]
  set x : ℤ → ℝ := fun j => (s j - t₁) / (2 * (t₂ - t₁)) with hx
  have hxt : ∀ j, t₁ + 2 * x j * (t₂ - t₁) = s j := fun j => by
    have := div_mul_cancel₀ (s j - t₁) hΔ.ne'
    simp only [x]
    linarith
  have hsin : ∀ j, 0 < j → j < 2 * P → s j ∈ Ioo t₁ t₂ := fun j h0 h1 =>
    ⟨hfirst.trans_le (hs.le_of_le (by omega) h0 h1.le),
      (hs.le_of_le h0.le (show j ≤ 2 * P - 1 by omega) (by omega)).trans_lt hlast'⟩
  have hxI : ∀ j, 0 < j → j < 2 * P → x j ∈ Ioo (0 : ℝ) (1 / 2) := fun j h0 h1 =>
    ⟨div_pos (by linarith [(hsin j h0 h1).1]) hΔ,
      (div_lt_iff₀ hΔ).2 (by linarith [(hsin j h0 h1).2])⟩
  have hgx : ∀ j, 0 < j → j < 2 * P → g (x j) = c (s j) := fun j h0 h1 => by
    rw [hgseg (Ioo_subset_Icc_self (hxI j h0 h1)), hxt]
  set U := x (2 * P - 1) with hU
  set W := x 1 + 1 with hW
  have hU' := hxI (2 * P - 1) (by omega) (by omega)
  have hW' := hxI 1 one_pos (by omega)
  have hsW : t₁ + 2 * (W - 1) * (t₂ - t₁) = s 1 := by rw [hW, add_sub_cancel_right, hxt]
  obtain ⟨θ, hθ, hpol, hθU, e3⟩ := exists_turn_angle (U := U) (W := W) htrim
    (fun t e => hgoff t (by rw [hg, e]; exact htrim.mem')) hturn hφ' hψ' hθA hpolA hφdef hθB
    (hCb ▸ hpolB) hψdef (hxt _) hsW hU' (by simpa [hW] using hW')
  rw [← hCb] at hpol
  have hnear := h.turnLine_near hP htrim ht₁ ht₂ hφ' hψ' (hxt _) hsW hU'
    (by simpa [hW] using hW')
  refine isPeriodicHomotopy_of_turn (K := k) (x := x) (C := c b) hP hgc hgper hgoff
    (hCb.symm ▸ htrim.mem') (by rw [hCre]; push_cast; ring) (fun j h0 h1 => ?_)
    (by linarith [hU'.2, hW'.1]) (fun j h0 h1 => by rw [hgx j h0 h1, hs.re_eq j h0.le h1.le])
    (fun j h0 h1 t ht => ?_) hnear hθ hpol below (by
      rw [hθU]
      exact hB0.le)
    (by
      rw [e3, ← hκ, add_sub_cancel_right]
      exact hA0.le) hy hyn
    (fun j h0 h1 => by rw [hgx j h0 h1, hin j h0 h1]) hlast
  · exact div_lt_div_of_pos_right (by linarith [hs.lt_succ j h0.le (by omega)]) hΔ
  · have hI : t ∈ Icc (0 : ℝ) (1 / 2) := ⟨(hxI j h0 (by omega)).1.le.trans ht.1.le,
      ht.2.le.trans (hxI (j + 1) (by omega) h1).2.le⟩
    rw [hgseg hI]
    exact hs.re_mem j h0.le (by omega) _ ⟨by rw [← hxt j]; nlinarith [ht.1],
      by rw [← hxt (j + 1)]; nlinarith [ht.2]⟩

end LevelFrame.IsStraightWave

end Manifold3.SeifertIsotopy

end
