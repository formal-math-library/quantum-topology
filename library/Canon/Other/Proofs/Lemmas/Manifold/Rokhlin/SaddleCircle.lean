import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LinearBox
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits

/-!
# The circles in which orbits reach a saddle with two planes

At a linear zero with two rates of each sign the orbits tending to it in one direction of time are
those through the points of a small circle in the plane of the other sign.

## Main results

* `Canon.IsLinearChart.tendsto_saddleCircle`, `Canon.IsLinearChart.exists_flow_eq_saddleCircle`.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))} {a b : Fin 4} {r : ℝ}

/-- A small circle in a coordinate plane of a chart. -/
def saddleCircle (χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))) (a b : Fin 4) (r u : ℝ) :
    M :=
  χ.symm (EuclideanSpace.single a (r * cos (2 * π * u)) +
    EuclideanSpace.single b (r * sin (2 * π * u)))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] in
/-- The circle closes up. -/
theorem periodic_saddleCircle : Periodic (saddleCircle χ a b r) 1 := fun u => by
  simp only [saddleCircle, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

private theorem circle_mem_coordBox (hr : 0 < r) (hab : a ≠ b) (u : ℝ) :
    (EuclideanSpace.single a (r * cos (2 * π * u)) +
      EuclideanSpace.single b (r * sin (2 * π * u)) : EuclideanSpace ℝ (Fin 4)) ∈ coordBox r :=
  fun l => by
  have h1 := mul_le_of_le_one_right hr.le (abs_cos_le_one (2 * π * u))
  have h2 := mul_le_of_le_one_right hr.le (abs_sin_le_one (2 * π * u))
  rcases eq_or_ne l a with rfl | ha
  · simpa [hab, abs_mul, abs_of_pos hr] using h1
  · rcases eq_or_ne l b with rfl | hb
    · simpa [ha, abs_mul, abs_of_pos hr] using h2
    · simpa [ha, hb] using hr.le

variable {V : M → EuclideanSpace ℝ (Fin 4)} {p : M} {φ : ℝ → M → M}

namespace IsLinearChart

variable [IsManifold (𝓡 4) ∞ M] (hc : IsLinearChart V p 2 χ) (hr0 : 0 < r)
  (hr : coordBox r ⊆ χ.target) (hab : a ≠ b)

omit [IsManifold (𝓡 4) ∞ M] in
include hc hr0 hr hab in
/-- The circle is smooth. -/
theorem contMDiff_saddleCircle : ContMDiff 𝓘(ℝ) (𝓡 4) ∞ (saddleCircle χ a b r) :=
  (contMDiffOn_symm_of_mem_maximalAtlas hc.mem_atlas).comp_contMDiff
    (ContDiff.contMDiff ((contDiff_piLp 2).2 fun l => by
      rcases eq_or_ne l a with rfl | ha
      · simp [hab]; fun_prop
      · rcases eq_or_ne l b with rfl | hb
        · simp [ha]; fun_prop
        · simp [ha, hb]; fun_prop)) fun u => hr (circle_mem_coordBox hr0 hab u)

omit [IsManifold (𝓡 4) ∞ M] in
include hc hr0 hr hab in
/-- The circle avoids the zero. -/
theorem saddleCircle_ne (u : ℝ) : saddleCircle χ a b r u ≠ p := fun e => by
  have e' := congrArg χ e
  rw [saddleCircle, χ.right_inv (hr (circle_mem_coordBox hr0 hab u)), hc.map_center] at e'
  have e1 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y a) e'
  have e2 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y b) e'
  simp [hab, hab.symm, hr0.ne'] at e1 e2
  nlinarith [cos_sq_add_sin_sq (2 * π * u)]

variable [T2Space M] (hF : IsFlowOf φ V)
  (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) M))
  {d : ℝ} (hd : d = 1 ∨ d = -1) (hsign : ∀ l, morseSign 2 l = d ↔ l ≠ a ∧ l ≠ b)

include hc hr0 hr hab hF hV hd hsign in
/-- The orbits through the circle tend to the zero. -/
theorem tendsto_saddleCircle (u : ℝ) :
    Tendsto (fun t => φ (d * t) (saddleCircle χ a b r u)) atTop (𝓝 p) := by
  have hm := hr (circle_mem_coordBox hr0 hab u)
  refine (hc.tendsto_iff hF hV hd hr0 hr).2 ⟨0, ?_⟩
  rw [hF.map_zero, saddleCircle]
  refine ⟨χ.map_target hm, ?_, fun l hl => ?_⟩
  · rw [χ.right_inv hm]
    exact circle_mem_coordBox hr0 hab u
  · rw [χ.right_inv hm]
    simp [((hsign l).1 hl).1, ((hsign l).1 hl).2]

include hc hr0 hr hab hF hV hd hsign in
/-- An orbit tending to the zero passes through the circle. -/
theorem exists_flow_eq_saddleCircle {x : M} (hxp : x ≠ p)
    (hx : Tendsto (fun t => φ (d * t) x) atTop (𝓝 p)) :
    ∃ t u, φ t x = saddleCircle χ a b r u := by
  obtain ⟨T, hsrc, hbox, hzero⟩ := (hc.tendsto_iff hF hV hd hr0 hr).1 hx
  set y := χ (φ T x) with hy
  have hy0 : ∀ l, l ≠ a → l ≠ b → y l = 0 := fun l h1 h2 => hzero l ((hsign l).2 ⟨h1, h2⟩)
  set w : ℂ := ⟨y a, y b⟩ with hw
  have hw0 : w ≠ 0 := fun e => by
    have e1 : y a = 0 := congrArg Complex.re e
    have e2 : y b = 0 := congrArg Complex.im e
    have hy' : y = 0 := by
      ext l
      rcases eq_or_ne l a with rfl | h1
      · exact e1
      rcases eq_or_ne l b with rfl | h2
      · exact e2
      exact hy0 l h1 h2
    have hTp : φ T x = p := χ.injOn hsrc hc.mem_source (by rw [← hy, hy', hc.map_center])
    exact hxp (by rw [← hF.neg_apply T x, hTp, hc.flow_center hF hV])
  have hdd : d * d = 1 := by rcases hd with e | e <;> simp [e]
  have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hlive : ∀ l, l = a ∨ l = b → morseSign 2 l * d = -1 := fun l hl => by
    have hne : morseSign 2 l ≠ d := fun e => by
      rcases hl with rfl | rfl
      exacts [((hsign l).1 e).1 rfl, ((hsign l).1 e).2 rfl]
    rcases morseSign_eq_or 2 l with e | e <;> rcases hd with e' | e' <;>
      simp [e, e'] at hne ⊢
  set s := d * log (‖w‖ / r)
  have hexp : ∀ l, l = a ∨ l = b → exp (morseSign 2 l * s) = r / ‖w‖ := fun l hl => by
    rw [show morseSign 2 l * s = morseSign 2 l * d * log (‖w‖ / r) by
        simp only [s]; ring, hlive l hl,
      neg_one_mul, exp_neg, exp_log (div_pos hpos hr0), inv_div]
  have hfin : linFlow 2 s y = EuclideanSpace.single a (r * cos (2 * π * (w.arg / (2 * π)))) +
      EuclideanSpace.single b (r * sin (2 * π * (w.arg / (2 * π)))) := by
    rw [mul_div_cancel₀ _ two_pi_pos.ne', Complex.cos_arg hw0, Complex.sin_arg]
    ext l
    rw [linFlow_apply]
    rcases eq_or_ne l a with rfl | h1
    · rw [hexp l (.inl rfl)]
      simp [hab, hw]
      ring
    rcases eq_or_ne l b with rfl | h2
    · rw [hexp l (.inr rfl)]
      simp [h1, hw]
      ring
    simp [hy0 l h1 h2, h1, h2]
  refine ⟨s + T, w.arg / (2 * π), ?_⟩
  rw [hF.map_add, hc.flow_eq hF hV hr hsrc hbox (hfin ▸ circle_mem_coordBox hr0 hab _), hfin]
  rfl

end IsLinearChart

end Canon

end
