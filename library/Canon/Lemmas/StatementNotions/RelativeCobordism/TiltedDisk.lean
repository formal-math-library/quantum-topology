/-
The planar diagram of vertical strands with one dotted unknot whose disk is not horizontal.
-/
import Canon.Lemmas.StatementNotions.RelativeCobordism.ErasedDots
import Canon.Lemmas.Tangle.ProductGeneric

/-!
# Vertical strands and one dotted unknot

## Main results

* `StatementNotions.KirbyTangle.hasGenericProjection_eraseDots_of_disk`: vertical strands and a dotted
  unknot around them have a generic projection if the disk is tilted.
-/

open Metric Set TangleB
open scoped Real

noncomputable section

namespace StatementNotions.KirbyTangle

variable {a c : ℕ} {v : List Bool} {K : KirbyTangle a c 1} {b k : ℝ}

/-- The points of vertical strands and of a dotted unknot around them, with the directions there. -/
theorem mem_orientedCarrier_eraseDots_of_disk
    (hK : K.orientedCarrier = (strands v).orientedCarrier) (hd : ∀ w, ‖w‖ = 1 → K.disk 0 w =
      (max 1 (v.length : ℝ) / 2 + (max 1 (v.length : ℝ) / 2 - 1 / 4) * w.re, b * w.im,
        1 / 2 + k * w.im)) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ K.eraseDots.orientedCarrier) :
    (∃ n < v.length, q.1.1 = 1 / 2 + n ∧ q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.2 ≠ 0) ∨
      ∃ w : ℂ, ‖w‖ = 1 ∧ q.1 = K.disk 0 w ∧ ∃ r : ℝ, r ≠ 0 ∧
        proj q.2 = r • ((max 1 (v.length : ℝ) / 2 - 1 / 4) * w.im, -(k * w.re)) := by
  rw [eraseDots, orientedCarrier_withBoundaries, hK, biUnion_range, mem_union, mem_iUnion] at hq
  obtain h | ⟨i, t, r, hr, rfl⟩ := hq
  · obtain ⟨n, hn, h1, h2, -, h4, -, h6⟩ := (mem_orientedCarrier_strands v _).1 h
    exact Or.inl ⟨n, hn, h1, h2, h4, by split_ifs at h6 <;> linarith⟩
  · rw [Subsingleton.elim i 0]
    have hre (θ : ℝ) : (circleMap 0 1 θ).re = Real.cos θ := by
      simp [circleMap, Complex.exp_ofReal_mul_I_re]
    have him (θ : ℝ) : (circleMap 0 1 θ).im = Real.sin θ := by
      simp [circleMap, Complex.exp_ofReal_mul_I_im]
    have hθ := (hasDerivAt_id t).const_mul (2 * π)
    have h := (((hθ.cos).const_mul (max 1 (v.length : ℝ) / 2 - 1 / 4)).const_add
      (max 1 (v.length : ℝ) / 2)).prodMk (((hθ.sin).const_mul b).prodMk
        (((hθ.sin).const_mul k).const_add (1 / 2)))
    refine Or.inr ⟨circleMap 0 1 (2 * π * t), by simp, rfl, -(2 * π * r), by
      simp [Real.pi_ne_zero, hr.ne'], ?_⟩
    have e : (fun t : ℝ => K.disk 0 (circleMap 0 1 (2 * π * t))) = fun t : ℝ =>
        (max 1 (v.length : ℝ) / 2 + (max 1 (v.length : ℝ) / 2 - 1 / 4) * Real.cos (2 * π * t),
          b * Real.sin (2 * π * t), 1 / 2 + k * Real.sin (2 * π * t)) := by
      funext t
      rw [hd _ (by simp), hre, him]
    rw [e, hre, him]
    erw [h.deriv]
    refine Prod.ext ?_ ?_ <;> simp only [proj, Prod.smul_mk, smul_eq_mul, id] <;> ring

/-- A tilted disk projects bijectively onto a planar disk. -/
theorem eq_of_proj_disk_eq (hk : k ≠ 0) {s : Set ℂ} (hd : ∀ w ∈ s, K.disk 0 w =
    (max 1 (v.length : ℝ) / 2 + (max 1 (v.length : ℝ) / 2 - 1 / 4) * w.re, b * w.im,
      1 / 2 + k * w.im)) {w w' : ℂ} (hw : w ∈ s) (hw' : w' ∈ s)
    (e : proj (K.disk 0 w) = proj (K.disk 0 w')) : w = w' := by
  have hW : (1 : ℝ) ≤ max 1 (v.length : ℝ) := le_max_left _ _
  rw [hd w hw, hd w' hw'] at e
  exact Complex.ext (mul_left_cancel₀ (by linarith) (add_left_cancel (congrArg Prod.fst e)))
    (mul_left_cancel₀ hk (add_left_cancel (congrArg Prod.snd e)))

/-- **Vertical strands with a tilted dotted unknot around them** have a generic projection. -/
theorem hasGenericProjection_eraseDots_of_disk (hk : k ≠ 0)
    (hK : K.orientedCarrier = (strands v).orientedCarrier) (hd : ∀ w, ‖w‖ = 1 → K.disk 0 w =
      (max 1 (v.length : ℝ) / 2 + (max 1 (v.length : ℝ) / 2 - 1 / 4) * w.re, b * w.im,
        1 / 2 + k * w.im)) : K.eraseDots.HasGenericProjection := by
  have hW : (1 : ℝ) ≤ max 1 (v.length : ℝ) := le_max_left _ _
  have hW' : (v.length : ℝ) ≤ max 1 (v.length : ℝ) := le_max_right _ _
  have hq {q} := mem_orientedCarrier_eraseDots_of_disk hK hd (q := q)
  have h₁ {w w'} := eq_of_proj_disk_eq (s := {w | ‖w‖ = 1}) hk hd (w := w) (w' := w')
  have hd₁ (w : ℂ) (hw : ‖w‖ = 1) : (K.disk 0 w).1 = _ := congrArg Prod.fst (hd w hw)
  generalize max 1 (v.length : ℝ) = W at *
  have hR : W / 2 - 1 / 4 ≠ 0 := by linarith
  -- two strands, and two arcs of the unknot, do not cross
  have h₀ {p q : ℝ × ℝ × ℝ} (hp : p.2.1 = 0) (hq : q.2.1 = 0) (e : proj p = proj q) : p = q :=
    Prod.ext (Prod.ext_iff.1 e).1 (Prod.ext (hp.trans hq.symm) (Prod.ext_iff.1 e).2)
  have h₁' {p q : ℝ × ℝ × ℝ} {w w' : ℂ} (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1) (hp : p = K.disk 0 w)
      (hq : q = K.disk 0 w') (e : proj p = proj q) : p = q := by
    rw [hp, hq] at e ⊢
    rw [h₁ hw hw' e]
  -- a strand crosses the unknot transversally
  have h₂ {q q' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} {n : ℕ} {w : ℂ} {r : ℝ} (hn : n < v.length)
      (hx : q.1.1 = 1 / 2 + n) (hv : q.2.1 = 0) (hv' : q.2.2.2 ≠ 0) (hw : ‖w‖ = 1)
      (hq' : q'.1 = K.disk 0 w) (hr : r ≠ 0)
      (hv₂ : proj q'.2 = r • ((W / 2 - 1 / 4) * w.im, -(k * w.re))) (e : proj q.1 = proj q'.1) :
      det2 (proj q.2) (proj q'.2) ≠ 0 := by
    have hn' : (n : ℝ) + 1 ≤ v.length := by exact_mod_cast hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have e1 : 1 / 2 + (n : ℝ) = W / 2 + (W / 2 - 1 / 4) * w.re := by
      rw [← hx, show q.1.1 = q'.1.1 from (Prod.ext_iff.1 e).1, hq', hd₁ w hw]
    have hy : w.im ≠ 0 := by
      intro h
      have h' := Complex.sq_norm w
      rw [hw, Complex.normSq_apply, h] at h'
      obtain h | h : w.re = 1 ∨ w.re = -1 := sq_eq_one_iff.1 (by linarith)
      · rw [h] at e1
        linarith
      · rw [h] at e1
        linarith
    rw [hv₂]
    simp only [det2, proj, hv, zero_mul, zero_sub, Prod.smul_fst, smul_eq_mul]
    exact neg_ne_zero.2 (mul_ne_zero hv' (mul_ne_zero hr (mul_ne_zero hR hy)))
  refine (hasGenericProjection_iff_orientedCarrier _).2 ⟨fun q hq₀ e => ?_,
    fun q hq₀ q' hq₀' hne e => ?_, fun q₁ hq₁ q₂ hq₂ q₃ hq₃ e e' => ?_⟩
  · obtain ⟨-, -, -, -, -, h⟩ | ⟨w, hw, -, r, hr, h⟩ := hq hq₀
    · exact h (Prod.ext_iff.1 e).2
    · rw [h] at e
      have e1 := (Prod.ext_iff.1 e).1
      have e2 := (Prod.ext_iff.1 e).2
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero,
        mul_eq_zero, hr, hR, hk, neg_eq_zero, false_or] at e1 e2
      rw [show w = 0 from Complex.ext e2 e1, norm_zero] at hw
      exact zero_ne_one hw
  · obtain ⟨n, hn, h1, h2, h3, h4⟩ | ⟨w, hw, h1, r, hr, h2⟩ := hq hq₀ <;>
      obtain ⟨n', hn', h1', h2', h3', h4'⟩ | ⟨w', hw', h1', r', hr', h2'⟩ := hq hq₀'
    · exact absurd (h₀ h2 h2' e) hne
    · exact h₂ hn h1 h3 h4 hw' h1' hr' h2' e
    · rw [← neg_ne_zero]
      convert h₂ hn' h1' h3' h4' hw h1 hr h2 e.symm using 1
      simp only [det2]
      ring
    · exact absurd (h₁' hw hw' h1 h1' e) hne
  · obtain ⟨-, -, -, h1, -⟩ | ⟨_, w1, h1, -⟩ := hq hq₁ <;>
      obtain ⟨-, -, -, h2, -⟩ | ⟨_, w2, h2, -⟩ := hq hq₂ <;>
        obtain ⟨-, -, -, h3, -⟩ | ⟨_, w3, h3, -⟩ := hq hq₃
    · exact Or.inl (h₀ h1 h2 e)
    · exact Or.inl (h₀ h1 h2 e)
    · exact Or.inr (Or.inr (h₀ h1 h3 (e.trans e')))
    · exact Or.inr (Or.inl (h₁' w2 w3 h2 h3 e'))
    · exact Or.inr (Or.inl (h₀ h2 h3 e'))
    · exact Or.inr (Or.inr (h₁' w1 w3 h1 h3 (e.trans e')))
    · exact Or.inl (h₁' w1 w2 h1 h2 e)
    · exact Or.inl (h₁' w1 w2 h1 h2 e)

end StatementNotions.KirbyTangle

end
