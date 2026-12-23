/-
Opposite spinors and the turns of the pairing of two lifts of fields of the disc.
-/
import Canon.Lemmas.Topology.PoleDegree

/-!
# Opposite spinors and how pairings turn

Two spinors are orthogonal exactly when their vectors point in opposite directions.  For a spinor
`s` of the vector `v` the form `PoleDegree.turnForm s` on `ℝ × ℂ` is the first order term of the
pairing with `s` of a spinor of a vector near `-v`: it kills `v`, and on a complement of `v` it
keeps or reverses the turning as the determinant with `v` says.

## Main results

* `PoleDegree.opposite_of_pairing_eq_zero`: orthogonal spinors belong to opposite directions.
* `PoleDegree.turnForm_det`: the sign of the turn form.
* `PoleDegree.hasPoleDegree_neg`: the degree of minus a field.
* `PoleDegree.winds_turning`: a real linear loop with dominant complex linear part turns once.
-/

open Set Metric ComplexConjugate

noncomputable section

namespace PoleDegree

/-- The hermitian pairing of two pairs. -/
def pairing (s s' : ℂ × ℂ) : ℂ := conj s.1 * s'.1 + conj s.2 * s'.2

/-- The pair orthogonal to `s` of the same norm. -/
def orth (s : ℂ × ℂ) : ℂ × ℂ := (-conj s.2, conj s.1)

/-- The pairing with `s` of the image of `orth s` under the matrix `[[a, c̄], [c, -a]]` of
`v = (a, c)`. -/
def turnForm (s : ℂ × ℂ) (v : ℝ × ℂ) : ℂ :=
  (v.1 : ℂ) * (-2 * (conj s.1 * conj s.2)) + conj v.2 * conj s.1 ^ 2 - v.2 * conj s.2 ^ 2

/-- The determinant of three vectors of `ℝ × ℂ`. -/
def det₃ (u v w : ℝ × ℂ) : ℝ :=
  u.1 * (v.2.re * w.2.im - v.2.im * w.2.re) - u.2.re * (v.1 * w.2.im - v.2.im * w.1) +
    u.2.im * (v.1 * w.2.re - v.2.re * w.1)

/-- The pairing of a pair with itself is not zero unless the pair is. -/
theorem pairing_self_ne_zero {s : ℂ × ℂ} (hs : s ≠ 0) : pairing s s ≠ 0 := by
  have h := sum_conj_ne_zero hs
  unfold pairing
  convert h using 1
  ring

/-- The orthogonal pair of a non-zero pair is not zero. -/
theorem orth_ne_zero {s : ℂ × ℂ} (hs : s ≠ 0) : orth s ≠ 0 := fun h => by
  have h1 : conj s.2 = 0 := neg_eq_zero.1 (congrArg Prod.fst h)
  have h2 : conj s.1 = 0 := congrArg Prod.snd h
  rw [map_eq_zero] at h1 h2
  exact hs (Prod.ext h2 h1)

/-- The orthogonal pair is a spinor of the opposite vector. -/
theorem IsSpinor.orth {v : ℝ × ℂ} {s : ℂ × ℂ} (h : IsSpinor v s) :
    IsSpinor (-v) (PoleDegree.orth s) := by
  have hl : len (-v) = len v := by simp [len]
  have h1 := congrArg conj h.1
  have h2 := congrArg conj h.2
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal] at h1 h2
  unfold IsSpinor PoleDegree.orth
  rw [hl]
  simp only [Prod.fst_neg, Prod.snd_neg, map_neg]
  push_cast at h1 h2 ⊢
  exact ⟨by linear_combination -h2, by linear_combination h1⟩

/-- Two vectors with a common spinor point in the same direction. -/
theorem IsSpinor.same_dir {v w : ℝ × ℂ} {s : ℂ × ℂ} (h : IsSpinor v s) (h' : IsSpinor w s)
    (hs : s ≠ 0) : len w • v = len v • w := by
  have hS := sum_conj_ne_zero hs
  obtain ⟨a1, a2⟩ := h.eq
  obtain ⟨b1, b2⟩ := h'.eq
  have e1 : (len w : ℂ) * v.1 = (len v : ℂ) * w.1 := mul_right_cancel₀ hS (by
    linear_combination (len w : ℂ) * a1 - (len v : ℂ) * b1)
  have e2 : (len w : ℂ) * v.2 = (len v : ℂ) * w.2 := mul_right_cancel₀ hS (by
    linear_combination (len w : ℂ) * a2 - (len v : ℂ) * b2)
  refine Prod.ext ?_ ?_
  · simpa using (show len w * v.1 = len v * w.1 by exact_mod_cast e1)
  · simpa [Complex.real_smul] using e2

/-- Orthogonal spinors belong to vectors in opposite directions. -/
theorem opposite_of_pairing_eq_zero {v w : ℝ × ℂ} {s s' : ℂ × ℂ} (h : IsSpinor v s) (hs : s ≠ 0)
    (h' : IsSpinor w s') (hs' : s' ≠ 0) (h0 : pairing s s' = 0) :
    len v • w = -(len w • v) := by
  have hS := sum_conj_ne_zero hs
  set c : ℂ := (s.1 * s'.2 - s.2 * s'.1) / (s.1 * conj s.1 + s.2 * conj s.2) with hc
  have e : s' = (c * (PoleDegree.orth s).1, c * (PoleDegree.orth s).2) := by
    unfold pairing at h0
    refine Prod.ext ?_ ?_ <;>
      simp only [PoleDegree.orth, hc] <;> rw [div_mul_eq_mul_div, eq_div_iff hS]
    · linear_combination s.1 * h0
    · linear_combination s.2 * h0
  have hneg := (h.orth).mul c
  rw [← e] at hneg
  have h2 := h'.same_dir hneg hs'
  rw [show len (-v) = len v by simp [len]] at h2
  rw [h2, smul_neg]

/-- The pairing with `s` of the projection of `orth s`. -/
theorem pairing_project (v : ℝ × ℂ) (s : ℂ × ℂ) :
    pairing s (project v (orth s)) = turnForm s v := by
  unfold pairing project orth turnForm
  push_cast
  ring

/-- The turn form is additive in the vector. -/
theorem turnForm_add (s : ℂ × ℂ) (v w : ℝ × ℂ) :
    turnForm s (v + w) = turnForm s v + turnForm s w := by
  unfold turnForm
  simp only [Prod.fst_add, Prod.snd_add, map_add]
  push_cast
  ring

/-- The turn form is homogeneous over the reals in the vector. -/
theorem turnForm_smul (s : ℂ × ℂ) (r : ℝ) (v : ℝ × ℂ) :
    turnForm s (r • v) = r * turnForm s v := by
  unfold turnForm
  simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, map_mul, Complex.conj_ofReal,
    smul_eq_mul]
  push_cast
  ring

/-- The turn form of a spinor kills its vector. -/
theorem IsSpinor.turnForm_self {v : ℝ × ℂ} {s : ℂ × ℂ} (h : IsSpinor v s) :
    turnForm s v = 0 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [turnForm]
  obtain ⟨a1, a2⟩ := h.eq
  have a2' := congrArg conj a2
  simp only [map_mul, map_add, Complex.conj_conj, Complex.conj_ofReal, map_ofNat] at a2'
  refine (mul_eq_zero.1 (?_ : turnForm s v * (s.1 * conj s.1 + s.2 * conj s.2) = 0)).resolve_right
    (sum_conj_ne_zero hs)
  unfold turnForm
  linear_combination (-2 * (conj s.1 * conj s.2)) * a1 + conj s.1 ^ 2 * a2' - conj s.2 ^ 2 * a2

/-- **The sign of the turn form.** -/
theorem turnForm_det {v : ℝ × ℂ} {s : ℂ × ℂ} (h : IsSpinor v s) (x y : ℝ × ℂ) :
    len v * (conj (turnForm s x) * turnForm s y).im =
      -(Complex.normSq s.1 + Complex.normSq s.2) ^ 2 * det₃ v x y := by
  obtain ⟨a1, a2⟩ := h.eq
  simp only [Complex.mul_conj] at a1
  rw [Complex.mul_conj, Complex.mul_conj] at a2
  have e1 : v.1 * (Complex.normSq s.1 + Complex.normSq s.2) =
      len v * (Complex.normSq s.1 - Complex.normSq s.2) := by exact_mod_cast a1
  have e2 := congrArg Complex.re a2
  have e3 := congrArg Complex.im a2
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
    at e2 e3
  unfold turnForm det₃
  simp only [Complex.normSq_apply, pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
    Complex.im_ofNat] at e1 e2 e3 ⊢
  linear_combination
    (s.1.re * s.1.re + s.1.im * s.1.im + (s.2.re * s.2.re + s.2.im * s.2.im)) *
      ((x.2.re * y.2.im - x.2.im * y.2.re) * e1 - (x.1 * y.2.im - x.2.im * y.1) * e2 +
        (x.1 * y.2.re - x.2.re * y.1) * e3)

/-- A closed positive loop does not turn. -/
theorem winds_of_pos {g : ℝ → ℝ} (hg : Continuous g) (h : ∀ θ, 0 < g θ)
    (hp : g (2 * Real.pi) = g 0) : Winds (fun θ => (g θ : ℂ)) 0 :=
  winds_of_re_pos (Complex.continuous_ofReal.comp hg) (fun θ => by simpa using h θ)
    (congrArg Complex.ofReal hp)

/-- A real linear loop whose complex linear part dominates turns once, also when the map varies
over the disc. -/
theorem winds_turning {α β : ℂ → ℂ} (hα : ContinuousOn α (closedBall 0 1))
    (hβ : ContinuousOn β (closedBall 0 1))
    (h : ∀ ζ ∈ closedBall (0 : ℂ) 1, ‖β ζ‖ < ‖α ζ‖) :
    Winds (fun θ => α (rim θ) * rim θ + β (rim θ) * conj (rim θ)) 1 := by
  have hα0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, α ζ ≠ 0 := fun ζ hζ e => by
    have := h ζ hζ
    rw [e, norm_zero] at this
    linarith [norm_nonneg (β ζ)]
  have hr0 : ∀ θ, rim θ ≠ 0 := fun θ => norm_ne_zero_iff.1 (by rw [norm_rim]; exact one_ne_zero)
  set g : ℝ → ℂ := fun θ => 1 + β (rim θ) / α (rim θ) * (conj (rim θ) / rim θ) with hgdef
  have hgc : Continuous g := continuous_const.add
    (((hβ.comp_continuous continuous_rim rim_mem).div
      (hα.comp_continuous continuous_rim rim_mem) fun θ => hα0 _ (rim_mem θ)).mul
        ((Complex.continuous_conj.comp continuous_rim).div continuous_rim hr0))
  have hgre : ∀ θ, 0 < (g θ).re := fun θ => by
    have hlt : ‖β (rim θ) / α (rim θ) * (conj (rim θ) / rim θ)‖ < 1 := by
      rw [norm_mul, norm_div, norm_div, Complex.norm_conj, norm_rim, div_one, mul_one,
        div_lt_one (norm_pos_iff.2 (hα0 _ (rim_mem θ)))]
      exact h _ (rim_mem θ)
    have := abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm _) hlt)
    rw [hgdef, Complex.add_re, Complex.one_re]
    linarith [this.1]
  have key := ((winds_of_ne_zero hα hα0).mul winds_rim).mul
    (winds_of_re_pos hgc hgre (by simp only [hgdef, rim_two_pi]))
  rw [add_zero, zero_add] at key
  convert key using 1
  funext θ
  have := hα0 _ (rim_mem θ)
  have := hr0 θ
  simp only [hgdef]
  field_simp

/-- If on the boundary the field is horizontal and `c` turns `m` times, minus the field has the
degree `-(n + m)`. -/
theorem hasPoleDegree_neg {f : ℂ → ℝ × ℂ} {n m : ℤ} (hf : ContinuousOn f (closedBall 0 1))
    (h0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, f ζ ≠ 0) (h : HasPoleDegree f n)
    (hb : ∀ θ, (f (rim θ)).1 = 0) (hm : Winds (fun θ => (f (rim θ)).2) m) :
    HasPoleDegree (fun ζ => -f ζ) (-(n + m)) := by
  obtain ⟨s, hs, hsx, hw⟩ := h
  refine ⟨fun ζ => orth (s ζ), (Complex.continuous_conj.comp_continuousOn hs.snd).neg.prodMk
    (Complex.continuous_conj.comp_continuousOn hs.fst),
    fun ζ hζ => ⟨(hsx ζ hζ).1.orth, orth_ne_zero (hsx ζ hζ).2⟩, ?_⟩
  have hlen : ∀ θ, 0 < len (f (rim θ)) := fun θ => len_pos (h0 _ (rim_mem θ))
  have hp := winds_of_pos (g := fun θ => (len (f (rim θ)))⁻¹)
    ((continuous_len.comp (hf.comp_continuous continuous_rim rim_mem)).inv₀
      fun θ => (hlen θ).ne') (fun θ => inv_pos.2 (hlen θ)) (by rw [rim_two_pi])
  have hc : Winds (fun _ => (-1 : ℂ)) 0 :=
    winds_of_ne_zero (g := fun _ => (-1 : ℂ)) continuousOn_const fun _ _ => by norm_num
  obtain ⟨ℓ, hℓ, he, hn⟩ := (hc.mul hp).mul (hm.conj.mul hw.conj)
  refine ⟨ℓ, hℓ, fun θ => (he θ).trans ?_, by rw [hn]; push_cast; ring⟩
  have h2 := (hsx _ (rim_mem θ)).1.2
  rw [hb θ, add_zero] at h2
  have h2' := congrArg conj h2
  simp only [map_mul, Complex.conj_ofReal] at h2'
  have hl : (len (f (rim θ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hlen θ).ne'
  simp only [orth]
  push_cast
  field_simp
  linear_combination -h2'

end PoleDegree
