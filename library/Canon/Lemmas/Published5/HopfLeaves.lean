/-
The cores of two leaves that form a Hopf link.
-/
import Canon.Lemmas.Clasper.CoreLinking

/-!
# A Hopf link over two circles of the plane

Two curves over circles of radius `39 / 20` about `-1` and `1`, in planes tilted in opposite ways,
form a Hopf link.

## Main definitions and results

* `Published5.hopfCore`: the curves.
* `Published5.modelLinking_hopfCore`: they link once.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Published5

/-- The curve over the circle of radius `39 / 20` about `-1` (for `false`) or `1` (for `true`) in a
plane that rises in the direction of `i` or `-i`. -/
def hopfCore (b : Bool) (t : ℝ) : ℝ × ℂ :=
  (39 / 80 * Real.sin t, if b then ⟨1 - 39 / 20 * Real.cos t, -(39 / 20 * Real.sin t)⟩ else
    ⟨-1 + 39 / 20 * Real.cos t, 39 / 20 * Real.sin t⟩)

/-- A closed curve over a circle of radius `r` about `x`, with the height of a tilted circle and of
the core of `Clasper.stdTube`. -/
def firstCurve (a b x r s : ℝ) : ℝ × ℂ :=
  (a * Real.sin s - b * (Real.sin (3 * s) / 4), ⟨x + r * Real.cos s, r * Real.sin s⟩)

/-- A closed curve over an ellipse about `x`. -/
def secondCurve (δ x p q t : ℝ) : ℝ × ℂ :=
  (-(δ * Real.sin t), ⟨x + p * Real.cos t, q * Real.sin t⟩)

theorem firstCurve_ne_secondCurve {a b x r δ y p q : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hδ : 0 < δ)
    (hq : 0 ≤ q) (hbq : b = 0 ∨ q = 0) (h₁ : |r - p| < y - x) (h₂ : y - x < r + p) (s t : ℝ) :
    firstCurve a b x r s ≠ secondCurve δ y p q t := by
  intro h
  have hh : a * Real.sin s - b * (Real.sin (3 * s) / 4) = -(δ * Real.sin t) := congrArg Prod.fst h
  have hR : x + r * Real.cos s = y + p * Real.cos t := congrArg (fun z => z.2.re) h
  have hI : r * Real.sin s = q * Real.sin t := congrArg (fun z => z.2.im) h
  have hS : Real.sin s = 0 := by
    rcases hbq with rfl | rfl
    · have : Real.sin s * (δ * r + q * a) = 0 := by linear_combination δ * hI + q * hh
      exact (mul_eq_zero.1 this).resolve_right (by positivity)
    · exact (mul_eq_zero.1 (hI.trans (zero_mul _))).resolve_left hr.ne'
  have hT : Real.sin t = 0 := by
    rw [Real.sin_three_mul, hS] at hh
    have : δ * Real.sin t = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hδ.ne'
  obtain ⟨h₃, h₄⟩ := abs_lt.1 h₁
  rcases Real.sin_eq_zero_iff_cos_eq.1 hS with hs | hs <;>
    rcases Real.sin_eq_zero_iff_cos_eq.1 hT with ht | ht <;> rw [hs, ht] at hR <;> linarith

theorem periodic_firstCurve (a b x r : ℝ) :
    Function.Periodic (firstCurve a b x r) (2 * Real.pi) := by
  intro s
  have h : Real.sin (3 * (s + 2 * Real.pi)) = Real.sin (3 * s) := by
    rw [show 3 * (s + 2 * Real.pi) = 3 * s + (3 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi]
  simp [firstCurve, h]

theorem periodic_secondCurve (δ x p q φ : ℝ) :
    Function.Periodic (fun t => secondCurve δ x p q (t + φ)) (2 * Real.pi) := by
  intro t
  simp [secondCurve, show t + 2 * Real.pi + φ = t + φ + 2 * Real.pi by ring]

theorem contDiff_mk {f g h : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 2 h) : ContDiff ℝ 2 fun p => ((f p, ⟨g p, h p⟩) : ℝ × ℂ) :=
  hf.prodMk (Complex.equivRealProdCLM.symm.contDiff.comp (hg.prodMk hh))

/-- The two curves, which run counterclockwise, have linking integral `4π`, that is linking number
`1`. -/
theorem modelLinking_hopfCore :
    Clasper.modelLinking (hopfCore false) (hopfCore true) = 4 * Real.pi := by
  have hσ : ContDiff ℝ 2 fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Clasper.contDiff_smoothTransition_fst.of_le (by norm_cast)
  have h0 := Real.smoothTransition.nonneg
  have h1 := Real.smoothTransition.le_one
  have hsin : ContDiff ℝ 2 fun p : ℝ × ℝ => Real.sin p.2 := Real.contDiff_sin.comp contDiff_snd
  have hcos : ContDiff ℝ 2 fun p : ℝ × ℝ => Real.cos p.2 := Real.contDiff_cos.comp contDiff_snd
  have hsin3 : ContDiff ℝ 2 fun p : ℝ × ℝ => Real.sin (3 * p.2) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)
  have hφ : ContDiff ℝ 2 fun p : ℝ × ℝ => p.2 + (1 - Real.smoothTransition p.1) * Real.pi :=
    contDiff_snd.add ((contDiff_const.sub hσ).mul contDiff_const)
  have e₁ := Clasper.modelLinking_eq_of_family
    (g₁ := fun u => firstCurve (39 / 80 * (1 - Real.smoothTransition u)) 0
      (-1 + 2 * Real.smoothTransition u) (39 / 20 + 1 / 20 * Real.smoothTransition u))
    (g₂ := fun u t => secondCurve (39 / 80 - 37 / 80 * Real.smoothTransition u)
      (1 + 2 * Real.smoothTransition u) (39 / 20 - 77 / 40 * Real.smoothTransition u)
      (39 / 20 * (1 - Real.smoothTransition u)) (t + (1 - Real.smoothTransition u) * Real.pi))
    (contDiff_mk (((contDiff_const.mul (contDiff_const.sub hσ)).mul hsin).sub
        (contDiff_const.mul (hsin3.div_const _)))
      ((contDiff_const.add (contDiff_const.mul hσ)).add
        ((contDiff_const.add (contDiff_const.mul hσ)).mul hcos))
      ((contDiff_const.add (contDiff_const.mul hσ)).mul hsin))
    (contDiff_mk ((contDiff_const.sub (contDiff_const.mul hσ)).mul (Real.contDiff_sin.comp hφ)).neg
      ((contDiff_const.add (contDiff_const.mul hσ)).add
        ((contDiff_const.sub (contDiff_const.mul hσ)).mul (Real.contDiff_cos.comp hφ)))
      ((contDiff_const.mul (contDiff_const.sub hσ)).mul (Real.contDiff_sin.comp hφ)))
    (fun u => periodic_firstCurve _ _ _ _) (fun u => periodic_secondCurve _ _ _ _ _)
    (fun u s t => firstCurve_ne_secondCurve (by linarith [h1 u]) (by linarith [h0 u])
      (by linarith [h1 u]) (by linarith [h1 u]) (Or.inl rfl)
      (abs_lt.2 ⟨by linarith [h0 u], by linarith [h1 u]⟩) (by linarith [h1 u]) s _) 0 1
  have e₂ := Clasper.modelLinking_eq_of_family
    (g₁ := fun u => firstCurve 0 (Real.smoothTransition u) 1 2)
    (g₂ := fun _ => secondCurve (1 / 40) 3 (1 / 40) 0)
    (contDiff_mk ((contDiff_const.mul hsin).sub (hσ.mul (hsin3.div_const _)))
      (contDiff_const.add (contDiff_const.mul hcos)) (contDiff_const.mul hsin))
    (contDiff_mk (contDiff_const.mul hsin).neg (contDiff_const.add (contDiff_const.mul hcos))
      (contDiff_const.mul hsin))
    (fun u => periodic_firstCurve _ _ _ _)
    (fun u => by simpa using periodic_secondCurve (1 / 40) 3 (1 / 40) 0 0)
    (fun u s t => firstCurve_ne_secondCurve le_rfl (by norm_num) (by norm_num) le_rfl
      (Or.inr rfl) (abs_lt.2 ⟨by norm_num, by norm_num⟩) (by norm_num) s t) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one] at e₁ e₂
  rw [← Clasper.modelLinking_stdTube_meridian]
  have c₁ : hopfCore false =
      firstCurve (39 / 80 * (1 - 0)) 0 (-1 + 2 * 0) (39 / 20 + 1 / 20 * 0) := by
    funext s
    simp [hopfCore, firstCurve]
  have c₂ : hopfCore true = fun t => secondCurve (39 / 80 - 37 / 80 * 0) (1 + 2 * 0)
      (39 / 20 - 77 / 40 * 0) (39 / 20 * (1 - 0)) (t + (1 - 0) * Real.pi) := by
    funext t
    refine Prod.ext ?_ (Complex.ext ?_ ?_)
    · simp [hopfCore, secondCurve]
    · simp [hopfCore, secondCurve]
      ring
    · simp [hopfCore, secondCurve]
  have c₃ : (fun s => Clasper.stdTube (s, 0)) = firstCurve 0 1 1 2 := by
    funext s
    refine Prod.ext ?_ (Complex.ext ?_ ?_)
    · simp [Clasper.stdTube, firstCurve]
    · simp [Clasper.stdTube, firstCurve, Complex.exp_ofReal_mul_I_re]
    · simp [Clasper.stdTube, firstCurve, Complex.exp_ofReal_mul_I_im]
  have c₄ : (fun t : ℝ => Clasper.stdTube (0, ((1 / 2 : ℝ) : ℂ) *
      Complex.exp ((t : ℂ) * Complex.I))) = secondCurve (1 / 40) 3 (1 / 40) 0 := by
    funext t
    refine Prod.ext ?_ (Complex.ext ?_ ?_)
    · simp [Clasper.stdTube, secondCurve, Complex.exp_ofReal_mul_I_im]
      ring
    · simp [Clasper.stdTube, secondCurve, Complex.exp_ofReal_mul_I_re, Complex.cos_ofReal_re]
      ring
    · simp [Clasper.stdTube, secondCurve]
  rw [c₁, c₂, c₃, c₄, e₁, ← e₂]
  norm_num

end Published5

end
