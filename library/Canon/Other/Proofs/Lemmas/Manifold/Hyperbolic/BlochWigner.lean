import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Lobachevsky
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# The Bloch–Wigner function and its five-term relation

The Bloch–Wigner function of `z` is written as the sum of the Lobachevsky functions at the angles
of the triangle `0`, `1`, `z`, with sign given by the orientation. It is the signed volume of the
ideal tetrahedron of cross ratio `z`, and the five-term relation says that the two ways to cut the
convex hull of five ideal points into tetrahedra have the same volume.

## Main definitions

* `Canon.blochWigner`

## Main results

* `Canon.blochWigner_one_sub`, `Canon.blochWigner_inv`
* `Canon.blochWigner_five_term`
-/

noncomputable section

open Complex Set MeasureTheory

namespace Canon

/-- `Λ a + Λ (b - a) - Λ b`: for `a`, `b` the arguments of `z` and `1 - z` the sum of the
Lobachevsky functions at the signed angles of the triangle `0`, `1`, `z`. -/
def triangleValue (a b : ℝ) : ℝ := lobachevsky a + lobachevsky (b - a) - lobachevsky b

/-- The Bloch–Wigner function. -/
def blochWigner (z : ℂ) : ℝ := triangleValue z.arg (1 - z).arg

variable {u v w x y : ℂ} {a b : ℝ}

/-- Exchanging the two arguments changes the sign. -/
theorem triangleValue_swap (a b : ℝ) : triangleValue b a = -triangleValue a b := by
  rw [triangleValue, triangleValue, ← neg_sub b a, lobachevsky_neg]
  ring

/-- The Lobachevsky function has period `π`. -/
theorem lobachevsky_periodic : Function.Periodic lobachevsky Real.pi := lobachevsky_add_pi

/-- Any choice of the arguments gives the Bloch–Wigner function. -/
theorem blochWigner_eq_triangleValue (h0 : w ≠ 0) (h1 : w ≠ 1) (ha : w = ‖w‖ * exp (a * I))
    (hb : 1 - w = ‖1 - w‖ * exp (b * I)) : blochWigner w = triangleValue a b := by
  have hk : ∀ {z : ℂ} {c : ℝ}, z ≠ 0 → z = ‖z‖ * exp (c * I) →
      ∃ k : ℤ, c = z.arg + k * Real.pi := by
    intro z c hz hc
    have he : exp (c * I) = exp (z.arg * I) := mul_left_cancel₀
      (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)) (hc.symm.trans (norm_mul_exp_arg_mul_I z).symm)
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 he
    refine ⟨2 * n, ?_⟩
    have := congrArg im hn
    simp at this
    push_cast
    linarith
  obtain ⟨i, rfl⟩ := hk h0 ha
  obtain ⟨j, rfl⟩ := hk (sub_ne_zero.2 h1.symm) hb
  have e : ∀ (c : ℝ) (n : ℤ), lobachevsky (c + n * Real.pi) = lobachevsky c := fun c n =>
    lobachevsky_periodic.int_mul n c
  rw [blochWigner, triangleValue, triangleValue, e, e,
    show (1 - w).arg + j * Real.pi - (w.arg + i * Real.pi) =
      (1 - w).arg - w.arg + ((j - i : ℤ) : ℝ) * Real.pi by push_cast; ring, e]

/-- Polar forms multiply. -/
theorem polar_mul (hu : u = ‖u‖ * exp (a * I)) (hv : v = ‖v‖ * exp (b * I)) :
    u * v = ‖u * v‖ * exp ((a + b : ℝ) * I) := by
  rw [norm_mul]
  push_cast
  rw [add_mul, Complex.exp_add]
  conv_lhs => rw [hu, hv]
  ring

/-- Polar forms divide. -/
theorem polar_div (hu : u = ‖u‖ * exp (a * I)) (hv : v = ‖v‖ * exp (b * I)) :
    u / v = ‖u / v‖ * exp ((a - b : ℝ) * I) := by
  rw [norm_div]
  push_cast
  rw [sub_mul, Complex.exp_sub]
  conv_lhs => rw [hu, hv]
  ring

/-- The Bloch–Wigner function is odd under `z ↦ 1 - z`. -/
theorem blochWigner_one_sub (z : ℂ) : blochWigner (1 - z) = -blochWigner z := by
  rw [blochWigner, blochWigner, sub_sub_cancel, triangleValue_swap]

/-- The Bloch–Wigner function is odd under inversion. -/
theorem blochWigner_inv (h0 : w ≠ 0) (h1 : w ≠ 1) : blochWigner w⁻¹ = -blochWigner w := by
  have ha := (norm_mul_exp_arg_mul_I w).symm
  have hb := (norm_mul_exp_arg_mul_I (1 - w)).symm
  have hm : (-1 : ℂ) = ‖(-1 : ℂ)‖ * exp ((Real.pi : ℝ) * I) := by simp [exp_pi_mul_I]
  have hone : (1 : ℂ) = ‖(1 : ℂ)‖ * exp ((0 : ℝ) * I) := by simp
  have e1 := polar_div hone ha
  have e2 := polar_div (polar_mul hm hb) ha
  rw [one_div, zero_sub] at e1
  rw [show (-1 : ℂ) * (1 - w) / w = 1 - w⁻¹ by field_simp; ring] at e2
  rw [blochWigner_eq_triangleValue (inv_ne_zero h0) (by rwa [Ne, inv_eq_one]) e1 e2, blochWigner,
    triangleValue, triangleValue, lobachevsky_neg,
    show Real.pi + (1 - w).arg - w.arg - -w.arg = (1 - w).arg + Real.pi by ring, lobachevsky_add_pi,
    show Real.pi + (1 - w).arg - w.arg = ((1 - w).arg - w.arg) + Real.pi by ring,
      lobachevsky_add_pi]
  ring

/-- The derivative along a path off the real axis: `log |z| d arg (1 - z) - log |1 - z| d arg z`. -/
theorem hasDerivAt_triangleValue {f g : ℝ → ℝ} {f' g' t : ℝ} (hw : w.im ≠ 0)
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (ef : w = ‖w‖ * exp (f t * I))
    (eg : 1 - w = ‖1 - w‖ * exp (g t * I)) :
    HasDerivAt (fun t => triangleValue (f t) (g t))
      (Real.log ‖w‖ * g' - Real.log ‖1 - w‖ * f') t := by
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 fun h => hw (by simp [h])
  have h1 : 0 < ‖1 - w‖ := norm_pos_iff.2 fun h => hw (by
    have := congrArg im h
    simp at this
    linarith)
  have sA : w.im = ‖w‖ * Real.sin (f t) := by
    conv_lhs => rw [ef]
    simp [exp_ofReal_mul_I_im]
  have sB : -w.im = ‖1 - w‖ * Real.sin (g t) := by
    have := congrArg im eg
    simp [exp_ofReal_mul_I_im] at this
    linarith
  have sC : -w.im = ‖1 - w‖ * ‖w‖ * Real.sin (g t - f t) := by
    have cA : w.re = ‖w‖ * Real.cos (f t) := by
      conv_lhs => rw [ef]
      simp [exp_ofReal_mul_I_re]
    have cB : 1 - w.re = ‖1 - w‖ * Real.cos (g t) := by
      have := congrArg re eg
      simpa [exp_ofReal_mul_I_re] using this
    rw [Real.sin_sub]
    linear_combination (‖w‖ * Real.cos (f t)) * sB - (‖1 - w‖ * Real.cos (g t)) * sA - w.im * cB -
      w.im * cA
  have key : ∀ {r θ : ℝ}, 0 < r → |r * Real.sin θ| = |w.im| →
      Real.log |2 * Real.sin θ| = Real.log (2 * |w.im|) - Real.log r ∧ Real.sin θ ≠ 0 := by
    intro r θ hr he
    have hne : Real.sin θ ≠ 0 := fun h => hw (by simpa [h] using he.symm)
    refine ⟨?_, hne⟩
    rw [← he, abs_mul, abs_mul, abs_of_pos hr, abs_two,
      show 2 * (r * |Real.sin θ|) = r * (2 * |Real.sin θ|) by ring,
      Real.log_mul hr.ne' (by simpa using hne)]
    ring
  obtain ⟨lA, nA⟩ := key h0 (θ := f t) (by rw [← sA])
  obtain ⟨lB, nB⟩ := key h1 (θ := g t) (by rw [← sB, abs_neg])
  obtain ⟨lC, nC⟩ := key (mul_pos h1 h0) (θ := g t - f t) (by rw [← sC, abs_neg])
  refine ((((hasDerivAt_lobachevsky_of_sin_ne_zero nA).comp t hf).add
    ((hasDerivAt_lobachevsky_of_sin_ne_zero nC).comp t (hg.sub hf))).sub
      ((hasDerivAt_lobachevsky_of_sin_ne_zero nB).comp t hg)).congr_deriv ?_
  rw [lA, lB, lC, Real.log_mul h1.ne' h0.ne']
  ring

/-- The five-term relation. -/
theorem blochWigner_five_term (hx : x.im ≠ 0) (hy : y.im ≠ 0) (hxy : (x * y).im ≠ 0) :
    blochWigner x + blochWigner y + blochWigner ((1 - x) / (1 - x * y)) + blochWigner (1 - x * y) +
      blochWigner ((1 - y) / (1 - x * y)) = 0 := by
  set α : ℝ → ℝ := fun t => (1 - (t : ℂ) * x).arg with hα
  set γ : ℝ → ℝ := fun t => (1 - (t : ℂ) * (x * y)).arg with hγ
  set p := x.arg
  set q := y.arg
  set s := (1 - y).arg
  set F : ℝ → ℝ := fun t => triangleValue p (α t) + triangleValue q s +
    triangleValue (α t - γ t) (p + s - γ t) - triangleValue (p + q) (γ t) +
      triangleValue (s - γ t) (q + α t - γ t) with hF
  have hsl : ∀ {z : ℂ}, z.im ≠ 0 → ∀ t : ℝ, 1 - (t : ℂ) * z ∈ slitPlane := by
    intro z hz t
    rcases eq_or_ne t 0 with h | h
    · left; simp [h]
    · right
      simp [hz, h]
  have hd : ∀ {z : ℂ}, z.im ≠ 0 → ∀ t : ℝ,
    DifferentiableAt ℝ (fun t : ℝ => (1 - (t : ℂ) * z).arg) t := by
    intro z hz t
    have h : HasDerivAt (fun t : ℝ => 1 - (t : ℂ) * z) (-z) t := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const z).const_sub 1 |>.comp_ofReal
    exact ((imCLM.hasFDerivAt.comp_hasDerivAt t (h.clog_real (hsl hz t))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => (log_im _).symm)).differentiableAt
  have hcont : Continuous F := by
    have hΛ : Continuous lobachevsky :=
      continuous_lobachevsky
    have h1 : Continuous α := continuous_iff_continuousAt.2 fun t => (hd hx t).continuousAt
    have h2 : Continuous γ := continuous_iff_continuousAt.2 fun t => (hd hxy t).continuousAt
    simp only [hF, triangleValue]
    fun_prop
  have hne : ∀ {z : ℂ}, z.im ≠ 0 → z ≠ 0 ∧ 1 - z ≠ 0 := fun hz =>
    ⟨fun h => hz (by simp [h]), fun h => hz (by simpa using congrArg im h)⟩
  have pol : ∀ z : ℂ, z = ‖z‖ * exp (z.arg * I) := fun z => (norm_mul_exp_arg_mul_I z).symm
  have pscale : ∀ {t : ℝ}, 0 < t → ∀ z : ℂ, (t : ℂ) * z = ‖(t : ℂ) * z‖ * exp (z.arg * I) :=
    fun {t} ht z => by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ht, ofReal_mul, mul_assoc, ← pol]
  have him : ∀ {t : ℝ}, 0 < t → ∀ {z : ℂ}, z.im ≠ 0 → ((t : ℂ) * z).im ≠ 0 := fun ht _ hz => by
    simp [hz, ht.ne']
  -- the remaining data at a parameter
  have data : ∀ {t : ℝ}, 0 < t →
      (1 - (t : ℂ) * (x * y) ≠ 0) ∧
      ((1 - (t : ℂ) * x) / (1 - t * (x * y)) =
        ‖(1 - (t : ℂ) * x) / (1 - t * (x * y))‖ * exp ((α t - γ t : ℝ) * I)) ∧
      (1 - (1 - (t : ℂ) * x) / (1 - t * (x * y)) =
        ‖1 - (1 - (t : ℂ) * x) / (1 - t * (x * y))‖ * exp ((p + s - γ t : ℝ) * I)) ∧
      ((1 - y) / (1 - t * (x * y)) = ‖(1 - y) / (1 - t * (x * y))‖ * exp ((s - γ t : ℝ) * I)) ∧
      (1 - (1 - y) / (1 - t * (x * y)) =
        ‖1 - (1 - y) / (1 - t * (x * y))‖ * exp ((q + α t - γ t : ℝ) * I)) := by
    intro t ht
    have hn := (hne (him ht hxy)).2
    have e3 : 1 - (1 - (t : ℂ) * x) / (1 - t * (x * y)) = (t * x) * (1 - y) / (1 - t * (x * y)) := by
      rw [one_sub_div hn]
      congr 1
      ring
    have e5 : 1 - (1 - y) / (1 - t * (x * y)) = y * (1 - t * x) / (1 - t * (x * y)) := by
      rw [one_sub_div hn]
      congr 1
      ring
    refine ⟨hn, polar_div (pol _) (pol _), ?_, polar_div (pol _) (pol _), ?_⟩
    · rw [e3]
      exact polar_div (polar_mul (pscale ht x) (pol _)) (pol _)
    · rw [e5]
      exact polar_div (polar_mul (pol _) (pol _)) (pol _)
  -- the exceptional parameters, at which one of the five points is real
  set S : Set ℝ := {0, ((x * y).im - x.im) / (normSq x * y.im),
    y.im / ((x * y).im - normSq y * x.im)} with hS
  have hder : ∀ t ∈ Ioo (0 : ℝ) 1 \ S, HasDerivAt F 0 t := by
    rintro t ⟨⟨ht, -⟩, htS⟩
    simp only [hS, mem_insert_iff, mem_singleton_iff, not_or] at htS
    obtain ⟨hn, a3, b3, a5, b5⟩ := data ht
    set u₃ := (1 - (t : ℂ) * x) / (1 - t * (x * y))
    set u₅ := (1 - y) / (1 - (t : ℂ) * (x * y))
    have hnx : normSq x ≠ 0 := normSq_eq_zero.not.2 (hne hx).1
    have i3 : u₃.im ≠ 0 := by
      intro h
      rw [div_im, ← sub_div, div_eq_zero_iff, or_iff_left (normSq_eq_zero.not.2 hn)] at h
      have h' : t * (t * (normSq x * y.im) - ((x * y).im - x.im)) = 0 := by
        simp only [normSq_apply, mul_im, mul_re, sub_im, sub_re, one_im, one_re, ofReal_re,
          ofReal_im] at h ⊢
        linear_combination -h
      exact htS.2.1 ((eq_div_iff (mul_ne_zero hnx hy)).2
        (sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_left ht.ne')))
    have i5 : u₅.im ≠ 0 := by
      intro h
      rw [div_im, ← sub_div, div_eq_zero_iff, or_iff_left (normSq_eq_zero.not.2 hn)] at h
      simp at h
      have h' : t * ((x * y).im - normSq y * x.im) = y.im := by
        simp [normSq_apply]
        linear_combination h
      refine htS.2.2 ((eq_div_iff fun h0 => hy ?_).2 h')
      rw [h0, mul_zero] at h'
      exact h'.symm
    have hα' := (hd hx t).hasDerivAt
    have hγ' := (hd hxy t).hasDerivAt
    set α' := deriv α t
    set γ' := deriv γ t
    have T1 := hasDerivAt_triangleValue (him ht hx) (hasDerivAt_const t p) hα' (pscale ht x) (pol _)
    have T3 := hasDerivAt_triangleValue i3 (hα'.sub hγ') (hγ'.const_sub (p + s)) a3 b3
    have T4 := hasDerivAt_triangleValue (him ht hxy) (hasDerivAt_const t (p + q)) hγ'
      (by rw [show (t : ℂ) * (x * y) = (t * x) * y by ring]
          exact polar_mul (pscale ht x) (pol y)) (pol _)
    have T5 := hasDerivAt_triangleValue i5 (hγ'.const_sub s) ((hα'.const_add q).sub hγ') a5 b5
    refine ((((T1.add (hasDerivAt_const t (triangleValue q s))).add T3).sub T4).add T5).congr_deriv ?_
    have n1 := (hne (him ht hx))
    have ny := hne hy
    simp only [u₃, u₅]
    rw [show 1 - (1 - (t : ℂ) * x) / (1 - t * (x * y)) = (t * x) * (1 - y) / (1 - t * (x * y)) by
        rw [one_sub_div hn]; congr 1; ring,
      show 1 - (1 - y) / (1 - (t : ℂ) * (x * y)) = y * (1 - t * x) / (1 - t * (x * y)) by
        rw [one_sub_div hn]; congr 1; ring,
      show (t : ℂ) * (x * y) = t * x * y by ring] at *
    rw [norm_div, norm_div, norm_div, norm_div, norm_mul ((t : ℂ) * x) y,
      norm_mul ((t : ℂ) * x) (1 - y), norm_mul y]
    have q1 := norm_ne_zero_iff.2 n1.1
    have q2 := norm_ne_zero_iff.2 n1.2
    have q3 := norm_ne_zero_iff.2 ny.1
    have q4 := norm_ne_zero_iff.2 ny.2
    have q5 := norm_ne_zero_iff.2 hn
    rw [Real.log_div q2 q5, Real.log_div (mul_ne_zero q1 q4) q5, Real.log_div q4 q5,
      Real.log_div (mul_ne_zero q3 q2) q5, Real.log_mul q1 q4, Real.log_mul q3 q2,
      Real.log_mul q1 q3]
    ring
  have hF01 : F 1 = F 0 := by
    have := integral_eq_of_hasDerivAt_off_countable_of_le F (fun _ => (0 : ℝ)) zero_le_one
      (Set.toFinite S).countable hcont.continuousOn hder (intervalIntegrable_const)
    simp at this
    linarith
  have hF0 : F 0 = 0 := by
    have hz : α 0 = 0 ∧ γ 0 = 0 := by simp [hα, hγ]
    simp only [hF, hz.1, hz.2, sub_zero, add_zero]
    rw [triangleValue_swap q s]
    simp only [triangleValue, sub_zero, zero_sub, lobachevsky_neg,
      show lobachevsky 0 = 0 by simp [lobachevsky]]
    ring
  obtain ⟨hn, a3, b3, a5, b5⟩ := data one_pos
  simp only [hF, hα, hγ, ofReal_one, one_mul] at hF01 hF0 a3 b3 a5 b5 hn
  have nx := hne hx
  have ny := hne hy
  have m3 : (1 - x) / (1 - x * y) ≠ 1 := fun h => by
    rw [div_eq_one_iff_eq hn, sub_right_inj] at h
    exact ny.2 (mul_left_cancel₀ nx.1 (show x * (1 - y) = x * 0 by linear_combination h))
  have m5 : (1 - y) / (1 - x * y) ≠ 1 := fun h => by
    rw [div_eq_one_iff_eq hn, sub_right_inj] at h
    exact nx.2 (mul_left_cancel₀ ny.1 (show y * (1 - x) = y * 0 by linear_combination h))
  have e4 : blochWigner (1 - x * y) = -triangleValue (p + q) (1 - x * y).arg := by
    rw [blochWigner_one_sub, blochWigner_eq_triangleValue (hne hxy).1
      (fun h => (hne hxy).2 (by rw [h, sub_self])) (polar_mul (pol x) (pol y)) (pol _)]
  rw [e4, blochWigner_eq_triangleValue (div_ne_zero nx.2 hn) m3 a3 b3,
    blochWigner_eq_triangleValue (div_ne_zero ny.2 hn) m5 a5 b5, blochWigner, blochWigner]
  linarith

end Canon

end
