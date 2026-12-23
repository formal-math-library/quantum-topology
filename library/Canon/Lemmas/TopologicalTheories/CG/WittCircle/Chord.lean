/-
Real trigonometric polynomials as products of chords and square norms.
-/
import Canon.Lemmas.CassonGordon.Twisted.Specialisation
import Canon.Lemmas.Knot.AveragedSignature

/-!
# Chords

A Laurent polynomial fixed by the involution is real on the unit circle.  The chord of two
angles `a`, `b` is the one of degree one with the values `4 sin ((x-a)/2) sin ((x-b)/2)`.  Every
nonzero fixed Laurent polynomial is a real constant times a square norm times a product of
chords, and a positive combination of the chords of two arcs with disjoint interiors is a square
norm.

## Main results

* `FarTopology.CG.WittCircle.exists_eq_prod_chord`: the factorisation.
* `FarTopology.CG.WittCircle.exists_combination_eq_sqNorm`: two disjoint arcs.
-/

open scoped LaurentPolynomial ComplexConjugate
open LaurentPolynomial Complex
open Knot.IsTwistedIntersectionMatrix (conjugate conjugate_mul conjugate_add conjugate_sub
  conjugate_C conjugate_T conjugate_conjugate eval_conjugate)

noncomputable section

namespace FarTopology.CG.WittCircle

/-- The value at the point `exp (i x)` of the unit circle. -/
abbrev ev (x : ℝ) : ℂ[T;T⁻¹] →+* ℂ :=
  LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits (Circle.exp x))

/-- A Laurent polynomial fixed by conjugation and `t ↦ t⁻¹`. -/
def IsSelfConj (f : ℂ[T;T⁻¹]) : Prop := conjugate f = f

/-- The square norm of a Laurent polynomial. -/
def sqNorm (f : ℂ[T;T⁻¹]) : ℂ[T;T⁻¹] := f * conjugate f

/-- A self-conjugate polynomial is real on the circle. -/
theorem IsSelfConj.im_ev {f : ℂ[T;T⁻¹]} (hf : IsSelfConj f) (x : ℝ) : (ev x f).im = 0 := by
  have h := eval_conjugate (Circle.exp x) f
  rw [hf] at h
  exact Complex.conj_eq_iff_im.1 h.symm

/-- A self-conjugate polynomial times another one. -/
theorem IsSelfConj.mul {f g : ℂ[T;T⁻¹]} (hf : IsSelfConj f) (hg : IsSelfConj g) :
    IsSelfConj (f * g) := by
  rw [IsSelfConj, conjugate_mul, hf, hg]

/-- The negative of a self-conjugate polynomial. -/
theorem IsSelfConj.neg {f : ℂ[T;T⁻¹]} (hf : IsSelfConj f) : IsSelfConj (-f) := by
  rw [IsSelfConj, ← zero_sub, conjugate_sub, hf,
    Knot.IsTwistedIntersectionMatrix.conjugate_zero]

/-- Real constants are self-conjugate. -/
theorem isSelfConj_C_ofReal (c : ℝ) : IsSelfConj (C (c : ℂ)) := by
  rw [IsSelfConj, conjugate_C, Complex.conj_ofReal]

/-- One is self-conjugate. -/
theorem isSelfConj_one : IsSelfConj (1 : ℂ[T;T⁻¹]) := by
  simpa using isSelfConj_C_ofReal 1

/-- Square norms are self-conjugate. -/
theorem isSelfConj_sqNorm (f : ℂ[T;T⁻¹]) : IsSelfConj (sqNorm f) := by
  rw [IsSelfConj, sqNorm, conjugate_mul, conjugate_conjugate, mul_comm]

/-- The square norm of a product. -/
theorem sqNorm_mul (f g : ℂ[T;T⁻¹]) : sqNorm (f * g) = sqNorm f * sqNorm g := by
  rw [sqNorm, conjugate_mul, sqNorm, sqNorm]
  ring

/-- The square norm of a product with a nonzero factor is nonzero. -/
theorem sqNorm_ne_zero {f : ℂ[T;T⁻¹]} (hf : f ≠ 0) : sqNorm f ≠ 0 := by
  refine mul_ne_zero hf fun h => hf ?_
  rw [← conjugate_conjugate f, h, Knot.IsTwistedIntersectionMatrix.conjugate_zero]

/-- The square norm of one. -/
theorem sqNorm_one : sqNorm (1 : ℂ[T;T⁻¹]) = 1 := by
  rw [sqNorm, isSelfConj_one, mul_one]

/-- The square norm of a real constant. -/
theorem sqNorm_C_ofReal (c : ℝ) : sqNorm (C (c : ℂ)) = C ((c : ℂ) * c) := by
  rw [sqNorm, isSelfConj_C_ofReal, ← map_mul]

/-- The values of a square norm. -/
theorem ev_sqNorm (x : ℝ) (f : ℂ[T;T⁻¹]) : ev x (sqNorm f) = (normSq (ev x f) : ℂ) := by
  rw [sqNorm, map_mul, ev, eval_conjugate, Complex.mul_conj]

/-- The powers of `t` at a point of the circle. -/
theorem ev_T (x : ℝ) (k : ℤ) : ev x (T k) = Complex.exp ((k * x : ℝ) * I) := by
  rw [ev, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val]
  change (Circle.exp x : ℂ) ^ k = _
  rw [Circle.coe_exp, ← Complex.exp_int_mul]
  push_cast
  ring_nf

/-- Constants at a point of the circle. -/
theorem ev_C (x : ℝ) (c : ℂ) : ev x (C c) = c := LaurentPolynomial.eval₂_C _ _ _

/-- Laurent polynomials with the same values at all points of the circle are equal. -/
theorem eq_of_ev {f g : ℂ[T;T⁻¹]} (h : ∀ x, ev x f = ev x g) : f = g := by
  by_contra hne
  obtain ⟨x, hx⟩ := (Knot.IsCassonGordonSignature.eventually_eval_exp_ne_zero
    (sub_ne_zero.2 hne) 0).exists
  exact hx (by rw [← ev, map_sub, h x, sub_self])

/-- The **chord** of the angles `a` and `b`. -/
def chord (a b : ℝ) : ℂ[T;T⁻¹] :=
  C (2 * Real.cos ((b - a) / 2) : ℂ) - C (Complex.exp (-((a + b) / 2 : ℝ) * I)) * T 1 -
    C (Complex.exp (((a + b) / 2 : ℝ) * I)) * T (-1)

/-- The values of a chord on the circle. -/
theorem ev_chord (x a b : ℝ) :
    ev x (chord a b) = ((4 * Real.sin ((x - a) / 2) * Real.sin ((x - b) / 2) : ℝ) : ℂ) := by
  simp only [chord, map_sub, map_mul, ev_C, ev_T, ← Complex.exp_add]
  have e : Complex.exp (-(((a + b) / 2 : ℝ) : ℂ) * I + ((((1 : ℤ) : ℝ) * x : ℝ) : ℂ) * I) +
      Complex.exp ((((a + b) / 2 : ℝ) : ℂ) * I + ((((-1 : ℤ) : ℝ) * x : ℝ) : ℂ) * I) =
      ((2 * Real.cos (x - (a + b) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul 2, Complex.ofReal_cos, Complex.cos]
    push_cast
    ring_nf
  have h := Real.cos_sub_cos ((b - a) / 2) (x - (a + b) / 2)
  rw [show ((b - a) / 2 + (x - (a + b) / 2)) / 2 = (x - a) / 2 by ring,
    show ((b - a) / 2 - (x - (a + b) / 2)) / 2 = -((x - b) / 2) by ring, Real.sin_neg] at h
  calc (2 * (Real.cos ((b - a) / 2) : ℂ)) - _ - _ = _ - (_ + _) := (sub_sub _ _ _)
    _ = ((2 * Real.cos ((b - a) / 2) - 2 * Real.cos (x - (a + b) / 2) : ℝ) : ℂ) := by
      rw [e]
      push_cast
      ring
    _ = _ := congrArg Complex.ofReal (by linarith)

/-- Chords are self-conjugate. -/
theorem isSelfConj_chord (a b : ℝ) : IsSelfConj (chord a b) :=
  eq_of_ev fun x => by rw [ev, eval_conjugate, ← ev, ev_chord, Complex.conj_ofReal]

/-- A chord is not zero. -/
theorem chord_ne_zero (a b : ℝ) : chord a b ≠ 0 := by
  intro h
  have hx : ∀ x, Real.sin ((x - a) / 2) * Real.sin ((x - b) / 2) = 0 := fun x => by
    have h' := congrArg (ev x) h
    rw [ev_chord, map_zero, Complex.ofReal_eq_zero, mul_assoc] at h'
    simpa using h'
  have h1 := hx (a + Real.pi)
  rw [show (a + Real.pi - a) / 2 = Real.pi / 2 by ring, Real.sin_pi_div_two, one_mul] at h1
  have h2 := hx (a + Real.pi / 2)
  rw [show (a + Real.pi / 2 - b) / 2 = (a + Real.pi - b) / 2 - Real.pi / 4 by ring, Real.sin_sub,
    h1, zero_mul, zero_sub, mul_neg, neg_eq_zero,
    show (a + Real.pi / 2 - a) / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four] at h2
  have hc := Real.sin_sq_add_cos_sq ((a + Real.pi - b) / 2)
  rw [h1] at hc
  rcases mul_eq_zero.1 h2 with h3 | h3
  · norm_num at h3
  rcases mul_eq_zero.1 h3 with h4 | h4
  · rw [h4] at hc; norm_num at hc
  · norm_num at h4

/-- The order of the two angles of a chord does not matter. -/
theorem chord_comm (a b : ℝ) : chord a b = chord b a :=
  eq_of_ev fun x => by rw [ev_chord, ev_chord]; push_cast; ring

/-- A chord with coinciding angles is a square norm. -/
theorem chord_self (a : ℝ) : chord a a = sqNorm (T 1 - C (Complex.exp (a * I))) := by
  refine eq_of_ev fun x => ?_
  rw [ev_chord, ev_sqNorm, map_sub, ev_T, ev_C, Complex.ofReal_inj, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Int.cast_one, one_mul]
  have h := Real.sin_sq_eq_half_sub ((x - a) / 2)
  rw [show 2 * ((x - a) / 2) = x - a by ring, Real.cos_sub] at h
  nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq a]

/-- Two chords with a common angle. -/
theorem chord_mul_chord (a b c : ℝ) : chord a c * chord c b = chord a b * chord c c :=
  eq_of_ev fun x => by simp only [map_mul, ev_chord]; push_cast; ring

/-- The involution read at the point `1 / z̄`. -/
theorem evalUnit_conjugate (u : ℂˣ) (f : ℂ[T;T⁻¹]) :
    Knot.CassonGordon.evalUnit u (conjugate f) =
      conj (Knot.CassonGordon.evalUnit (Units.map (starRingEnd ℂ : ℂ →* ℂ) u)⁻¹ f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [conjugate_add, map_add, map_add, map_add, hp, hq]
  | C_mul_T n c =>
    rw [conjugate_mul, conjugate_C, conjugate_T, map_mul, map_mul,
      Knot.CassonGordon.evalUnit_C, Knot.CassonGordon.evalUnit_C, Knot.CassonGordon.evalUnit,
      LaurentPolynomial.eval₂_T, Knot.CassonGordon.evalUnit, LaurentPolynomial.eval₂_T,
      map_mul, inv_zpow', Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
      Units.coe_map, map_zpow₀]
    simp

/-- A self-conjugate polynomial of positive degree splits off the square norm of `t - z` or a
chord. -/
theorem exists_factor {N : ℕ} {f : ℂ[T;T⁻¹]} (hf : IsSelfConj f) (hf0 : f ≠ 0)
    {p : Polynomial ℂ} (hp : p.natDegree ≤ 2 * (N + 1))
    (hpf : p.toLaurent = f * T ((N + 1 : ℕ) : ℤ)) :
    ∃ (e g : ℂ[T;T⁻¹]) (q : Polynomial ℂ), f = e * g ∧
      ((∃ z : ℂ, e = sqNorm (T 1 - C z)) ∨ (∃ a ∈ Set.Ioc (-Real.pi) Real.pi,
        ∃ b ∈ Set.Ioc (-Real.pi) Real.pi, e = chord a b) ∨ e = 1) ∧
      q.natDegree ≤ 2 * N ∧ q.toLaurent = g * T (N : ℤ) := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, (isUnit_T _).mul_left_eq_zero] at hpf
    exact hf0 hpf
  have key : ∀ (z w : ℂ) (p' : Polynomial ℂ) (c : ℂ) (e : ℂ[T;T⁻¹]),
      p = (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C w) * p' →
      (T 1 - C z) * (T 1 - C w) = e * (C c * T 1) →
      ∃ (g : ℂ[T;T⁻¹]) (q : Polynomial ℂ), f = e * g ∧ q.natDegree ≤ 2 * N ∧
        q.toLaurent = g * T (N : ℤ) := by
    intro z w p' c e hpp he
    refine ⟨C c * p'.toLaurent * T (-(N : ℤ)), Polynomial.C c * p', ?_, ?_, ?_⟩
    · refine (isUnit_T ((N + 1 : ℕ) : ℤ)).mul_left_injective ?_
      simp only
      rw [← hpf, hpp, map_mul, map_mul, map_sub, map_sub, Polynomial.toLaurent_X,
        Polynomial.toLaurent_C, Polynomial.toLaurent_C, he]
      have : (T (-(N : ℤ)) : ℂ[T;T⁻¹]) * T ((N + 1 : ℕ) : ℤ) = T 1 := by
        rw [← T_add]; congr 1; push_cast; ring
      calc e * (C c * T 1) * p'.toLaurent
          = e * (C c * p'.toLaurent) * (T (-(N : ℤ)) * T ((N + 1 : ℕ) : ℤ)) := by
            rw [this]; ring
        _ = _ := by ring
    · have hp' : p' ≠ 0 := fun h => hp0 (by rw [hpp, h, mul_zero])
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [hpp, Polynomial.natDegree_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)) hp', Polynomial.natDegree_mul
        (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C] at hp
      omega
    · rw [map_mul, Polynomial.toLaurent_C, mul_assoc (C c * _), ← T_add, neg_add_cancel, T_zero,
        mul_one]
  -- the reflection `z ↦ 1 / z̄` keeps the roots off zero
  have hroot : ∀ z : ℂ, z ≠ 0 → p.IsRoot z → p.IsRoot (conj z)⁻¹ := by
    intro z hz h
    have h1 := Knot.CassonGordon.eval_of_toLaurent_eq hpf (Units.mk0 z hz)
    rw [show p.eval ((Units.mk0 z hz : ℂˣ) : ℂ) = 0 from h, eq_comm, mul_eq_zero,
      or_iff_left (pow_ne_zero _ (Units.ne_zero _))] at h1
    have h2 := evalUnit_conjugate (Units.mk0 z hz) f
    rw [hf, h1, eq_comm, map_eq_zero_iff _ (starRingEnd ℂ).injective] at h2
    have h3 := Knot.CassonGordon.eval_of_toLaurent_eq hpf
      (Units.map (starRingEnd ℂ : ℂ →* ℂ) (Units.mk0 z hz))⁻¹
    rw [h2, zero_mul, Units.val_inv_eq_inv_val, Units.coe_map] at h3
    exact h3
  have offCircle : ∀ z : ℂ, z ≠ 0 → z * conj z ≠ 1 → p.IsRoot z →
      ∃ (e g : ℂ[T;T⁻¹]) (q : Polynomial ℂ), f = e * g ∧
      ((∃ z : ℂ, e = sqNorm (T 1 - C z)) ∨ (∃ a ∈ Set.Ioc (-Real.pi) Real.pi,
        ∃ b ∈ Set.Ioc (-Real.pi) Real.pi, e = chord a b) ∨ e = 1) ∧
      q.natDegree ≤ 2 * N ∧ q.toLaurent = g * T (N : ℤ) := by
    intro z hz hz1 hzr
    have hcz : conj z ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).2 hz
    obtain ⟨p₁, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hzr
    have hw := hroot z hz hzr
    rw [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero, sub_eq_zero,
      or_iff_right (fun h => hz1 (by
        calc z * conj z = (conj z)⁻¹ * conj z := by rw [h]
          _ = 1 := inv_mul_cancel₀ hcz))] at hw
    obtain ⟨p₂, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hw
    obtain ⟨g, q, h⟩ := key z (conj z)⁻¹ p₂ (-(conj z)⁻¹) (sqNorm (T 1 - C z))
      (mul_assoc _ _ _).symm (by
        rw [sqNorm, conjugate_sub, conjugate_T, conjugate_C, mul_assoc]
        congr 1
        have hT : (T (-1) : ℂ[T;T⁻¹]) * T 1 = 1 := by
          rw [← T_add, neg_add_cancel, T_zero]
        have hC : C (conj z) * C (conj z)⁻¹ = (1 : ℂ[T;T⁻¹]) := by
          rw [← map_mul, mul_inv_cancel₀ hcz, map_one]
        rw [map_neg]
        linear_combination (C (conj z)⁻¹ * hT) - (T 1 * hC))
    exact ⟨_, g, q, h.1, Or.inl ⟨z, rfl⟩, h.2⟩
  have hshift : ∀ j : ℕ, p.coeff j = f.coeff ((j : ℤ) - ((N + 1 : ℕ) : ℤ)) := fun j => by
    have h1 : p.toLaurent.coeff (j : ℤ) = p.coeff j := by
      rw [coeff_toLaurent]
      exact Finsupp.mapDomain_apply Nat.castEmbedding.injective _ _
    rw [← h1, hpf, T, AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul ((j : ℤ) - ((N + 1 : ℕ) : ℤ))
      (fun m _ => by omega), mul_one]
  have hsym : ∀ j k : ℕ, j + k = 2 * (N + 1) → p.coeff j = conj (p.coeff k) := fun j k hjk => by
    conv_lhs => rw [hshift, ← show conjugate f = f from hf]
    rw [hshift, conjugate, invert_apply, AddMonoidAlgebra.coeff_mapRingHom]
    congr 2
    omega
  by_cases htop : p.coeff 0 = 0
  · -- the degree is in fact lower
    obtain ⟨q, rfl⟩ : Polynomial.X ∣ p := Polynomial.X_dvd_iff.2 htop
    have hqf : q.toLaurent = f * T (N : ℤ) := by
      refine (isUnit_T 1).mul_left_injective ?_
      simp only
      rw [mul_assoc, ← T_add, show ((N : ℤ) + 1) = ((N + 1 : ℕ) : ℤ) by push_cast; ring, ← hpf,
        map_mul, Polynomial.toLaurent_X, mul_comm]
    refine ⟨1, f, q, (one_mul f).symm, Or.inr (Or.inr rfl),
      Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_, hqf⟩
    rw [← Polynomial.coeff_X_mul]
    rcases eq_or_lt_of_le (show 2 * N + 1 ≤ j by omega) with rfl | h
    · rw [hsym (2 * N + 1 + 1) 0 (by omega), htop, map_zero]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · have hdeg : p.natDegree = 2 * (N + 1) := le_antisymm hp
      (Polynomial.le_natDegree_of_ne_zero fun h => htop (by
        rw [hsym 0 (2 * (N + 1)) (by omega), h, map_zero]))
    have hne : ∀ z, p.IsRoot z → z ≠ 0 := by
      rintro z h rfl
      exact htop (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact h)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p (by
      rw [Polynomial.degree_eq_natDegree hp0, hdeg]
      exact_mod_cast (by omega : 2 * (N + 1) ≠ 0))
    by_cases hz1 : z * conj z = 1
    swap
    · exact offCircle z (hne z hz) hz1 hz
    obtain ⟨p₁, hp₁⟩ := Polynomial.dvd_iff_isRoot.2 hz
    have hp₁0 : p₁ ≠ 0 := fun h => hp0 (by rw [hp₁, h, mul_zero])
    have hd₁ : p₁.degree ≠ 0 := by
      rw [hp₁, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hp₁0,
        Polynomial.natDegree_X_sub_C] at hdeg
      rw [Polynomial.degree_eq_natDegree hp₁0]
      exact_mod_cast (by omega : p₁.natDegree ≠ 0)
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_root p₁ hd₁
    have hwp : p.IsRoot w := by rw [hp₁, Polynomial.IsRoot, Polynomial.eval_mul, hw, mul_zero]
    by_cases hw1 : w * conj w = 1
    swap
    · exact offCircle w (hne w hwp) hw1 hwp
    obtain ⟨p₂, hp₂⟩ := Polynomial.dvd_iff_isRoot.2 hw
    have hexp : ∀ u : ℂ, u * conj u = 1 → u = Complex.exp ((arg u : ℝ) * I) := fun u hu => by
      have hn : ‖u‖ = 1 := by
        rw [Complex.mul_conj] at hu
        have h1 : Complex.normSq u = 1 := by exact_mod_cast hu
        rw [Complex.normSq_eq_norm_sq] at h1
        nlinarith [norm_nonneg u, h1]
      simpa [hn] using (Complex.norm_mul_exp_arg_mul_I u).symm
    obtain ⟨g, q, h⟩ := key z w p₂ (-Complex.exp (((arg z + arg w) / 2 : ℝ) * I))
      (chord (arg z) (arg w)) (by rw [hp₁, hp₂, mul_assoc]) (by
        refine eq_of_ev fun x => ?_
        simp only [chord, map_mul, map_sub, ev_C, ev_T]
        conv_lhs => rw [hexp z hz1, hexp w hw1]
        rw [Complex.ofReal_cos, Complex.cos]
        simp only [sub_mul, mul_sub, mul_neg, neg_mul, mul_add, mul_div_assoc',
          ← Complex.exp_add, two_mul]
        push_cast
        ring_nf
        simp only [← Complex.exp_add]
        ring_nf)
    exact ⟨_, g, q, h.1, Or.inr (Or.inl ⟨_, ⟨neg_pi_lt_arg z, arg_le_pi z⟩, _,
      ⟨neg_pi_lt_arg w, arg_le_pi w⟩, rfl⟩), h.2⟩

/-- **Factorisation into chords.**  A nonzero self-conjugate polynomial is a real constant times
a square norm times chords with angles in `(-π, π]`. -/
theorem exists_eq_prod_chord {f : ℂ[T;T⁻¹]} (hf : IsSelfConj f) (hf0 : f ≠ 0) :
    ∃ (c : ℝ) (g : ℂ[T;T⁻¹]) (l : List (ℝ × ℝ)), c ≠ 0 ∧ g ≠ 0 ∧
      (∀ p ∈ l, p.1 ∈ Set.Ioc (-Real.pi) Real.pi ∧ p.2 ∈ Set.Ioc (-Real.pi) Real.pi) ∧
      f = C (c : ℂ) * sqNorm g * (l.map fun p => chord p.1 p.2).prod := by
  obtain ⟨N, p, hp, hpf⟩ : ∃ (N : ℕ) (p : Polynomial ℂ),
      p.natDegree ≤ 2 * N ∧ p.toLaurent = f * T (N : ℤ) := by
    obtain ⟨n, p, hpf⟩ := f.exists_T_pow
    refine ⟨n + p.natDegree, p * Polynomial.X ^ p.natDegree, ?_, ?_⟩
    · refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_X_pow]
      omega
    · rw [map_mul, Polynomial.toLaurent_X_pow, hpf, mul_assoc, ← T_add, Nat.cast_add]
  induction N generalizing f p with
  | zero =>
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.1 (Nat.le_zero.1 (by omega : p.natDegree ≤ 0))
    rw [Polynomial.toLaurent_C, Nat.cast_zero, T_zero, mul_one] at hpf
    subst hpf
    have hc : (c.re : ℂ) = c := by
      refine Complex.conj_eq_iff_re.1 ?_
      have h := congrArg (ev 0) (show conjugate (C c) = C c from hf)
      rwa [conjugate_C, ev_C, ev_C] at h
    refine ⟨c.re, 1, [], fun h => hf0 (by rw [← hc, h]; simp), one_ne_zero, by simp, ?_⟩
    rw [sqNorm_one, hc]
    simp
  | succ N ih =>
    obtain ⟨e, g, q, rfl, he, hq, hqg⟩ := exists_factor hf hf0 hp hpf
    obtain ⟨he0, hg0⟩ := mul_ne_zero_iff.1 hf0
    have hes : IsSelfConj e := by
      rcases he with ⟨z, rfl⟩ | ⟨a, -, b, -, rfl⟩ | rfl
      exacts [isSelfConj_sqNorm _, isSelfConj_chord _ _, isSelfConj_one]
    have hg : IsSelfConj g := by
      have h := hf
      rw [IsSelfConj, conjugate_mul, hes] at h
      exact mul_left_cancel₀ he0 h
    obtain ⟨c, g', l, hc, hg', hl, rfl⟩ := ih hg hg0 q hq hqg
    rcases he with ⟨z, rfl⟩ | ⟨a, ha, b, hb, rfl⟩ | rfl
    · refine ⟨c, (T 1 - C z) * g', l, hc, mul_ne_zero ?_ hg', hl, ?_⟩
      · exact (mul_ne_zero_iff.1 he0).1
      · rw [sqNorm_mul]; ring
    · refine ⟨c, g', (a, b) :: l, hc, hg', ?_, ?_⟩
      · exact List.forall_mem_cons.2 ⟨⟨ha, hb⟩, hl⟩
      · rw [List.map_cons, List.prod_cons]; ring
    · exact ⟨c, g', l, hc, hg', hl, one_mul _⟩

/-- **Two arcs with disjoint interiors.**  A positive combination of the chords of the arcs
`[a, b]` and `[c, d]` is the square norm of a nonzero polynomial. -/
theorem exists_combination_eq_sqNorm {a b c d : ℝ} (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (hda : d < a + 2 * Real.pi) :
    ∃ (u v : ℝ) (g : ℂ[T;T⁻¹]), 0 < u ∧ 0 < v ∧ g ≠ 0 ∧
      C (u : ℂ) * chord a b + C (v : ℂ) * chord c d = sqNorm g := by
  set h₁ := (b - a) / 2 with hh₁
  set h₂ := (d - c) / 2 with hh₂
  set m₁ := (a + b) / 2 with hm₁
  set m₂ := (c + d) / 2 with hm₂
  have hpi := Real.pi_pos
  have hs₁ : 0 < Real.sin h₁ :=
    Real.sin_pos_of_pos_of_lt_pi (by rw [hh₁]; linarith) (by rw [hh₁]; linarith)
  have hs₂ : 0 < Real.sin h₂ :=
    Real.sin_pos_of_pos_of_lt_pi (by rw [hh₂]; linarith) (by rw [hh₂]; linarith)
  set s := Real.sin (h₁ + h₂) with hs
  have hs0 : 0 < s :=
    Real.sin_pos_of_pos_of_lt_pi (by rw [hh₁, hh₂]; linarith) (by rw [hh₁, hh₂]; linarith)
  set P := Real.sin h₂ * Real.cos m₁ + Real.sin h₁ * Real.cos m₂ with hP
  set Q := Real.sin h₂ * Real.sin m₁ + Real.sin h₁ * Real.sin m₂ with hQ
  have hcos : Real.cos (m₂ - m₁) ≤ Real.cos (h₁ + h₂) := by
    rcases le_total (m₂ - m₁) Real.pi with h | h
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by rw [hh₁, hh₂]; linarith) h
        (by rw [hh₁, hh₂, hm₁, hm₂]; linarith)
    · rw [← Real.cos_two_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by rw [hh₁, hh₂]; linarith) (by linarith)
        (by rw [hh₁, hh₂, hm₁, hm₂]; linarith)
  have hPQ : P ^ 2 + Q ^ 2 ≤ s ^ 2 := by
    have e1 : P ^ 2 + Q ^ 2 = Real.sin h₂ ^ 2 + Real.sin h₁ ^ 2 +
        2 * Real.sin h₂ * Real.sin h₁ * Real.cos (m₂ - m₁) := by
      rw [hP, hQ, Real.cos_sub]
      linear_combination (Real.sin h₂ ^ 2) * Real.sin_sq_add_cos_sq m₁ +
        (Real.sin h₁ ^ 2) * Real.sin_sq_add_cos_sq m₂
    have e2 : s ^ 2 = Real.sin h₂ ^ 2 + Real.sin h₁ ^ 2 +
        2 * Real.sin h₂ * Real.sin h₁ * Real.cos (h₁ + h₂) := by
      rw [hs, Real.sin_add, Real.cos_add]
      linear_combination (Real.sin h₁ ^ 2) * Real.sin_sq_add_cos_sq h₂ +
        (Real.sin h₂ ^ 2) * Real.sin_sq_add_cos_sq h₁
    rw [e1, e2]
    nlinarith [mul_pos hs₁ hs₂]
  set r := Real.sqrt (s ^ 2 - (P ^ 2 + Q ^ 2)) with hr
  have hr2 : r ^ 2 = s ^ 2 - (P ^ 2 + Q ^ 2) := Real.sq_sqrt (by linarith)
  set α := Real.sqrt (s + r) with hα
  have hsr : 0 < s + r := by have := Real.sqrt_nonneg (s ^ 2 - (P ^ 2 + Q ^ 2)); linarith
  have hα2 : α ^ 2 = s + r := Real.sq_sqrt hsr.le
  have hα0 : α ≠ 0 := (Real.sqrt_pos.2 hsr).ne'
  set β : ℂ := -((P : ℂ) - Q * I) / α with hβ
  set g : ℂ[T;T⁻¹] := C (α : ℂ) + C β * T 1 with hg
  refine ⟨Real.sin h₂, Real.sin h₁, g, hs₂, hs₁, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun f : ℂ[T;T⁻¹] => f.coeff 0) h0
    simp [hg, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single] at h1
    exact hα0 h1
  · refine eq_of_ev fun x => ?_
    have hch : ∀ a b : ℝ, ev x (chord a b) =
        ((2 * Real.cos ((b - a) / 2) - 2 * (Real.cos x * Real.cos ((a + b) / 2) +
          Real.sin x * Real.sin ((a + b) / 2)) : ℝ) : ℂ) := by
      intro a b
      rw [ev_chord, ← Real.cos_sub, ← mul_sub, Real.cos_sub_cos,
        show ((b - a) / 2 + (x - (a + b) / 2)) / 2 = (x - a) / 2 by ring,
        show ((b - a) / 2 - (x - (a + b) / 2)) / 2 = -((x - b) / 2) by ring, Real.sin_neg]
      congr 1
      ring
    rw [map_add, map_mul, map_mul, ev_C, ev_C, hch, hch, ev_sqNorm, hg, map_add, map_mul, ev_C,
      ev_C, ev_T, ← hh₁, ← hh₂, ← hm₁, ← hm₂, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, Complex.ofReal_inj, Complex.normSq_apply, hβ]
    simp only [Int.cast_one, one_mul, neg_div, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.div_ofReal_re,
      Complex.div_ofReal_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_sub, zero_add]
    have e : s = Real.sin h₂ * Real.cos h₁ + Real.sin h₁ * Real.cos h₂ := by
      rw [hs, Real.sin_add]; ring
    field_simp
    rw [hP, hQ] at hr2 ⊢
    linear_combination (-1 : ℝ) * hr2 + (-2 * r - (α ^ 2 - (s + r))) * hα2 - (2 * α ^ 2) * e -
      ((Real.sin h₂ * Real.cos m₁ + Real.sin h₁ * Real.cos m₂) ^ 2 +
        (Real.sin h₂ * Real.sin m₁ + Real.sin h₁ * Real.sin m₂) ^ 2) * Real.sin_sq_add_cos_sq x

end FarTopology.CG.WittCircle
