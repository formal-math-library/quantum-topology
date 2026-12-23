import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.SaddleValue
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Volume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.Acute

/-!
# The volume of the three tetrahedra for the knot `5₂`

Each of the three tetrahedra has dihedral angles `a`, `2 a`, `π - 3 a` with `a = -arg q`. So the
glued space has three times the sum of the Lobachevsky functions of these angles as hyperbolic
volume, which at a saddle of the potential of `5₂` is `2π` times the real part of the potential.

## Main results

* `Canon.FiveTwo.hasHyperbolicVolume_gluing`
* `Canon.FiveTwo.IsSaddle.hasHyperbolicVolume_gluing`
-/

noncomputable section

open Real

namespace Canon.FiveTwo

open UpperHalfSpace3 IdealTetrahedron

variable {q : ℂ}

/-- A signed power with small argument has positive real part. -/
theorem re_shape_pos (hq : IsShape q) {p : ℤ × ℤ} (hp : p ∈ shapes)
    (h : |((shapeArg p).1 : ℝ) * (-q.arg) + (shapeArg p).2 * π| < π / 2) :
    0 < ((p.2 : ℂ) * q ^ p.1).re := by
  obtain ⟨e, -, hne⟩ := arg_shape hq hp
  rw [← e] at h
  refine (Complex.abs_arg_lt_pi_div_two_iff.1 h).resolve_right fun h0 => hne ?_
  rw [h0, Complex.arg_zero]

/-- The measure of each tetrahedron. -/
theorem hyperbolicMeasure_cell_tileVertex (hq : IsShape q) (i : Fin 3) :
    hyperbolicMeasure (cell (tileVertex q i)) = ENNReal.ofReal (lobachevsky (-q.arg) +
      lobachevsky (2 * -q.arg) + lobachevsky (π - 3 * -q.arg)) := by
  obtain ⟨h1, h2⟩ := hq.arg_mem
  have hπ := pi_pos
  have h := hq.cube
  have h0 := hq.ne_zero
  -- each flag below presents the shape as `-q ^ 3` or `q ^ (-2)`
  set σ : Equiv.Perm (Fin 4) := if i = 1 then 1 else Equiv.swap 2 3 with hσ
  have hp : (crossExp (i, σ), crossSign (i, σ)) = if i = 1 then (-2, 1) else (3, -1) := by
    rw [hσ]
    revert i
    decide +kernel
  rw [← cell_comp_perm (tileVertex q i) σ]
  have hz := crossRatio_tileVertex hq (i, σ)
  simp only at hz
  have hv : IsIndependent (tileVertex q i ∘ σ) := by
    refine isIndependent_of_crossRatio ?_ ?_ ?_ ?_ fun h' => ?_
    iterate 4
      exact vecDet_ne_zero (independent_tileVertex hq i) (σ.injective.ne (by decide))
    have := imSign_mul_im_pos hq (crossExp_mem (i, σ))
    rw [← crossRatio_tileVertex hq (i, σ)] at this
    simp [Function.comp] at h'
    simp [h'] at this
  have e1 : 1 - q ^ 2 = ((-1 : ℤ) : ℂ) * q ^ (3 : ℤ) := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
    push_cast
    linear_combination h
  have mem : ((2, 1) : ℤ × ℤ) ∈ shapes ∧ ((-1, 1) : ℤ × ℤ) ∈ shapes ∧
      ((1, 1) : ℤ × ℤ) ∈ shapes ∧ ((-2, 1) : ℤ × ℤ) ∈ shapes ∧ ((3, -1) : ℤ × ℤ) ∈ shapes := by
    decide +kernel
  obtain ⟨m2, m1', m1, m2', m3⟩ := mem
  have small : ∀ x : ℝ, -(π / 2) < x → x < π / 2 → |x| < π / 2 := fun x a b => abs_lt.2 ⟨a, b⟩
  have r2 := re_shape_pos hq m2 (small _ (by norm_num [shapeArg]; linarith)
    (by norm_num [shapeArg]; linarith))
  have r1 := re_shape_pos hq m1 (small _ (by norm_num [shapeArg]; linarith)
    (by norm_num [shapeArg]; linarith))
  have r1' := re_shape_pos hq m1' (small _ (by norm_num [shapeArg]; linarith)
    (by norm_num [shapeArg]; linarith))
  have r2' := re_shape_pos hq m2' (small _ (by norm_num [shapeArg]; linarith)
    (by norm_num [shapeArg]; linarith))
  have r3 := re_shape_pos hq m3 (small _ (by norm_num [shapeArg]; linarith)
    (by norm_num [shapeArg]; linarith))
  have i3 : 0 < (1 - q ^ 2).im := by
    rw [e1]
    simpa [imSign] using imSign_mul_im_pos hq m3
  have i2' : 0 < (q ^ (-2 : ℤ)).im := by simpa [imSign] using imSign_mul_im_pos hq m2'
  have a1 : q⁻¹.arg = -q.arg := by rw [Complex.arg_inv, if_neg (by linarith)]
  have a2 : (q ^ (-2 : ℤ)).arg = 2 * -q.arg := by
    have e := (arg_shape hq m2').1
    rw [Int.cast_one, one_mul] at e
    rw [e]
    norm_num [shapeArg]
  have a3 : (1 - q ^ 2).arg = π - 3 * -q.arg := by
    rw [e1, (arg_shape hq m3).1]
    norm_num [shapeArg]
    ring
  simp only [Int.cast_one, one_mul, zpow_one, zpow_neg_one] at r1 r1' r2 r2'
  rw [← e1] at r3
  obtain hi | hi := eq_or_ne i 1
  · rw [if_pos hi, Prod.mk.injEq] at hp
    rw [hp.1, hp.2, Int.cast_one, one_mul] at hz
    set z := q ^ (-2 : ℤ) with hzdef
    have hz1 : 1 - z = q := by
      rw [hzdef, zpow_neg]
      field_simp
      linear_combination -h
    have hinv : 1 - 1 / z = 1 - q ^ 2 := by
      rw [hzdef, zpow_neg, one_div, inv_inv]
      norm_cast
    have hre : z.re < 1 := by
      have : 0 < (1 - z).re := by rw [hz1]; exact r1
      simpa using this
    have hacute : z.re < Complex.normSq z := by
      have : 0 < (1 - 1 / z).re := by rw [hinv]; exact r3
      have hn : 0 < Complex.normSq z := Complex.normSq_pos.2 (zpow_ne_zero _ h0)
      simp [Complex.inv_re, div_lt_one hn] at this
      exact this
    rw [hyperbolicMeasure_cell_of_crossRatio hv hz i2' r2' hre hacute, hz1,
      one_div q, hinv, a1, a2, a3]
    congr 1
    ring_nf
  · rw [if_neg hi, Prod.mk.injEq] at hp
    rw [hp.1, hp.2, ← e1] at hz
    set z := 1 - q ^ 2 with hzdef
    have hz1 : 1 - z = q ^ 2 := by rw [hzdef]; ring
    have hinv : 1 - 1 / z = q⁻¹ := by
      rw [show z = -q ^ 3 by rw [hzdef]; linear_combination h]
      field_simp
      linear_combination h
    have hre : z.re < 1 := by
      have : 0 < (1 - z).re := by rw [hz1]; exact_mod_cast r2
      simpa using this
    have hzne : z ≠ 0 := fun h' => by simp [h'] at r3
    have hacute : z.re < Complex.normSq z := by
      have : 0 < (1 - 1 / z).re := by rw [hinv]; exact r1'
      have hn : 0 < Complex.normSq z := Complex.normSq_pos.2 hzne
      simp [Complex.inv_re, div_lt_one hn] at this
      exact this
    have hz2 : 1 / (1 - z) = q ^ (-2 : ℤ) := by
      rw [hz1, zpow_neg, one_div]
      norm_cast
    rw [hyperbolicMeasure_cell_of_crossRatio hv hz i3 r3 hre hacute, hz2, hinv, a1, a2, a3]
    congr 1
    ring_nf

/-- The three glued tetrahedra have three times the volume of one as hyperbolic volume. -/
theorem hasHyperbolicVolume_gluing (hq : IsShape q) :
    HasHyperbolicVolume (Quot (gluing q).Glue)
      (3 * (lobachevsky (-q.arg) + lobachevsky (2 * -q.arg) + lobachevsky (π - 3 * -q.arg))) := by
  obtain ⟨h1, h2⟩ := hq.arg_mem
  have hπ := pi_pos
  have hv := add_nonneg (add_nonneg
    (lobachevsky_pos (θ := -q.arg) (by linarith) (by linarith)).le
    (lobachevsky_pos (θ := 2 * -q.arg) (by linarith) (by linarith)).le)
    (lobachevsky_pos (θ := π - 3 * -q.arg) (by linarith) (by linarith)).le
  simpa [mul_add] using IdealGluing.hasHyperbolicVolume (isMatched_gluing hq) (isGauge_gluing hq)
    (fun _ => hv) (hyperbolicMeasure_cell_tileVertex hq)

variable {t₀ u₀ : ℂ}

/-- At a saddle `q = exp (-π i t)` is a shape. -/
theorem IsSaddle.isShape (h : IsSaddle t₀ u₀) :
    IsShape (Complex.exp (-(π * Complex.I * t₀))) ∧
      (Complex.exp (-(π * Complex.I * t₀))).arg = -(π * t₀.re) := by
  obtain ⟨ht, ht'⟩ := h.re_fst
  have hπ := pi_pos
  have harg : (Complex.exp (-(π * Complex.I * t₀))).arg = -(π * t₀.re) := by
    rw [Complex.arg_exp, (toIocMod_eq_self _).2 (by simp; constructor <;> nlinarith)]
    simp
  refine ⟨⟨?_, ?_⟩, harg⟩
  · have hc := h.cube_root
    rw [Complex.exp_neg]
    have := Complex.exp_ne_zero (π * Complex.I * t₀)
    field_simp
    linear_combination hc
  · rw [harg]
    constructor <;> nlinarith

/-- At a saddle the glued tetrahedra have `2π` times the real part of the potential as hyperbolic
volume. -/
theorem IsSaddle.hasHyperbolicVolume_gluing (h : IsSaddle t₀ u₀) :
    HasHyperbolicVolume (Quot (gluing (Complex.exp (-(π * Complex.I * t₀)))).Glue)
      (2 * π * (potential t₀ u₀).re) := by
  obtain ⟨hq, harg⟩ := h.isShape
  have e := FiveTwo.hasHyperbolicVolume_gluing hq
  rw [harg, neg_neg] at e
  rwa [h.two_pi_mul_re_potential]

end Canon.FiveTwo

end
