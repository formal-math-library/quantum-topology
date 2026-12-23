import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.BlochWigner
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.SignedStraightVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.Symmetry

/-!
# The signed volume of four ideal points

The signed straight volume of the null forms of four vectors is the Bloch–Wigner function of their
cross ratio, also where they are dependent. Off the right-angled shapes this is the measure of the
tetrahedron; the right-angled ones are reached by the relation among the faces of five points, so
the ideal volume of a chain is a sum of signed straight volumes.

## Main results

* `Canon.IdealTetrahedron.idealVolume_eq_straightVolume`
-/

noncomputable section

open MeasureTheory Matrix Set
open scoped MatrixGroups ComplexConjugate

namespace Canon.IdealTetrahedron

open Canon.UpperHalfSpace3

variable {v : Fin 4 → Fin 2 → ℂ} {z w : ℂ}

/-- The coordinates of the null form of a vector. -/
abbrev idealForm (v : Fin 2 → ℂ) : Fin 4 → ℝ := formCoords (nullForm v)

theorem idealForm_apply (v : Fin 2 → ℂ) : idealForm v =
    ![Complex.normSq (v 0), Complex.normSq (v 1), (v 0 * conj (v 1)).re,
      (v 0 * conj (v 1)).im] := by
  funext k
  fin_cases k <;> simp [idealForm, formCoords, nullForm_apply, Complex.normSq_apply]

theorem idealForm_smul (c : ℂ) (v : Fin 2 → ℂ) :
    idealForm (c • v) = Complex.normSq c • idealForm v := by
  funext k
  fin_cases k <;> simp [idealForm, formCoords, nullForm_apply, Complex.normSq_apply] <;> ring

theorem congrMatrix_mulVec_idealForm (g : SL(2, ℂ)) (v : Fin 2 → ℂ) :
    congrMatrix g *ᵥ idealForm v = idealForm ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) := by
  rw [congrMatrix_mulVec, idealForm, idealForm, coordForm_formCoords, nullForm_mulVec]
  ext a b
  simp [nullForm_apply, mul_comm]

theorem isConeForm_idealForm {v : Fin 2 → ℂ} (hv : v ≠ 0) : IsConeForm (idealForm v) := by
  rw [idealForm_apply]
  refine ⟨Complex.normSq_nonneg _, Complex.normSq_nonneg _, ?_, ?_⟩
  · have h := Complex.normSq_apply (v 0 * conj (v 1))
    rw [map_mul, Complex.normSq_conj] at h
    simp only [Matrix.cons_val]
    nlinarith
  · have : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext fun k => by fin_cases k <;> simp [h.1, h.2])
    simp only [formTrace, LinearMap.add_apply, LinearMap.proj_apply, Matrix.cons_val]
    rcases this with h | h <;>
      linarith [Complex.normSq_pos.2 h, Complex.normSq_nonneg (v 0), Complex.normSq_nonneg (v 1)]

/-- The vectors of `∞`, `0`, `1` and `z`. -/
def standardVertices (z : ℂ) : Fin 4 → Fin 2 → ℂ := ![![1, 0], ![0, 1], ![1, 1], ![z, 1]]

/-- The signed volume of the ideal tetrahedron on `∞`, `0`, `1`, `z`. -/
def shapeVolume (z : ℂ) : ℝ := straightVolume fun k => idealForm (standardVertices z k)

/-- The signed volume of four vectors only depends on their cross ratio. -/
theorem straightVolume_idealForm (h01 : vecDet (v 0) (v 1) ≠ 0) (h02 : vecDet (v 0) (v 2) ≠ 0)
    (h12 : vecDet (v 1) (v 2) ≠ 0) (h03 : vecDet (v 0) (v 3) ≠ 0) :
    straightVolume (fun k => idealForm (v k)) =
      shapeVolume (crossRatio (v 0) (v 1) (v 2) (v 3)) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq
    (vecDet (v 0) (v 1) * vecDet (v 0) (v 2) * vecDet (v 1) (v 2)) two_pos
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    !![-(v 1 1) * vecDet (v 0) (v 2), v 1 0 * vecDet (v 0) (v 2);
      -(v 0 1) * vecDet (v 1) (v 2), v 0 0 * vecDet (v 1) (v 2)] with hM
  have hMv : ∀ x, M *ᵥ x = ![vecDet (v 0) (v 2) * vecDet (v 1) x,
      vecDet (v 1) (v 2) * vecDet (v 0) x] := fun x => by
    funext a
    fin_cases a <;> simp [hM, vecDet, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hdet : M.det = -(r ^ 2) := by
    rw [hr, hM, det_fin_two]
    simp [vecDet]
    ring
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp [h01, h02, h12] at hr
  set s : ℂ := Complex.I * r⁻¹ with hs
  have hs0 : s ≠ 0 := mul_ne_zero Complex.I_ne_zero (inv_ne_zero hr0)
  have hg : (s • M).det = 1 := by
    rw [det_smul, Fintype.card_fin, hdet, hs, mul_pow, Complex.I_sq]
    field_simp
  set g : SL(2, ℂ) := ⟨s • M, hg⟩
  have hz : vecDet (v 0) (v 2) * vecDet (v 1) (v 3) =
      vecDet (v 1) (v 2) * (vecDet (v 0) (v 3) * crossRatio (v 0) (v 1) (v 2) (v 3)) := by
    rw [crossRatio]
    field_simp
  set e : Fin 4 → ℂ := ![-(s * vecDet (v 0) (v 2) * vecDet (v 0) (v 1)),
    s * vecDet (v 1) (v 2) * vecDet (v 0) (v 1),
    s * vecDet (v 0) (v 2) * vecDet (v 1) (v 2),
    s * vecDet (v 1) (v 2) * vecDet (v 0) (v 3)] with he
  have hvert : ∀ k, (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v k =
      e k • standardVertices (crossRatio (v 0) (v 1) (v 2) (v 3)) k := fun k => by
    have hneg : vecDet (v 1) (v 0) = -vecDet (v 0) (v 1) := by simp [vecDet]; ring
    show (s • M) *ᵥ v k = _
    rw [smul_mulVec, hMv]
    funext a
    fin_cases k <;> fin_cases a <;> simp [he, standardVertices, hneg] <;>
      first | ring1 | linear_combination s * hz
  have he0 : ∀ k, 0 < Complex.normSq (e k) := fun k => Complex.normSq_pos.2 <| by
    fin_cases k <;> simp [he, hs0, h01, h02, h03, h12]
  rw [shapeVolume, ← straightVolume_congr g fun k => idealForm (v k)]
  refine Eq.trans (congrArg straightVolume (funext fun k => ?_)) (straightVolume_smul he0)
  rw [congrMatrix_mulVec_idealForm, hvert, idealForm_smul]

/-- The determinant of the forms of `∞`, `0`, `1`, `z` is the height of `z`. -/
theorem det_standardVertices (z : ℂ) :
    (Matrix.of fun k => idealForm (standardVertices z k)).det = z.im := by
  have h := det_nullForms_infinity 0 1 z
  rw [show (fun k => idealForm (standardVertices z k)) =
      ![(![1, 0, 0, 0] : Fin 4 → ℝ), formCoords (nullForm ![0, 1]),
        formCoords (nullForm ![1, 1]), formCoords (nullForm ![z, 1])] from funext fun k => by
    fin_cases k <;> simp [standardVertices, idealForm_apply]]
  simpa using h

/-- A real shape has no volume. -/
theorem shapeVolume_eq_zero (hz : z.im = 0) : shapeVolume z = 0 := by
  have h : (Matrix.of fun k => idealForm (standardVertices z k)).det = 0 := by
    rw [det_standardVertices, hz]
  simp [shapeVolume, straightVolume, coneSign, h]

/-- Cyclically permuting `0`, `1`, `z` keeps the volume. -/
theorem shapeVolume_one_div (h1 : z ≠ 1) : shapeVolume (1 / (1 - z)) = shapeVolume z := by
  set σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3 with hσ
  have hs : (Equiv.Perm.sign σ : ℤ) = 1 := by
    simp [hσ]
  have h := straightVolume_comp_perm σ fun k => idealForm (standardVertices z k)
  rw [hs, Int.cast_one, one_mul] at h
  have hz : z - 1 ≠ 0 := sub_ne_zero.2 h1
  have e : crossRatio (standardVertices z (σ 0)) (standardVertices z (σ 1))
      (standardVertices z (σ 2)) (standardVertices z (σ 3)) = 1 / (1 - z) := by
    simp [hσ, Equiv.swap_apply_def, standardVertices, crossRatio, vecDet]
  rw [← e, ← straightVolume_idealForm (v := fun k => standardVertices z (σ k))]
  · exact h
  all_goals simp [hσ, Equiv.swap_apply_def, standardVertices, vecDet, h1.symm, sub_eq_zero]

/-- Conjugation reverses the volume. -/
theorem shapeVolume_conj (z : ℂ) : shapeVolume (conj z) = -shapeVolume z := by
  set w := fun k => idealForm (standardVertices z k)
  have he : (fun k => idealForm (standardVertices (conj z) k)) = fun k => flipLast (w k) :=
    funext fun k => by
      fin_cases k <;>
        simp [w, standardVertices, idealForm_apply, flipLast_apply]
  have hne : ∀ u : ℂ, ∀ k, standardVertices u k ≠ 0 := fun u k e => by
    have h0 := congrFun e 0
    have h1 := congrFun e 1
    fin_cases k <;> simp [standardVertices] at h0 h1
  have hw : ∀ k, IsConeForm (w k) := fun k => isConeForm_idealForm (hne z k)
  have hwc : ∀ k, IsConeForm (flipLast (w k)) := fun k => by
    rw [← congrFun he k]
    exact isConeForm_idealForm (hne _ k)
  have hd : (Matrix.of fun k => flipLast (w k)).det = -(Matrix.of w).det := by
    rw [← he, det_standardVertices, det_standardVertices, Complex.conj_im]
  rw [shapeVolume, he, shapeVolume, straightVolume_eq_det_mul hwc, straightVolume_eq_det_mul hw,
    formGram_flipLast, hd]
  ring

/-- The relation among the faces of `∞`, `0`, `1`, `z`, `w`. -/
theorem shapeVolume_five_term (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hw0 : w ≠ 0) :
    shapeVolume z - shapeVolume w + shapeVolume (w / z) - shapeVolume ((1 - w) / (1 - z)) +
      shapeVolume (z * (1 - w) / (w * (1 - z))) = 0 := by
  set p : Fin 5 → Fin 2 → ℂ := ![![1, 0], ![0, 1], ![1, 1], ![z, 1], ![w, 1]] with hp
  have h := sum_straightVolume_succAbove (w := fun l => idealForm (p l)) fun l =>
    isConeForm_idealForm fun e => by
      have h0 := congrFun e 0
      have h1 := congrFun e 1
      fin_cases l <;> simp [hp] at h0 h1
  have key : ∀ i : Fin 5, straightVolume ((fun l => idealForm (p l)) ∘ i.succAbove) =
      shapeVolume (crossRatio (p (i.succAbove 0)) (p (i.succAbove 1)) (p (i.succAbove 2))
        (p (i.succAbove 3))) := fun i => by
    refine straightVolume_idealForm (v := p ∘ i.succAbove) ?_ ?_ ?_ ?_ <;>
      fin_cases i <;>
      simp [hp, Fin.succAbove, vecDet, sub_eq_zero, hz0, hw0, hz1.symm]
  simp only [Fin.sum_univ_five, key] at h
  simp [hp, Fin.succAbove, crossRatio, vecDet] at h
  ring_nf at h ⊢
  linarith

/-- The Bloch–Wigner function is odd under conjugation. -/
theorem blochWigner_conj (z : ℂ) : blochWigner (conj z) = -blochWigner z := by
  have l0 : lobachevsky 0 = 0 := by
    have h := lobachevsky_neg 0
    rw [neg_zero] at h
    linarith
  by_cases h : z = 0 ∨ z = 1
  · rcases h with rfl | rfl <;> simp [blochWigner, triangleValue, l0]
  push Not at h
  have hp : ∀ u : ℂ, conj u = ‖conj u‖ * Complex.exp (((-u.arg : ℝ) : ℂ) * Complex.I) :=
      fun u => by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj]
    simp
  have hq := hp (1 - z)
  rw [map_sub, map_one] at hq
  rw [blochWigner_eq_triangleValue (w := conj z) (by simpa using h.1)
      (fun e => h.2 (by simpa using congrArg conj e)) (hp z) hq,
    blochWigner, triangleValue, triangleValue, neg_sub_neg,
    ← neg_sub (1 - z).arg z.arg, lobachevsky_neg, lobachevsky_neg, lobachevsky_neg]
  ring

/-- The Bloch–Wigner function vanishes on the real line. -/
theorem blochWigner_eq_zero (hz : z.im = 0) : blochWigner z = 0 := by
  have h := blochWigner_conj z
  rw [Complex.conj_eq_iff_im.2 hz] at h
  linarith

/-- Cyclically permuting `0`, `1`, `z` keeps the Bloch–Wigner function. -/
theorem blochWigner_one_div (h0 : z ≠ 0) (h1 : z ≠ 1) :
    blochWigner (1 / (1 - z)) = blochWigner z := by
  rw [one_div, blochWigner_inv (sub_ne_zero.2 h1.symm) (by simpa using h0), blochWigner_one_sub,
    neg_neg]

theorem im_one_div (z : ℂ) : (1 / (1 - z)).im = z.im / Complex.normSq (1 - z) := by
  simp [Complex.inv_im]

/-- The shape is acute or has an obtuse angle at the apex. -/
def IsDirect (z : ℂ) : Prop :=
  0 < z.re ∧ z.re < 1 ∧ z.re < Complex.normSq z ∨ Complex.normSq z < z.re

theorem shapeVolume_eq_of_isDirect (him : 0 < z.im) (h : IsDirect z) :
    shapeVolume z = blochWigner z := by
  have hz1 : z ≠ 1 := fun e => by simp [e] at him
  have hz0 : z ≠ 0 := fun e => by simp [e] at him
  have hc : crossRatio (standardVertices z 0) (standardVertices z 1) (standardVertices z 2)
      (standardVertices z 3) = z := by
    simp [crossRatio, vecDet, standardVertices]
  have hv : IsIndependent (standardVertices z) := isIndependent_of_crossRatio
    (by simp [standardVertices, vecDet]) (by simp [standardVertices, vecDet])
    (by simp [standardVertices, vecDet, hz0]) (by simp [standardVertices, vecDet])
    (by rw [hc]; exact him.ne')
  obtain ⟨hD, hm⟩ := hyperbolicMeasure_cell_eq_blochWigner hv hc him h
  have hdet := det_standardVertices z
  have key := straightVolume_nullForms (v := standardVertices z) (Equiv.refl _)
    (by simp [standardVertices]) (by simp only [Equiv.refl_apply]; exact hdet ▸ him.ne')
  simp only [Equiv.refl_apply] at key
  rw [shapeVolume, show (fun k => idealForm (standardVertices z k)) =
    fun k => formCoords (nullForm (standardVertices z k)) from rfl, key, hm,
    show (Matrix.of fun k => formCoords (nullForm (standardVertices z k))).det = z.im from hdet,
    sign_pos him, ENNReal.toReal_ofReal hD]
  simp

/-- Off the right angles every shape rotates to a direct one. -/
theorem shapeVolume_eq_of_pos (him : 0 < z.im) (h0 : z.re ≠ 0) (h1 : z.re ≠ 1)
    (hs : Complex.normSq z ≠ z.re) : shapeVolume z = blochWigner z := by
  by_cases hd : IsDirect z
  · exact shapeVolume_eq_of_isDirect him hd
  have hz0 : z ≠ 0 := fun e => by simp [e] at him
  have hz1 : z ≠ 1 := fun e => by simp [e] at him
  set u := 1 / (1 - z) with hu
  have hn : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.2 (sub_ne_zero.2 hz1.symm)
  have hu1 : u ≠ 1 := fun e => by
    rw [hu, one_div, inv_eq_one] at e
    exact hz0 (by linear_combination -e)
  have hu0 : u ≠ 0 := by simp [hu, sub_ne_zero.2 hz1.symm]
  have huim : 0 < u.im := by rw [hu, im_one_div]; exact div_pos him hn
  have hure : u.re = (1 - z.re) / Complex.normSq (1 - z) := by simp [hu, Complex.inv_re]
  have hunq : Complex.normSq u = 1 / Complex.normSq (1 - z) := by simp [hu]
  by_cases hneg : z.re < 0
  · -- the obtuse angle is at `0`
    have : IsDirect u := Or.inr <| by
      rw [hure, hunq, div_lt_div_iff_of_pos_right hn]
      linarith
    rw [← shapeVolume_one_div hz1, ← blochWigner_one_div hz0 hz1]
    exact shapeVolume_eq_of_isDirect huim this
  · have hgt : 1 < z.re := by
      by_contra hle
      rcases lt_or_gt_of_ne hs with h | h
      · exact hd (Or.inr h)
      · exact hd (Or.inl ⟨lt_of_le_of_ne (not_lt.1 hneg) h0.symm,
          lt_of_le_of_ne (not_lt.1 hle) h1, h⟩)
    set t := 1 / (1 - u) with ht
    have htn : 0 < Complex.normSq (1 - u) := Complex.normSq_pos.2 (sub_ne_zero.2 hu1.symm)
    have htim : 0 < t.im := by rw [ht, im_one_div]; exact div_pos huim htn
    have : IsDirect t := Or.inr <| by
      have hur : u.re < 0 := by rw [hure]; exact div_neg_of_neg_of_pos (by linarith) hn
      rw [ht]
      simp only [one_div, Complex.inv_re, map_inv₀, Complex.sub_re, Complex.one_re]
      rw [inv_eq_one_div, div_lt_div_iff_of_pos_right htn]
      linarith
    rw [← shapeVolume_one_div hz1, ← blochWigner_one_div hz0 hz1, ← hu, ← shapeVolume_one_div hu1,
      ← blochWigner_one_div hu0 hu1]
    exact shapeVolume_eq_of_isDirect htim this

/-- Off the right angles the signed volume is the Bloch–Wigner function. -/
theorem shapeVolume_eq_of_ne (him : z.im ≠ 0) (h0 : z.re ≠ 0) (h1 : z.re ≠ 1)
    (hs : Complex.normSq z ≠ z.re) : shapeVolume z = blochWigner z := by
  rcases lt_or_gt_of_ne him with h | h
  · have := shapeVolume_eq_of_pos (z := conj z) (by simpa using h) (by simpa using h0)
      (by simpa using h1) (by simpa using hs)
    rw [shapeVolume_conj, blochWigner_conj] at this
    linarith
  · exact shapeVolume_eq_of_pos h h0 h1 hs

/-- A right-angled shape is reached from five points. -/
theorem shapeVolume_eq_of_five (him : z.im ≠ 0) (him' : w.im ≠ 0)
    (hq : (w / z).im ≠ 0)
    (h₂ : shapeVolume (w / z) = blochWigner (w / z))
    (h₃ : shapeVolume ((1 - w) / (1 - z)) = blochWigner ((1 - w) / (1 - z)))
    (h₄ : shapeVolume (z * (1 - w) / (w * (1 - z))) = blochWigner (z * (1 - w) / (w * (1 - z)))) :
    shapeVolume z - blochWigner z = shapeVolume w - blochWigner w := by
  have hz0 : z ≠ 0 := fun e => by simp [e] at him
  have hz1 : z ≠ 1 := fun e => by simp [e] at him
  have hw0 : w ≠ 0 := fun e => by simp [e] at him'
  have hw1 : w ≠ 1 := fun e => by simp [e] at him'
  have hS := shapeVolume_five_term (w := w) hz0 hz1 hw0
  have hi : ∀ {u : ℂ}, u.im ≠ 0 → (1 / u).im ≠ 0 := fun {u} hu => by
    simpa [Complex.inv_im] using ⟨hu, fun e : u = 0 => hu (by simp [e])⟩
  have hxy : w / z * (1 / w) = 1 / z := by field_simp
  have hD := blochWigner_five_term hq (hi him') (by rw [hxy]; exact hi him)
  have hz' : z - 1 ≠ 0 := sub_ne_zero.2 hz1
  have hw' : w - 1 ≠ 0 := sub_ne_zero.2 hw1
  rw [hxy, show (1 - 1 / w) / (1 - 1 / z) = z * (1 - w) / (w * (1 - z)) by field_simp; ring,
    show (1 - w / z) / (1 - 1 / z) = 1 - (1 - w) / (1 - z) by field_simp; ring,
    blochWigner_one_sub, blochWigner_one_sub, one_div, one_div, blochWigner_inv hw0 hw1,
    blochWigner_inv hz0 hz1] at hD
  linarith

/-- The signed volume of a shape is the Bloch–Wigner function. -/
theorem shapeVolume_eq_blochWigner (h0 : z ≠ 0) (h1 : z ≠ 1) :
    shapeVolume z = blochWigner z := by
  wlog him : 0 < z.im generalizing z
  · rcases lt_or_eq_of_le (not_lt.1 him) with hneg | hzero
    · have := @this (conj z) (by simpa using h0) (fun e => h1 (by simpa using congrArg conj e))
        (by simpa using hneg)
      rw [shapeVolume_conj, blochWigner_conj] at this
      linarith
    · rw [shapeVolume_eq_zero hzero, blochWigner_eq_zero hzero]
  -- it is enough to treat the right angle at the apex
  suffices key : ∀ u : ℂ, 0 < u.im → Complex.normSq u = u.re → shapeVolume u = blochWigner u by
    by_cases hs : Complex.normSq z = z.re
    · exact key z him hs
    have hn : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.2 (sub_ne_zero.2 h1.symm)
    set u := 1 / (1 - z) with hu
    have huim : 0 < u.im := by rw [hu, im_one_div]; exact div_pos him hn
    have hu1 : u ≠ 1 := fun e => by
      rw [hu, one_div, inv_eq_one] at e
      exact h0 (by linear_combination -e)
    have hu0 : u ≠ 0 := by simp [hu, sub_ne_zero.2 h1.symm]
    by_cases hr0 : z.re = 0
    · rw [← shapeVolume_one_div h1, ← blochWigner_one_div h0 h1]
      refine key _ huim ?_
      simp [Complex.inv_re, hr0]
    by_cases hr1 : z.re = 1
    · rw [← shapeVolume_one_div h1, ← blochWigner_one_div h0 h1, ← hu, ← shapeVolume_one_div hu1,
        ← blochWigner_one_div hu0 hu1]
      have htn : 0 < Complex.normSq (1 - u) := Complex.normSq_pos.2 (sub_ne_zero.2 hu1.symm)
      refine key _ (by rw [im_one_div]; exact div_pos huim htn) ?_
      simp [hu, Complex.inv_re, hr1]
    exact shapeVolume_eq_of_ne him.ne' hr0 hr1 hs
  intro u him hu
  have hre : 0 < u.re := by
    rw [← hu, Complex.normSq_pos]
    exact fun e => by simp [e] at him
  have hre1 : u.re < 1 := by
    rw [Complex.normSq_apply] at hu
    nlinarith
  by_cases hhalf : u.re = 1 / 2
  · have him2 : u.im = 1 / 2 := by
      rw [Complex.normSq_apply, hhalf] at hu
      nlinarith
    have ev : u = ⟨1 / 2, 1 / 2⟩ := Complex.ext hhalf him2
    subst ev
    have e2 : (⟨3, 1⟩ : ℂ) / ⟨1 / 2, 1 / 2⟩ = ⟨4, -2⟩ := by
      rw [div_eq_iff (by norm_num [Complex.ext_iff])]
      norm_num [Complex.ext_iff]
    have e3 : (1 - (⟨3, 1⟩ : ℂ)) / (1 - ⟨1 / 2, 1 / 2⟩) = ⟨-1, -3⟩ := by
      rw [div_eq_iff (by norm_num [Complex.ext_iff])]
      norm_num [Complex.ext_iff]
    have e4 : (⟨1 / 2, 1 / 2⟩ : ℂ) * (1 - ⟨3, 1⟩) / (⟨3, 1⟩ * (1 - ⟨1 / 2, 1 / 2⟩)) =
        ⟨1 / 10, -7 / 10⟩ := by
      rw [div_eq_iff (by norm_num [Complex.ext_iff])]
      norm_num [Complex.ext_iff]
    have hd : ∀ {a b : ℝ}, b ≠ 0 → a ≠ 0 → a ≠ 1 → a * a + b * b ≠ a →
        shapeVolume ⟨a, b⟩ = blochWigner ⟨a, b⟩ := fun hb ha ha' hn =>
      shapeVolume_eq_of_ne hb ha ha' (by rwa [Complex.normSq_apply])
    have h := shapeVolume_eq_of_five (z := ⟨1 / 2, 1 / 2⟩) (w := ⟨3, 1⟩) (by norm_num) (by simp)
      (by rw [e2]; simp) ?_ ?_ ?_
    · rw [hd one_ne_zero three_ne_zero (by norm_num) (by norm_num), sub_self] at h
      linarith
    · rw [e2]
      exact hd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [e3]
      exact hd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [e4]
      exact hd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- otherwise take the conjugate for the fifth point
  have hu0 : u ≠ 0 := fun e => by simp [e] at him
  have hu1 : u ≠ 1 := fun e => by simp [e] at him
  have hsq : u.im * u.im = u.re * (1 - u.re) := by
    rw [Complex.normSq_apply] at hu
    linarith
  have hq : conj u / u = ⟨2 * u.re - 1, -2 * u.im⟩ := by
    rw [div_eq_iff hu0]
    simp [Complex.ext_iff]
    constructor <;> nlinarith
  have hq' : (1 - conj u) / (1 - u) = ⟨1 - 2 * u.re, 2 * (u.im)⟩ := by
    rw [div_eq_iff (sub_ne_zero.2 hu1.symm)]
    simp [Complex.ext_iff]
    constructor <;> nlinarith
  have h := shapeVolume_eq_of_five (z := u) (w := conj u) him.ne' (by simpa using him.ne')
    (by rw [hq]; simpa using him.ne') ?_ ?_ ?_
  · rw [shapeVolume_conj, blochWigner_conj] at h
    linarith
  · rw [hq]
    refine shapeVolume_eq_of_ne (by simpa using him.ne') ?_ ?_ ?_
    · exact fun e : 2 * u.re - 1 = 0 => hhalf (by linarith)
    · exact fun e : 2 * u.re - 1 = 1 => hre1.ne (by linarith)
    · rw [Complex.normSq_apply]
      exact fun e : (2 * u.re - 1) * (2 * u.re - 1) + -2 * u.im * (-2 * u.im) = 2 * u.re - 1 =>
        hre1.ne (by nlinarith)
  · rw [hq']
    refine shapeVolume_eq_of_ne (by simpa using him.ne') ?_ ?_ ?_
    · exact fun e : 1 - 2 * u.re = 0 => hhalf (by linarith)
    · exact fun e : 1 - 2 * u.re = 1 => hre.ne' (by linarith)
    · rw [Complex.normSq_apply]
      exact fun e : (1 - 2 * u.re) * (1 - 2 * u.re) + 2 * u.im * (2 * u.im) = 1 - 2 * u.re =>
        hre.ne' (by nlinarith)
  · have e1 : u * (1 - conj u) = ⟨0, u.im⟩ := by
      simp [Complex.ext_iff]
      constructor <;> linarith
    have e2 : conj u * (1 - u) = ⟨0, -u.im⟩ := by
      simp [Complex.ext_iff]
      constructor <;> linarith
    have e3 : (⟨0, u.im⟩ : ℂ) / ⟨0, -u.im⟩ = -1 := by
      rw [div_eq_iff (by simp [Complex.ext_iff, him.ne'])]
      simp [Complex.ext_iff]
    rw [e1, e2, e3, shapeVolume_eq_zero (by simp), blochWigner_eq_zero (by simp)]

/-- The ideal volume of four vectors is the signed volume of their null forms, also where two of
them are dependent or one is zero: both vanish there. -/
theorem idealVolume_eq_straightVolume (v : Fin 4 → Fin 2 → ℂ) :
    idealVolume v = straightVolume fun k => formCoords (nullForm (v k)) := by
  rw [idealVolume, show (fun k => formCoords (nullForm (v k))) = fun k => idealForm (v k) from rfl]
  by_cases hv : ∀ k l, k ≠ l → vecDet (v k) (v l) ≠ 0
  · have h : ∀ k l : Fin 4, k ≠ l → vecDet (v k) (v l) ≠ 0 := hv
    have h03 := h 0 3 (by decide)
    have h12 := h 1 2 (by decide)
    rw [straightVolume_idealForm (h 0 1 (by decide)) (h 0 2 (by decide)) h12 h03]
    refine (shapeVolume_eq_blochWigner ?_ fun e => ?_).symm
    · simp [crossRatio, h 0 2 (by decide), h 1 3 (by decide), h03, h12]
    · rw [crossRatio, div_eq_one_iff_eq (mul_ne_zero h12 h03)] at e
      refine mul_ne_zero (h 0 1 (by decide)) (h 2 3 (by decide)) ?_
      simp only [vecDet] at e ⊢
      linear_combination e
  push Not at hv
  obtain ⟨k, l, hkl, hd⟩ := hv
  have hdet : (Matrix.of fun k => idealForm (v k)).det = 0 := by
    by_cases hk : v k = 0
    · exact Matrix.det_eq_zero_of_row_eq_zero k fun a => by
        fin_cases a <;> simp [idealForm_apply, hk]
    obtain ⟨c, hc⟩ : ∃ c : ℂ, v l = c • v k := by
      rw [vecDet, sub_eq_zero] at hd
      by_cases h0 : v k 0 = 0
      · have h1 : v k 1 ≠ 0 := fun h1 => hk (funext fun a => by fin_cases a <;> simp [h0, h1])
        refine ⟨v l 1 / v k 1, funext fun a => ?_⟩
        fin_cases a
        · simpa [h0, h1] using hd
        · simp [h1]
      · refine ⟨v l 0 / v k 0, funext fun a => ?_⟩
        fin_cases a
        · simp [h0]
        · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
          rw [div_mul_eq_mul_div, eq_div_iff h0]
          linear_combination hd
    rw [← Matrix.det_updateRow_add_smul_self _ hkl.symm (-Complex.normSq c)]
    refine Matrix.det_eq_zero_of_row_eq_zero l fun a => ?_
    simp [hc, idealForm_smul]
  have hz : (crossRatio (v 0) (v 1) (v 2) (v 3)).im = 0 := by
    have key : crossRatio (v 0) (v 1) (v 2) (v 3) = 0 ∨
        crossRatio (v 0) (v 1) (v 2) (v 3) = 1 := by
      have P : vecDet (v 0) (v 2) * vecDet (v 1) (v 3) - vecDet (v 1) (v 2) * vecDet (v 0) (v 3) =
          vecDet (v 0) (v 1) * vecDet (v 2) (v 3) := by
        simp only [vecDet]
        ring
      have hs : ∀ a b : Fin 4, vecDet (v b) (v a) = -vecDet (v a) (v b) := fun a b => by
        simp only [vecDet]
        ring
      by_cases hN : vecDet (v 0) (v 2) = 0 ∨ vecDet (v 1) (v 3) = 0 ∨ vecDet (v 1) (v 2) = 0 ∨
          vecDet (v 0) (v 3) = 0
      · left
        rcases hN with h | h | h | h <;> simp [crossRatio, h]
      push Not at hN
      right
      rw [crossRatio, div_eq_one_iff_eq (mul_ne_zero hN.2.2.1 hN.2.2.2)]
      have h' : vecDet (v 0) (v 1) = 0 ∨ vecDet (v 2) (v 3) = 0 := by
        have hd' : vecDet (v l) (v k) = 0 := by rw [hs k l, hd, neg_zero]
        fin_cases k <;> fin_cases l <;> first
          | exact absurd rfl hkl
          | exact Or.inl hd
          | exact Or.inr hd
          | exact Or.inl hd'
          | exact Or.inr hd'
          | exact absurd hd hN.1
          | exact absurd hd hN.2.1
          | exact absurd hd hN.2.2.1
          | exact absurd hd hN.2.2.2
          | exact absurd hd' hN.1
          | exact absurd hd' hN.2.1
          | exact absurd hd' hN.2.2.1
          | exact absurd hd' hN.2.2.2
      rcases h' with h | h <;> rw [h] at P <;> linear_combination P
    rcases key with h | h <;> simp [h]
  rw [blochWigner_eq_zero hz, straightVolume, integral_eq_zero_of_ae]
  exact .of_forall fun p => by simp [coneSign_eq_zero_of_det_eq_zero hdet]

end Canon.IdealTetrahedron

end
