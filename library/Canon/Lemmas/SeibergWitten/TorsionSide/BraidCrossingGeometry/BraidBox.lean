/-
A box at a crossing of a closed braid, whose twist switches the crossing.
-/
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Kirby.CrossingCircle.Box
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.CrossingPaths
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A box at a crossing of a closed braid

Where two strands of a closed braid cross they are drawn straight, the axis of the box is radial,
so transversal to both, and the two strands run through it in opposite directions.  In the shear
of the box the strand that moves away from the axis is over.  The twist of the box keeps radius
and angle and switches the heights, so it carries a closure of `α σᵢ γ` to one of `α σᵢ⁻¹ γ`.

## Main definitions

* `SeibergWitten.TorsionSide.crossingBox`: the box at the letter after the first `j` of `ℓ`.

## Main results

* `SeibergWitten.TorsionSide.isBox_crossingBox`: it is a box of the straightened closed braid.
* `SeibergWitten.TorsionSide.exists_isBox_crossing_of_words`: every crossing of a closed braid
  has a box whose twist switches it.
-/

open Kirby.CrossingCircle Braid Braid.ClosedBraid Set Function
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten.TorsionSide

variable {n : ℕ}

/-- The box at the crossing of the slots `i` and `i + 1` in the letter between the depths `j` and
`j + 1` of a word of length `ℓ`: `u` runs towards the axis, and in the shear `z (1 + u i)` the real
part is the height and the imaginary part runs back in the angle. -/
def crossingBox (n i j ℓ : ℕ) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  cyl ((n : ℝ) - i - 1 / 2 - p.1 / 64, (p.2 * (1 + p.1 * Complex.I)).re / 2)
    (2 * Real.pi * ((j : ℝ) + 1 / 2 - (p.2 * (1 + p.1 * Complex.I)).im / 64) / ℓ)

/-- The sheared window is bounded along the angle. -/
theorem abs_im_shear_lt {p : ℝ × ℂ} (hp : p ∈ window) :
    |(p.2 * (1 + p.1 * Complex.I)).im| < 15 := by
  obtain ⟨hu, hz⟩ := hp
  have hre := (Complex.abs_re_le_norm p.2).trans_lt hz
  have him := (Complex.abs_im_le_norm p.2).trans_lt hz
  simp only [Complex.mul_im, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.one_im]
  have hmul : |p.2.re * p.1| ≤ 5 * 2 := by
    rw [abs_mul]
    exact mul_le_mul hre.le hu.le (abs_nonneg _) (by norm_num)
  rw [abs_le] at hmul
  rw [abs_lt] at him ⊢
  constructor <;> nlinarith

/-- The box avoids the axis. -/
theorem crossingBox_radius_pos {i : ℕ} (hi : i + 2 ≤ n) {p : ℝ × ℂ} (hp : p ∈ window) :
    0 < (n : ℝ) - i - 1 / 2 - p.1 / 64 := by
  have : (i : ℝ) + 2 ≤ n := by exact_mod_cast hi
  linarith [(abs_lt.1 hp.1).2]

/-- The box is smooth. -/
theorem contDiff_crossingBox (n i j ℓ : ℕ) : ContDiff ℝ ∞ (crossingBox n i j ℓ) := by
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2 * (1 + p.1 * Complex.I) :=
    contDiff_snd.mul (contDiff_const.add
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const))
  exact contDiff_cyl ((contDiff_const.sub (contDiff_fst.div_const _)).prodMk
    ((Complex.reCLM.contDiff.comp hw).div_const _))
    ((contDiff_const.mul (contDiff_const.sub ((Complex.imCLM.contDiff.comp hw).div_const _))
      ).div_const _)

/-- Points at depths inside one turn are equal only at equal depth, radius and height. -/
theorem eq_of_cyl_eq {ℓ t t' : ℝ} {p p' : ℝ × ℝ} (hℓ : 0 < ℓ) (ht : t ∈ Ico 0 ℓ)
    (ht' : t' ∈ Ico 0 ℓ) (hp : 0 < p.1) (hp' : 0 < p'.1)
    (e : cyl p (2 * Real.pi * t / ℓ) = cyl p' (2 * Real.pi * t' / ℓ)) : p = p' ∧ t = t' := by
  obtain ⟨h1, m, hm⟩ := cyl_eq_cyl hp hp' e
  refine ⟨h1, ?_⟩
  have hm' : t - t' = m * ℓ := by
    field_simp at hm
    nlinarith [Real.pi_pos]
  have hlt : |(m : ℝ)| < 1 := by
    have h2 : |t - t'| < ℓ := abs_lt.2 ⟨by linarith [ht.1, ht'.2], by linarith [ht.2, ht'.1]⟩
    rw [hm', abs_mul, abs_of_pos hℓ] at h2
    nlinarith
  have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  rw [hm0, Int.cast_zero, zero_mul] at hm'
  linarith

/-- The box stays inside the first turn. -/
theorem crossingBox_depth_mem {j ℓ : ℕ} (hj : j < ℓ) {p : ℝ × ℂ} (hp : p ∈ window) :
    (j : ℝ) + 1 / 2 - (p.2 * (1 + p.1 * Complex.I)).im / 64 ∈ Ico 0 (ℓ : ℝ) := by
  have h := abs_lt.1 (abs_im_shear_lt hp)
  have hj' : (j : ℝ) + 1 ≤ ℓ := by exact_mod_cast hj
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]

/-- The box is injective on the window. -/
theorem crossingBox_injOn {i j ℓ : ℕ} (hi : i + 2 ≤ n) (hj : j < ℓ) :
    InjOn (crossingBox n i j ℓ) window := by
  intro p hp q hq e
  obtain ⟨h1, h2⟩ := eq_of_cyl_eq (by exact_mod_cast Nat.zero_lt_of_lt hj)
    (crossingBox_depth_mem hj hp) (crossingBox_depth_mem hj hq)
    (crossingBox_radius_pos hi hp) (crossingBox_radius_pos hi hq) e
  have hu : p.1 = q.1 := by linarith [congrArg Prod.fst h1]
  have hre : (p.2 * (1 + p.1 * Complex.I)).re = (q.2 * (1 + q.1 * Complex.I)).re := by
    linarith [congrArg Prod.snd h1]
  have hw : p.2 * (1 + p.1 * Complex.I) = q.2 * (1 + p.1 * Complex.I) := by
    conv_rhs => rw [hu]
    exact Complex.ext hre (by linarith)
  exact Prod.ext hu (mul_right_cancel₀ (shearPoint_ne_zero p.1) hw)

/-- The differential of the box is injective on the window. -/
theorem crossingBox_fderiv_injective {i j ℓ : ℕ} (hi : i + 2 ≤ n) (hj : j < ℓ) {p : ℝ × ℂ}
    (hp : p ∈ window) : Injective (fderiv ℝ (crossingBox n i j ℓ) p) := by
  refine (injective_iff_map_eq_zero _).2 fun d hd => ?_
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast Nat.zero_lt_of_lt hj
  set R : ℝ → ℝ := fun s => (n : ℝ) - i - 1 / 2 - (p.1 + s * d.1) / 64 with hR
  set W : ℝ → ℂ := fun s => (p.2 + s * d.2) * (1 + ((p.1 + s * d.1 : ℝ) : ℂ) * Complex.I)
  set T : ℝ → ℝ := fun s => 2 * Real.pi * ((j : ℝ) + 1 / 2 - (W s).im / 64) / ℓ with hT
  set w' : ℂ := d.2 * (1 + p.1 * Complex.I) + p.2 * (d.1 * Complex.I) with hw'
  have hg : HasDerivAt (fun s : ℝ => cyl (R s, (W s).re / 2) (T s)) 0 0 := by
    have hline : HasDerivAt (fun s : ℝ => p + s • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p
    have h := ((contDiff_crossingBox n i j ℓ).differentiable (by simp) p).hasFDerivAt
    have h' : HasFDerivAt (crossingBox n i j ℓ) (fderiv ℝ (crossingBox n i j ℓ) p)
        (p + (0 : ℝ) • d) := by simpa using h
    have h'' := h'.comp_hasDerivAt (0 : ℝ) hline
    rw [hd] at h''
    simpa [Function.comp_def, crossingBox, R, W, T, Complex.real_smul] using h''
  have hlin : ∀ c e : ℝ, HasDerivAt (fun s : ℝ => c + s * e) e 0 := fun c e => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const e).const_add c
  have hW : HasDerivAt W w' 0 := by
    have h1 : HasDerivAt (fun s : ℝ => p.2 + (s : ℂ) * d.2) d.2 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const d.2).const_add p.2
    have h2 : HasDerivAt (fun s : ℝ => 1 + ((p.1 + s * d.1 : ℝ) : ℂ) * Complex.I)
        (d.1 * Complex.I) 0 :=
      (((hlin p.1 d.1).ofReal_comp).mul_const Complex.I).const_add 1
    exact (h1.mul h2).congr_deriv (by simp [hw'])
  have hRd : HasDerivAt R (-(d.1 / 64)) 0 :=
    ((hlin p.1 d.1).div_const 64).const_sub _
  have hH : HasDerivAt (fun s => (W s).re / 2) (w'.re / 2) 0 :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hW).div_const 2
  have hTd : HasDerivAt T (2 * Real.pi * -(w'.im / 64) / ℓ) 0 :=
    ((((Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hW).div_const 64).const_sub
      _).const_mul _).div_const _
  have hk : ∀ k : Fin 3, HasDerivAt (fun s : ℝ => cyl (R s, (W s).re / 2) (T s) k) 0 0 :=
    fun k => by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg
  have e0 := (hk 0).unique (hRd.mul hTd.cos)
  have e1 := (hk 1).unique (hRd.mul hTd.sin)
  have e2 := (hk 2).unique hH
  have hR0 : 0 < R 0 := by simpa [R] using crossingBox_radius_pos hi hp
  have hcs := Real.cos_sq_add_sin_sq (T 0)
  have ed : -(d.1 / 64) = 0 := by
    linear_combination Real.cos (T 0) * e0.symm + Real.sin (T 0) * e1.symm + (d.1 / 64) * hcs
  have et : R 0 * (2 * Real.pi * -(w'.im / 64) / ℓ) = 0 := by
    linear_combination -Real.sin (T 0) * e0.symm + Real.cos (T 0) * e1.symm -
      (R 0 * (2 * Real.pi * -(w'.im / 64) / ℓ)) * hcs
  have hd1 : d.1 = 0 := by linarith
  have him : w'.im = 0 := by
    have h := (mul_eq_zero.1 et).resolve_left hR0.ne'
    field_simp at h
    nlinarith [Real.pi_pos]
  have hw0 : w' = 0 := Complex.ext (by simpa using e2.symm) him
  rw [hw', hd1] at hw0
  simp only [Complex.ofReal_zero, zero_mul, mul_zero, add_zero] at hw0
  exact Prod.ext hd1 ((mul_eq_zero.1 hw0).resolve_right (shearPoint_ne_zero p.1))

variable (u : List (BraidStep n)) (i : Fin (n - 1)) (v : List (BraidStep n))

/-- The point of the slot `q` when the letter is at `-x + h i`. -/
theorem pagePos_slotPoint (x h : ℝ) (q : Fin n) :
    pagePos n (slotPoint i (((-x : ℝ) : ℂ) + (h : ℂ) * Complex.I) q) =
      if q.val = i.val then ((n : ℝ) - i.val - 1 / 2 - x / 2, h / 2)
      else if q.val = i.val + 1 then ((n : ℝ) - i.val - 1 / 2 + x / 2, -(h / 2))
      else ((n : ℝ) - q.val, 0) := by
  unfold slotPoint
  split_ifs <;> simp only [pagePos] <;> refine Prod.ext ?_ ?_ <;> simp <;> ring

/-- The length of the list. -/
theorem length_stepList {α : Type*} (a : α) (x y : List α) :
    ((x ++ a :: y).length : ℝ) = x.length + 1 + y.length := by
  simp only [List.length_append, List.length_cons]
  push_cast
  ring

/-- Switching a straight step keeps the permutation. -/
theorem stepPerm_switch :
    stepPerm (u ++ switchedStep i :: v) = stepPerm (u ++ straightStep i :: v) := by
  rw [stepPerm_append, stepPerm_append]
  rfl

/-- A point of the straightened closed braid in the box is on one of its two segments. -/
theorem eq_of_mem_crossingBox {k : Fin n} {t : ℝ}
    (ht : t ∈ Ico 0 ((u ++ straightStep i :: v).length : ℝ)) {p : ℝ × ℂ} (hp : p ∈ window)
    (e : cyl (pagePos n (stepStrand (u ++ straightStep i :: v) k t))
      (2 * Real.pi * t / (u ++ straightStep i :: v).length) =
        crossingBox n i.val u.length (u ++ straightStep i :: v).length p) :
    t = (u.length : ℝ) + 1 / 2 - (p.2 * (1 + p.1 * Complex.I)).im / 64 ∧
      (((stepPerm u k).val = i.val + 1 ∧ p.2 = 1) ∨
        ((stepPerm u k).val = i.val ∧ p.2 = -1)) := by
  have hj : u.length < (u ++ straightStep i :: v).length := by simp
  have hi : i.val + 2 ≤ n := by omega
  have hr : 0 < (pagePos n (stepStrand (u ++ straightStep i :: v) k t)).1 := by
    have := stepStrand_re_le (u ++ straightStep i :: v) k t
    simp only [pagePos]
    linarith
  obtain ⟨h1, h2⟩ := eq_of_cyl_eq (Nat.cast_pos.2 (Nat.zero_lt_of_lt hj)) ht
    (crossingBox_depth_mem hj hp) hr (crossingBox_radius_pos hi hp) e
  refine ⟨h2, ?_⟩
  have hw := abs_lt.1 (abs_im_shear_lt hp)
  set w := p.2 * (1 + p.1 * Complex.I) with hwdef
  set q := stepPerm u k
  have hs : |2 * (t - u.length) - 1| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [stepStrand_append_cons_of_mem _ _ _ _ (by linarith) (by linarith)] at h1
  simp only [straightStep_index, straightStep_path] at h1
  rw [crossPath_of_abs_le _ hs,
    show (1 - 2 * (t - u.length) : ℝ) = -(2 * (t - u.length) - 1) by ring,
    pagePos_slotPoint] at h1
  have hcancel : ∀ σ : ℂ, w = σ * (1 + p.1 * Complex.I) → p.2 = σ := fun σ h =>
    mul_right_cancel₀ (shearPoint_ne_zero p.1) h
  split_ifs at h1 with hl hrt <;>
    have e1 := congrArg Prod.fst h1 <;> have e2 := congrArg Prod.snd h1 <;>
    simp only at e1 e2
  · exact Or.inr ⟨hl, hcancel (-1) (Complex.ext (by simp; linarith) (by simp; linarith))⟩
  · exact Or.inl ⟨hrt, hcancel 1 (Complex.ext (by simp; linarith) (by simp; linarith))⟩
  · exfalso
    have hu := abs_lt.1 hp.1
    rcases Nat.lt_or_ge q.val i.val with h | h
    · have : (q.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
      linarith
    · have : (i.val : ℝ) + 2 ≤ q.val := by
        have : i.val + 2 ≤ q.val := by omega
        exact_mod_cast this
      linarith

/-- The strands of a straight crossing of height `h` at the place of the box. -/
private theorem segment_point {h : ℝ → ℝ} (hh : IsStepPath true (crossPath h)) {k : Fin n}
    {σ z : ℂ} {y : ℝ}
    (hσ : ((stepPerm u k).val = i.val + 1 ∧ σ = 1) ∨
      ((stepPerm u k).val = i.val ∧ σ = -1)) (hy : |y| < 2)
    (hre : (z * (1 + y * Complex.I)).re = -σ.re * h (-σ.re * y / 32))
    (him : (z * (1 + y * Complex.I)).im = σ.re * y) :
    crossingBox n i.val u.length (u ++ straightStep i :: v).length (y, z) =
      cyl (pagePos n (stepStrand (u ++ ⟨i, true, crossPath h, hh⟩ :: v) k
        ((u.length : ℝ) + 1 / 2 - σ.re * y / 64)))
        (2 * Real.pi * ((u.length : ℝ) + 1 / 2 - σ.re * y / 64) /
          (u ++ straightStep i :: v).length) := by
  have hy' := abs_lt.1 hy
  have hσy : -2 < σ.re * y ∧ σ.re * y < 2 := by
    rcases hσ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp <;> constructor <;> linarith
  simp only [crossingBox]
  rw [hre, him, stepStrand_append_cons_of_mem _ _ _ _ (by linarith) (by linarith)]
  dsimp only
  rw [
    show (u.length : ℝ) + 1 / 2 - σ.re * y / 64 - u.length = 1 / 2 - σ.re * y / 64 by ring,
    crossPath_of_abs_le _ (abs_le.2 ⟨by linarith, by linarith⟩),
    show (1 - 2 * (1 / 2 - σ.re * y / 64) : ℝ) = -(-σ.re * y / 32) by ring,
    show 2 * (1 / 2 - σ.re * y / 64) - 1 = -σ.re * y / 32 by ring, pagePos_slotPoint]
  congr 1
  rcases hσ with ⟨hq, rfl⟩ | ⟨hq, rfl⟩
  · rw [if_neg (by omega), if_pos hq]
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  · rw [if_pos hq]
    refine Prod.ext ?_ ?_
    · simp; ring
    · simp

/-- The straight segments. -/
theorem crossingBox_segment {k : Fin n} {σ : ℂ} {y : ℝ}
    (hσ : ((stepPerm u k).val = i.val + 1 ∧ σ = 1) ∨
      ((stepPerm u k).val = i.val ∧ σ = -1)) (hy : |y| < 2) :
    crossingBox n i.val u.length (u ++ straightStep i :: v).length (y, σ) =
      cyl (pagePos n (stepStrand (u ++ straightStep i :: v) k
        ((u.length : ℝ) + 1 / 2 - σ.re * y / 64)))
        (2 * Real.pi * ((u.length : ℝ) + 1 / 2 - σ.re * y / 64) /
          (u ++ straightStep i :: v).length) := by
  refine segment_point u i v (h := fun _ => -1) (straightStep i).isPath hσ hy ?_ ?_ <;>
    rcases hσ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp

/-- The switched segments. -/
private theorem switched_point {k : Fin n} {σ : ℂ} {y : ℝ}
    (hσ : ((stepPerm u k).val = i.val + 1 ∧ σ = 1) ∨
      ((stepPerm u k).val = i.val ∧ σ = -1)) (hy : |y| < 2) :
    crossingBox n i.val u.length (u ++ straightStep i :: v).length (y, σ * twistFactor y) =
      cyl (pagePos n (stepStrand (u ++ switchedStep i :: v) k
        ((u.length : ℝ) + 1 / 2 - σ.re * y / 64)))
        (2 * Real.pi * ((u.length : ℝ) + 1 / 2 - σ.re * y / 64) /
          (u ++ straightStep i :: v).length) := by
  have hw : σ * twistFactor y * (1 + y * Complex.I) = σ * ((switchProfile y : ℂ) + y * Complex.I) :=
    by rw [mul_assoc, twistFactor_mul_shearPoint]
  have heven : switchProfile (-y) = switchProfile y := by simp [switchProfile]
  refine segment_point u i v (h := switchedHeight) (switchedStep i).isPath hσ hy ?_ ?_ <;>
    rw [hw] <;>
    rcases hσ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [switchedHeight] <;> ring_nf
  all_goals simp [heven]

/-- The twist of the box carries the straightened crossing to the switched one. -/
private theorem twistMap_stepStrand
    (hinj : InjOn (crossingBox n i.val u.length (u ++ straightStep i :: v).length) window)
    {k : Fin n} {t : ℝ} (ht : t ∈ Ico 0 ((u ++ straightStep i :: v).length : ℝ)) :
    twistMap (crossingBox n i.val u.length (u ++ straightStep i :: v).length)
        (cyl (pagePos n (stepStrand (u ++ straightStep i :: v) k t))
          (2 * Real.pi * t / (u ++ straightStep i :: v).length)) =
      cyl (pagePos n (stepStrand (u ++ switchedStep i :: v) k t))
        (2 * Real.pi * t / (u ++ straightStep i :: v).length) := by
  by_cases hmem : cyl (pagePos n (stepStrand (u ++ straightStep i :: v) k t))
      (2 * Real.pi * t / (u ++ straightStep i :: v).length) ∈
        crossingBox n i.val u.length (u ++ straightStep i :: v).length '' window
  · obtain ⟨⟨y, z⟩, hp, e⟩ := hmem
    obtain ⟨hteq, hσ⟩ := eq_of_mem_crossingBox u i v ht hp e.symm
    have hz : ‖z‖ = 1 := by rcases hσ with ⟨-, hz⟩ | ⟨-, hz⟩ <;> rw [show z = _ from hz] <;> simp
    rw [← e, twistMap, if_pos (mem_image_of_mem _ hp), hinj.leftInvOn_invFunOn hp,
      twist_strand y hz]
    dsimp only at hσ hteq ⊢
    rw [switched_point u i v hσ hp.1]
    have him : (z * (1 + y * Complex.I)).im = z.re * y := by
      rcases hσ with ⟨-, hz⟩ | ⟨-, hz⟩ <;> rw [show z = _ from hz] <;> simp
    simp only [him] at hteq
    rw [← hteq]
  · rw [twistMap, if_neg hmem]
    suffices h : stepStrand (u ++ straightStep i :: v) k t =
        stepStrand (u ++ switchedStep i :: v) k t by rw [h]
    rcases le_or_gt t (u.length : ℝ) with h1 | h1
    · rw [stepStrand_append_of_le _ _ _ h1, stepStrand_append_of_le _ _ _ h1]
    rcases le_or_gt t (u.length + 1 : ℝ) with h2 | h2
    · rw [stepStrand_append_cons_of_mem _ _ _ _ h1.le h2,
        stepStrand_append_cons_of_mem _ _ _ _ h1.le h2]
      simp only [straightStep_index, straightStep_path, switchedStep_index, switchedStep_path]
      set s := t - (u.length : ℝ) with hs
      by_cases hfar : 1 ≤ |32 * (2 * s - 1)|
      · congr 1
        simp only [crossPath, switchedHeight, switchProfile_of_one_le hfar]
      · rw [not_le, abs_lt] at hfar
        by_cases hq : (stepPerm u k).val = i.val + 1
        · refine absurd ⟨(-32 * (2 * s - 1), 1), ⟨?_, by norm_num⟩, ?_⟩ hmem
          · rw [abs_lt]; constructor <;> linarith
          · rw [crossingBox_segment u i v (.inl ⟨hq, rfl⟩) (abs_lt.2 ⟨by linarith, by linarith⟩),
              show (u.length : ℝ) + 1 / 2 - (1 : ℂ).re * (-32 * (2 * s - 1)) / 64 = t by
                simp [hs]; ring]
        by_cases hq' : (stepPerm u k).val = i.val
        · refine absurd ⟨(32 * (2 * s - 1), -1), ⟨?_, by norm_num⟩, ?_⟩ hmem
          · rw [abs_lt]; constructor <;> linarith
          · rw [crossingBox_segment u i v (.inr ⟨hq', rfl⟩) (abs_lt.2 ⟨by linarith, by linarith⟩),
              show (u.length : ℝ) + 1 / 2 - (-1 : ℂ).re * (32 * (2 * s - 1)) / 64 = t by
                simp [hs]; ring]
        rw [slotPoint_other hq' hq, slotPoint_other hq' hq]
    · rw [stepStrand_append_cons_of_ge _ _ _ _ h2.le, stepStrand_append_cons_of_ge _ _ _ _ h2.le]
      rfl

/-- The closed steps with a straight one have the box at it, and its twist switches it. -/
theorem isBox_crossingBox {m : ℕ} (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, (stepPerm (u ++ straightStep i :: v)).SameCycle (f c) k)
    (hf' : ∀ k : Fin n, ∃! c : Fin m, (stepPerm (u ++ switchedStep i :: v)).SameCycle (f c) k) :
    ∃ a b, IsBox (stepLink (u ++ straightStep i :: v) f hf) a b
        (crossingBox n i.val u.length (u ++ straightStep i :: v).length) ∧
      ∀ c t, twistMap (crossingBox n i.val u.length (u ++ straightStep i :: v).length)
          (stepLink (u ++ straightStep i :: v) f hf c t) =
        stepLink (u ++ switchedStep i :: v) f hf' c t := by
  have hi : i.val + 2 ≤ n := by omega
  have hj : u.length < (u ++ straightStep i :: v).length := by simp
  have hlen : (u ++ switchedStep i :: v).length = (u ++ straightStep i :: v).length := by simp
  set w := u ++ straightStep i :: v with hwdef
  set ρ := stepPerm w
  have hinj := crossingBox_injOn (i := i.val) hi hj
  set ka := (stepPerm u).symm ⟨i.val, by omega⟩
  set kb := (stepPerm u).symm ⟨i.val + 1, by omega⟩
  have hka : (stepPerm u ka).val = i.val := by simp [ka]
  have hkb : (stepPerm u kb).val = i.val + 1 := by simp [kb]
  obtain ⟨a, ⟨qa, hqa⟩, ha'⟩ := hf ka
  obtain ⟨b, ⟨qb, hqb⟩, hb'⟩ := hf kb
  have hseg : ∀ (c : Fin m) (q : ℤ) (k : Fin n) (σ : ℂ), (ρ ^ q) (f c) = k →
      ((stepPerm u k).val = i.val + 1 ∧ σ = 1 ∨ (stepPerm u k).val = i.val ∧ σ = -1) →
      ∀ y : ℝ, |y| < 2 → crossingBox n i.val u.length w.length (y, σ) =
        stepLink w f hf c
          ((2 * Real.pi * ((u.length : ℝ) + 1 / 2) / w.length + q * (2 * Real.pi)) /
              minimalPeriod ρ (f c) -
            σ.re * (2 * Real.pi / (64 * w.length * minimalPeriod ρ (f c))) * y) := by
    intro c q k σ hk hσ y hy
    have hd : (0 : ℝ) < minimalPeriod ρ (f c) := Nat.cast_pos.2 (minimalPeriod_pos ρ _)
    have hℓ : (0 : ℝ) < w.length := Nat.cast_pos.2 (Nat.zero_lt_of_lt hj)
    have hy' := abs_lt.1 hy
    have hT : (u.length : ℝ) + 1 / 2 - σ.re * y / 64 ∈ Ico 0 (w.length : ℝ) := by
      rw [hwdef, length_stepList]
      have h0 := Nat.cast_nonneg (α := ℝ) u.length
      have h1 := Nat.cast_nonneg (α := ℝ) v.length
      rcases hσ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp <;> constructor <;> linarith
    rw [crossingBox_segment u i v hσ hy, stepLink_apply]
    have harg : (minimalPeriod ρ (f c) : ℝ) *
        ((2 * Real.pi * ((u.length : ℝ) + 1 / 2) / w.length + q * (2 * Real.pi)) /
            minimalPeriod ρ (f c) -
          σ.re * (2 * Real.pi / (64 * w.length * minimalPeriod ρ (f c))) * y) =
        2 * Real.pi * ((u.length : ℝ) + 1 / 2 - σ.re * y / 64) / w.length +
          q * (2 * Real.pi) := by
      field_simp
      ring
    rw [harg, apply_add_int_mul_two_pi ρ _
      (stepPos_add_two_pi w), hk, cyl_add_int_mul_two_pi, stepPos_depth w _ hT]
  refine ⟨a, b, ⟨?_, hinj, fun p hp => ?_, fun c t p hp e => ?_, ?_, ?_⟩, fun c t => ?_⟩
  · exact (contDiff_crossingBox _ _ _ _).contMDiff.contMDiffOn
  · rw [mfderiv_eq_fderiv]
    have hinjd := crossingBox_fderiv_injective (n := n) hi hj hp
    have hs : Surjective (fderiv ℝ (crossingBox n i.val u.length w.length) p) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        simp [Module.finrank_prod, Complex.finrank_real_complex])).1 hinjd
    exact ⟨hinjd, hs⟩
  · obtain ⟨q, t', ht', hpos⟩ := exists_stepPos_depth (n := n) (Nat.zero_lt_of_lt hj)
      ((minimalPeriod ρ (f c) : ℝ) * t)
    rw [stepLink_apply, hpos w rfl] at e
    obtain ⟨-, hσ⟩ := eq_of_mem_crossingBox u i v ht' hp e
    rcases hσ with ⟨hq, hz⟩ | ⟨hq, hz⟩
    · refine Or.inl ⟨hb' c ⟨q, (Equiv.eq_symm_apply _).2 (Fin.ext ?_)⟩, hz⟩
      exact hq
    · refine Or.inr ⟨ha' c ⟨q, (Equiv.eq_symm_apply _).2 (Fin.ext ?_)⟩, hz⟩
      exact hq
  · refine ⟨_, _, ?_, fun y hy => by
      simpa [w] using hseg b qb kb 1 hqb (.inl ⟨hkb, rfl⟩) y hy⟩
    have := minimalPeriod_pos ρ (f b)
    have : 0 < w.length := Nat.zero_lt_of_lt hj
    positivity
  · refine ⟨_, _, ?_, fun y hy => by
      simpa [w] using hseg a qa ka (-1) hqa (.inr ⟨hka, rfl⟩) y hy⟩
    have := minimalPeriod_pos ρ (f a)
    have : 0 < w.length := Nat.zero_lt_of_lt hj
    positivity
  · obtain ⟨q, t', ht', hpos⟩ := exists_stepPos_depth (n := n) (Nat.zero_lt_of_lt hj)
      ((minimalPeriod ρ (f c) : ℝ) * t)
    rw [stepLink_apply, stepLink_apply, hpos w rfl, stepPerm_switch,
      hpos _ hlen, stepPerm_switch, hlen]
    exact twistMap_stepStrand u i v hinj ht'

/-- The box of a crossing of words, with the closures before and after the twist. -/
theorem exists_isBox_crossing_of_words (x y : List (Fin (n - 1) × Bool)) {m : ℕ}
    (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, (stepPerm (x.map BraidStep.ofLetter ++
      straightStep i :: y.map BraidStep.ofLetter)).SameCycle (f c) k) :
    ∃ a b, IsBox (stepLink _ f hf) a b
        (crossingBox n i.val x.length (x ++ (i, true) :: y).length) ∧
      IsClosure (BraidGroup.mk n (FreeGroup.mk x) * BraidGroup.σ i *
        BraidGroup.mk n (FreeGroup.mk y)) (stepLink _ f hf) ∧
      ∀ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m,
        (∀ k t, L' k t = twistMap (crossingBox n i.val x.length (x ++ (i, true) :: y).length)
          (stepLink _ f hf k t)) →
          IsClosure (BraidGroup.mk n (FreeGroup.mk x) * (BraidGroup.σ i)⁻¹ *
            BraidGroup.mk n (FreeGroup.mk y)) L' := by
  have hmk : ∀ c : Bool, BraidGroup.mk n (FreeGroup.mk (x ++ (i, c) :: y)) =
      BraidGroup.mk n (FreeGroup.mk x) * BraidGroup.mk n (FreeGroup.mk [(i, c)]) *
        BraidGroup.mk n (FreeGroup.mk y) := fun c => by
    rw [← map_mul, ← map_mul, FreeGroup.mul_mk, FreeGroup.mul_mk, List.append_assoc,
      List.singleton_append]
  have hjoin : ∀ {b : Bool} {s : BraidStep n}, (BraidStep.ofLetter (i, b)).Joined s →
      List.Forall₂ BraidStep.Joined ((x ++ (i, b) :: y).map BraidStep.ofLetter)
        (x.map BraidStep.ofLetter ++ s :: y.map BraidStep.ofLetter) := fun {b s} hs => by
    rw [List.map_append, List.map_cons]
    exact List.rel_append (List.forall₂_same.2 fun a _ => .refl a)
      (.cons hs (List.forall₂_same.2 fun a _ => .refl a))
  obtain ⟨a, b, hbox, htwist⟩ := isBox_crossingBox (x.map BraidStep.ofLetter) i
    (y.map BraidStep.ofLetter) f hf (by rwa [stepPerm_switch])
  simp only [List.length_map, List.length_append, List.length_cons] at hbox htwist ⊢
  refine ⟨a, b, hbox, ?_, fun L' hL' => ?_⟩
  · have h := isClosure_stepLink (hjoin (joined_straightStep i)) f hf
    rw [hmk, show (FreeGroup.mk [(i, true)] : FreeGroup (Fin (n - 1))) = FreeGroup.of i from rfl,
      BraidGroup.mk_of] at h
    exact h
  · have hf₁ : ∀ k : Fin n, ∃! c : Fin m, (stepPerm (x.map BraidStep.ofLetter ++
        switchedStep i :: y.map BraidStep.ofLetter)).SameCycle (f c) k := by rwa [stepPerm_switch]
    obtain rfl : L' = stepLink _ f hf₁ :=
      Knot.Link.ext fun c t => (hL' c t).trans (htwist c t)
    have hf₂ : ∀ k : Fin n, ∃! c : Fin m, (stepPerm (x.map BraidStep.ofLetter ++
        (⟨i, true, crossPath fun _ => 1, isStepPath_crossPath contDiff_const one_ne_zero⟩ ::
          y.map BraidStep.ofLetter))).SameCycle (f c) k := by
      rw [stepPerm_append] at hf₁ ⊢
      exact hf₁
    have h := (isClosure_stepLink (hjoin (joined_straightStep_inv i)) f hf₂).of_isotopic
      (stepLink_isotopic (List.rel_append (List.forall₂_same.2 fun a _ => .refl a)
        (.cons (joined_switchedStep i) (List.forall₂_same.2 fun a _ => .refl a))) f hf₂ hf₁)
    rw [hmk, show (FreeGroup.mk [(i, false)] : FreeGroup (Fin (n - 1))) = (FreeGroup.of i)⁻¹
      from rfl, map_inv, BraidGroup.mk_of] at h
    exact h

end SeibergWitten.TorsionSide

end
