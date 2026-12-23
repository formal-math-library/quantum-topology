/-
Rotations of space by quaternions and turns that follow a moving direction.
-/
import Canon.RibbonGraph.Boundary
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Connected.PathConnected

/-!
# Turns of space that keep a vector upward

A quaternion `q ≠ 0` turns space by `v ↦ q v q⁻¹`. Let `n σ`, `σ ∈ [0, 1]`, be a continuous
family of nonzero covectors of space, thought of as the differential of a height, for which the
third coordinate vector is upward at both ends. Then a smooth family of quaternions `H (u, τ)`
exists which is `1` on three sides of the square of parameters and whose turns on the fourth
side keep the third coordinate vector upward all along. So a small coupon can follow the motion
of its centre while it stays upward, and its turn can be undone afterwards.

## Main definitions

* `RibbonGraphB.quatTurn`: the rotation by a quaternion.
* `RibbonGraphB.turnTime`: the time of the family of covectors at a time of the turn.

## Main statements

* `RibbonGraphB.exists_upright_turn`: the family of quaternions.
-/

open Set Filter
open scoped ContDiff Quaternion Topology

noncomputable section

namespace RibbonGraphB

/-- The sum of the products of the coordinates of two vectors of space. -/
def pairing (n v : ℝ × ℝ × ℝ) : ℝ :=
  n.1 * v.1 + n.2.1 * v.2.1 + n.2.2 * v.2.2

/-- A vector of space as a quaternion without real part. -/
def vecQuat (v : ℝ × ℝ × ℝ) : ℍ[ℝ] :=
  ⟨0, v.1, v.2.1, v.2.2⟩

@[simp] theorem re_vecQuat (v : ℝ × ℝ × ℝ) : (vecQuat v).re = 0 := rfl
@[simp] theorem imI_vecQuat (v : ℝ × ℝ × ℝ) : (vecQuat v).imI = v.1 := rfl
@[simp] theorem imJ_vecQuat (v : ℝ × ℝ × ℝ) : (vecQuat v).imJ = v.2.1 := rfl
@[simp] theorem imK_vecQuat (v : ℝ × ℝ × ℝ) : (vecQuat v).imK = v.2.2 := rfl

/-- The three imaginary coordinates of a quaternion. -/
def quatVec (q : ℍ[ℝ]) : ℝ × ℝ × ℝ :=
  (q.imI, q.imJ, q.imK)

/-- A vector conjugated by a quaternion: `q v q̄`. -/
def quatSandwich (q : ℍ[ℝ]) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  quatVec (q * vecQuat v * star q)

/-- The rotation of space by a quaternion. -/
def quatTurn (q : ℍ[ℝ]) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Quaternion.normSq q)⁻¹ • quatSandwich q v

/-- A conjugated vector has no real part. -/
theorem vecQuat_quatSandwich (q : ℍ[ℝ]) (v : ℝ × ℝ × ℝ) :
    vecQuat (quatSandwich q v) = q * vecQuat v * star q := by
  ext <;> simp [quatSandwich, quatVec]
  ring

/-- Conjugation by a product. -/
theorem quatSandwich_mul (p q : ℍ[ℝ]) (v : ℝ × ℝ × ℝ) :
    quatSandwich (p * q) v = quatSandwich p (quatSandwich q v) := by
  conv_rhs => rw [quatSandwich, vecQuat_quatSandwich]
  rw [quatSandwich, star_mul]
  simp only [mul_assoc]

/-- Conjugation by the conjugate is adjoint to conjugation. -/
theorem pairing_quatSandwich (q : ℍ[ℝ]) (n v : ℝ × ℝ × ℝ) :
    pairing n (quatSandwich q v) = pairing (quatSandwich (star q) n) v := by
  simp [pairing, quatSandwich, quatVec]
  ring

/-- The rotation by one is the identity. -/
theorem quatTurn_one (v : ℝ × ℝ × ℝ) : quatTurn 1 v = v := by
  simp [quatTurn, quatSandwich, quatVec]

/-- Rotations keep the sum of the squares of the coordinates. -/
theorem pairing_quatTurn_self {q : ℍ[ℝ]} (hq : q ≠ 0) (v : ℝ × ℝ × ℝ) :
    pairing (quatTurn q v) (quatTurn q v) = pairing v v := by
  have hN : ∀ w, pairing w w = Quaternion.normSq (vecQuat w) := fun w => by
    rw [Quaternion.normSq_def']
    simp [pairing]
    ring
  have hS : pairing (quatSandwich q v) (quatSandwich q v) =
      Quaternion.normSq q ^ 2 * pairing v v := by
    rw [hN, hN, vecQuat_quatSandwich, map_mul, map_mul, Quaternion.normSq_star]
    ring
  have h0 := Quaternion.normSq_ne_zero.2 hq
  calc pairing (quatTurn q v) (quatTurn q v)
      = (Quaternion.normSq q)⁻¹ ^ 2 * pairing (quatSandwich q v) (quatSandwich q v) := by
        simp [quatTurn, pairing]
        ring
    _ = pairing v v := by rw [hS]; field_simp

/-- The rotation by the inverse undoes the rotation. -/
theorem quatTurn_star_quatTurn {q : ℍ[ℝ]} (hq : q ≠ 0) (v : ℝ × ℝ × ℝ) :
    quatTurn (star q) (quatTurn q v) = v := by
  have hs : ∀ (c : ℝ) w, quatSandwich (star q) (c • w) = c • quatSandwich (star q) w := by
    intro c w
    ext <;> simp [quatSandwich, quatVec] <;> ring
  have hv : quatSandwich (star q) (quatSandwich q v) = Quaternion.normSq q ^ 2 • v := by
    rw [← quatSandwich_mul, Quaternion.star_mul_self]
    ext <;> simp [quatSandwich, quatVec] <;> ring
  have h0 := Quaternion.normSq_ne_zero.2 hq
  rw [quatTurn, quatTurn, hs, hv, Quaternion.normSq_star, smul_smul, smul_smul]
  rw [show (Quaternion.normSq q)⁻¹ * (Quaternion.normSq q)⁻¹ * Quaternion.normSq q ^ 2 = 1 by
    field_simp, one_smul]

/-- The imaginary and the real coordinates of a quaternion are smooth. -/
theorem contDiff_quat_coords :
    ContDiff ℝ ∞ (fun q : ℍ[ℝ] => q.re) ∧ ContDiff ℝ ∞ (fun q : ℍ[ℝ] => q.imI) ∧
      ContDiff ℝ ∞ (fun q : ℍ[ℝ] => q.imJ) ∧ ContDiff ℝ ∞ fun q : ℍ[ℝ] => q.imK :=
  ⟨(⟨⟨⟨fun q => q.re, fun _ _ => rfl⟩, fun _ _ => rfl⟩, Quaternion.continuous_re⟩ :
      ℍ[ℝ] →L[ℝ] ℝ).contDiff,
    (⟨⟨⟨fun q => q.imI, fun _ _ => rfl⟩, fun _ _ => rfl⟩, Quaternion.continuous_imI⟩ :
      ℍ[ℝ] →L[ℝ] ℝ).contDiff,
    (⟨⟨⟨fun q => q.imJ, fun _ _ => rfl⟩, fun _ _ => rfl⟩, Quaternion.continuous_imJ⟩ :
      ℍ[ℝ] →L[ℝ] ℝ).contDiff,
    (⟨⟨⟨fun q => q.imK, fun _ _ => rfl⟩, fun _ _ => rfl⟩, Quaternion.continuous_imK⟩ :
      ℍ[ℝ] →L[ℝ] ℝ).contDiff⟩

/-- The rotations depend smoothly on the quaternion and the vector. -/
theorem contDiffAt_quatTurn {p : ℍ[ℝ] × ℝ × ℝ × ℝ} (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℍ[ℝ] × ℝ × ℝ × ℝ => quatTurn z.1 z.2) p := by
  obtain ⟨h0, h1, h2, h3⟩ := contDiff_quat_coords
  have c0 := h0.comp (contDiff_fst (E := ℍ[ℝ]) (F := ℝ × ℝ × ℝ))
  have c1 := h1.comp (contDiff_fst (E := ℍ[ℝ]) (F := ℝ × ℝ × ℝ))
  have c2 := h2.comp (contDiff_fst (E := ℍ[ℝ]) (F := ℝ × ℝ × ℝ))
  have c3 := h3.comp (contDiff_fst (E := ℍ[ℝ]) (F := ℝ × ℝ × ℝ))
  have hN : ContDiff ℝ ∞ fun z : ℍ[ℝ] × ℝ × ℝ × ℝ => Quaternion.normSq z.1 := by
    simp only [Quaternion.normSq_def']
    exact (((c0.pow 2).add (c1.pow 2)).add (c2.pow 2)).add (c3.pow 2)
  have hS : ContDiff ℝ ∞ fun z : ℍ[ℝ] × ℝ × ℝ × ℝ => quatSandwich z.1 z.2 := by
    simp only [quatSandwich, quatVec, re_vecQuat, imI_vecQuat, imJ_vecQuat, imK_vecQuat, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    fun_prop
  exact (hN.contDiffAt.inv (Quaternion.normSq_ne_zero.2 hp)).smul hS.contDiffAt

/-- The quaternion form of the upward condition: the third coordinate vector, conjugated by `q`,
pairs positively with `n`. -/
def uprightForm (n : ℝ × ℝ × ℝ) (q : ℍ[ℝ]) : ℝ :=
  pairing n (quatSandwich q (0, 0, 1))

/-- The upward condition is continuous. -/
theorem continuous_uprightForm :
    Continuous fun z : (ℝ × ℝ × ℝ) × ℍ[ℝ] => uprightForm z.1 z.2 := by
  simp only [uprightForm, pairing, quatSandwich, quatVec, re_vecQuat, imI_vecQuat, imJ_vecQuat,
    imK_vecQuat, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  obtain ⟨h0, h1, h2, h3⟩ := contDiff_quat_coords
  have c0 := h0.continuous.comp (continuous_snd (X := ℝ × ℝ × ℝ) (Y := ℍ[ℝ]))
  have c1 := h1.continuous.comp (continuous_snd (X := ℝ × ℝ × ℝ) (Y := ℍ[ℝ]))
  have c2 := h2.continuous.comp (continuous_snd (X := ℝ × ℝ × ℝ) (Y := ℍ[ℝ]))
  have c3 := h3.continuous.comp (continuous_snd (X := ℝ × ℝ × ℝ) (Y := ℍ[ℝ]))
  simp only [Function.comp_def] at c0 c1 c2 c3
  fun_prop

/-- A quaternion satisfying the upward condition is not zero, and its rotation carries the third
coordinate vector upward. -/
theorem pairing_quatTurn_pos {n : ℝ × ℝ × ℝ} {q : ℍ[ℝ]} (h : 0 < uprightForm n q) :
    q ≠ 0 ∧ 0 < pairing n (quatTurn q (0, 0, 1)) := by
  have hq : q ≠ 0 := by
    rintro rfl
    simp [uprightForm, pairing, quatSandwich, quatVec] at h
  refine ⟨hq, ?_⟩
  have h0 : 0 < Quaternion.normSq q :=
    (Quaternion.normSq_nonneg (a := q)).lt_of_ne' (Quaternion.normSq_ne_zero.2 hq)
  have : pairing n (quatTurn q (0, 0, 1)) = (Quaternion.normSq q)⁻¹ * uprightForm n q := by
    simp [quatTurn, pairing, uprightForm]
    ring
  rw [this]
  exact mul_pos (inv_pos.2 h0) h

/-- The quaternion that turns the unit vector `m` onto the unit vector `n`. -/
def turnTowards (m n : ℝ × ℝ × ℝ) : ℍ[ℝ] :=
  1 - vecQuat n * vecQuat m

/-- Turning along a moving unit vector keeps the upward condition. -/
theorem uprightForm_turnTowards_mul {m n : ℝ × ℝ × ℝ} (hm : pairing m m = 1)
    (hn : pairing n n = 1) (q : ℍ[ℝ]) :
    uprightForm n (turnTowards m n * q) =
      Quaternion.normSq (turnTowards m n) * uprightForm m q := by
  have hsq : ∀ w, pairing w w = 1 → vecQuat w * vecQuat w = -1 := fun w hw => by
    simp only [pairing] at hw
    ext <;> simp [] <;> linarith
  set g := turnTowards m n with hg
  have hng : vecQuat n * g = g * vecQuat m := by
    rw [hg, turnTowards, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, hsq n hn, mul_assoc,
      hsq m hm]
    simp [add_comm]
  have key : quatSandwich (star g) n = Quaternion.normSq g • m := by
    rw [quatSandwich, star_star, mul_assoc, hng, ← mul_assoc, Quaternion.star_mul_self]
    ext <;> simp [quatVec]
  rw [uprightForm, uprightForm, quatSandwich_mul, pairing_quatSandwich g, key]
  simp [pairing]
  ring

/-- Along a continuous path of unit vectors the upward condition can be carried continuously. -/
theorem exists_upright_path {n : ℝ → ℝ × ℝ × ℝ} (hn : Continuous n)
    (hn1 : ∀ σ, pairing (n σ) (n σ) = 1) (h0 : 0 < (n 0).2.2) :
    ∃ q : ℝ → ℍ[ℝ], Continuous q ∧ q 0 = 1 ∧ ∀ σ ∈ Icc (0 : ℝ) 1, 0 < uprightForm (n σ) (q σ) := by
  -- on short intervals the vector stays near
  obtain ⟨δ, hδ, hnear⟩ : ∃ δ > 0, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ σ' ∈ Icc (0 : ℝ) 1,
      |σ - σ'| < δ → 0 < 1 + pairing (n σ') (n σ) := by
    have hc : IsCompact ((fun σ => (σ, σ)) '' Icc (0 : ℝ) 1) :=
      isCompact_Icc.image (continuous_id.prodMk continuous_id)
    have ho : IsOpen {p : ℝ × ℝ | 0 < 1 + pairing (n p.2) (n p.1)} :=
      isOpen_lt continuous_const (by unfold pairing; fun_prop)
    obtain ⟨δ, hδ, hsub⟩ := hc.exists_thickening_subset_open ho (by
      rintro _ ⟨σ, -, rfl⟩
      show 0 < 1 + pairing (n σ) (n σ)
      rw [hn1]
      norm_num)
    refine ⟨δ, hδ, fun σ hσ σ' _ h => ?_⟩
    have hp := hsub ((Metric.mem_thickening_iff (x := (σ, σ'))).2 ⟨(σ, σ), ⟨σ, hσ, rfl⟩, ?_⟩)
    · exact hp
    simp only [Prod.dist_eq, dist_self, Real.dist_eq, abs_sub_comm σ' σ]
    exact max_lt hδ h
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  set h : ℝ := 1 / (N + 1) with hh
  have hh0 : 0 < h := by positivity
  have step : ∀ j : ℕ, j ≤ N + 1 → ∃ q : ℝ → ℍ[ℝ], Continuous q ∧ q 0 = 1 ∧
      ∀ σ ∈ Icc (0 : ℝ) (j * h), 0 < uprightForm (n σ) (q σ) := by
    intro j
    induction j with
    | zero =>
      refine fun _ => ⟨fun _ => 1, continuous_const, rfl, fun σ hσ => ?_⟩
      obtain rfl : σ = 0 := by
        simp only [Nat.cast_zero, zero_mul] at hσ
        exact le_antisymm hσ.2 hσ.1
      simpa [uprightForm, pairing, quatSandwich, quatVec] using h0
    | succ j ih =>
      intro hj
      obtain ⟨q, hq, hq0, hqp⟩ := ih (Nat.le_of_succ_le hj)
      have hj1 : ((j + 1 : ℕ) : ℝ) * h ≤ 1 := by
        rw [hh, mul_one_div, div_le_one (by positivity)]
        exact_mod_cast hj
      refine ⟨fun σ => if σ ≤ j * h then q σ
        else (2⁻¹ : ℝ) • (turnTowards (n (j * h)) (n σ) * q (j * h)), ?_, ?_, fun σ hσ => ?_⟩
      · refine Continuous.if_le hq ?_ continuous_id continuous_const fun σ hσ => ?_
        · have : Continuous fun σ => vecQuat (n σ) := by
            have e : (fun σ => vecQuat (n σ)) = fun σ =>
                (n σ).1 • vecQuat (1, 0, 0) + (n σ).2.1 • vecQuat (0, 1, 0) +
                  (n σ).2.2 • vecQuat (0, 0, 1) := by
              funext σ
              ext <;> simp
            rw [e]
            fun_prop
          simp only [turnTowards]
          fun_prop
        · subst hσ
          have h1 := hn1 ((j : ℝ) * h)
          simp only [pairing] at h1
          have e : turnTowards (n (j * h)) (n (j * h)) = 2 := by
            rw [turnTowards, show (2 : ℍ[ℝ]) = 1 - (-1) by norm_num]
            congr 1
            ext <;> simp [] <;> linarith
          rw [e, two_mul, smul_add, ← add_smul]
          norm_num
      · simp [hq0, mul_nonneg (Nat.cast_nonneg j) hh0.le]
      · by_cases hσj : σ ≤ j * h
        · simp only [if_pos hσj]
          exact hqp σ ⟨hσ.1, hσj⟩
        · simp only [if_neg hσj]
          push Not at hσj
          have hσ1 : σ ≤ 1 := hσ.2.trans hj1
          have hjm : (j : ℝ) * h ∈ Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg (Nat.cast_nonneg j) hh0.le, hσj.le.trans hσ1⟩
          have hlt : |σ - j * h| < δ := by
            rw [abs_of_pos (sub_pos.2 hσj)]
            push_cast at hσ
            linarith [hσ.2, hN]
          have hg : 0 < (turnTowards (n (j * h)) (n σ)).re := by
            have := hnear σ ⟨hσ.1, hσ1⟩ _ hjm hlt
            simp only [turnTowards, pairing] at this ⊢
            simp
            linarith
          have hgn : 0 < Quaternion.normSq (turnTowards (n (j * h)) (n σ)) :=
            (Quaternion.normSq_nonneg (a := turnTowards (n (j * h)) (n σ))).lt_of_ne'
              (Quaternion.normSq_ne_zero.2 fun e => by simp [e] at hg)
          have hhalf : ∀ (m : ℝ × ℝ × ℝ) (z : ℍ[ℝ]),
              uprightForm m ((2⁻¹ : ℝ) • z) = 4⁻¹ * uprightForm m z := fun m z => by
            simp [uprightForm, pairing, quatSandwich, quatVec]
            ring
          rw [hhalf, uprightForm_turnTowards_mul (hn1 _) (hn1 _)]
          exact mul_pos (by norm_num)
            (mul_pos hgn (hqp _ ⟨mul_nonneg (Nat.cast_nonneg j) hh0.le, le_rfl⟩))
  obtain ⟨q, hq, hq0, hqp⟩ := step (N + 1) le_rfl
  refine ⟨q, hq, hq0, fun σ hσ => hqp σ ⟨hσ.1, hσ.2.trans ?_⟩⟩
  rw [hh]
  push_cast
  rw [mul_one_div, div_self (by positivity)]

/-- For a vector with positive third coordinate, the quaternions satisfying the upward condition
are joined to one among themselves. -/
theorem joinedIn_uprightForm {n : ℝ × ℝ × ℝ} (hn : pairing n n = 1) (h3 : 0 < n.2.2) {q : ℍ[ℝ]}
    (hq : 0 < uprightForm n q) : JoinedIn {z | 0 < uprightForm n z} q 1 := by
  set e : ℝ × ℝ × ℝ := (0, 0, 1) with he
  set g := turnTowards e n with hg
  have he1 : pairing e e = 1 := by simp [pairing, he]
  have hg0 : 0 < Quaternion.normSq g := by
    refine (Quaternion.normSq_nonneg (a := g)).lt_of_ne' (Quaternion.normSq_ne_zero.2 fun h => ?_)
    have := congrArg (fun z : ℍ[ℝ] => z.re) h
    simp [hg, turnTowards, he] at this
    linarith
  have heform : ∀ z : ℍ[ℝ], uprightForm e z =
      z.re ^ 2 + z.imK ^ 2 - z.imI ^ 2 - z.imJ ^ 2 := fun z => by
    simp [uprightForm, pairing, quatSandwich, quatVec, he]
    ring
  have hline : ∀ (a b : ℍ[ℝ]),
      (∀ s ∈ Icc (0 : ℝ) 1, 0 < uprightForm e ((1 - s) • a + s • b)) →
      JoinedIn {z | 0 < uprightForm n z} (g * a) (g * b) := by
    intro a b h
    refine JoinedIn.ofLine (f := fun s : ℝ => g * ((1 - s) • a + s • b)) ?_ (by simp) (by simp) ?_
    · exact (continuous_const.mul (by fun_prop)).continuousOn
    · rintro _ ⟨s, hs, rfl⟩
      show 0 < uprightForm n (g * _)
      rw [uprightForm_turnTowards_mul he1 hn]
      exact mul_pos hg0 (h s hs)
  set h := g⁻¹ * q with hh
  have hgne : g ≠ 0 := fun e' => by simp [e'] at hg0
  have hq' : g * h = q := by rw [hh, ← mul_assoc, mul_inv_cancel₀ hgne, one_mul]
  have hh0 : 0 < uprightForm e h := by
    have := hq
    rw [← hq', uprightForm_turnTowards_mul he1 hn] at this
    exact pos_of_mul_pos_right this hg0.le
  set t : ℝ := if 0 ≤ h.imK then 1 else -1 with ht
  -- drop the first two imaginary coordinates, then go around the origin
  have j1 := hline h (h.re • (1 : ℍ[ℝ]) + vecQuat (0, 0, h.imK)) fun s hs => by
    rw [heform] at hh0 ⊢
    simp
    nlinarith [sq_nonneg h.imI, sq_nonneg h.imJ, mul_nonneg hs.1 (sub_nonneg.2 hs.2),
      sq_nonneg (1 - s), mul_le_mul_of_nonneg_right (show (1 - s) ^ 2 ≤ 1 by nlinarith [hs.1, hs.2])
        (add_nonneg (sq_nonneg h.imI) (sq_nonneg h.imJ))]
  have j2 := hline (h.re • (1 : ℍ[ℝ]) + vecQuat (0, 0, h.imK)) (vecQuat (0, 0, t)) fun s hs => by
    rw [heform] at hh0 ⊢
    simp [ht]
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simp
      nlinarith [sq_nonneg h.imI, sq_nonneg h.imJ]
    · split_ifs with hk
      · have : 0 < (1 - s) * h.imK + s := by nlinarith [mul_nonneg (sub_nonneg.2 hs.2) hk]
        nlinarith [sq_nonneg ((1 - s) * h.re)]
      · have : (1 - s) * h.imK + -s < 0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs.2) (not_le.1 hk).le]
        nlinarith [sq_nonneg ((1 - s) * h.re)]
  have j3 := hline (vecQuat (0, 0, t)) 1 fun s hs => by
    rw [heform]
    simp [ht]
    split_ifs <;> nlinarith [hs.1, hs.2]
  -- turn the last vector back
  have j4 : JoinedIn {z | 0 < uprightForm n z} (g * 1) 1 := by
    refine JoinedIn.ofLine (f := fun s : ℝ => 1 + (1 - s) • (g - 1)) ?_ (by simp) (by simp) ?_
    · exact (by fun_prop : Continuous _).continuousOn
    · rintro _ ⟨s, hs, rfl⟩
      have hform : uprightForm n (1 + (1 - s) • (g - 1)) =
          n.2.2 * (1 + (1 - s) ^ 2) + 2 * (1 - s) := by
        simp only [pairing] at hn
        simp [hg, turnTowards, uprightForm, pairing, quatSandwich, quatVec, he]
        linear_combination (2 * (1 - s) + (1 - s) ^ 2 * n.2.2) * hn
      show 0 < uprightForm n _
      rw [hform]
      nlinarith [hs.1, hs.2, sq_nonneg (1 - s)]
  have := (j1.trans j2).trans (j3.trans j4)
  rwa [hq'] at this

/-- A continuous path of quaternions on the unit interval is near a smooth one with the same
ends. -/
theorem exists_contDiff_near {q : ℝ → ℍ[ℝ]} (hq : Continuous q) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℝ → ℍ[ℝ], ContDiff ℝ ∞ Q ∧ Q 0 = q 0 ∧ Q 1 = q 1 ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, ‖Q σ - q σ‖ < ε := by
  obtain ⟨hre, hI, hJ, hK⟩ := contDiff_quat_coords
  have hε8 : 0 < ε / 16 := by linarith
  obtain ⟨P0, hP0⟩ := exists_polynomial_near_of_continuousOn 0 1 _
    (hre.continuous.comp hq).continuousOn _ hε8
  obtain ⟨P1, hP1⟩ := exists_polynomial_near_of_continuousOn 0 1 _
    (hI.continuous.comp hq).continuousOn _ hε8
  obtain ⟨P2, hP2⟩ := exists_polynomial_near_of_continuousOn 0 1 _
    (hJ.continuous.comp hq).continuousOn _ hε8
  obtain ⟨P3, hP3⟩ := exists_polynomial_near_of_continuousOn 0 1 _
    (hK.continuous.comp hq).continuousOn _ hε8
  set P : ℝ → ℍ[ℝ] := fun σ => P0.eval σ • (1 : ℍ[ℝ]) + P1.eval σ • vecQuat (1, 0, 0) +
    P2.eval σ • vecQuat (0, 1, 0) + P3.eval σ • vecQuat (0, 0, 1) with hP
  have hev : ∀ R : Polynomial ℝ, ContDiff ℝ ∞ fun σ => R.eval σ := fun R => by
    simp_rw [Polynomial.eval_eq_sum_range]
    fun_prop
  have hPc : ContDiff ℝ ∞ P :=
    ((((hev P0).smul contDiff_const).add ((hev P1).smul contDiff_const)).add
      ((hev P2).smul contDiff_const)).add ((hev P3).smul contDiff_const)
  have hnorm : ∀ z : ℍ[ℝ], ‖z‖ ≤ |z.re| + |z.imI| + |z.imJ| + |z.imK| := fun z => by
    have h2 : ‖z‖ * ‖z‖ = z.re ^ 2 + z.imI ^ 2 + z.imJ ^ 2 + z.imK ^ 2 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    refine (abs_le_of_sq_le_sq' ?_ ?_).2
    · rw [sq, h2]
      nlinarith [sq_abs z.re, sq_abs z.imI, sq_abs z.imJ, sq_abs z.imK, abs_nonneg z.re,
        abs_nonneg z.imI, abs_nonneg z.imJ, abs_nonneg z.imK]
    · positivity
  have hPnear : ∀ σ ∈ Icc (0 : ℝ) 1, ‖P σ - q σ‖ ≤ ε / 4 := fun σ hσ => by
    refine (hnorm _).trans ?_
    have a := (hP0 σ hσ).le
    have b := (hP1 σ hσ).le
    have c := (hP2 σ hσ).le
    have d := (hP3 σ hσ).le
    simp only [Function.comp] at a b c d
    simp [hP]
    linarith
  set Q : ℝ → ℍ[ℝ] := fun σ => P σ + (1 - σ) • (q 0 - P 0) + σ • (q 1 - P 1) with hQ
  have hQc : ContDiff ℝ ∞ Q :=
    (hPc.add ((contDiff_const.sub contDiff_id).smul contDiff_const)).add
      (contDiff_id.smul contDiff_const)
  refine ⟨Q, hQc, by simp [hQ], by simp [hQ], fun σ hσ => ?_⟩
  have e : Q σ - q σ = (P σ - q σ) + ((1 - σ) • (q 0 - P 0) + σ • (q 1 - P 1)) := by
    simp only [hQ]
    abel
  have a := hPnear σ hσ
  have b := hPnear 0 ⟨le_rfl, zero_le_one⟩
  have c := hPnear 1 ⟨zero_le_one, le_rfl⟩
  have d : ‖(1 - σ) • (q 0 - P 0) + σ • (q 1 - P 1)‖ ≤ ε / 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_sub_rev (q 0),
      norm_sub_rev (q 1), abs_of_nonneg (sub_nonneg.2 hσ.2), abs_of_nonneg hσ.1]
    nlinarith [hσ.1, hσ.2, norm_nonneg (P 0 - q 0), norm_nonneg (P 1 - q 1)]
  rw [e]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Along a continuous path of unit vectors that stands still after the time `1 / 2`, upward at
both ends, there is a smooth path of quaternions from one to one satisfying the upward
condition. -/
theorem exists_contDiff_upright {m : ℝ → ℝ × ℝ × ℝ} (hmc : Continuous m)
    (hm1 : ∀ σ, pairing (m σ) (m σ) = 1) (hm0 : 0 < (m 0).2.2) (hm13 : 0 < (m 1).2.2)
    (hhalf : ∀ σ, 1 / 2 ≤ σ → m σ = m 1) :
    ∃ Q : ℝ → ℍ[ℝ], ContDiff ℝ ∞ Q ∧ Q 0 = 1 ∧ Q 1 = 1 ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, 0 < uprightForm (m σ) (Q σ) := by
  -- a continuous upward path from one to one
  obtain ⟨q₁, hq₁, hq₁0, hq₁p⟩ := exists_upright_path hmc hm1 hm0
  have hhalf' : 0 < uprightForm (m 1) (q₁ (1 / 2)) := by
    rw [← hhalf (1 / 2) le_rfl]
    exact hq₁p _ ⟨by norm_num, by norm_num⟩
  obtain ⟨γ, hγ⟩ := joinedIn_uprightForm (hm1 1) hm13 hhalf'
  set q₂ : ℝ → ℍ[ℝ] := fun σ => if σ ≤ 1 / 2 then q₁ σ else γ.extend (2 * σ - 1) with hq₂
  have hq₂c : Continuous q₂ := Continuous.if_le hq₁
    (γ.continuous_extend.comp (by fun_prop)) continuous_id continuous_const fun σ hσ => by
      rw [hσ]
      norm_num
  have hq₂p : ∀ σ ∈ Icc (0 : ℝ) 1, 0 < uprightForm (m σ) (q₂ σ) := fun σ hσ => by
    by_cases h : σ ≤ 1 / 2
    · simp only [hq₂, if_pos h]
      exact hq₁p σ hσ
    · simp only [hq₂, if_neg h]
      have hmem : 2 * σ - 1 ∈ unitInterval := ⟨by linarith, by linarith [hσ.2]⟩
      rw [hhalf σ (by linarith), γ.extend_apply hmem]
      exact hγ ⟨_, hmem⟩
  have hq₂0 : q₂ 0 = 1 := by simp [hq₂, hq₁0]
  have hq₂1 : q₂ 1 = 1 := by
    simp only [hq₂, if_neg (show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num)]
    norm_num
  -- a smooth one
  obtain ⟨ε, hε, hεp⟩ : ∃ ε > 0, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ z : ℍ[ℝ], ‖z - q₂ σ‖ < ε →
      0 < uprightForm (m σ) z := by
    have hc : IsCompact ((fun σ => (σ, q₂ σ)) '' Icc (0 : ℝ) 1) :=
      isCompact_Icc.image (continuous_id.prodMk hq₂c)
    have ho : IsOpen {p : ℝ × ℍ[ℝ] | 0 < uprightForm (m p.1) p.2} :=
      isOpen_lt continuous_const
        (continuous_uprightForm.comp ((hmc.comp continuous_fst).prodMk continuous_snd))
    obtain ⟨ε, hε, hsub⟩ := hc.exists_thickening_subset_open ho (by
      rintro _ ⟨σ, hσ, rfl⟩
      exact hq₂p σ hσ)
    refine ⟨ε, hε, fun σ hσ z hz => hsub
      ((Metric.mem_thickening_iff (x := (σ, z))).2 ⟨(σ, q₂ σ), ⟨σ, hσ, rfl⟩, ?_⟩)⟩
    rw [Prod.dist_eq, dist_self, dist_eq_norm]
    exact max_lt hε hz
  obtain ⟨Q, hQc, hQ0', hQ1', hQn⟩ := exists_contDiff_near hq₂c hε
  have hQp : ∀ σ ∈ Icc (0 : ℝ) 1, 0 < uprightForm (m σ) (Q σ) := fun σ hσ =>
    hεp σ hσ _ (hQn σ hσ)
  exact ⟨Q, hQc, hQ0'.trans hq₂0, hQ1'.trans hq₂1, hQp⟩

/-- A smooth path of nonzero quaternions from one to one is contracted smoothly, through paths
with the same property, to the path that stands still. -/
theorem exists_contraction {Q : ℝ → ℍ[ℝ]} (hQc : ContDiff ℝ ∞ Q) (hQ0 : Q 0 = 1) (hQ1 : Q 1 = 1)
    (hQne : ∀ σ ∈ Icc (0 : ℝ) 1, Q σ ≠ 0) :
    ∃ H : ℝ × ℝ → ℍ[ℝ], ContDiff ℝ ∞ H ∧ (∀ p, H p ≠ 0) ∧ (∀ u τ, τ ≤ 0 → H (u, τ) = 1) ∧
      (∀ u τ, 1 ≤ τ → H (u, τ) = 1) ∧ (∀ u τ, 1 ≤ u → H (u, τ) = 1) ∧
      ∀ u τ, u ≤ 0 → H (u, τ) = Q (Real.smoothTransition τ) := by
  -- a direction that the path misses, towards which it is contracted
  obtain ⟨p, hp⟩ := (ContDiff.dense_compl_range_of_finrank_lt_finrank
    (f := fun z : ℝ × ℝ => z.1 • Q z.2)
    ((contDiff_fst.smul ((hQc.comp contDiff_snd).of_le (m := 1) (by simp))).of_le le_rfl)
    (by rw [Module.finrank_prod, Module.finrank_self, Quaternion.finrank_eq_four]; norm_num)).nonempty
  have hpne : p ≠ 0 := fun h => hp ⟨(0, 0), by simp [h]⟩
  set T : ℝ → ℍ[ℝ] → ℍ[ℝ] := fun u z => (1 - u) • z + u • (-p) with hT
  have hTne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (0 : ℝ) 1, T u (Q σ) ≠ 0 := by
    intro u hu σ hσ h
    rcases eq_or_ne u 0 with rfl | hu0
    · simp [hT] at h
      exact hQne σ hσ h
    · refine hp ⟨((1 - u) / u, σ), ?_⟩
      simp only [hT, smul_neg, add_neg_eq_zero] at h
      show ((1 - u) / u) • Q σ = p
      rw [div_eq_inv_mul, mul_smul, h, inv_smul_smul₀ hu0]
  set st : ℝ → ℝ := Real.smoothTransition with hst
  have hst01 : ∀ x, st x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hT1 : ∀ u ∈ Icc (0 : ℝ) 1, T u 1 ≠ 0 := fun u hu => by
    rw [← hQ0]; exact hTne u hu 0 h01
  have hstd : ContDiff ℝ ∞ st := Real.smoothTransition.contDiff
  refine ⟨fun z => T (st z.1) (Q (st z.2)) * (T (st z.1) 1)⁻¹, ?_, fun z => mul_ne_zero
    (hTne _ (hst01 _) _ (hst01 _)) (inv_ne_zero (hT1 _ (hst01 _))), ?_, ?_, ?_, ?_⟩
  · have hu : ContDiff ℝ ∞ fun z : ℝ × ℝ => st z.1 := hstd.comp contDiff_fst
    have hA : ContDiff ℝ ∞ fun z : ℝ × ℝ => T (st z.1) (Q (st z.2)) :=
      ((contDiff_const.sub hu).smul (hQc.comp (hstd.comp contDiff_snd))).add (hu.smul contDiff_const)
    have hB : ContDiff ℝ ∞ fun z : ℝ × ℝ => T (st z.1) 1 :=
      ((contDiff_const.sub hu).smul contDiff_const).add (hu.smul contDiff_const)
    refine hA.mul ?_
    obtain ⟨r0, r1, r2, r3⟩ := contDiff_quat_coords
    have hN : ContDiff ℝ ∞ fun w : ℍ[ℝ] => Quaternion.normSq w := by
      simp only [Quaternion.normSq_def']
      exact (((r0.pow 2).add (r1.pow 2)).add (r2.pow 2)).add (r3.pow 2)
    show ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      (Quaternion.normSq (T (st z.1) 1))⁻¹ • star (T (st z.1) 1)
    have hstar : ContDiff ℝ ∞ fun w : ℍ[ℝ] => star w := by
      have e : (fun w : ℍ[ℝ] => star w) = fun w => (2 * w.re) • (1 : ℍ[ℝ]) - w := by
        funext w
        ext <;> simp [two_mul]
      rw [e]
      exact ((contDiff_const.mul r0).smul contDiff_const).sub contDiff_id
    exact ((hN.comp hB).inv fun z => Quaternion.normSq_ne_zero.2 (hT1 _ (hst01 z.1))).smul
      (hstar.comp hB)
  · intro u τ hτ
    simp only [hst, Real.smoothTransition.zero_of_nonpos hτ, hQ0]
    exact mul_inv_cancel₀ (hT1 _ (hst01 _))
  · intro u τ hτ
    simp only [hst, Real.smoothTransition.one_of_one_le hτ, hQ1]
    exact mul_inv_cancel₀ (hT1 _ (hst01 _))
  · intro u τ hu
    simp only [hst, Real.smoothTransition.one_of_one_le hu, hT, sub_self, zero_smul, one_smul,
      zero_add]
    exact mul_inv_cancel₀ (neg_ne_zero.2 hpne)
  · intro u τ hu
    simp [hst, Real.smoothTransition.zero_of_nonpos hu, hT]

/-- The time of the family of covectors at the time `τ` of the turn: it ends at `1` halfway. -/
def turnTime (τ : ℝ) : ℝ :=
  Real.smoothTransition (2 * Real.smoothTransition τ)

/-- **Turns that keep a vector upward and can be undone.** For a continuous family of nonzero
covectors for which the third coordinate vector is upward at both ends, a smooth family of
nonzero quaternions is `1` on the sides `τ ≤ 0`, `τ ≥ 1` and `u ≥ 1` of the square of parameters,
and on the side `u ≤ 0`, where they do not depend on `u`, its turns keep the third coordinate
vector upward. -/
theorem exists_upright_turn {n : ℝ → ℝ × ℝ × ℝ} (hn : ContinuousOn n (Icc 0 1))
    (hne : ∀ σ ∈ Icc (0 : ℝ) 1, n σ ≠ 0) (h0 : 0 < (n 0).2.2) (h1 : 0 < (n 1).2.2) :
    ∃ H : ℝ × ℝ → ℍ[ℝ], ContDiff ℝ ∞ H ∧ (∀ p, H p ≠ 0) ∧ (∀ u τ, τ ≤ 0 → H (u, τ) = 1) ∧
      (∀ u τ, 1 ≤ τ → H (u, τ) = 1) ∧ (∀ u τ, 1 ≤ u → H (u, τ) = 1) ∧
      (∀ u τ, u ≤ 0 → H (u, τ) = H (0, τ)) ∧
      ∀ τ, 0 < pairing (n (turnTime τ)) (quatTurn (H (0, τ)) (0, 0, 1)) := by
  -- the unit covectors at the times of the whole motion
  set κ : ℝ → ℝ := fun σ => Real.smoothTransition (2 * σ) with hκ
  have hκc : Continuous κ := Real.smoothTransition.continuous.comp (continuous_const.mul continuous_id)
  have hκm : ∀ σ, κ σ ∈ Icc (0 : ℝ) 1 := fun σ =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hnκ : Continuous fun σ => n (κ σ) := hn.comp_continuous hκc hκm
  set L : ℝ → ℝ := fun σ => Real.sqrt (pairing (n (κ σ)) (n (κ σ))) with hL
  have hLpos : ∀ σ, 0 < L σ := fun σ => by
    refine Real.sqrt_pos.2 ?_
    have := hne _ (hκm σ)
    simp only [pairing]
    rcases eq_or_ne (n (κ σ)).1 0 with a | a
    · rcases eq_or_ne (n (κ σ)).2.1 0 with b | b
      · rcases eq_or_ne (n (κ σ)).2.2 0 with c | c
        · exact absurd (Prod.ext a (Prod.ext b c)) this
        · nlinarith [mul_self_pos.2 c]
      · nlinarith [mul_self_pos.2 b, mul_self_nonneg (n (κ σ)).2.2]
    · nlinarith [mul_self_pos.2 a, mul_self_nonneg (n (κ σ)).2.1, mul_self_nonneg (n (κ σ)).2.2]
  set m : ℝ → ℝ × ℝ × ℝ := fun σ => (L σ)⁻¹ • n (κ σ) with hm
  have hmc : Continuous m := by
    refine (Continuous.inv₀ ?_ fun σ => (hLpos σ).ne').smul hnκ
    have hp : Continuous fun w : ℝ × ℝ × ℝ => pairing w w := by unfold pairing; fun_prop
    exact Real.continuous_sqrt.comp (hp.comp hnκ)
  have hm1 : ∀ σ, pairing (m σ) (m σ) = 1 := fun σ => by
    have hsq : L σ ^ 2 = pairing (n (κ σ)) (n (κ σ)) := Real.sq_sqrt (by
      simp only [pairing]; nlinarith [mul_self_nonneg (n (κ σ)).1, mul_self_nonneg (n (κ σ)).2.1,
        mul_self_nonneg (n (κ σ)).2.2])
    calc pairing (m σ) (m σ) = (L σ)⁻¹ ^ 2 * pairing (n (κ σ)) (n (κ σ)) := by
          simp [hm, pairing]; ring
      _ = 1 := by rw [← hsq]; field_simp [(hLpos σ).ne']
  have hm0 : 0 < (m 0).2.2 := by
    have e : κ 0 = 0 := by simp [hκ]
    simp only [hm, Prod.smul_snd, smul_eq_mul, e]
    exact mul_pos (inv_pos.2 (hLpos 0)) h0
  have hhalf : ∀ σ, 1 / 2 ≤ σ → m σ = m 1 := fun σ hσ => by
    have e : ∀ ρ, 1 / 2 ≤ ρ → κ ρ = 1 := fun ρ hρ =>
      Real.smoothTransition.one_of_one_le (by linarith)
    simp only [hm, hL, e σ hσ, e 1 (by norm_num)]
  have hm13 : 0 < (m 1).2.2 := by
    have e : κ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [hm, Prod.smul_snd, smul_eq_mul, e]
    exact mul_pos (inv_pos.2 (hLpos 1)) h1
  obtain ⟨Q, hQc, hQ0, hQ1, hQp⟩ := exists_contDiff_upright hmc hm1 hm0 hm13 hhalf
  obtain ⟨H, hH, hne', h0', h1', h2', h3'⟩ := exists_contraction hQc hQ0 hQ1 fun σ hσ =>
    (pairing_quatTurn_pos (hQp σ hσ)).1
  refine ⟨H, hH, hne', h0', h1', h2', fun u τ hu => by rw [h3' u τ hu, h3' 0 τ le_rfl],
    fun τ => ?_⟩
  rw [h3' 0 τ le_rfl]
  have hτ : Real.smoothTransition τ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
  have h := (pairing_quatTurn_pos (hQp _ hτ)).2
  have hL' := hLpos (Real.smoothTransition τ)
  have : pairing (m (Real.smoothTransition τ))
      (quatTurn (Q (Real.smoothTransition τ)) (0, 0, 1)) = (L (Real.smoothTransition τ))⁻¹ *
        pairing (n (turnTime τ)) (quatTurn (Q (Real.smoothTransition τ)) (0, 0, 1)) := by
    simp [hm, pairing, hκ, turnTime]
    ring
  rw [this] at h
  exact pos_of_mul_pos_right h (inv_pos.2 hL').le

end RibbonGraphB

end
