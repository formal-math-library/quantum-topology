/-
Isometries of four-space as pairs of unit quaternions.
-/
import Canon.Lemmas.Quaternion.AdPair
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Isometries of the quaternions

A linear isometry of the quaternions is `x ↦ p x q̄` or `x ↦ p x̄ q̄` for unit quaternions `p` and
`q`. The maps of the second kind fix a vector that is not zero, and so do those of the first kind
when `p` and `q` have equal real parts.

## Main results

* `Quaternion.exists_isometry_eq`: the two kinds.
* `Quaternion.exists_fixed_star`: the second kind has a fixed vector.
* `Quaternion.exists_ne_zero_mul_eq_mul`: equal real parts give a fixed vector.
* `Quaternion.eq_or_neg_of_forall_mul_star`: only `±(1, 1)` act trivially.
-/

open Metric
open scoped Quaternion RealInnerProductSpace

noncomputable section

namespace Quaternion

theorem mul_self_eq_neg_one {u : ℍ[ℝ]} (h0 : u.re = 0) (h : ‖u‖ = 1) : u * u = -1 := by
  have hu : star u = -u := by ext <;> simp [h0]
  have h1 : u * star u = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h]; simp
  rw [hu, mul_neg] at h1
  exact neg_eq_iff_eq_neg.1 h1

/-- An orthogonal map that fixes `1` is a conjugation, or a conjugation after the conjugate. -/
theorem exists_conj_of_map_one (R : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (h1 : R 1 = 1) :
    ∃ c : sphere (0 : ℍ[ℝ]) 1, (∀ x, R x = (c : ℍ[ℝ]) * x * star (c : ℍ[ℝ])) ∨
      ∀ x, R x = (c : ℍ[ℝ]) * star x * star (c : ℍ[ℝ]) := by
  set i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  set j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  set k : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
  have hi' : i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hj' : j.re = 0 ∧ j.imI = 0 ∧ j.imJ = 1 ∧ j.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hk' : k.re = 0 ∧ k.imI = 0 ∧ k.imJ = 0 ∧ k.imK = 1 := ⟨rfl, rfl, rfl, rfl⟩
  have hre : ∀ x : ℍ[ℝ], (R x).re = x.re := fun x => by
    have h := R.inner_map_map x 1
    rwa [h1, Quaternion.inner_def, Quaternion.inner_def, star_one, mul_one, mul_one] at h
  have hn : ∀ x : ℍ[ℝ], x.re = 0 → normSq x = 1 → R x * R x = -1 := fun x hx hx1 =>
    mul_self_eq_neg_one ((hre x).trans hx)
      ((R.norm_map x).trans (norm_eq_one_of_normSq_eq_one hx1))
  have hij : R i * R j = -(R j * R i) := by
    have hsum : (R i + R j) * (R i + R j) = -(2 : ℝ) := by
      have e : R i + R j = R (i + j) := (map_add R i j).symm
      have hs : star (R (i + j)) = -R (i + j) := by
        ext <;> simp [hre, hi', hj'] <;> ring
      have h2 : R (i + j) * star (R (i + j)) = ((2 : ℝ) : ℍ[ℝ]) := by
        rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, R.norm_map,
          ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
        simp [hi', hj']
        norm_num
        rfl
      rw [hs, mul_neg] at h2
      rw [e, ← neg_eq_iff_eq_neg.1 h2]
    rw [add_mul, mul_add, mul_add, hn i rfl ((normSq_def' _).trans (by simp [hi'])),
      hn j rfl ((normSq_def' _).trans (by simp [hj']))] at hsum
    have h2 : ((2 : ℝ) : ℍ[ℝ]) = 1 + 1 := by rw [← coe_one, ← coe_add]; norm_num
    rw [h2] at hsum
    rw [eq_neg_iff_add_eq_zero]
    calc R i * R j + R j * R i = -1 + R i * R j + (R j * R i + -1) + (1 + 1) := by abel
      _ = 0 := by rw [hsum]; abel
  obtain ⟨c, hc⟩ := exists_adPair_eq (r := (R i, R j))
    ⟨hn i rfl ((normSq_def' _).trans (by simp [hi'])),
      hn j rfl ((normSq_def' _).trans (by simp [hj'])), hij⟩
  have hci : (c : ℍ[ℝ]) * i * star (c : ℍ[ℝ]) = R i := congrArg Prod.fst hc
  have hcj : (c : ℍ[ℝ]) * j * star (c : ℍ[ℝ]) = R j := congrArg Prod.snd hc
  -- the map read after undoing the conjugation
  let L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
    { toFun := fun x => star (c : ℍ[ℝ]) * R x * c
      map_add' := fun x y => by simp [mul_add, add_mul]
      map_smul' := fun r x => by simp }
  have hL1 : L 1 = 1 := by simp [L, h1, star_mul_sphere]
  have hLi : L i = i := by simp only [L, LinearMap.coe_mk, AddHom.coe_mk, ← hci, star_conj_conj]
  have hLj : L j = j := by simp only [L, LinearMap.coe_mk, AddHom.coe_mk, ← hcj, star_conj_conj]
  have hnorm : ∀ x, ‖L x‖ = ‖x‖ := fun x => by simp [L]
  have hinner : ∀ x y, ⟪L x, L y⟫ = ⟪x, y⟫ := LinearMap.norm_map_iff_inner_map_map L |>.1 hnorm
  have hk : L k = k ∨ L k = -k := by
    have a1 := hinner k 1
    have a2 := hinner k i
    have a3 := hinner k j
    have a4 : normSq (L k) = normSq k := by
      rw [normSq_eq_norm_mul_self, normSq_eq_norm_mul_self, hnorm]
    rw [hL1] at a1
    rw [hLi] at a2
    rw [hLj] at a3
    simp [Quaternion.inner_def, hi', hj', hk'] at a1 a2 a3
    simp [normSq_def', hk'] at a4
    rw [a1, a2, a3] at a4
    simp at a4
    rcases a4 with h | h
    · left; ext <;> simp [hk', a1, a2, a3, h]
    · right; ext <;> simp [hk', a1, a2, a3, h]
  have hdec : ∀ x : ℍ[ℝ], x = x.re • (1 : ℍ[ℝ]) + x.imI • i + x.imJ • j + x.imK • k := fun x => by
    ext <;> simp [hi', hj', hk']
  have hback : ∀ x, R x = (c : ℍ[ℝ]) * L x * star (c : ℍ[ℝ]) := fun x => (conj_star_conj c _).symm
  rcases hk with hk | hk
  · refine ⟨c, Or.inl fun x => ?_⟩
    rw [hback, show L x = x by
      conv_lhs => rw [hdec x]
      simp only [map_add, map_smul, hL1, hLi, hLj, hk]
      exact (hdec x).symm]
  · have hkS : k ∈ sphere (0 : ℍ[ℝ]) 1 := mem_sphere_zero_iff_norm.2
      (norm_eq_one_of_normSq_eq_one ((normSq_def' _).trans (by simp [hk'])))
    refine ⟨c * ⟨k, hkS⟩, Or.inr fun x => ?_⟩
    rw [hback, show L x = k * star x * star k by
      conv_lhs => rw [hdec x]
      simp only [map_add, map_smul, hL1, hLi, hLj, hk]
      ext <;> simp [hi', hj', hk']]
    simp [mul_assoc, star_mul]

/-- A linear isometry of the quaternions is `x ↦ p x q̄` or `x ↦ p x̄ q̄`. -/
theorem exists_isometry_eq (γ : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :
    ∃ p q : sphere (0 : ℍ[ℝ]) 1, (∀ x, γ x = (p : ℍ[ℝ]) * x * star (q : ℍ[ℝ])) ∨
      ∀ x, γ x = (p : ℍ[ℝ]) * star x * star (q : ℍ[ℝ]) := by
  let a : sphere (0 : ℍ[ℝ]) 1 :=
    ⟨γ 1, by rw [mem_sphere_zero_iff_norm, γ.norm_map, norm_one]⟩
  let La : ℍ[ℝ] →ₗᵢ[ℝ] ℍ[ℝ] :=
    ⟨LinearMap.mulLeft ℝ (star (a : ℍ[ℝ])), fun x => by
      rw [LinearMap.mulLeft_apply, norm_mul, norm_star, norm_eq_of_mem_sphere, one_mul]⟩
  obtain ⟨c, hc⟩ := exists_conj_of_map_one (γ.trans (La.toLinearIsometryEquiv rfl))
    (show star (a : ℍ[ℝ]) * γ 1 = 1 from star_mul_sphere a)
  refine ⟨a * c, c, hc.imp (fun h x => ?_) fun h x => ?_⟩
  all_goals
    have h' : star (a : ℍ[ℝ]) * γ x = _ := h x
    rw [Metric.unitSphere.coe_mul, mul_assoc (a : ℍ[ℝ]), mul_assoc (a : ℍ[ℝ]), ← h', ← mul_assoc,
      mul_star_sphere, one_mul]

/-- A map `x ↦ p x̄ q̄` fixes a vector that is not zero. -/
theorem exists_fixed_star (p q : sphere (0 : ℍ[ℝ]) 1) :
    ∃ x : ℍ[ℝ], x ≠ 0 ∧ (p : ℍ[ℝ]) * star x * star (q : ℍ[ℝ]) = x := by
  by_cases h : (p : ℍ[ℝ]) + star (q : ℍ[ℝ]) = 0
  · have key : ∀ v : ℍ[ℝ], star v = -v →
        (p : ℍ[ℝ]) * star ((p : ℍ[ℝ]) * v) * -(p : ℍ[ℝ]) = (p : ℍ[ℝ]) * v := fun v hv => by
      rw [star_mul, hv]
      simp [mul_assoc, star_mul_sphere]
    refine ⟨(p : ℍ[ℝ]) * (Complex.I : ℍ[ℝ]), mul_ne_zero (ne_zero_of_mem_unit_sphere p)
      fun h0 => one_ne_zero (congrArg QuaternionAlgebra.imI h0), ?_⟩
    rw [eq_neg_of_add_eq_zero_right h]
    exact key _ (by ext <;> simp)
  · refine ⟨_, h, ?_⟩
    rw [star_add, star_star, mul_add, add_mul, mul_star_sphere, one_mul, mul_assoc,
      mul_star_sphere, mul_one, add_comm]

/-- Two unit quaternions with equal real parts are conjugate. -/
theorem exists_ne_zero_mul_eq_mul (p q : sphere (0 : ℍ[ℝ]) 1)
    (h : (p : ℍ[ℝ]).re = (q : ℍ[ℝ]).re) : ∃ x : ℍ[ℝ], x ≠ 0 ∧ (p : ℍ[ℝ]) * x = x * (q : ℍ[ℝ]) := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  rw [mem_sphere_zero_iff_norm] at hp hq
  have hp' : normSq p = 1 := by rw [normSq_eq_norm_mul_self, hp, one_mul]
  have hq' : normSq q = 1 := by rw [normSq_eq_norm_mul_self, hq, one_mul]
  rw [normSq_def'] at hp' hq'
  change p.re = q.re at h
  have hu : ∀ w : ℍ[ℝ], w.im * w.im = ((-(w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2) : ℝ) : ℍ[ℝ]) :=
    fun w => by
      ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_im, imI_im, imJ_im, imK_im, re_coe,
        imI_coe, imJ_coe, imK_coe] <;> ring
  have hsq : p.im * p.im = q.im * q.im := by
    rw [hu, hu]; congr 1; rw [h] at hp'; linarith
  have key : ∀ x : ℍ[ℝ], p.im * x = x * q.im → p * x = x * q := fun x hx => by
    rw [← re_add_im p, ← re_add_im q, add_mul, mul_add, hx, h, coe_commutes]
  by_cases h0 : p.im + q.im = 0
  · have hq0 : q.im = -p.im := eq_neg_of_add_eq_zero_right h0
    by_cases hv : p.im = 0
    · exact ⟨1, one_ne_zero, key 1 (by rw [hq0, hv]; simp)⟩
    have hanti : ∀ w : ℍ[ℝ], p.im * (p.im * w - w * p.im) = (p.im * w - w * p.im) * q.im :=
      fun w => by
        rw [hq0, mul_neg, sub_mul, neg_sub, mul_sub, ← mul_assoc p.im p.im w,
          mul_assoc w p.im p.im, hu, coe_commutes, mul_assoc]
    by_contra hno
    push Not at hno
    have hall : ∀ w : ℍ[ℝ], p.im * w = w * p.im := fun w => by
      by_contra hw
      exact hno _ (sub_ne_zero.2 hw) (key _ (hanti w))
    obtain ⟨t, ht⟩ := exists_eq_coe_of_commute (hall _) (hall _)
    exact hv (by rw [← im_idem, ht, im_coe])
  · exact ⟨_, h0, key _ (by rw [mul_add, add_mul, hsq, add_comm])⟩

/-- Only `±(1, 1)` act trivially by `x ↦ p x q̄`. -/
theorem eq_or_neg_of_forall_mul_star {p q : sphere (0 : ℍ[ℝ]) 1}
    (h : ∀ x : ℍ[ℝ], (p : ℍ[ℝ]) * x * star (q : ℍ[ℝ]) = x) :
    ((p : ℍ[ℝ]) = 1 ∧ (q : ℍ[ℝ]) = 1) ∨ ((p : ℍ[ℝ]) = -1 ∧ (q : ℍ[ℝ]) = -1) := by
  have hx : ∀ x : ℍ[ℝ], (p : ℍ[ℝ]) * x = x * q := fun x => by
    conv_rhs => rw [← h x]
    rw [mul_assoc, star_mul_sphere, mul_one]
  have hpq : (p : ℍ[ℝ]) = q := by simpa using hx 1
  obtain ⟨t, ht⟩ := exists_eq_coe_of_commute ((hx _).trans (by rw [hpq]))
    ((hx _).trans (by rw [hpq]))
  have hn := norm_eq_of_mem_sphere p
  rw [ht, Quaternion.norm_coe, Real.norm_eq_abs, abs_eq zero_le_one] at hn
  rcases hn with rfl | rfl <;> [left; right] <;> rw [← hpq, ht] <;> simp

end Quaternion

end
