/-
Extensions of the integers by a lattice through a matrix of finite order are flat Seifert groups.
-/
import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.Code
import Canon.Lemmas.LowDimensionalTopology.Fibred.Sol.Bundle

/-!
# Extensions by elliptic matrices

Let a group be an extension of `ℤ` by `ℤ²` through a matrix `A` of determinant one and trace
`0`, `-1` or `1`.  Some `v` makes `v` and `A v` a basis, as a definite form of discriminant `-4`
or `-3` takes a unit as value.  With a lift `t` of the generator, the elements `v t⁻ᵏ`, its
companion and `t⁻¹` have the relations of three cones `(2, 4, 4)`, `(3, 3, 3)`, `(2, 3, 6)` with
twisting numbers one over the sphere and obstruction number `-1`, so the group is that flat
Seifert group.

## Main results

* `LowDimensionalTopology.Sol.exists_unit_value`: values of definite forms of small discriminant.
* `LowDimensionalTopology.Sol.nonempty_equiv_of_elliptic`: recognising the extension.
* `LowDimensionalTopology.Sol.exists_seifertCode_of_elliptic`: the code.

This file contains auxiliary lemmas only.
-/

open Matrix Multiplicative NormalSurfaces.SeifertClass NormalSurfaces.Conjugacy
open LowDimensionalTopology.ClosedFibred

namespace LowDimensionalTopology.Sol

/-- A binary form of discriminant between `-4` and `-1` takes a unit as value. -/
theorem exists_unit_value (c e b : ℤ) (hneg : e * e - 4 * c * b < 0)
    (hlow : -4 ≤ e * e - 4 * c * b) :
    ∃ x y : ℤ, IsUnit (c * x * x + e * x * y + b * y * y) := by
  induction hn : c.natAbs using Nat.strong_induction_on generalizing c e b with
  | _ n ih =>
    subst hn
    have hc0 : c ≠ 0 := by
      rintro rfl
      nlinarith [mul_self_nonneg e]
    by_cases h1 : c.natAbs = 1
    · exact ⟨1, 0, by simpa [Int.isUnit_iff_natAbs_eq] using h1⟩
    have h2 : 2 ≤ |c| := by rw [Int.abs_eq_natAbs]; omega
    obtain ⟨k, hk⟩ : ∃ k : ℤ, |e + 2 * c * k| ≤ |c| := by
      have hm : (0 : ℤ) < 2 * |c| := by omega
      have hq := Int.mul_ediv_add_emod (e + |c|) (2 * |c|)
      have hlo := Int.emod_nonneg (e + |c|) hm.ne'
      have hhi := Int.emod_lt_of_pos (e + |c|) hm
      rcases abs_choice c with habs | habs
      · refine ⟨-((e + |c|) / (2 * |c|)), abs_le.2 ⟨?_, ?_⟩⟩ <;>
          simp only [habs] at hq hlo hhi ⊢ <;> linarith
      · refine ⟨(e + |c|) / (2 * |c|), abs_le.2 ⟨?_, ?_⟩⟩ <;>
          simp only [habs] at hq hlo hhi ⊢ <;> linarith
    set e' := e + 2 * c * k with he'
    set b' := c * k * k + e * k + b with hb'
    have hD : e' * e' - 4 * c * b' = e * e - 4 * c * b := by
      rw [he', hb']
      ring
    have hlt : |b'| < |c| := by
      by_contra! hle
      have h3 : |c| * |c| ≤ |c * b'| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hle (abs_nonneg c)
      have h4 : e' * e' ≤ |c| * |c| := by
        rw [← abs_mul_abs_self e']
        exact mul_le_mul hk hk (abs_nonneg _) (abs_nonneg _)
      have h5 : 0 ≤ c * b' := by nlinarith [mul_self_nonneg e']
      rw [abs_of_nonneg h5] at h3
      nlinarith
    obtain ⟨x, y, hxy⟩ :=
      ih b'.natAbs (by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hlt; omega) b' (-e') c (by
        nlinarith) (by nlinarith) rfl
    refine ⟨-y + k * x, x, ?_⟩
    convert hxy using 1
    rw [he', hb']
    ring

/-- **A vector that spans the lattice with its image.** -/
theorem exists_cyclic_basis {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det = 1)
    (htr : |A.trace| ≤ 1) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℤ, IsUnit P.det ∧ P *ᵥ ![0, 1] = A *ᵥ (P *ᵥ ![1, 0]) := by
  rw [det_fin_two] at hA
  rw [trace_fin_two, abs_le] at htr
  obtain ⟨x, y, hxy⟩ := exists_unit_value (A 1 0) (A 1 1 - A 0 0) (-A 0 1)
    (by nlinarith [mul_nonneg (sub_nonneg.2 htr.1) (sub_nonneg.2 htr.2)])
    (by nlinarith [mul_self_nonneg (A 0 0 + A 1 1)])
  refine ⟨!![x, A 0 0 * x + A 0 1 * y; y, A 1 0 * x + A 1 1 * y], ?_, ?_⟩
  · convert hxy using 1
    simp [det_fin_two]
    ring
  · ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

variable {G S : Type*} [Group G] [Group S]

/-- **The extension from two generators with its relations.** -/
theorem nonempty_equiv_of_elliptic {ι : Multiplicative Vec →* G} {π : G →* Multiplicative ℤ}
    {t : G} {A P : Matrix (Fin 2) (Fin 2) ℤ} (hinj : Function.Injective ι)
    (hex : ∀ g, π g = 1 ↔ ∃ v : Vec, ι (ofAdd v) = g) (ht : π t = ofAdd 1) (hA : A.det = 1)
    (hconj : ∀ v : Vec, t * ι (ofAdd v) * t⁻¹ = ι (ofAdd (A *ᵥ v))) (hP : IsUnit P.det)
    (hPv : P *ᵥ ![0, 1] = A *ᵥ (P *ᵥ ![1, 0])) {X T : S} (hXY : Commute X (T * X * T⁻¹))
    (hT : T * (T * X * T⁻¹) * T⁻¹ = X⁻¹ * (T * X * T⁻¹) ^ A.trace)
    (hgen : Subgroup.closure ({X, T} : Set S) = ⊤) (E : S →* G) (hET : E T = t)
    (hEX : E X = ι (ofAdd (P *ᵥ ![1, 0]))) : Nonempty (S ≃* G) := by
  set Q := P⁻¹ with hQ
  have hQP : Q * P = 1 := nonsing_inv_mul P hP
  have hPQ : P * Q = 1 := mul_nonsing_inv P hP
  let φ := latticeHom X (T * X * T⁻¹) hXY
  let M := Q * A * P
  have hsq : A * A = A.trace • A - 1 := by
    rw [det_fin_two] at hA
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_two, trace_fin_two]
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  have hM0 : M *ᵥ ![1, 0] = ![0, 1] := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hPv, mulVec_mulVec, hQP, one_mulVec]
  have hM1 : M *ᵥ ![0, 1] = ![-1, A.trace] := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hPv, mulVec_mulVec (P *ᵥ ![1, 0]) A A, hsq, sub_mulVec,
      smul_mulVec,
      one_mulVec, ← hPv, mulVec_sub, mulVec_smul, mulVec_mulVec, mulVec_mulVec, hQP, one_mulVec,
      one_mulVec]
    ext i
    fin_cases i <;> simp
  have hφ : ∀ u : Vec, T * φ (ofAdd u) * T⁻¹ = φ (ofAdd (M *ᵥ u)) := fun u => by
    refine conj_ext T M ?_ ?_ u
    · rw [hM0]; simp [φ, latticeHom]
    · rw [hM1]; simp [φ, latticeHom, hT]
  let ψ := φ.comp (mulVecHom Q)
  have hψ : ∀ w : Vec, T * ψ (ofAdd w) * T⁻¹ = ψ (ofAdd (A *ᵥ w)) := fun w => by
    show T * φ (ofAdd (Q *ᵥ w)) * T⁻¹ = φ (ofAdd (Q *ᵥ (A *ᵥ w)))
    rw [hφ, mulVec_mulVec, mulVec_mulVec, mul_assoc, hPQ, mul_one]
  -- conjugation by the powers
  have hpow : ∀ k : ℤ, ∀ w : Vec, ∃ w' : Vec, t ^ k * ι (ofAdd w) * (t ^ k)⁻¹ = ι (ofAdd w') ∧
      T ^ k * ψ (ofAdd w) * (T ^ k)⁻¹ = ψ (ofAdd w') := fun k => by
    induction k with
    | zero => exact fun w => ⟨w, by simp, by simp⟩
    | succ k ih =>
      intro w
      obtain ⟨w', h1, h2⟩ := ih w
      refine ⟨A *ᵥ w', ?_, ?_⟩
      · rw [← hconj, ← h1]; group
      · rw [← hψ, ← h2]; group
    | pred k ih =>
      intro w
      obtain ⟨w', h1, h2⟩ := ih w
      have hw : A *ᵥ (A.adjugate *ᵥ w') = w' := by
        rw [mulVec_mulVec, mul_adjugate, hA, one_smul, one_mulVec]
      refine ⟨A.adjugate *ᵥ w', ?_, ?_⟩
      · have e := hconj (A.adjugate *ᵥ w')
        rw [hw, ← h1] at e
        rw [show ι (ofAdd (A.adjugate *ᵥ w')) = t⁻¹ * (t * ι (ofAdd (A.adjugate *ᵥ w')) * t⁻¹) * t
          by group, e]
        group
      · have e := hψ (A.adjugate *ᵥ w')
        rw [hw, ← h2] at e
        rw [show ψ (ofAdd (A.adjugate *ᵥ w')) = T⁻¹ * (T * ψ (ofAdd (A.adjugate *ᵥ w')) * T⁻¹) * T
          by group, e]
        group
  -- the part in the lattice
  have hpart : ∀ g : G, ∃ u : Vec, ι (ofAdd u) = g * (t ^ toAdd (π g))⁻¹ := fun g =>
    (hex _).1 (by
      rw [map_mul, map_inv, map_zpow, ht, mul_inv_eq_one, ← ofAdd_zsmul, smul_eq_mul, mul_one,
        ofAdd_toAdd])
  choose u hu using hpart
  let F : G →* S := MonoidHom.mk' (fun g => ψ (ofAdd (u g)) * T ^ toAdd (π g)) fun g h => by
    obtain ⟨w, h1, h2⟩ := hpow (toAdd (π g)) (u h)
    have e : u (g * h) = u g + w := ofAdd.injective (hinj (by
      rw [hu, ofAdd_add, map_mul ι, hu, ← h1, hu, map_mul π, toAdd_mul, _root_.zpow_add]
      group))
    simp only [e, ofAdd_add, map_mul, toAdd_mul, _root_.zpow_add, ← h2]
    group
  have hFι : ∀ w : Vec, F (ι (ofAdd w)) = ψ (ofAdd w) := fun w => by
    have hπ : π (ι (ofAdd w)) = 1 := (hex _).2 ⟨w, rfl⟩
    have e : u (ι (ofAdd w)) = w := ofAdd.injective (hinj (by rw [hu, hπ]; simp))
    simp [F, e, hπ]
  have hFt : F t = T := by
    have e : u t = 0 := ofAdd.injective (hinj (by rw [hu, ht]; simp))
    simp [F, e, ht]
  have hψX : ψ (ofAdd (P *ᵥ ![1, 0])) = X := by
    show φ (ofAdd (Q *ᵥ (P *ᵥ ![1, 0]))) = X
    rw [mulVec_mulVec, hQP, one_mulVec]
    simp [φ, latticeHom]
  have hEψ : ∀ w : Vec, E (ψ (ofAdd w)) = ι (ofAdd w) := fun w => by
    have key : E.comp φ = ι.comp (mulVecHom P) := by
      refine latticeMap_ext ?_ ?_
      · simp [φ, latticeHom, hEX]
      · simp only [MonoidHom.comp_apply, mulVecHom_apply, φ, latticeHom, MonoidHom.mk'_apply,
          toAdd_ofAdd, cons_val_zero, cons_val_one, zpow_zero, zpow_one, one_mul, map_mul, map_inv,
          hET, hEX, hconj, hPv]
    have h := DFunLike.congr_fun key (ofAdd (Q *ᵥ w))
    simp only [MonoidHom.comp_apply, mulVecHom_apply, mulVec_mulVec, hPQ, one_mulVec] at h
    exact h
  refine ⟨E.toMulEquiv F (MonoidHom.eq_of_eqOn_dense hgen ?_) (MonoidHom.ext fun g => ?_)⟩
  · rintro a (rfl | rfl)
    · rw [MonoidHom.comp_apply, hEX, hFι, hψX, MonoidHom.id_apply]
    · simp [hET, hFt]
  · show E (ψ (ofAdd (u g)) * T ^ toAdd (π g)) = g
    rw [map_mul, map_zpow, hEψ, hu, hET, inv_mul_cancel_right]

/-- The relations of three cones of multiplicities `2`, `4`, `4`. -/
theorem cone_relations_four (X T : S) :
    Commute X (T * X * T⁻¹) ∧ T * (T * X * T⁻¹) * T⁻¹ = X⁻¹ * (T * X * T⁻¹) ^ (0 : ℤ) ↔
      Commute (T ^ 4) X ∧ (X * (T ^ 2)⁻¹) ^ 2 * T ^ 4 = 1 ∧
        ((X * (T ^ 2)⁻¹)⁻¹ * (T ^ 4)⁻¹ * T) ^ 4 * T ^ 4 = 1 := by
  rw [zpow_zero, mul_one]
  constructor
  · rintro ⟨hXY, h2⟩
    have s2 : T ^ 2 * X * (T ^ 2)⁻¹ = X⁻¹ := by rw [← h2]; simp [pow_succ, mul_assoc]
    have s2' : (T ^ 2)⁻¹ * X * T ^ 2 = X⁻¹ :=
      calc _ = (T ^ 2)⁻¹ * (T ^ 2 * X * (T ^ 2)⁻¹)⁻¹ * T ^ 2 := by rw [s2, _root_.inv_inv]
        _ = X⁻¹ := by simp [pow_succ, mul_assoc]
    have s4 : Commute (T ^ 4) X := by
      rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul,
        show T ^ 4 * X * (T ^ 4)⁻¹ = T ^ 2 * (T ^ 2 * X * (T ^ 2)⁻¹) * (T ^ 2)⁻¹ by
            simp [pow_succ, mul_assoc], s2,
        show T ^ 2 * X⁻¹ * (T ^ 2)⁻¹ = (T ^ 2 * X * (T ^ 2)⁻¹)⁻¹ by
            simp [pow_succ, mul_assoc], s2, inv_inv]
    have hc : (X * (T ^ 2)⁻¹)⁻¹ * (T ^ 4)⁻¹ * T = X * T⁻¹ := by
      rw [show (X * (T ^ 2)⁻¹)⁻¹ * (T ^ 4)⁻¹ * T =
        (T ^ 2 * X * (T ^ 2)⁻¹)⁻¹ * T⁻¹ by simp [pow_succ, mul_assoc], s2, inv_inv]
    have s1 : T⁻¹ * X * T = (T * X * T⁻¹)⁻¹ := by
      rw [← _root_.inv_inj, inv_inv, show (T⁻¹ * X * T)⁻¹ = T⁻¹ * X⁻¹ * T by
          simp [mul_assoc], ← h2]; simp [mul_assoc]
    have s3 : (T ^ 3)⁻¹ * X * T ^ 3 = T * X * T⁻¹ := by
      rw [show (T ^ 3)⁻¹ * X * T ^ 3 = T * ((T ^ 4)⁻¹ * (X * T ^ 4)) * T⁻¹ by
          simp [pow_succ, mul_assoc],
        ← s4.eq, inv_mul_cancel_left]
    refine ⟨s4, ?_, ?_⟩
    · rw [show (X * (T ^ 2)⁻¹) ^ 2 * T ^ 4 = X * ((T ^ 2)⁻¹ * X * T ^ 2) by
        simp [pow_succ, mul_assoc], s2',
        mul_inv_cancel]
    · rw [hc, show (X * T⁻¹) ^ 4 * T ^ 4 =
          X * (T⁻¹ * X * T) * ((T ^ 2)⁻¹ * X * T ^ 2) * ((T ^ 3)⁻¹ * X * T ^ 3) by
        simp [pow_succ, mul_assoc], s1, s2', s3]
      rw [hXY.inv_right.eq]; simp [mul_assoc]
  · rintro ⟨s4, r1, r2⟩
    have s2' : (T ^ 2)⁻¹ * X * T ^ 2 = X⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ?_
      rw [← r1]; simp [pow_succ, mul_assoc]
    have s2 : T ^ 2 * X * (T ^ 2)⁻¹ = X⁻¹ :=
      calc _ = T ^ 2 * ((T ^ 2)⁻¹ * X * T ^ 2)⁻¹ * (T ^ 2)⁻¹ := by rw [s2', _root_.inv_inv]
        _ = X⁻¹ := by simp [pow_succ, mul_assoc]
    have hc : (X * (T ^ 2)⁻¹)⁻¹ * (T ^ 4)⁻¹ * T = X * T⁻¹ := by
      rw [show (X * (T ^ 2)⁻¹)⁻¹ * (T ^ 4)⁻¹ * T =
        (T ^ 2 * X * (T ^ 2)⁻¹)⁻¹ * T⁻¹ by simp [pow_succ, mul_assoc], s2, inv_inv]
    have s1 : T⁻¹ * X * T = (T * X * T⁻¹)⁻¹ := by
      rw [show (T * X * T⁻¹)⁻¹ = T * X⁻¹ * T⁻¹ by
          simp [mul_assoc], ← s2']; simp [pow_succ, mul_assoc]
    have s3 : (T ^ 3)⁻¹ * X * T ^ 3 = T * X * T⁻¹ := by
      rw [show (T ^ 3)⁻¹ * X * T ^ 3 = T * ((T ^ 4)⁻¹ * (X * T ^ 4)) * T⁻¹ by
          simp [pow_succ, mul_assoc],
        ← s4.eq, inv_mul_cancel_left]
    rw [hc, show (X * T⁻¹) ^ 4 * T ^ 4 =
        X * (T⁻¹ * X * T) * ((T ^ 2)⁻¹ * X * T ^ 2) * ((T ^ 3)⁻¹ * X * T ^ 3) by
      simp [pow_succ, mul_assoc], s1, s2', s3] at r2
    refine ⟨?_, by rw [← s2]; simp [pow_succ, mul_assoc]⟩
    rw [mul_eq_one_iff_eq_inv, mul_inv_eq_iff_eq_mul] at r2
    exact Commute.inv_right_iff.1 (by rw [commute_iff_eq]; exact r2)

/-- The relations of three cones of multiplicities `3`, `3`, `3`. -/
theorem cone_relations_three (X T : S) :
    Commute X (T * X * T⁻¹) ∧ T * (T * X * T⁻¹) * T⁻¹ = X⁻¹ * (T * X * T⁻¹) ^ (-1 : ℤ) ↔
      Commute (T ^ 3) X ∧ (X * (T ^ 1)⁻¹) ^ 3 * T ^ 3 = 1 ∧
        ((X * (T ^ 1)⁻¹)⁻¹ * (T ^ 3)⁻¹ * T) ^ 3 * T ^ 3 = 1 := by
  rw [_root_.zpow_neg_one]
  set Y := T * X * T⁻¹ with hY
  have e1 : (X * (T ^ 1)⁻¹) ^ 3 * T ^ 3 = X * (T⁻¹ * X * T) * ((T ^ 2)⁻¹ * X * T ^ 2) := by
    simp [pow_succ, mul_assoc]
  have e2 : ((X * (T ^ 1)⁻¹)⁻¹ * (T ^ 3)⁻¹ * T) ^ 3 * T ^ 3 =
      Y⁻¹ * X⁻¹ * (T⁻¹ * X * T)⁻¹ := by
    simp [hY, pow_succ, mul_assoc]
  have hsh : Commute (T ^ 3) X → T⁻¹ * X * T = T * Y * T⁻¹ ∧ (T ^ 2)⁻¹ * X * T ^ 2 = Y :=
    fun s3 => by
      constructor
      · rw [show T * Y * T⁻¹ = T⁻¹ * (T ^ 3 * X) * (T ^ 2)⁻¹ by
          simp [hY, pow_succ, mul_assoc], s3.eq]
        simp [pow_succ, mul_assoc]
      · rw [show Y = (T ^ 2)⁻¹ * (T ^ 3 * X) * T⁻¹ by simp [hY, pow_succ, mul_assoc], s3.eq]
        simp [pow_succ, mul_assoc]
  constructor
  · rintro ⟨hXY, h2⟩
    have s3 : Commute (T ^ 3) X := by
      rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul]
      rw [show T ^ 3 * X * (T ^ 3)⁻¹ = T * (T * Y * T⁻¹) * T⁻¹ by
          simp [hY, pow_succ, mul_assoc], h2,
        show T * (X⁻¹ * Y⁻¹) * T⁻¹ = (T * X * T⁻¹)⁻¹ * (T * Y * T⁻¹)⁻¹ by
          simp [mul_assoc], h2, ← hY]
      simp
    obtain ⟨hi, hii⟩ := hsh s3
    refine ⟨s3, ?_, ?_⟩
    · rw [e1, hi, hii, h2]; simp
    · rw [e2, hi, h2, hXY.inv_inv.eq, mul_inv_cancel]
  · rintro ⟨s3, r1, r2⟩
    obtain ⟨hi, hii⟩ := hsh s3
    have h2 : T * Y * T⁻¹ = X⁻¹ * Y⁻¹ := by
      rw [e1, hi, hii] at r1
      rw [eq_inv_mul_iff_mul_eq, ← mul_eq_one_iff_eq_inv]
      exact r1
    refine ⟨?_, h2⟩
    rw [e2, hi, h2] at r2
    rw [commute_iff_eq]
    calc X * Y = X * Y * (Y⁻¹ * X⁻¹ * (X⁻¹ * Y⁻¹)⁻¹) := by rw [r2, mul_one]
      _ = Y * X := by simp [mul_assoc]

/-- The relations of three cones of multiplicities `2`, `3`, `6`. -/
theorem cone_relations_six (X T : S) :
    Commute X (T * X * T⁻¹) ∧ T * (T * X * T⁻¹) * T⁻¹ = X⁻¹ * (T * X * T⁻¹) ^ (1 : ℤ) ↔
      Commute (T ^ 6) X ∧ (X * (T ^ 3)⁻¹) ^ 2 * T ^ 6 = 1 ∧
        ((X * (T ^ 3)⁻¹)⁻¹ * (T ^ 6)⁻¹ * T) ^ 3 * T ^ 6 = 1 := by
  rw [zpow_one]
  set Y := T * X * T⁻¹ with hY
  have e1 : (X * (T ^ 3)⁻¹) ^ 2 * T ^ 6 = X * ((T ^ 3)⁻¹ * X * T ^ 3) := by
    simp [pow_succ, mul_assoc]
  have hshift : Commute (T ^ 6) X → (T ^ 3)⁻¹ * X * T ^ 3 = T ^ 3 * X * (T ^ 3)⁻¹ ∧
      (T ^ 2)⁻¹ * X * T ^ 2 = T * (T ^ 3 * X * (T ^ 3)⁻¹) * T⁻¹ ∧
      (T ^ 4)⁻¹ * X * T ^ 4 = T * Y * T⁻¹ := fun s6 => by
    refine ⟨?_, ?_, ?_⟩
    · rw [show T ^ 3 * X * (T ^ 3)⁻¹ = (T ^ 3)⁻¹ * (T ^ 6 * X) * (T ^ 3)⁻¹ by
        simp [pow_succ, mul_assoc], s6.eq]
      simp [pow_succ, mul_assoc]
    · rw [show T * (T ^ 3 * X * (T ^ 3)⁻¹) * T⁻¹ = (T ^ 2)⁻¹ * (T ^ 6 * X) * (T ^ 4)⁻¹ by
        simp [pow_succ, mul_assoc],
        s6.eq]
      simp [pow_succ, mul_assoc]
    · rw [show T * Y * T⁻¹ = (T ^ 4)⁻¹ * (T ^ 6 * X) * (T ^ 2)⁻¹ by
        simp [hY, pow_succ, mul_assoc], s6.eq]
      simp [pow_succ, mul_assoc]
  have e2 : T ^ 3 * X * (T ^ 3)⁻¹ = X⁻¹ →
      ((X * (T ^ 3)⁻¹)⁻¹ * (T ^ 6)⁻¹ * T) ^ 3 * T ^ 6 =
        X * ((T ^ 2)⁻¹ * X * T ^ 2) * ((T ^ 4)⁻¹ * X * T ^ 4) := fun e => by
    rw [show (X * (T ^ 3)⁻¹)⁻¹ * (T ^ 6)⁻¹ * T = (T ^ 3 * X * (T ^ 3)⁻¹)⁻¹ * (T ^ 2)⁻¹ by
        simp [pow_succ, mul_assoc],
      e, inv_inv]
    simp [pow_succ, mul_assoc]
  constructor
  · rintro ⟨hXY, h2⟩
    have s3 : T ^ 3 * X * (T ^ 3)⁻¹ = X⁻¹ := by
      rw [show T ^ 3 * X * (T ^ 3)⁻¹ = T * (T * Y * T⁻¹) * T⁻¹ by
          simp [hY, pow_succ, mul_assoc], h2,
        show T * (X⁻¹ * Y) * T⁻¹ = (T * X * T⁻¹)⁻¹ * (T * Y * T⁻¹) by simp [mul_assoc], h2, ← hY,
        ← mul_assoc, ← (hXY.inv_inv).eq, inv_mul_cancel_right]
    have s6 : Commute (T ^ 6) X := by
      rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul,
        show T ^ 6 * X * (T ^ 6)⁻¹ = T ^ 3 * (T ^ 3 * X * (T ^ 3)⁻¹) * (T ^ 3)⁻¹ by
            simp [pow_succ, mul_assoc], s3,
        show T ^ 3 * X⁻¹ * (T ^ 3)⁻¹ = (T ^ 3 * X * (T ^ 3)⁻¹)⁻¹ by
            simp [pow_succ, mul_assoc], s3, inv_inv]
    obtain ⟨g1, g2, g3⟩ := hshift s6
    refine ⟨s6, by rw [e1, g1, s3, mul_inv_cancel], ?_⟩
    rw [e2 s3, g2, g3, s3, h2, show T * X⁻¹ * T⁻¹ = Y⁻¹ by simp [hY, mul_assoc],
      hXY.inv_right.eq]
    simp [mul_assoc]
  · rintro ⟨s6, r1, r2⟩
    obtain ⟨g1, g2, g3⟩ := hshift s6
    rw [e1, g1] at r1
    have s3 := eq_inv_of_mul_eq_one_right r1
    rw [e2 s3, g2, g3, s3, show T * X⁻¹ * T⁻¹ = Y⁻¹ by simp [hY, mul_assoc]] at r2
    have h2 : T * Y * T⁻¹ = Y * X⁻¹ := by
      rw [eq_inv_of_mul_eq_one_right r2]
      simp
    have hc : Commute Y X⁻¹ := by
      have h3 : T * (T * Y * T⁻¹) * T⁻¹ = (Y * X⁻¹) * Y⁻¹ := by
        rw [h2, show T * (Y * X⁻¹) * T⁻¹ = (T * Y * T⁻¹) * (T * X * T⁻¹)⁻¹ by
            simp [mul_assoc], h2, ← hY]
      rw [show T * (T * Y * T⁻¹) * T⁻¹ = T ^ 3 * X * (T ^ 3)⁻¹ by
          simp [hY, pow_succ, mul_assoc], s3,
        eq_mul_inv_iff_mul_eq] at h3
      exact h3.symm
    exact ⟨(Commute.inv_left_iff.1 hc.symm), h2.trans hc.eq⟩

/-- **The flat code of an extension from the relations of three cones.** -/
theorem exists_seifertCode_of_relations {ι : Multiplicative Vec →* G}
    {π : G →* Multiplicative ℤ} {t : G} {A P : Matrix (Fin 2) (Fin 2) ℤ}
    (hinj : Function.Injective ι) (hex : ∀ g, π g = 1 ↔ ∃ v : Vec, ι (ofAdd v) = g)
    (ht : π t = ofAdd 1) (hA : A.det = 1)
    (hconj : ∀ v : Vec, t * ι (ofAdd v) * t⁻¹ = ι (ofAdd (A *ᵥ v))) (hP : IsUnit P.det)
    (hPv : P *ᵥ ![0, 1] = A *ᵥ (P *ᵥ ![1, 0])) (a₀ a₁ n k : ℕ)
    (hnormal : isNormalCode ((true, 0), [(a₀, 1), (a₁, 1), (n, 1)], -1) = true)
    (hrel : ∀ X T : G,
      Commute X (T * X * T⁻¹) ∧ T * (T * X * T⁻¹) * T⁻¹ = X⁻¹ * (T * X * T⁻¹) ^ A.trace ↔
        Commute (T ^ n) X ∧ (X * (T ^ k)⁻¹) ^ a₀ * T ^ n = 1 ∧
          ((X * (T ^ k)⁻¹)⁻¹ * (T ^ n)⁻¹ * T) ^ a₁ * T ^ n = 1)
    (hrel' : ∀ (H : Type) [Group H] (X T : H),
      Commute X (T * X * T⁻¹) ∧ T * (T * X * T⁻¹) * T⁻¹ = X⁻¹ * (T * X * T⁻¹) ^ A.trace ↔
        Commute (T ^ n) X ∧ (X * (T ^ k)⁻¹) ^ a₀ * T ^ n = 1 ∧
          ((X * (T ^ k)⁻¹)⁻¹ * (T ^ n)⁻¹ * T) ^ a₁ * T ^ n = 1) :
    ∃ c : SeifertCode, isNormalCode c = true ∧
      Nonempty (listedGroup (presentation c) ≃* G) := by
  refine ⟨((true, 0), [(a₀, 1), (a₁, 1), (n, 1)], -1), hnormal, ?_⟩
  obtain ⟨e⟩ := nonempty_presentation_iso ((true, 0), [(a₀, 1), (a₁, 1), (n, 1)], -1)
  suffices h : Nonempty (SeifertGroup true 0 ![a₀, a₁, n] (fun _ : Fin 3 => (1 : ℤ)) (-1) ≃* G) by
    obtain ⟨f⟩ := h
    have hα : (fun i : Fin 3 => ([(a₀, (1 : ℤ)), (a₁, 1), (n, 1)][i.1]).1) = ![a₀, a₁, n] :=
      funext fun i => by fin_cases i <;> rfl
    have hβ : (fun i : Fin 3 => ([(a₀, (1 : ℤ)), (a₁, 1), (n, 1)][i.1]).2) = fun _ => (1 : ℤ) :=
      funext fun i => by fin_cases i <;> rfl
    refine ⟨e.symm.trans ?_⟩
    show SeifertGroup true 0 (fun i : Fin 3 => ([(a₀, (1 : ℤ)), (a₁, 1), (n, 1)][i.1]).1)
      (fun i : Fin 3 => ([(a₀, (1 : ℤ)), (a₁, 1), (n, 1)][i.1]).2) (-1) ≃* G
    rw [hα, hβ]
    exact f
  set α : Fin 3 → ℕ := ![a₀, a₁, n]
  set β : Fin 3 → ℤ := fun _ => 1
  -- the relations in the group of the code
  set h : SeifertGroup true 0 α β (-1) := PresentedGroup.of none
  set c : Fin 3 → SeifertGroup true 0 α β (-1) := fun i => PresentedGroup.of (some (cone i))
  have F := isSeifertFamily_of (ε := true) (g := 0) (α := α) (β := β) (b := (-1 : ℤ))
  have hbase : c 0 * c 1 * c 2 = h⁻¹ := by
    simpa [List.ofFn_succ, surfaceWord, mul_assoc, c, h] using F.base
  have hpow : ∀ i, c i ^ α i * h = 1 := fun i => by simpa [β, c, h] using F.powers i
  have hT : (c 2)⁻¹ ^ n = h := by
    rw [inv_pow, eq_inv_of_mul_eq_one_right (hpow 2)]
    rfl
  set T := (c 2)⁻¹ with hTdef
  set X := c 0 * T ^ k
  have hX : X * (T ^ k)⁻¹ = c 0 := mul_inv_cancel_right _ _
  have hc1 : (c 0)⁻¹ * h⁻¹ * T = c 1 := by
    rw [← hbase, hTdef]
    group
  have hcen : Commute (T ^ n) X := by
    rw [hT]
    have hc : ∀ i, Commute h (c i) := fun i => (commute_cone_fibre i).symm
    exact (hc 0).mul_right ((hc 2).inv_right.pow_right k)
  obtain ⟨hXY, hTT⟩ := (hrel' _ X T).2 ⟨hcen, by rw [hX, hT]; exact hpow 0,
    by rw [hX, hT, hc1]; exact hpow 1⟩
  -- the relations in the extension
  set x := ι (ofAdd (P *ᵥ ![1, 0])) with hx
  have hy : t * x * t⁻¹ = ι (ofAdd (P *ᵥ ![0, 1])) := by rw [hx, hconj, hPv]
  have hsq : A * A = A.trace • A - 1 := by
    rw [det_fin_two] at hA
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_two, trace_fin_two]
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  obtain ⟨htn, ht0, ht1⟩ := (hrel x t).1 ⟨by
      rw [hy, hx]
      exact (Commute.all _ _).map ι, by
      rw [hy, hconj, hPv, mulVec_mulVec, hsq, sub_mulVec, smul_mulVec, one_mulVec, hx,
        sub_eq_neg_add, ofAdd_add, map_mul, ofAdd_neg, map_inv, ofAdd_zsmul, map_zpow]⟩
  let f : Option (Gen true 0 3) → G := fun o => o.elim (t ^ n)
    (Sum.elim ![x * (t ^ k)⁻¹, (x * (t ^ k)⁻¹)⁻¹ * (t ^ n)⁻¹ * t, t⁻¹] fun p => p.1.elim0)
  have hf : IsSeifertFamily α β (-1) f := by
    refine ⟨?_, ?_, fun i => ?_⟩
    · rintro (i | ⟨j, -⟩)
      swap; · exact j.elim0
      have htt : Commute (t ^ n) t := (Commute.refl t).pow_left n
      simp only [baseSign, Units.val_one, zpow_one]
      rw [mul_inv_eq_iff_eq_mul]
      refine Commute.eq (Commute.symm ?_)
      fin_cases i <;>
        simp only [f, Option.elim, Sum.elim_inl, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          cons_val_zero, cons_val_one, cons_val]
      · exact htn.mul_right (htt.pow_right k).inv_right
      · exact (((htn.mul_right (htt.pow_right k).inv_right).inv_right).mul_right
          (Commute.refl _).inv_right).mul_right htt
      · exact htt.inv_right
    · simp [f, List.ofFn_succ, surfaceWord]
      group
    · fin_cases i
      · show (x * (t ^ k)⁻¹) ^ a₀ * (t ^ n) ^ (1 : ℤ) = 1
        rw [zpow_one]; exact ht0
      · show ((x * (t ^ k)⁻¹)⁻¹ * (t ^ n)⁻¹ * t) ^ a₁ * (t ^ n) ^ (1 : ℤ) = 1
        rw [zpow_one]; exact ht1
      · show t⁻¹ ^ n * (t ^ n) ^ (1 : ℤ) = 1
        rw [zpow_one, inv_pow, inv_mul_cancel]
  have hgen : Subgroup.closure ({X, T} : Set (SeifertGroup true 0 α β (-1))) = ⊤ := by
    refine top_le_iff.1 ?_
    rw [← PresentedGroup.closure_range_of (seifertRels true 0 α β (-1)), Subgroup.closure_le]
    have hXm : X ∈ Subgroup.closure ({X, T} : Set _) := Subgroup.subset_closure (Or.inl rfl)
    have hTm : T ∈ Subgroup.closure ({X, T} : Set _) := Subgroup.subset_closure (Or.inr rfl)
    have hh : h ∈ Subgroup.closure ({X, T} : Set _) := hT ▸ pow_mem hTm n
    have h0 : c 0 ∈ Subgroup.closure ({X, T} : Set _) :=
      hX ▸ mul_mem hXm (inv_mem (pow_mem hTm k))
    rintro _ ⟨_ | i | ⟨j, -⟩, rfl⟩
    · exact hh
    · show c i ∈ _
      fin_cases i
      · exact h0
      · exact hc1 ▸ mul_mem (mul_mem (inv_mem h0) (inv_mem hh)) hTm
      · exact inv_mem_iff.1 hTm
    · exact j.elim0
  have hE : hf.hom T = t := by
    show hf.hom ((c 2)⁻¹) = t
    rw [map_inv, show hf.hom (c 2) = f (some (cone 2)) from hf.hom_of _]
    exact _root_.inv_inv t
  refine nonempty_equiv_of_elliptic hinj hex ht hA hconj hP hPv hXY hTT hgen hf.hom hE ?_
  show hf.hom (c 0 * T ^ k) = x
  rw [map_mul, map_pow, hE, show hf.hom (c 0) = f (some (cone 0)) from hf.hom_of _]
  exact inv_mul_cancel_right x _

/-- **An extension by an elliptic matrix has a flat Seifert code.** -/
theorem exists_seifertCode_of_elliptic {ι : Multiplicative Vec →* G}
    {π : G →* Multiplicative ℤ} {t : G} {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hinj : Function.Injective ι) (hex : ∀ g, π g = 1 ↔ ∃ v : Vec, ι (ofAdd v) = g)
    (ht : π t = ofAdd 1) (hA : A.det = 1) (htr : |A.trace| ≤ 1)
    (hconj : ∀ v : Vec, t * ι (ofAdd v) * t⁻¹ = ι (ofAdd (A *ᵥ v))) :
    ∃ c : SeifertCode, isNormalCode c = true ∧
      Nonempty (listedGroup (presentation c) ≃* G) := by
  obtain ⟨P, hP, hPv⟩ := exists_cyclic_basis hA htr
  rw [abs_le] at htr
  obtain h | h | h : A.trace = 0 ∨ A.trace = -1 ∨ A.trace = 1 := by omega
  · exact exists_seifertCode_of_relations hinj hex ht hA hconj hP hPv 2 4 4 2 (by decide)
      (h ▸ cone_relations_four) (fun _ _ => h ▸ cone_relations_four)
  · exact exists_seifertCode_of_relations hinj hex ht hA hconj hP hPv 3 3 3 1 (by decide)
      (h ▸ cone_relations_three) (fun _ _ => h ▸ cone_relations_three)
  · exact exists_seifertCode_of_relations hinj hex ht hA hconj hP hPv 2 3 6 3 (by decide)
      (h ▸ cone_relations_six) (fun _ _ => h ▸ cone_relations_six)

end LowDimensionalTopology.Sol
