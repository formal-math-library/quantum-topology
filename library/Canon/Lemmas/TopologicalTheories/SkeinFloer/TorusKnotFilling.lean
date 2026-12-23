/-
Representations of the fillings of `T(2, 2n + 1)`: irreducible, or finite cyclic and rigid.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.FiniteOrderDeformation
import Canon.Lemmas.TopologicalTheories.SkeinFloer.FiniteOrderDiagonal
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Reducible representations of the fillings of `T(2, 2n + 1)`

Let `a ^ 2 = b ^ (2n + 1)` in a group, let `m = a * (b ^ n)⁻¹` and suppose that
`m ^ p * (a ^ 2 * (m ^ (4n + 2))⁻¹) ^ q = 1`, as in the group of the filling of slope `p / q`. Let
`2n + 1` be prime to `p` if four divides `p`. A representation in `SL₂(ℂ)` with a common
eigenvector is then abelian, and so is each of its first order deformations: when `a` has non-zero
trace, `a` is a combination of `1` and the central `a ^ 2`, and otherwise `b` is `-1` and taking
`(2n + 1)`-st roots is unique to first order. So all values are powers of the one at `m`, which has
order dividing `p`, and the deformation is trivial.

## Main results

* `FarTopology.SkeinFloer.Torus.commute_of_eigenvector`: reducible representations are abelian.
* `FarTopology.SkeinFloer.Torus.exists_conj_diag`: and diagonalisable.
* `FarTopology.SkeinFloer.Torus.exists_conj_const`: and rigid to first order.
-/

open Matrix
open scoped MatrixGroups

namespace FarTopology.SkeinFloer.Torus

section Group

variable {G : Type*} [Group G] {a b : G} {n : ℕ} {p q : ℤ}

/-- When the generators commute both are powers of the meridian, whose `p`-th power is one. -/
theorem eq_pow_of_commute (hrel : a ^ 2 = b ^ (2 * n + 1))
    (hslope : (a * (b ^ n)⁻¹) ^ p * (a ^ 2 * ((a * (b ^ n)⁻¹) ^ (4 * n + 2))⁻¹) ^ q = 1)
    (h : Commute a b) :
    a = (a * (b ^ n)⁻¹) ^ (2 * n + 1) ∧ b = (a * (b ^ n)⁻¹) ^ 2 ∧ (a * (b ^ n)⁻¹) ^ p = 1 := by
  set m := a * (b ^ n)⁻¹ with hm
  have hb : b = m ^ 2 := by
    rw [hm, ((h.pow_right n).inv_right).mul_pow, hrel, inv_pow, ← pow_mul, eq_mul_inv_iff_mul_eq,
      ← pow_succ', mul_comm n 2]
  have ha : a = m ^ (2 * n + 1) := by
    rw [pow_succ', pow_mul, ← hb, hm, inv_mul_cancel_right]
  have hl : a ^ 2 * (m ^ (4 * n + 2))⁻¹ = 1 := by
    rw [ha, ← pow_mul, show (2 * n + 1) * 2 = 4 * n + 2 by ring, mul_inv_cancel]
  rw [hl, _root_.one_zpow, mul_one] at hslope
  exact ⟨ha, hb, hslope⟩

/-- If the generators commute and `a ^ 2` has order two then `b` is `a ^ 2`. -/
theorem eq_sq_of_commute (hfour : 4 ∣ p → IsCoprime p (2 * n + 1))
    (hrel : a ^ 2 = b ^ (2 * n + 1))
    (hslope : (a * (b ^ n)⁻¹) ^ p * (a ^ 2 * ((a * (b ^ n)⁻¹) ^ (4 * n + 2))⁻¹) ^ q = 1)
    (h : Commute a b) (h4 : (a ^ 2) ^ 2 = 1) (h2 : a ^ 2 ≠ 1) : b = a ^ 2 := by
  obtain ⟨ha, hb, hp⟩ := eq_pow_of_commute hrel hslope h
  set m := a * (b ^ n)⁻¹
  rw [ha, ← pow_mul, ← pow_mul] at h4
  rw [ha, ← pow_mul] at h2
  have hd : (orderOf m : ℤ) ∣ p := orderOf_dvd_iff_zpow_eq_one.2 hp
  have hd4 : (orderOf m : ℤ) ∣ 4 * (2 * n + 1) := by
    have h := Int.natCast_dvd_natCast.2 (orderOf_dvd_of_pow_eq_one h4)
    rw [show (2 * n + 1) * (2 * 2) = 4 * (2 * n + 1) by ring] at h
    exact_mod_cast h
  by_cases hp4 : (4 : ℤ) ∣ p
  · have hdvd : (orderOf m : ℤ) ∣ 4 :=
      ((hfour hp4).of_isCoprime_of_dvd_left hd).dvd_of_dvd_mul_right hd4
    have hm4 : m ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.1 (by exact_mod_cast hdvd)
    rw [ha, ← pow_mul, hb, show (2 * n + 1) * 2 = 4 * n + 2 by ring, pow_add, pow_mul, hm4,
      one_pow, one_mul]
  · refine absurd (orderOf_dvd_iff_pow_eq_one.1 ?_) h2
    -- the order is not divisible by four, so it divides `2 * (2n + 1)`
    have hnot : ¬ 4 ∣ orderOf m := fun h => hp4 ((Int.natCast_dvd_natCast.2 h).trans hd)
    have hdn : orderOf m ∣ 4 * (2 * n + 1) := by exact_mod_cast hd4
    obtain ⟨k, hk⟩ := hdn
    rcases Nat.even_or_odd (orderOf m) with ⟨e, he⟩ | hodd
    · have he' : e.Coprime 2 := Nat.coprime_two_right.2 <| Nat.odd_iff.2 <| by
        by_contra h
        exact hnot ⟨e / 2, by omega⟩
      have hek : e ∣ 2 * (2 * n + 1) := ⟨k, by rw [he, ← two_mul, mul_assoc] at hk; omega⟩
      rw [he, ← two_mul, mul_comm _ 2]
      exact mul_dvd_mul_left 2 (he'.dvd_of_dvd_mul_left hek)
    · exact ((Nat.Coprime.pow_right 2 (Nat.coprime_two_right.2 hodd)).dvd_of_dvd_mul_left
        ⟨k, hk⟩).mul_right 2

end Group

section Complex

variable {Γ : Type*} [Group Γ] {a b : Γ} {n : ℕ} {p q : ℤ} {ρ : Γ →* SL(2, ℂ)}

/-- The square of a matrix of determinant one is a combination of it and the identity. -/
theorem coe_sq_eq {R : Type*} [CommRing R] (A : SL(2, R)) :
    (A ^ 2).1 = A.1.trace • A.1 - 1 := by
  have hdet := A.det_coe
  rw [Matrix.det_fin_two] at hdet
  rw [pow_two, SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;> grind

/-- With non-zero trace at `a` the values at the generators commute. -/
theorem commute_of_isUnit_trace {R : Type*} [CommRing R] {A B : SL(2, R)} {k : ℕ}
    (hrel : A ^ 2 = B ^ k) (hA : IsUnit A.1.trace) : Commute A B := by
  have h := congrArg Subtype.val ((hrel ▸ Commute.pow_self B k : Commute (A ^ 2) B).eq)
  simp only [SpecialLinearGroup.coe_mul, coe_sq_eq, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, sub_left_inj] at h
  exact Subtype.ext (hA.smul_left_cancel.1 h)

/-- With zero trace at `a` a common eigenvector forces the value at `b` to be `-1`. -/
theorem eq_neg_one_of_eigenvector (hfour : 4 ∣ p → IsCoprime p (2 * n + 1))
    (hrel : a ^ 2 = b ^ (2 * n + 1))
    (hslope : (a * (b ^ n)⁻¹) ^ p * (a ^ 2 * ((a * (b ^ n)⁻¹) ^ (4 * n + 2))⁻¹) ^ q = 1)
    (hv : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ k : ℂ, (ρ γ).1 *ᵥ v = k • v)
    (htr : (ρ a).1.trace = 0) : ρ b = -1 := by
  obtain ⟨v, hv, hev⟩ := hv
  choose χ hχ using hev
  have hmul : ∀ γ δ, χ (γ * δ) = χ γ * χ δ := fun γ δ => smul_left_injective ℂ hv <| by
    show χ (γ * δ) • v = (χ γ * χ δ) • v
    rw [← hχ, map_mul, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hχ, Matrix.mulVec_smul,
      hχ, smul_smul, mul_comm]
  have hone : χ 1 = 1 := smul_left_injective ℂ hv <| by
    show χ 1 • v = (1 : ℂ) • v
    rw [← hχ, map_one, SpecialLinearGroup.coe_one, Matrix.one_mulVec, one_smul]
  let f : Γ →* ℂˣ := MonoidHom.toHomUnits ⟨⟨χ, hone⟩, hmul⟩
  have hf : ∀ γ, (f γ : ℂ) = χ γ := fun γ => rfl
  have hA2 : ρ (a ^ 2) = -1 := by
    refine Subtype.ext ?_
    rw [map_pow, coe_sq_eq, htr, zero_smul, zero_sub]
    simp
  have hfa2 : f (a ^ 2) = -1 := by
    refine Units.ext (smul_left_injective ℂ hv ?_)
    show (f (a ^ 2) : ℂ) • v = ((-1 : ℂˣ) : ℂ) • v
    rw [hf, ← hχ, hA2]
    simp [Matrix.neg_mulVec]
  have hfb : f b = -1 := by
    rw [map_pow] at hfa2
    rw [← hfa2]
    refine eq_sq_of_commute (q := q) hfour (by rw [← map_pow, hrel, map_pow])
      (by simpa using congrArg f hslope) (Commute.all _ _) (by rw [hfa2, neg_one_sq]) ?_
    rw [hfa2]
    intro h
    exact absurd (congrArg Units.val h) (by norm_num)
  -- `ρ b` has finite order and eigenvalue `-1`
  have hBk : ρ b ^ (2 * (2 * n + 1)) = 1 := by
    rw [mul_comm, pow_mul, ← map_pow, ← hrel, hA2, neg_one_sq]
  obtain ⟨P, u, w, huw, hP⟩ := exists_conj_diag_of_pow_eq_one (by omega) hBk
  have hev' : (Skein.FigureEightFilling.upperMatrix u w 0 huw).1 *ᵥ (P.1 *ᵥ v) = -(P.1 *ᵥ v) := by
    rw [← hP, Matrix.mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel_right,
      SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hχ, ← hf, hfb]
    simp [Matrix.mulVec_neg]
  have hPv : P.1 *ᵥ v ≠ 0 := fun h0 => hv <| by
    simpa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, P.det_coe] using
      congrArg (P.1.adjugate *ᵥ ·) h0
  have e0 := congrFun hev' 0
  have e1 := congrFun hev' 1
  generalize P.1 *ᵥ v = w' at e0 e1 hPv
  simp [Skein.FigureEightFilling.coe_upperMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] at e0 e1
  have huw' : u = -1 ∧ w = -1 := by
    by_cases h0 : w' 0 = 0
    · have h1 : w' 1 ≠ 0 := fun h1 => hPv (funext fun i => by fin_cases i <;> assumption)
      have hw : w = -1 := mul_right_cancel₀ h1 (by rw [e1]; ring)
      exact ⟨by rw [hw] at huw; linear_combination -huw, hw⟩
    · have hu : u = -1 := mul_right_cancel₀ h0 (by rw [e0]; ring)
      exact ⟨hu, by rw [hu] at huw; linear_combination -huw⟩
  have hup : Skein.FigureEightFilling.upperMatrix u w 0 huw = -1 := by
    obtain ⟨rfl, rfl⟩ := huw'
    apply Subtype.ext
    simp [Skein.FigureEightFilling.coe_upperMatrix, Matrix.one_fin_two]
  rw [hup, mul_inv_eq_iff_eq_mul, neg_one_mul, ← mul_neg_one P] at hP
  exact mul_left_cancel hP

/-- **The reducible representations of the filling are abelian.** -/
theorem commute_of_eigenvector (hfour : 4 ∣ p → IsCoprime p (2 * n + 1))
    (hrel : a ^ 2 = b ^ (2 * n + 1))
    (hslope : (a * (b ^ n)⁻¹) ^ p * (a ^ 2 * ((a * (b ^ n)⁻¹) ^ (4 * n + 2))⁻¹) ^ q = 1)
    (hv : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ k : ℂ, (ρ γ).1 *ᵥ v = k • v) :
    Commute (ρ a) (ρ b) := by
  by_cases htr : (ρ a).1.trace = 0
  · rw [eq_neg_one_of_eigenvector hfour hrel hslope hv htr]
    exact (Commute.one_right _).neg_right
  · exact commute_of_isUnit_trace (by rw [← map_pow, hrel, map_pow]) (Ne.isUnit htr)

/-- Where the values at the generators commute all values are powers of that at the meridian. -/
theorem mem_zpowers {H : Type*} [Group H] (hgen : Subgroup.closure {a, b} = ⊤)
    (hrel : a ^ 2 = b ^ (2 * n + 1))
    (hslope : (a * (b ^ n)⁻¹) ^ p * (a ^ 2 * ((a * (b ^ n)⁻¹) ^ (4 * n + 2))⁻¹) ^ q = 1)
    (σ : Γ →* H) (h : Commute (σ a) (σ b)) :
    σ (a * (b ^ n)⁻¹) ^ p = 1 ∧ ∀ γ, σ γ ∈ Subgroup.zpowers (σ (a * (b ^ n)⁻¹)) := by
  obtain ⟨ha, hb, hp⟩ := eq_pow_of_commute (a := σ a) (b := σ b) (n := n) (p := p) (q := q)
    (by rw [← map_pow, hrel, map_pow]) (by simpa using congrArg σ hslope) h
  have hm : σ (a * (b ^ n)⁻¹) = σ a * (σ b ^ n)⁻¹ := by simp
  refine ⟨hm ▸ hp, fun γ => ?_⟩
  have hle : Subgroup.closure {a, b} ≤ (Subgroup.zpowers (σ (a * (b ^ n)⁻¹))).comap σ := by
    rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    simp only [SetLike.mem_coe, Subgroup.mem_comap, hm]
    exact ⟨⟨(2 * n + 1 : ℕ), by simp only [zpow_natCast]; exact ha.symm⟩,
      ⟨(2 : ℕ), by simp only [zpow_natCast]; exact hb.symm⟩⟩
  exact hle (hgen ▸ Subgroup.mem_top γ)

/-- The reducible representations of the filling are diagonalisable. -/
theorem exists_conj_diag (hp : p ≠ 0) (hfour : 4 ∣ p → IsCoprime p (2 * n + 1))
    (hgen : Subgroup.closure {a, b} = ⊤) (hrel : a ^ 2 = b ^ (2 * n + 1))
    (hslope : (a * (b ^ n)⁻¹) ^ p * (a ^ 2 * ((a * (b ^ n)⁻¹) ^ (4 * n + 2))⁻¹) ^ q = 1)
    (hv : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ k : ℂ, (ρ γ).1 *ᵥ v = k • v) :
    ∃ P : SL(2, ℂ), ∀ γ, (P * ρ γ * P⁻¹).1 0 1 = 0 ∧ (P * ρ γ * P⁻¹).1 1 0 = 0 := by
  obtain ⟨hpow, hall⟩ :=
    mem_zpowers hgen hrel hslope ρ (commute_of_eigenvector hfour hrel hslope hv)
  exact exists_conj_diag_of_forall_mem_zpowers ρ (Int.natAbs_ne_zero.2 hp)
    (pow_natAbs_eq_one.2 hpow) hall

/-- **The reducible representations of the filling are rigid to first order.** A representation
over a square zero extension `S` of `ℂ` whose value at the closed point has a common eigenvector is
conjugate to that value by a matrix that is one there. -/
theorem exists_conj_const {S : Type*} [CommRing S] [Algebra ℂ S] (π : S →ₐ[ℂ] ℂ)
    (hπ : ∀ u v : S, π u = 0 → π v = 0 → u * v = 0) (hp : p ≠ 0)
    (hfour : 4 ∣ p → IsCoprime p (2 * n + 1)) (hgen : Subgroup.closure {a, b} = ⊤)
    (hrel : a ^ 2 = b ^ (2 * n + 1))
    (hslope : (a * (b ^ n)⁻¹) ^ p * (a ^ 2 * ((a * (b ^ n)⁻¹) ^ (4 * n + 2))⁻¹) ^ q = 1)
    (σ : Γ →* SL(2, S))
    (hv : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      ∀ γ, ∃ k : ℂ, (SpecialLinearGroup.map π.toRingHom (σ γ)).1 *ᵥ v = k • v) :
    ∃ Q : GL (Fin 2) S, (Q : Matrix (Fin 2) (Fin 2) S).map π = 1 ∧
      ∀ γ, (σ γ : Matrix (Fin 2) (Fin 2) S) * (Q : Matrix (Fin 2) (Fin 2) S) =
        (Q : Matrix (Fin 2) (Fin 2) S) *
          (σ γ : Matrix (Fin 2) (Fin 2) S).map (fun s => algebraMap ℂ S (π s)) := by
  have hrelσ : σ a ^ 2 = σ b ^ (2 * n + 1) := by rw [← map_pow, hrel, map_pow]
  have htr0 : ((SpecialLinearGroup.map π.toRingHom).comp σ a).1.trace = π (σ a).1.trace := by
    simp [Matrix.trace_fin_two]
  have hcomm : Commute (σ a) (σ b) := by
    by_cases ht : π (σ a).1.trace = 0
    · have hB : SpecialLinearGroup.map π.toRingHom (σ b) = -1 :=
        eq_neg_one_of_eigenvector (ρ := (SpecialLinearGroup.map π.toRingHom).comp σ) hfour hrel
          hslope hv (htr0.trans ht)
      set A := (σ a).1 with hA
      set E := -(σ b).1 - 1 with hEdef
      have hE : ∀ i j, π (E i j) = 0 := fun i j => by
        have h := congrFun (congrFun (congrArg Subtype.val hB) i) j
        fin_cases i <;> fin_cases j <;> simp at h <;> simp [hEdef, h]
      have hEE : E * E = 0 := by
        ext i j
        simp [Matrix.mul_apply, hπ _ _ (hE _ _) (hE _ _)]
      have hpowE : ∀ k : ℕ, (1 + E) ^ k = 1 + (k : S) • E := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hEE, smul_zero,
            add_zero, Nat.cast_succ, add_smul, one_smul]
          abel
      have hA2 : (σ a ^ 2).1 = -(1 + ((2 * n + 1 : ℕ) : S) • E) := by
        rw [hrelσ, SpecialLinearGroup.coe_pow, ← hpowE, ← Odd.neg_pow ⟨n, by ring⟩, hEdef]
        congr 1
        abel
      have hAE : Commute A E := by
        have h := congrArg Subtype.val (Commute.pow_self (σ a) 2).eq
        simp only [SpecialLinearGroup.coe_mul, hA2, ← hA, neg_mul, mul_neg, neg_inj, add_mul,
          mul_add, one_mul, mul_one, add_right_inj, smul_mul_assoc, mul_smul_comm] at h
        have hu : IsUnit ((2 * n + 1 : ℕ) : S) := by
          rw [← map_natCast (algebraMap ℂ S)]
          exact (Ne.isUnit (Nat.cast_ne_zero.2 (by omega))).map _
        exact (hu.smul_left_cancel.1 h).symm
      refine Subtype.ext ?_
      rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
        show (σ b).1 = -(1 + E) by rw [hEdef]; abel]
      exact ((Commute.one_right A).add_right hAE).neg_right.eq
    · exact commute_of_isUnit_trace hrelσ (isUnit_of_apply_ne_zero π hπ ht)
  obtain ⟨hpow, hall⟩ := mem_zpowers hgen hrel hslope σ hcomm
  exact exists_conj_const_of_forall_mem_zpowers π hπ σ (Int.natAbs_ne_zero.2 hp)
    (pow_natAbs_eq_one.2 hpow) hall

end Complex

end FarTopology.SkeinFloer.Torus
