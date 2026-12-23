import Canon.Other.Proofs.CharacterVariety.Representation
import Canon.Other.Proofs.Lemmas.CharacterVariety.FiniteOrderTrace
import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupSkein.Isomorphism
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoGenerator
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Representations of the groups of fillings of `T(2, 2n + 1)`

Let `a ^ 2 = b ^ (2n + 1)` in a group, let `m = a b ^ (-n)`, and let the element
`m ^ p (a ^ 2 m ^ (-4n - 2)) ^ q` be trivial, as in the group of the filling of slope `p / q` of
the exterior of the torus knot. Over a local `ℂ`-algebra a representation in `SL₂` either is
abelian or sends `a ^ 2` to `-1`; in both cases `a`, `m` and `a m` have finite order. Hence the
traces are locally constant on the representation scheme and the character ring is reduced.

## Main results

* `Canon.CharacterVariety.TorusKnotFilling.commute_or_sq_eq_neg_one`
* `Canon.CharacterVariety.TorusKnotFilling.isReduced_characterRing`
-/

open Matrix Polynomial
open scoped MatrixGroups

namespace Canon.CharacterVariety.TorusKnotFilling

section Group

variable {G H : Type*} [Group G] [Group H] {n : ℕ} {p q : ℤ} {a b : G}

/-- The meridian `a b ^ (-n)` of the torus knot in the generators with `a ^ 2 = b ^ (2n + 1)`. -/
def meridian (n : ℕ) (a b : G) : G := a * (b ^ n)⁻¹

/-- The class of the slope `p / q`, with longitude `a ^ 2 m ^ (-4n - 2)` for the meridian `m`. -/
def slopeElement (n : ℕ) (p q : ℤ) (a b : G) : G :=
  meridian n a b ^ p * (a ^ 2 * (meridian n a b ^ (4 * n + 2))⁻¹) ^ q

lemma map_meridian (f : G →* H) : f (meridian n a b) = meridian n (f a) (f b) := by
  simp [meridian]

lemma map_slopeElement (f : G →* H) :
    f (slopeElement n p q a b) = slopeElement n p q (f a) (f b) := by
  simp [slopeElement, map_meridian]

variable (hrel : a ^ 2 = b ^ (2 * n + 1))

include hrel

/-- The square of `a` commutes with `b`. -/
lemma commute_sq : Commute (a ^ 2) b := hrel ▸ Commute.pow_self b _

/-- The square of `a` commutes with the meridian. -/
lemma commute_sq_meridian : Commute (a ^ 2) (meridian n a b) :=
  (Commute.pow_self a 2).mul_right ((commute_sq hrel).pow_right n).inv_right

/-- The slope is a power of the meridian times a power of the central element `a ^ 2`. -/
lemma slopeElement_eq :
    slopeElement n p q a b = meridian n a b ^ (p - (4 * n + 2) * q) * (a ^ 2) ^ q := by
  rw [slopeElement, ((commute_sq_meridian hrel).pow_right (4 * n + 2)).inv_right.mul_zpow,
    _root_.inv_zpow', ← zpow_natCast (meridian n a b), ← _root_.zpow_mul,
    ((commute_sq_meridian hrel).zpow_zpow q _).eq, ← mul_assoc, ← _root_.zpow_add]
  congr 2
  push_cast
  ring

/-- When `a` and `b` commute they are powers of the meridian and the slope is `m ^ p`. -/
lemma eq_pow_meridian_of_commute (h : Commute a b) :
    b = meridian n a b ^ 2 ∧ a = meridian n a b ^ (2 * n + 1) ∧
      slopeElement n p q a b = meridian n a b ^ p := by
  set m := meridian n a b with hm
  have hc : Commute a (b ^ n)⁻¹ := (h.pow_right n).inv_right
  have hb : b = m ^ 2 := by
    rw [hm, meridian, hc.mul_pow, hrel, inv_pow, eq_mul_inv_iff_mul_eq, ← pow_mul, ← pow_succ']
    ring_nf
  have ha : a = m ^ (2 * n + 1) := by
    have : a = m * b ^ n := by rw [hm, meridian, inv_mul_cancel_right]
    rw [this, hb, ← pow_mul, ← pow_succ']
  refine ⟨hb, ha, ?_⟩
  rw [slopeElement, ← hm, ha, ← pow_mul, show (2 * n + 1) * 2 = 4 * n + 2 by ring, mul_inv_cancel,
    _root_.one_zpow, mul_one]

/-- The generator `b` is a word in `a` and the meridian. -/
lemma eq_sq_mul_meridian : b = a ^ 2 * (a⁻¹ * meridian n a b) ^ 2 := by
  rw [meridian, inv_mul_cancel_left, hrel, inv_pow, eq_mul_inv_iff_mul_eq, ← pow_mul, ← pow_succ',
    mul_comm]

/-- If `a` and `b` commute, `a ^ 2 = c` has order two and the slope is trivial, then `b = c`. -/
lemma eq_sq_of_commute (hfour : 4 ∣ p → IsCoprime p (2 * n + 1)) (h : Commute a b)
    (hc : (a ^ 2) ^ 2 = 1) (hc' : a ^ 2 ≠ 1) (hslope : slopeElement n p q a b = 1) :
    b = a ^ 2 := by
  obtain ⟨hb, ha, hs⟩ := eq_pow_meridian_of_commute (p := p) (q := q) hrel h
  set m := meridian n a b
  rw [ha, ← pow_mul] at hc hc'
  rw [← pow_mul] at hc
  set d := orderOf m with hd
  have h1 : d ∣ 4 * (2 * n + 1) := by
    rw [hd, show 4 * (2 * n + 1) = (2 * n + 1) * (2 * 2) by ring]
    exact orderOf_dvd_of_pow_eq_one hc
  have h2 : ¬ d ∣ 2 * (2 * n + 1) := by
    rw [hd, orderOf_dvd_iff_pow_eq_one, mul_comm 2]
    exact hc'
  have h3 : (d : ℤ) ∣ p := orderOf_dvd_iff_zpow_eq_one.2 (hs ▸ hslope)
  have h4 : 4 ∣ d := by
    rcases Nat.even_or_odd d with ⟨e, he⟩ | ho
    · rcases Nat.even_or_odd e with ⟨f, hf⟩ | ho
      · exact ⟨f, by omega⟩
      · refine absurd ?_ h2
        have hd2 : 2 * e ∣ 2 * (2 * (2 * n + 1)) := by
          rw [show 2 * e = d by omega, ← mul_assoc]
          exact h1
        have : e ∣ 2 * n + 1 :=
          (Nat.coprime_two_right.2 ho).dvd_of_dvd_mul_left
            ((Nat.mul_dvd_mul_iff_left two_pos).1 hd2)
        rw [show d = 2 * e by omega]
        exact Nat.mul_dvd_mul_left 2 this
    · exact absurd (((Nat.Coprime.pow_right 2 (Nat.coprime_two_right.2 ho)).dvd_of_dvd_mul_left
        h1).mul_left 2) h2
  have h5 : d.Coprime (2 * n + 1) := by
    have h := (hfour ((Int.natCast_dvd_natCast.2 h4).trans h3)).of_isCoprime_of_dvd_left h3
    exact Nat.isCoprime_iff_coprime.1 (by exact_mod_cast h)
  have h6 : d ∣ 4 := h5.dvd_of_dvd_mul_right h1
  rw [ha, ← pow_mul, hb, show (2 * n + 1) * 2 = 4 * n + 2 by ring, pow_add,
    orderOf_dvd_iff_pow_eq_one.1 (h6.mul_right n), one_mul]

end Group

section Local

variable {R : Type*} [CommRing R] [Algebra ℂ R] [IsLocalRing R] {n : ℕ} {p q : ℤ}
  {A B : SL(2, R)}

/-- A representation over a local `ℂ`-algebra of the group of the filling is abelian, or sends
`a` to a matrix of trace zero and square `-1` and the trace of `b` to a root of `S₂ₙ`. -/
theorem commute_or_sq_eq_neg_one (hfour : 4 ∣ p → IsCoprime p (2 * n + 1))
    (hrel : A ^ 2 = B ^ (2 * n + 1)) (hslope : slopeElement n p q A B = 1) :
    Commute A B ∨ (A.1.trace = 0 ∧ A ^ 2 = -1 ∧
      (Chebyshev.S R (2 * n : ℕ)).eval B.1.trace = 0) := by
  set X : Matrix (Fin 2) (Fin 2) R := A.1 * B.1 - B.1 * A.1 with hX
  set t := A.1.trace
  set u := (Chebyshev.S R (2 * n : ℕ)).eval B.1.trace
  have hcX : X = 0 → Commute A B := fun h => Subtype.ext (by simpa [hX, sub_eq_zero] using h)
  have ht : t • X = 0 := by
    have h := congrArg (fun M : SL(2, R) => M.1) (commute_sq hrel).eq
    simp only [pow_two, SpecialLinearGroup.coe_mul, mul_self_eq_trace_smul_sub_one A.2] at h
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      sub_left_inj] at h
    rw [hX, smul_sub, h, sub_self]
  have hu : u • X = 0 := by
    have h := congrArg (fun M : SL(2, R) => M.1) ((hrel ▸ Commute.pow_self A 2).eq)
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_pow,
      pow_succ_eq_chebyshev_smul_sub B.2] at h
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      sub_left_inj] at h
    rw [hX, smul_sub, h, sub_self]
  have hsq : t = 0 → A ^ 2 = -1 := fun h0 => Subtype.ext <| by
    rw [pow_two, SpecialLinearGroup.coe_mul, mul_self_eq_trace_smul_sub_one A.2]
    simp [show A.1.trace = 0 from h0]
  by_cases hunit : ∃ i j, IsUnit (X i j)
  · obtain ⟨i, j, hij⟩ := hunit
    have h0 : ∀ r : R, r • X = 0 → r = 0 := fun r hr =>
      hij.mul_left_eq_zero.1 (congrFun (congrFun hr i) j)
    exact Or.inr ⟨h0 t ht, hsq (h0 t ht), h0 u hu⟩
  push Not at hunit
  by_cases htu : IsUnit t
  · exact Or.inl (hcX (htu.smul_eq_zero.1 ht))
  by_cases huu : IsUnit u
  · exact Or.inl (hcX (huu.smul_eq_zero.1 hu))
  -- otherwise the residual representation contradicts `eq_sq_of_commute`
  exfalso
  let F := IsLocalRing.ResidueField R
  let res : R →+* F := IsLocalRing.residue R
  have : CharZero F := charZero_of_injective_algebraMap (R := ℂ)
    ((algebraMap ℂ F).injective)
  have hres : ∀ r : R, ¬IsUnit r → res r = 0 := fun r hr =>
    (IsLocalRing.residue_eq_zero_iff r).2 ((IsLocalRing.mem_maximalIdeal r).2 hr)
  let f : SL(2, R) →* SL(2, F) := SpecialLinearGroup.map res
  have hf : ∀ (M : SL(2, R)) i j, (f M).1 i j = res (M.1 i j) := fun M i j => rfl
  have htr : (f A).1.trace = 0 := by
    simpa [Matrix.trace_fin_two, hf, t] using hres t htu
  have hA2 : f A ^ 2 = -1 := Subtype.ext <| by
    rw [pow_two, SpecialLinearGroup.coe_mul, mul_self_eq_trace_smul_sub_one (f A).2, htr]
    simp
  have hne : (-1 : SL(2, F)) ≠ 1 := fun h => by
    have h00 := congrArg (fun M : SL(2, F) => M.1 0 0) h
    norm_num at h00
  have hfc : Commute (f A) (f B) := by
    show f A * f B = f B * f A
    refine Subtype.ext (Matrix.ext fun i j => sub_eq_zero.1 ?_)
    have h := hres _ (hunit i j)
    rw [hX, Matrix.sub_apply, map_sub] at h
    simpa [Matrix.mul_apply, hf] using h
  have hB := eq_sq_of_commute (q := q) (by rw [← map_pow, hrel, map_pow]) hfour hfc
    (by rw [hA2]; exact neg_one_sq) (hA2 ▸ hne)
    (by rw [← map_slopeElement, hslope, map_one])
  have h0 := hres u huu
  rw [← Polynomial.eval_map_apply, Chebyshev.map_S,
    show res B.1.trace = (f B).1.trace by simp [Matrix.trace_fin_two, hf], hB, hA2] at h0
  simp [Matrix.trace_one, Chebyshev.S_eval_neg_two] at h0
  exact_mod_cast h0

/-- In a local `ℂ`-algebra the images of `a`, `m` and `a m` have a common finite order. -/
theorem exists_pow_eq_one (hp : p ≠ 0) (hk : p ≠ (4 * n + 2) * q)
    (hfour : 4 ∣ p → IsCoprime p (2 * n + 1))
    (hrel : A ^ 2 = B ^ (2 * n + 1)) (hslope : slopeElement n p q A B = 1) :
    ∃ N : ℕ, 0 < N ∧ A ^ N = 1 ∧ meridian n A B ^ N = 1 ∧ (A * meridian n A B) ^ N = 1 := by
  set M := meridian n A B with hMdef
  rcases commute_or_sq_eq_neg_one hfour hrel hslope with hc | ⟨-, hA2, -⟩
  · obtain ⟨-, hA, hs⟩ := eq_pow_meridian_of_commute (p := p) (q := q) hrel hc
    rw [← hMdef] at hA hs
    have hM : M ^ p.natAbs = 1 := pow_natAbs_eq_one.2 (hs ▸ hslope)
    have hj : ∀ j : ℕ, (M ^ j) ^ p.natAbs = 1 := fun j => by
      rw [← pow_mul, mul_comm, pow_mul, hM, one_pow]
    refine ⟨p.natAbs, Int.natAbs_pos.2 hp, hA ▸ hj _, hM, ?_⟩
    rw [hA, ← pow_succ]
    exact hj _
  · set k := p - (4 * n + 2) * q with hkdef
    have hk0 : 0 < k.natAbs := Int.natAbs_pos.2 (sub_ne_zero.2 hk)
    have hM2 : M ^ (2 * k.natAbs) = 1 := by
      rw [pow_mul, pow_natAbs_eq_one, ← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]
      have h := hslope
      rw [slopeElement_eq hrel, hA2, ← hMdef, ← hkdef, mul_eq_one_iff_eq_inv] at h
      rw [h, zpow_natCast, inv_pow, ← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul,
        zpow_natCast, neg_one_sq, _root_.one_zpow, inv_one]
    have hA4 : A ^ 4 = 1 := by rw [pow_mul A 2 2, hA2, neg_one_sq]
    have hB : B ^ (2 * (2 * n + 1)) = 1 := by
      rw [mul_comm, pow_mul, ← hrel, hA2, neg_one_sq]
    refine ⟨4 * (2 * n + 1) * (2 * k.natAbs), by positivity, ?_, ?_, ?_⟩
    · rw [mul_assoc, pow_mul, hA4, one_pow]
    · rw [mul_comm _ (2 * k.natAbs), pow_mul, hM2, one_pow]
    · have hAM : (A * M) ^ 2 = ((B ^ 2) ^ n)⁻¹ := by
        rw [hMdef, meridian, ← mul_assoc, ← pow_two, hA2, neg_one_mul, neg_sq, ← inv_pow,
          ← pow_mul, ← pow_mul, mul_comm, inv_pow]
      have hBn : ((B ^ 2) ^ n) ^ (2 * n + 1) = 1 := by
        rw [← pow_mul, ← pow_mul, show 2 * (n * (2 * n + 1)) = 2 * (2 * n + 1) * n by ring,
          pow_mul, hB, one_pow]
      rw [show 4 * (2 * n + 1) * (2 * k.natAbs) = 2 * ((2 * n + 1) * (4 * k.natAbs)) by ring,
        pow_mul, hAM, pow_mul, inv_pow, hBn, inv_one, one_pow]

end Local

/-- The meridian and `a` generate when `a` and `b` do. -/
lemma closure_meridian_eq_top {G : Type*} [Group G] {n : ℕ} {a b : G}
    (hrel : a ^ 2 = b ^ (2 * n + 1)) (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) :
    Subgroup.closure ({a, meridian n a b} : Set G) = ⊤ := by
  rw [eq_top_iff, ← hgen, Subgroup.closure_le]
  have ha : a ∈ Subgroup.closure ({a, meridian n a b} : Set G) :=
    Subgroup.subset_closure (by simp)
  have hm : meridian n a b ∈ Subgroup.closure ({a, meridian n a b} : Set G) :=
    Subgroup.subset_closure (by simp)
  have hb' : b ∈ Subgroup.closure ({a, meridian n a b} : Set G) := by
    have h := mul_mem (pow_mem ha 2) (pow_mem (mul_mem (inv_mem ha) hm) 2)
    rwa [← eq_sq_mul_meridian hrel] at h
  rintro x (rfl | rfl)
  exacts [ha, hb']

/-- The character ring of a group with the relations of a filling of the exterior of
`T(2, 2n + 1)` along `p / q` is reduced when the slope is neither `0` nor `4n + 2` and `p` is
prime to `2n + 1` if four divides it. -/
theorem isReduced_characterRing {G : Type*} [Group G] {n : ℕ} {p q : ℤ} {a b : G}
    (hp : p ≠ 0) (hk : p ≠ (4 * n + 2) * q) (hfour : 4 ∣ p → IsCoprime p (2 * n + 1))
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) (hrel : a ^ 2 = b ^ (2 * n + 1))
    (hslope : slopeElement n p q a b = 1) : IsReduced (characterRing G) := by
  refine ⟨fun x hx => Subtype.ext (eq_zero_of_localization _ fun m hm => ?_)⟩
  let R := Localization.AtPrime m
  let f : representationRing G →ₐ[ℂ] R :=
    IsScalarTower.toAlgHom ℂ (representationRing G) R
  let ρ : G →* SL(2, R) :=
    (SpecialLinearGroup.map (f : representationRing G →+* R)).comp (universalRepresentation G)
  obtain ⟨N, hN, hA, hM, hAM⟩ := exists_pow_eq_one hp hk hfour
    (A := ρ a) (B := ρ b) (by rw [← map_pow, hrel, map_pow])
    (by rw [← map_slopeElement, hslope, map_one])
  have hconst : ∀ y : SL(2, R), y ^ N = 1 → y.1.trace ∈ (algebraMap ℂ R).range := fun y hy => by
    obtain ⟨c, hc⟩ := exists_trace_eq_algebraMap_of_pow_eq_one hN hy
    exact ⟨c, hc.symm⟩
  rw [← map_meridian] at hM hAM
  have htrace : ∀ g, (ρ g).1.trace ∈ (algebraMap ℂ R).range :=
    trace_mem_of_two_generators (closure_meridian_eq_top hrel hgen) ρ (hconst _ hA)
      (hconst _ hM) (hconst _ (by rwa [map_mul]))
  have hall : ∀ y : characterRing G, f y ∈ (algebraMap ℂ R).range := fun y => by
    obtain ⟨z, rfl⟩ := GroupSkein.toCharacterRing_surjective y
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    show (f.comp (characterRing G).val) (MvPolynomial.aeval (traceElement G) w) ∈ _
    induction w using MvPolynomial.induction_on with
    | C c => exact ⟨c, by simp⟩
    | add u v hu hv => rw [map_add, map_add]; exact add_mem hu hv
    | mul_X u g hu =>
      rw [map_mul, map_mul, MvPolynomial.aeval_X]
      refine mul_mem hu ?_
      show f (universalMatrix G g).trace ∈ _
      rw [AddMonoidHom.map_trace]
      exact htrace g
  obtain ⟨c, hc⟩ := hall x
  have hnil : IsNilpotent (algebraMap ℂ R c) := hc ▸ hx.map (f.comp (characterRing G).val)
  have hc0 : c = 0 := IsReduced.eq_zero c
    ((IsNilpotent.map_iff (algebraMap ℂ R).injective).1 hnil)
  show f x = 0
  rw [← hc, hc0, map_zero]

end Canon.CharacterVariety.TorusKnotFilling
