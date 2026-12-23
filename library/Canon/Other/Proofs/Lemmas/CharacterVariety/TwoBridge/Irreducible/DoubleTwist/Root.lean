import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.DoubleTwist.Curve
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.DoubleTwist.Relation
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# The root of the relation of a double twist knot is irreducible

In the traces `s = c - y` and `D = 2 - y` the root of the relation of `J(k, l)` is, up to a factor
in `s`, the separated equation at `q = 2 + κ(s) D`, so it is irreducible over the rational
functions in `s`; it vanishes on no line of constant `s`.

## Main results

* `Canon.CharacterVariety.DoubleTwist.irreducible_root`
-/

noncomputable section

open Polynomial
open Polynomial.Chebyshev (S)

namespace Canon.CharacterVariety.DoubleTwist

variable {R A : Type*} [CommRing R] [CommRing A] (φ : R →+* A)

theorem map_twist (k : ℤ) :
    (twistTop R k).map φ = twistTop A k ∧ (twistBottom R k).map φ = twistBottom A k := by
  constructor
  · simp only [twistTop]; split_ifs <;> simp
  · simp only [twistBottom]; split_ifs <;> simp

theorem map_eval_twist (k : ℤ) (s : R) :
    φ ((twistTop R k).eval s) = (twistTop A k).eval (φ s) ∧
      φ ((twistBottom R k).eval s) = (twistBottom A k).eval (φ s) := by
  rw [← (map_twist φ k).1, ← (map_twist φ k).2]
  simp

theorem map_eval_S (a : ℤ) (s : R) : φ ((S R a).eval s) = (S A a).eval (φ s) := by
  rw [← Chebyshev.map_S φ, eval_map_apply]

theorem map_bandFactor (l : ℤ) (s : R) : φ (bandFactor l s) = bandFactor l (φ s) := by
  simp only [bandFactor]
  split_ifs <;> simp [map_eval_S, map_eval_twist]

theorem map_bandTrace (l : ℤ) (s D : R) : φ (bandTrace l s D) = bandTrace l (φ s) (φ D) := by
  simp [bandTrace, map_bandFactor, map_eval_twist, map_ofNat]

theorem map_root (k l : ℤ) (c y : R) : φ (root k l c y) = root k l (φ c) (φ y) := by
  simp only [root]
  split_ifs <;>
    simp [map_bandFactor, map_bandTrace, map_eval_twist, map_eval_S, map_ofNat]

omit [CommRing A] in
theorem twistTop_sub_twistBottom (a : ℤ) :
    twistTop R (2 * a) - twistBottom R (2 * a) = (X - 2) * S R (a - 1) := by
  rw [(twistTop_two_mul R a).1, (twistTop_two_mul R a).2, Chebyshev.S_eq (R := R) a]
  ring

/-- A polynomial with numbers as coefficients at the inner variable. -/
theorem eval_C_X (p : ℂ[X]) : (p.map ((C : ℂ[X] →+* ℂ[X][X]).comp C)).eval (C X) = C p := by
  rw [eval_map, ← hom_eval₂, eval₂_C_X]

/-- A polynomial with numbers as coefficients after a substitution for the outer variable. -/
theorem map_C_comp (p : ℂ[X]) (u : ℂ[X][X]) :
    (p.map C).comp u = (p.map ((C : ℂ[X] →+* ℂ[X][X]).comp C)).eval u := by
  rw [comp, eval₂_map, eval_map]

/-- The change of variables `c = s + 2 - D`, `y = 2 - D`. -/
def changeVariables : ℂ[X][X] ≃+* ℂ[X][X] :=
  RingEquiv.ofRingHom (eval₂RingHom (aeval (C X + (2 - X))).toRingHom (2 - X))
    (eval₂RingHom (aeval (C X - X)).toRingHom (2 - X))
    (ringHom_ext' (ringHom_ext (fun a => by simp) (by simp)) (by simp))
    (ringHom_ext' (ringHom_ext (fun a => by simp) (by simp)) (by simp))

/-- The coefficient of `D` in the trace of the loop around the band of `l` half twists. -/
def bandCoeff (l : ℤ) : ℂ[X] := bandFactor l (X : ℂ[X]) * (twistTop ℂ l - twistBottom ℂ l)

theorem changeVariables_root (k l : ℤ) : changeVariables (root k l (C X) X) =
    if Even k then ((twistBottom ℂ k).map C).comp (2 + X * C (bandCoeff l)) -
      X * C (bandFactor l X * twistBottom ℂ l) *
        ((S ℂ (k / 2 - 1)).map C).comp (2 + X * C (bandCoeff l))
    else C (twistBottom ℂ l) * ((twistTop ℂ k).map C).comp (2 + X * C (bandCoeff l)) -
      C (twistTop ℂ l) * ((twistBottom ℂ k).map C).comp (2 + X * C (bandCoeff l)) := by
  set ι := (C : ℂ[X] →+* ℂ[X][X]).comp C
  have hl : (twistTop ℂ[X][X] l).eval (C X) = C (twistTop ℂ l) ∧
      (twistBottom ℂ[X][X] l).eval (C X) = C (twistBottom ℂ l) := by
    rw [← (map_twist ι l).1, ← (map_twist ι l).2, eval_C_X, eval_C_X]
    exact ⟨rfl, rfl⟩
  have hχ : bandFactor l (C X : ℂ[X][X]) = C (bandFactor l X) := (map_bandFactor C l X).symm
  have hq : bandTrace l (C X : ℂ[X][X]) X = 2 + X * C (bandCoeff l) := by
    rw [bandTrace, hχ, hl.1, hl.2, bandCoeff, ← C_sub, ← C_mul]
  show changeVariables.toRingHom _ = _
  rw [map_root]
  rw [show changeVariables.toRingHom (C X) = C X + (2 - X) by simp [changeVariables],
    show changeVariables.toRingHom X = 2 - X by simp [changeVariables], root]
  rw [add_sub_cancel_right, sub_sub_cancel, hq, hχ, hl.1, hl.2]
  simp only [map_C_comp]
  rw [(map_twist ι k).1, (map_twist ι k).2, Chebyshev.map_S]
  split_ifs
  · rw [C_mul]; ring
  · rfl

/-- The separated equation at `q = 2 + κ(s) D` is the root times a polynomial in `s`. -/
theorem exists_C_mul_changeVariables_root (k : ℤ) {l : ℤ}
    (hne : twistTop ℂ l ≠ twistBottom ℂ l) : ∃ r : ℂ[X], r ≠ 0 ∧
      C r * changeVariables (root k l (C X) X) =
        (twistEquation k l).comp (2 + X * C (bandCoeff l)) := by
  rw [changeVariables_root]
  rcases Int.even_or_odd' k with ⟨a, rfl | rfl⟩
  · refine ⟨twistTop ℂ l - twistBottom ℂ l, sub_ne_zero.2 hne, ?_⟩
    have e := congrArg (fun p => (p.map C).comp (2 + X * C (bandCoeff l)))
      (twistTop_sub_twistBottom (R := ℂ) a)
    simp only [Polynomial.map_sub, sub_comp, Polynomial.map_mul, mul_comp, map_X, X_comp,
      Polynomial.map_ofNat, ofNat_comp] at e
    rw [if_pos (even_two_mul a), show 2 * a / 2 = a by omega, twistEquation, sub_comp, mul_comp,
      mul_comp, C_comp, C_comp, C_sub, C_mul]
    rw [show X * C (bandCoeff l) = 2 + X * C (bandCoeff l) - 2 by ring, add_sub_cancel_left] at e
    rw [show bandCoeff l = bandFactor l X * (twistTop ℂ l - twistBottom ℂ l) from rfl, C_mul,
      C_sub] at e ⊢
    linear_combination (C (twistBottom ℂ l)) * e
  · refine ⟨-1, neg_ne_zero.2 one_ne_zero, ?_⟩
    rw [if_neg (Int.not_even_two_mul_add_one a), twistEquation, sub_comp, mul_comp, mul_comp,
      C_comp, C_comp, C_neg, C_1]
    ring

theorem bandCoeff_ne_zero {l : ℤ} (hne : twistTop ℂ l ≠ twistBottom ℂ l) : bandCoeff l ≠ 0 := by
  refine mul_ne_zero ?_ (sub_ne_zero.2 hne)
  rcases Int.even_or_odd' l with ⟨i, rfl | rfl⟩
  · have e : (X - 2) * S ℂ (i - 1) ≠ 0 := twistTop_sub_twistBottom (R := ℂ) i ▸ sub_ne_zero.2 hne
    rw [bandFactor_two_mul]
    rw [show (S ℂ[X] (i - 1)).eval X = S ℂ (i - 1) by
      rw [← Chebyshev.map_S C, eval_map, eval₂_C_X]]
    exact right_ne_zero_of_mul e
  · rw [bandFactor_two_mul_add_one, (twistTop_two_mul_add_one ℂ i).1,
      (twistTop_two_mul_add_one ℂ i).2] at *
    rw [← Chebyshev.map_S C, ← Chebyshev.map_S C, eval_map, eval_map, eval₂_C_X, eval₂_C_X]
    exact sub_ne_zero.2 hne.symm

/-- The root vanishes on no line of constant `s`. -/
theorem map_changeVariables_root_ne_zero {k l : ℤ} (hk : 2 ≤ k.natAbs) (hl : 2 ≤ l.natAbs)
    (heven : Even k ∨ Even l) (s : ℂ) :
    (changeVariables (root k l (C X) X)).map (evalRingHom s) ≠ 0 := by
  intro h0
  rw [changeVariables_root] at h0
  rcases Int.even_or_odd' k with ⟨a, rfl | rfl⟩
  · rw [if_pos (even_two_mul a)] at h0
    have h2 := congrArg (eval 0) h0
    simp [map_comp, (twistTop_two_mul ℂ a).2, eval_comp,
      Chebyshev.S_eval_two] at h2
    ring_nf at h2
    norm_num at h2
  · obtain ⟨i, rfl⟩ := (heven.resolve_left (Int.not_even_two_mul_add_one a)).two_dvd
    rw [if_neg (Int.not_even_two_mul_add_one a)] at h0
    set T := (twistTop ℂ (2 * i)).eval s with hT
    set B := (twistBottom ℂ (2 * i)).eval s with hB
    set P := twistBottom ℂ (2 * a + 1)
    set Q := twistTop ℂ (2 * a + 1)
    set κ := (bandCoeff (2 * i)).eval s with hκ
    have hid : (evalRingHom s).comp C = RingHom.id ℂ := RingHom.ext fun z => eval_C
    have key : ∀ D : ℂ, B * Q.eval (2 + D * κ) - T * P.eval (2 + D * κ) = 0 := fun D => by
      simpa [map_comp, eval_comp, Polynomial.map_map, hid, T, B, κ, P, Q, mul_comm D] using
        congrArg (eval D) h0
    have hTB : ¬(T = 0 ∧ B = 0) := fun h => by
      obtain ⟨u, v, huv⟩ := isCoprime_twist_int (2 * i)
      simpa [← hT, ← hB, h.1, h.2] using congrArg (eval s) huv
    by_cases hκ0 : κ = 0
    · have h2 := key 0
      rw [zero_mul, add_zero, show Q = S ℂ a from (twistTop_two_mul_add_one ℂ a).1,
        show P = S ℂ (a - 1) from (twistTop_two_mul_add_one ℂ a).2, Chebyshev.S_eval_two,
        Chebyshev.S_eval_two] at h2
      push_cast at h2
      have e := congrArg (eval s) (twistTop_sub_twistBottom (R := ℂ) i)
      simp only [eval_sub, eval_mul, eval_X, eval_ofNat, ← hT, ← hB] at e
      have hTB' : T = B := by
        rw [hκ, bandCoeff, bandFactor_two_mul, eval_mul, eval_sub, ← hT, ← hB, mul_eq_zero,
          show (S ℂ[X] (i - 1)).eval X = S ℂ (i - 1) by
            rw [← Chebyshev.map_S C, eval_map, eval₂_C_X]] at hκ0
        rcases hκ0 with h | h
        · rw [h, mul_zero] at e
          exact sub_eq_zero.1 e
        · exact sub_eq_zero.1 h
      have hB0 : B = 0 := by rw [hTB'] at h2; linear_combination h2
      exact hTB ⟨hTB'.trans hB0, hB0⟩
    · have hpoly : C B * Q - C T * P = 0 := Polynomial.funext fun q => by
        simpa [div_mul_cancel₀ _ hκ0] using key ((q - 2) / κ)
      obtain ⟨hQ, hP, -, -, d⟩ := natDegree_twist hk
      have hB0 : B ≠ 0 := fun hB0 => by
        simp [hB0, show P ≠ 0 from hP] at hpoly
        exact hTB ⟨hpoly, hB0⟩
      have hT0 : T ≠ 0 := fun hT0 => by
        simp [hT0, show Q ≠ 0 from hQ] at hpoly
        exact hTB ⟨hT0, hpoly⟩
      have e : (C B * Q).natDegree = (C T * P).natDegree := by rw [sub_eq_zero.1 hpoly]
      rw [natDegree_C_mul hB0, natDegree_C_mul hT0] at e
      simp only [P, Q] at e
      omega

/-- The root of the relation of a hyperbolic double twist knot `J(k, l)`, `k ≠ l`, is
irreducible. -/
theorem irreducible_root {k l : ℤ} (hk : 2 ≤ k.natAbs) (hl : 2 ≤ l.natAbs) (hkl : k ≠ l)
    (heven : Even k ∨ Even l) : Irreducible (root k l (C X : ℂ[X][X]) X) := by
  rw [← MulEquiv.irreducible_iff changeVariables.toMulEquiv]
  show Irreducible (changeVariables (root k l (C X) X))
  set P := changeVariables (root k l (C X) X)
  have hne : twistTop ℂ l ≠ twistBottom ℂ l := fun e => by
    obtain ⟨-, -, -, -, d⟩ := natDegree_twist hl
    rw [e] at d
    omega
  have hprim : P.IsPrimitive := fun r hr => by
    by_contra hu
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_root r fun h0 => hu (isUnit_iff_degree_eq_zero.2 h0)
    obtain ⟨t, ht⟩ := hr
    refine map_changeVariables_root_ne_zero hk hl heven s ?_
    show P.map (evalRingHom s) = 0
    rw [ht, Polynomial.map_mul, map_C, coe_evalRingHom, hs, C_0, zero_mul]
  rw [hprim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℂ)]
  set φ := algebraMap ℂ[X] (RatFunc ℂ)
  have hφ : Function.Injective φ := FaithfulSMul.algebraMap_injective _ _
  obtain ⟨r, hr, hP⟩ := exists_C_mul_changeVariables_root k hne
  have : Invertible (φ (bandCoeff l)) :=
    invertibleOfNonzero ((map_ne_zero_iff _ hφ).2 (bandCoeff_ne_zero hne))
  have hirr := (MulEquiv.irreducible_iff
    (algEquivCMulXAddC (φ (bandCoeff l)) 2).toMulEquiv).2 (irreducible_map_twistEquation hk hl hkl)
  have e : C (φ r) * P.map φ = ((twistEquation k l).map φ).comp (C (φ (bandCoeff l)) * X + C 2) :=
      by
    rw [← map_C, ← Polynomial.map_mul, hP, map_comp]
    simp [mul_comm X, add_comm, map_ofNat]
  refine (irreducible_isUnit_mul (isUnit_C.2 ((map_ne_zero_iff _ hφ).2 hr).isUnit)).1 ?_
  rw [e, comp_eq_aeval]
  exact hirr

end Canon.CharacterVariety.DoubleTwist

end
