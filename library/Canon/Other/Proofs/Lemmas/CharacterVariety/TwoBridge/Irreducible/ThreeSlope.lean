import Canon.Other.Proofs.Lemmas.Algebra.SquareSubstitution
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.SquarefreeAtZero
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.ThreeTwists
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The curve of a slope with second entry one third

For a slope `(a, b)` with `3 b ≡ ± 1` modulo `a` the trace is the one next to three half twists,
whose square root is linear in a monomial with coefficients in `t`: its curve is parametrised by
`t`. A monic curve that has simple points on the line `c = 0` and one parametrisation through all
of them is irreducible, so the square root of the trace less two is irreducible over `ℂ`, also
with `x ^ 2` for `c`. This replaces the appeal of Lê and Tran to Burde for `b(p, 3)`.

## Main results

* `Canon.CharacterVariety.irreducible_squareRoot_of_three`
-/

noncomputable section

open Polynomial

namespace Canon.CharacterVariety

open UnorientedVirtualTangleDiagram

/-- The evaluation at the point `(0, y)`. -/
def evalOnAxis (y : ℂ) : ℂ[X][X] →+* ℂ := (evalRingHom y).comp (mapRingHom (evalRingHom 0))

/-- A monic curve with simple points at `c = 0` and a parametrisation through all of them is
irreducible. -/
theorem irreducible_of_parametrisation {B : Type*} [CommRing B] [IsDomain B] {f : ℂ[X][X]}
    (hm : f.Monic) (hd : f.natDegree ≠ 0) (hsq : Squarefree (f.map (evalRingHom 0)))
    (π : ℂ[X][X] →+* B) (hπ : π f = 0)
    (hev : ∀ y, evalOnAxis y f = 0 → ∃ ev : B →+* ℂ, ev.comp π = evalOnAxis y) :
    Irreducible f := by
  refine ⟨fun h => hd (natDegree_eq_zero_of_isUnit h), fun g h hgh => ?_⟩
  have hlead : IsUnit (g.leadingCoeff * h.leadingCoeff) := by
    rw [← leadingCoeff_mul, ← hgh, hm.leadingCoeff]; exact isUnit_one
  -- a second factor vanishing where the first does gives a double point
  have key : ∀ g h : ℂ[X][X], f = g * h → π g = 0 → IsUnit h.leadingCoeff → IsUnit h := by
    intro g h hgh hg hh
    by_contra hu
    have hd' : h.natDegree ≠ 0 := fun h0 => hu (by
      rw [eq_C_of_natDegree_eq_zero h0] at hh ⊢
      rw [leadingCoeff_C] at hh
      exact isUnit_C.2 hh)
    have hdeg : (h.map (evalRingHom 0)).natDegree = h.natDegree :=
      natDegree_map_of_leadingCoeff_ne_zero _ (hh.map _).ne_zero
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (h.map (evalRingHom 0)) (fun h0 => hd' (by
      rw [← hdeg]; exact natDegree_eq_of_degree_eq_some h0))
    obtain ⟨ev, hev⟩ := hev y (by
      rw [hgh, map_mul, show evalOnAxis y h = 0 from hy, mul_zero])
    have hgy : (g.map (evalRingHom 0)).IsRoot y := by
      show evalOnAxis y g = 0
      rw [← hev, RingHom.comp_apply, hg, map_zero]
    have h2 : (X - C y) * (X - C y) ∣ f.map (evalRingHom 0) := by
      rw [hgh, Polynomial.map_mul]
      exact mul_dvd_mul (dvd_iff_isRoot.2 hgy) (dvd_iff_isRoot.2 hy)
    exact not_isUnit_X_sub_C y (hsq _ h2)
  rw [hgh, map_mul, mul_eq_zero] at hπ
  rcases hπ with hπ | hπ
  · exact .inr (key g h hgh hπ (isUnit_of_mul_isUnit_right hlead))
  · exact .inl (key h g (hgh.trans (mul_comm g h)) hπ (isUnit_of_mul_isUnit_left hlead))

/-- A slope with second entry one third is one next to three half twists, sheared. -/
theorem exists_slopeTrace_eq_threeTwists {v : ℤ × ℤ} (hodd : Odd v.1) (hv : 1 < v.1.natAbs)
    (hb : v.1 ∣ 3 * v.2 - 1 ∨ v.1 ∣ 3 * v.2 + 1) :
    ∃ j k : ℤ, j ≠ 0 ∧ (Even k ↔ Even v.2) ∧ ∀ {R : Type} [CommRing R] (c y : R),
      slopeTrace c y v = slopeTrace c (if Even k then y else c - y) (1 + 6 * j, 2 * j) := by
  obtain ⟨j, hj⟩ : ∃ j, v.1 = 1 + 6 * j ∨ -v.1 = 1 + 6 * j := by
    obtain ⟨i, hi⟩ := hodd
    have h3 : ¬ 3 ∣ v.1 := fun h3 => by
      rcases hb with h | h <;> obtain ⟨z, hz⟩ := h3.trans h <;> omega
    refine ⟨if v.1 % 6 = 1 then v.1 / 6 else -(v.1 / 6) - 1, ?_⟩
    split_ifs <;> omega
  obtain ⟨w, hw, hw1, hpar, hF⟩ : ∃ w : ℤ × ℤ, w.1 = 1 + 6 * j ∧
      (w.1 ∣ 3 * w.2 - 1 ∨ w.1 ∣ 3 * w.2 + 1) ∧ (Even w.2 ↔ Even v.2) ∧
        ∀ {R : Type} [CommRing R] (c y : R), slopeTrace c y w = slopeTrace c y v := by
    rcases hj with hj | hj
    · exact ⟨v, hj, hb, Iff.rfl, fun _ _ => rfl⟩
    · refine ⟨-v, hj, ?_, even_neg, fun c y => slopeTrace_neg c y v⟩
      simp only [Prod.fst_neg, Prod.snd_neg, neg_dvd]
      rcases hb with h | h
      · exact .inr ((dvd_neg.2 h).trans (dvd_of_eq (by ring)))
      · exact .inl ((dvd_neg.2 h).trans (dvd_of_eq (by ring)))
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, w.1 ∣ 3 * (w.2 - ε * (2 * j)) := by
    have h1 : w.1 ∣ 3 * (2 * j) + 1 := dvd_of_eq (by rw [hw]; ring)
    rcases hw1 with h | h
    · exact ⟨-1, (dvd_add h h1).trans
        (dvd_of_eq (by push_cast [Units.val_neg, Units.val_one]; ring))⟩
    · exact ⟨1, (dvd_sub h h1).trans (dvd_of_eq (by push_cast [Units.val_one]; ring))⟩
  obtain ⟨k, hk⟩ : w.1 ∣ w.2 - ε * (2 * j) :=
    IsCoprime.dvd_of_dvd_mul_left ⟨1, -2 * j, by rw [hw]; ring⟩ hε
  refine ⟨j, k, fun h0 => by omega, ?_, fun c y => ?_⟩
  · rw [← hpar, show w.2 = k * (1 + 6 * j) + ε * (2 * j) by rw [← hw]; linear_combination hk]
    have ho : ¬ Even (1 + 6 * j) := fun ⟨z, hz⟩ => by omega
    simp [Int.even_add, Int.even_mul, ho]
  · rw [← hF c y, ← slopeTrace_sheared c y ε k (v := (1 + 6 * j, 2 * j)) ⟨1, -3, by ring⟩]
    congr 1
    exact Prod.ext hw (by show w.2 = _; rw [← hw]; linear_combination hk)

/-- The product of `X` with the numerator `S j + S (j - 1)` and the denominator `S (j - 1)` of the
parametrisation, both taken at `t = X - 2`; it is inverted. -/
def threeTwistInverted (j : ℤ) : ℂ[X] :=
  X * (Chebyshev.S ℂ j + Chebyshev.S ℂ (j - 1)).comp (X - 2) *
    (Chebyshev.S ℂ (j - 1)).comp (X - 2)

/-- The curve of the slope `(6 j + 1, 2 j)` has a point over the localised ring of `X = t + 2` that
specialises to each of its complex points. -/
theorem exists_threeTwistPoint {j : ℤ} (hj : j ≠ 0) :
    IsDomain (Localization.Away (threeTwistInverted j)) ∧
      ∃ u r : Localization.Away (threeTwistInverted j), threeTwistRoot u r j = 0 ∧ u - 1 ≠ 0 ∧
        ∀ u₀ r₀ : ℂ, threeTwistRoot u₀ r₀ j = 0 →
          ∃ ev : Localization.Away (threeTwistInverted j) →+* ℂ, ev u = u₀ ∧ ev r = r₀ ∧
            ∀ a : ℂ, ev (algebraMap ℂ[X] _ (C a)) = a := by
  have hdef : threeTwistInverted j =
      X * (Chebyshev.S ℂ j + Chebyshev.S ℂ (j - 1)).comp (X - 2) *
        (Chebyshev.S ℂ (j - 1)).comp (X - 2) := rfl
  set P : ℂ[X] := (Chebyshev.S ℂ j + Chebyshev.S ℂ (j - 1)).comp (X - 2)
  set Q : ℂ[X] := (Chebyshev.S ℂ (j - 1)).comp (X - 2)
  have hP0 : P.eval 0 ≠ 0 := by
    simp only [P, eval_comp, eval_sub, eval_X, eval_ofNat, zero_sub, eval_add,
      Chebyshev.S_eval_neg_two, Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one,
      Units.val_neg, Int.cast_neg, Int.cast_sub, Int.cast_one, sub_add_cancel, neg_mul,
      ← sub_eq_add_neg, ← mul_sub, add_sub_cancel_left]
    simp
  have hQ0 : Q.eval 0 ≠ 0 := by
    simp [Q, Chebyshev.S_eval_neg_two, hj]
  have hPQ : ∀ z : ℂ, P.eval z ≠ 0 ∨ Q.eval z ≠ 0 := fun z => by
    by_contra hz
    push Not at hz
    have h1 := congrArg (eval (z - 2)) (Chebyshev.S_sq_add_S_sq ℂ (j - 1))
    simp only [P, Q, eval_comp, eval_sub, eval_X, eval_ofNat, eval_add] at hz
    obtain ⟨hz₁, hz₂⟩ := hz
    rw [hz₂, add_zero] at hz₁
    simp [hz₁, hz₂] at h1
  set d := threeTwistInverted j
  have hd0 : d ≠ 0 := by
    rw [hdef]
    exact mul_ne_zero (mul_ne_zero X_ne_zero fun h0 => hP0 (by simp [h0]))
      fun h0 => hQ0 (by simp [h0])
  have hdom := IsLocalization.isDomain_localization (M := Submonoid.powers d)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd0)
  refine ⟨hdom, ?_⟩
  set ι := algebraMap ℂ[X] (Localization.Away d)
  set e : (Localization.Away d) := IsLocalization.Away.invSelf d
  have hde : ι X * ι P * ι Q * e = 1 := by
    rw [← map_mul, ← map_mul, ← hdef]; exact IsLocalization.Away.mul_invSelf d
  set ub : (Localization.Away d) := -(ι X ^ 2 * ι Q ^ 2 * e)
  set rb : (Localization.Away d) := ι P ^ 4 * ι X * e ^ 2
  have ht : rb * ub ^ 2 - 2 = ι (X - 2) := by
    rw [map_sub, map_ofNat]
    linear_combination ι X * ((ι X * ι P * ι Q * e) ^ 3 + (ι X * ι P * ι Q * e) ^ 2 +
      ι X * ι P * ι Q * e + 1) * hde
  have hS : ∀ i, (Chebyshev.S (Localization.Away d) i).eval (rb * ub ^ 2 - 2) =
      ι ((Chebyshev.S ℂ i).comp (X - 2)) := fun i => by
    rw [ht, ← Chebyshev.map_S (ι.comp C) i, eval_map, comp, ← coe_eval₂RingHom,
      ← coe_eval₂RingHom]
    exact RingHom.congr_fun (ringHom_ext (fun a => by simp) (by simp) :
      eval₂RingHom (ι.comp C) (ι (X - 2)) = ι.comp (eval₂RingHom C (X - 2))) _
  have hroot : threeTwistRoot ub rb j = 0 := by
    rw [threeTwistRoot, hS, hS]
    have hP : ι P = ι ((Chebyshev.S ℂ j).comp (X - 2)) + ι Q := by rw [← map_add, ← add_comp]
    linear_combination -hP - ι P * ((ι X * ι P * ι Q * e) ^ 2 + ι X * ι P * ι Q * e + 1) * hde
  refine ⟨ub, rb, hroot, ?_, fun u r hρ => ?_⟩
  · intro hu
    have h1 : ι (P + X * Q) = 0 := by
      rw [map_add, map_mul]
      linear_combination -ι P * hu - ι X * ι Q * hde
    have h2 := (map_eq_zero_iff ι (IsLocalization.injective (Localization.Away d)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd0))).1 h1
    exact hP0 (by simpa using congrArg (eval 0) h2)
  · set s := r * u ^ 2 with hs_def
    have hPs : P.eval s + Q.eval s * (u * r) = 0 := by
      simp only [P, Q, eval_comp, eval_sub, eval_X, eval_ofNat, eval_add]
      rw [threeTwistRoot] at hρ
      linear_combination hρ
    have hQs : Q.eval s ≠ 0 := fun hq => by
      rw [hq, zero_mul, add_zero] at hPs
      exact (hPQ s).elim (· hPs) (· hq)
    have hPs0 : P.eval s ≠ 0 := fun hp => by
      rw [hp, zero_add, mul_eq_zero, or_iff_right hQs] at hPs
      exact hP0 (by rwa [show s = 0 by linear_combination u * hPs] at hp)
    have hs : s ≠ 0 := fun h0 => hPs0 (by
      have h1 : u * r = 0 := by
        rcases mul_eq_zero.1 h0 with h1 | h1
        · rw [h1, mul_zero]
        · rw [(pow_eq_zero_iff two_ne_zero).1 h1, zero_mul]
      rwa [h1, mul_zero, add_zero] at hPs)
    have hds : IsUnit (evalRingHom s d) := isUnit_iff_ne_zero.2 (by simp [hdef, hs, hPs0, hQs])
    set ev : (Localization.Away d) →+* ℂ := IsLocalization.Away.lift d hds
    have hι : ∀ q, ev (ι q) = q.eval s := fun q => IsLocalization.Away.lift_eq d hds q
    have he1 : s * P.eval s * Q.eval s * ev e = 1 := by
      have := congrArg ev hde
      simpa [map_mul, hι] using this
    have hub : ev ub = u := by
      simp only [ub, map_neg, map_mul, map_pow, hι, eval_X]
      linear_combination u * he1 - s * Q.eval s * ev e * u * hPs +
        s * Q.eval s ^ 2 * ev e * -hs_def
    have hrb : ev rb = r := by
      simp only [rb, map_mul, map_pow, hι, eval_X]
      have hPeq : P.eval s = -(Q.eval s * (u * r)) := by linear_combination hPs
      rw [hPeq] at he1 ⊢
      linear_combination r * (s * -(Q.eval s * (u * r)) * Q.eval s * ev e + 1) * he1 -
        s * Q.eval s ^ 4 * u ^ 2 * r ^ 3 * ev e ^ 2 * hs_def
    exact ⟨ev, hub, hrb, fun a => (hι _).trans eval_C⟩

/-- For a slope `(a, b)` with `3 b ≡ ± 1` modulo `a` the square root is irreducible over `ℂ`, also
with `x ^ 2` for `c`. -/
theorem irreducible_squareRoot_of_three {v : ℤ × ℤ} {f Φ : ℤ[X][X]} (h : IsSlopeTrace v f)
    (hΦ : IsSquareRoot v f Φ) (hf : f = slopeTrace (C X : ℤ[X][X]) X v) (hv : 1 < v.1.natAbs)
    (hb : v.1 ∣ 3 * v.2 - 1 ∨ v.1 ∣ 3 * v.2 + 1) :
    Irreducible (Φ.map (mapRingHom (Int.castRingHom ℂ))) ∧
      Irreducible ((Φ.map (mapRingHom (Int.castRingHom ℂ))).map (expand ℂ 2).toRingHom) := by
  have hodd : Odd v.1 := Int.natAbs_odd.1 ⟨Φ.natDegree, hΦ.natDegree_eq.symm⟩
  obtain ⟨j, k, hj, hk, hslope⟩ := exists_slopeTrace_eq_threeTwists hodd hv hb
  obtain ⟨ε, hε⟩ := hΦ.sub_two
  have hL := abelianForm.eq_1 v.2
  -- the value of the trace under any evaluation
  have heval : ∀ {S : Type} [CommRing S] (ψ : ℤ[X][X] →+* S) (u r : S), ψ (C X) = u + 3 - r →
      (if Even k then ψ X else ψ (C X) - ψ X) = u + 1 →
      ψ (C (C (ε : ℤ))) * ψ (abelianForm v.2) * ψ Φ ^ 2 =
        (u - 1) * threeTwistRoot u r j ^ 2 := by
    intro S _ ψ u r hc hy
    have he := congrArg ψ hε
    rw [map_sub, map_ofNat, hf, map_slopeTrace, hslope, hy, hc, slopeTrace_threeTwists,
      map_mul, map_mul, map_pow] at he
    linear_combination -he
  set ΦC := Φ.map (mapRingHom (Int.castRingHom ℂ))
  have hm : ΦC.Monic := hΦ.monic.map _
  have h0 : ΦC.map (evalRingHom 0) = Φ.map evalAtZero := by
    rw [Polynomial.map_map, evalAtZero]
    congr 1
    ext <;> simp
  have hG := hΦ.squarefree_abelianForm_mul h
  have hsq : Squarefree (ΦC.map (evalRingHom 0)) := by
    rw [h0]
    exact hG.squarefree_of_dvd ⟨_, (Polynomial.map_mul _).trans (mul_comm _ _)⟩
  have hd : ΦC.natDegree ≠ 0 := by
    rw [hΦ.monic.natDegree_map]
    have := hΦ.natDegree_eq
    omega
  obtain ⟨_, ub, rb, hroot, hub1, hlift⟩ := exists_threeTwistPoint hj
  set cb := ub + 3 - rb
  set yb := if Even k then ub + 1 else cb - (ub + 1)
  set π : ℂ[X][X] →+* Localization.Away (threeTwistInverted j) :=
    eval₂RingHom (eval₂RingHom ((algebraMap ℂ[X] _).comp C) cb) yb
  have hπΦ : π ΦC = 0 := by
    set ψ := π.comp (mapRingHom (mapRingHom (Int.castRingHom ℂ))) with hψ
    have hψc : ψ (C X) = cb := by simp [ψ, π]
    have hψy : ψ X = yb := by simp [ψ, π]
    have he := heval ψ ub rb hψc (by rw [hψc, hψy]; simp only [yb]; split_ifs <;> ring)
    rw [hroot, zero_pow two_ne_zero, mul_zero] at he
    have hne : ψ (abelianForm v.2) ≠ 0 := by
      have hA : ψ (abelianForm v.2) = ub - 1 := by
        rw [hL]
        by_cases hev : Even v.2
        · rw [if_pos hev, map_sub, hψy, map_ofNat, map_ofNat]
          simp only [yb, hk.2 hev, if_true]; ring
        · rw [if_neg hev, map_sub, hψy, map_sub, map_sub, hψc, map_ofNat, map_ofNat]
          simp only [yb, mt hk.1 hev, if_false]; ring
      rw [hA]
      exact hub1
    have hεu : IsUnit (ψ (C (C (ε : ℤ)))) :=
      ((isUnit_C.2 (isUnit_C.2 ε.isUnit)).map ψ)
    rw [mul_eq_zero, mul_eq_zero, or_iff_left hne] at he
    · exact (pow_eq_zero_iff two_ne_zero).1 (he.resolve_left hεu.ne_zero)
  have hirr : Irreducible ΦC := by
    refine irreducible_of_parametrisation hm hd hsq π hπΦ fun y hy => ?_
    set ψ := (evalOnAxis y).comp (mapRingHom (mapRingHom (Int.castRingHom ℂ))) with hψ
    have hψc : ψ (C X) = 0 := by simp [ψ, evalOnAxis]
    have hψy : ψ X = y := by simp [ψ, evalOnAxis]
    have hψΦ : ψ Φ = 0 := hy
    set u := (if Even k then y else -y) - 1 with hu
    set r := u + 3
    have he := heval ψ u r (by rw [hψc]; ring) (by
      rw [hψc, hψy]; simp only [u]; split_ifs <;> ring)
    rw [hψΦ, zero_pow two_ne_zero, mul_zero, eq_comm, mul_eq_zero,
      pow_eq_zero_iff two_ne_zero] at he
    have hu1 : u - 1 ≠ 0 := fun h1 => by
      have hA : ψ (abelianForm v.2) = 0 := by
        rw [hL]
        by_cases hev : Even v.2
        · rw [if_pos hev, map_sub, hψy, map_ofNat, map_ofNat]
          simp only [u, hk.2 hev, if_true] at h1; linear_combination h1
        · rw [if_neg hev, map_sub, hψy, map_sub, map_sub, hψc, map_ofNat, map_ofNat]
          simp only [u, mt hk.1 hev, if_false] at h1; linear_combination h1
      have hroots : ∀ q : ℤ[X][X], ψ q = 0 → (q.map evalAtZero).IsRoot y := fun q hq => by
        rw [IsRoot.def, ← hq]
        simp only [ψ, evalOnAxis, RingHom.comp_apply, coe_mapRingHom, coe_evalRingHom,
          Polynomial.map_map]
        congr 2
        ext <;> simp [evalAtZero]
      refine not_isUnit_X_sub_C y (hG _ ?_)
      rw [Polynomial.map_mul]
      exact mul_dvd_mul (dvd_iff_isRoot.2 (hroots _ hA)) (dvd_iff_isRoot.2 (hroots _ hψΦ))
    have hρ := he.resolve_left hu1
    obtain ⟨ev, hub, hrb, hι⟩ := hlift u r hρ
    refine ⟨ev, ?_⟩
    refine ringHom_ext (fun q => ?_) ?_
    · refine RingHom.congr_fun (ringHom_ext (fun a => ?_) ?_ :
        (ev.comp π).comp C = (evalOnAxis y).comp C) q
      · simp [π, evalOnAxis, hι]
      · simp [π, evalOnAxis, cb, hub, hrb, r, map_ofNat]
    · simp only [π, evalOnAxis, RingHom.comp_apply, coe_eval₂RingHom, eval₂_X, coe_mapRingHom,
        map_X, coe_evalRingHom, eval_X, yb, cb]
      split_ifs with hev <;> simp [hub, hrb, u, r, hev, map_ofNat]
  exact ⟨hirr, irreducible_map_expand_two hm hirr hsq⟩

end Canon.CharacterVariety

end
