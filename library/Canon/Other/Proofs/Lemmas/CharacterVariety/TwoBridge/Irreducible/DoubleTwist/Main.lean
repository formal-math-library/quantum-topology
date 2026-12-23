import Canon.Other.Proofs.Knot.Families.TwoBridge
import Canon.Other.Proofs.Lemmas.Algebra.SquareSubstitution
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.DoubleTwist.Root
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.SideComponents
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.SquarefreeAtZero
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.Parity

/-!
# The characters of double twist knots

The monic square root of the relation of `J(k, l)` is associated to the irreducible root in closed
form, so for `k ≠ l` and `2 ≤ |k|, |l|` the character variety has two irreducible components.

## Main results

* `Canon.CharacterVariety.DoubleTwist.hasIrreducibleSide`
* `Canon.CharacterVariety.ncard_componentIdeals_of_isDoubleTwist`
-/

noncomputable section

open Polynomial

namespace Canon.CharacterVariety

open UnorientedVirtualTangleDiagram

namespace DoubleTwist

theorem continuedFractionPair_eq (k l : ℤ) : continuedFractionPair [0, k, -l] = (-l, 1 - k * l) :=
    by
  simp [continuedFractionPair]
  ring

/-- The relation less two is a line times the square of the irreducible root. -/
theorem exists_line_mul_root_sq {k l : ℤ} (h : Even k ∨ Even l) :
    ∃ L : ℂ[X][X], Irreducible L ∧
      (endTraces (C X : ℂ[X][X]) X true [0, k, -l]).1 - 2 = L * root k l (C X : ℂ[X][X]) X ^ 2 := by
  by_cases hk : Even k
  · refine ⟨C X - X - 2, ?_, endTraces_sub_two_of_even (R := ℂ[X][X]) hk l (C X) X⟩
    have e : (C X - X - 2 : ℂ[X][X]) = C (-1 : ℂ[X]) * (X - C (X - 2 : ℂ[X])) := by
      rw [C_neg, C_1, C_sub, C_ofNat]; ring
    rw [e, irreducible_isUnit_mul (isUnit_C.2 isUnit_one.neg)]
    exact irreducible_X_sub_C _
  · refine ⟨X - C (2 : ℂ[X]), irreducible_X_sub_C _, ?_⟩
    rw [C_ofNat]
    exact endTraces_sub_two_of_even_right (R := ℂ[X][X]) (Int.not_even_iff_odd.1 hk)
      (h.resolve_left hk) (C X) X

/-- A monic square root over the integers is associated to an irreducible root over `ℂ`. -/
theorem irreducible_map_squareRoot {v : ℤ × ℤ} {f Φ : ℤ[X][X]} (hΦ : IsSquareRoot v f Φ)
    {L R : ℂ[X][X]} (hL : Irreducible L) (hR : Irreducible R)
    (hf : f.map (mapRingHom (Int.castRingHom ℂ)) - 2 = L * R ^ 2) :
    Irreducible (Φ.map (mapRingHom (Int.castRingHom ℂ))) := by
  obtain ⟨ε, hε⟩ := hΦ.sub_two
  set ψ := mapRingHom (Int.castRingHom ℂ)
  set K := (C (C (ε : ℤ)) * abelianForm v.2).map ψ with hKdef
  have hK : Irreducible K := by
    have hu : IsUnit ((C (C (ε : ℤ)) : ℤ[X][X]).map ψ) :=
      (isUnit_C.2 (isUnit_C.2 ε.isUnit)).map (mapRingHom ψ)
    rw [hKdef, Polynomial.map_mul, irreducible_isUnit_mul hu, abelianForm]
    split_ifs
    · have e : ((X - C 2 : ℤ[X][X])).map ψ = X - C (ψ 2) := by
        rw [Polynomial.map_sub, map_X, map_C]
      rw [e]
      exact irreducible_X_sub_C _
    · have e : ((C (X - 2 : ℤ[X]) - X : ℤ[X][X])).map ψ =
          C (-1 : ℂ[X]) * (X - C (ψ (X - 2))) := by
        rw [Polynomial.map_sub, map_C, map_X, C_neg, C_1]; ring
      rw [e, irreducible_isUnit_mul (isUnit_C.2 isUnit_one.neg)]
      exact irreducible_X_sub_C _
  have he : L * R ^ 2 = K * Φ.map ψ ^ 2 := by
    rw [← hf, hKdef, ← Polynomial.map_pow, ← Polynomial.map_mul, ← hε, Polynomial.map_sub,
      Polynomial.map_ofNat]
  have hp : Prime R := UniqueFactorizationMonoid.irreducible_iff_prime.1 hR
  obtain ⟨t, ht⟩ : R ∣ Φ.map ψ := by
    by_contra hndvd
    exact hR.not_isUnit (hK.squarefree R (sq R ▸ hp.pow_dvd_of_dvd_mul_right 2
      (mt hp.dvd_of_dvd_pow hndvd) (he ▸ Dvd.intro_left L rfl)))
  have ht' : L = K * t ^ 2 := by
    refine mul_right_cancel₀ (pow_ne_zero 2 hR.ne_zero) ?_
    rw [he, ht]
    ring
  rw [ht, irreducible_mul_isUnit (hL.squarefree t ⟨K, by rw [ht']; ring⟩)]
  exact hR

/-- One side of `J(k, l)` has an irreducible square root for `k ≠ l` and `2 ≤ |k|, |l|`. -/
theorem hasIrreducibleSide {k l : ℤ} (hk : 2 ≤ k.natAbs) (hl : 2 ≤ l.natAbs) (hkl : k ≠ l)
    (hodd : Odd (1 - k * l)) : HasIrreducibleSide [0, k, -l] := by
  have heven : Even k ∨ Even l := Int.even_mul.1 (by
    obtain ⟨j, hj⟩ := hodd
    exact ⟨-j, by linear_combination -hj⟩)
  obtain ⟨m, -, hG⟩ := exists_slopes_endTraces [0, k, -l]
  obtain ⟨hfor, -⟩ := hG _ isTwistStable_isSlopeTrace hasSlopes_base
  obtain ⟨Φ, hΦ⟩ := exists_squareRoot hfor (by rw [continuedFractionPair_eq]; exact hodd)
  obtain ⟨L, hL, he⟩ := exists_line_mul_root_sq heven
  refine ⟨_, _, Φ, .inl rfl, hfor, hΦ, irreducible_map_expand_two (hΦ.monic.map _)
    (irreducible_map_squareRoot hΦ hL (irreducible_root hk hl hkl heven) ?_) ?_⟩
  · rw [← he]
    congr 1
    have h := congrArg Prod.fst
      (map_endTraces (mapRingHom (mapRingHom (Int.castRingHom ℂ))) (C X) X true [0, k, -l])
    simpa using h
  · rw [Polynomial.map_map, show (evalRingHom 0).comp (mapRingHom (Int.castRingHom ℂ)) =
      evalAtZero from Polynomial.ringHom_ext (by simp [evalAtZero]) (by simp [evalAtZero])]
    exact (hΦ.squarefree_abelianForm_mul hfor).squarefree_of_dvd
      ⟨_, (Polynomial.map_mul _).trans (mul_comm _ _)⟩

end DoubleTwist

/-- A double twist knot `J(k, l)` with `k ≠ l` and `2 ≤ |k|, |l|` is a two-bridge knot with two
components of characters. -/
theorem ncard_componentIdeals_of_isDoubleTwist {K : Knot} {k l : ℤ}
    (h : K.1.IsDoubleTwist k l) (hk : 2 ≤ k.natAbs) (hl : 2 ≤ l.natAbs) (hkl : k ≠ l) :
    K.1.IsTwoBridge ∧
      ∀ x : ↥(K.1.sphereImage)ᶜ, (componentIdeals (knotGroup K.1.sphereImage x)).ncard = 2 := by
  have hrep : (denominatorClosure (rationalTangle [0, k, -l])).Represents K.1 := h
  have hd : 1 < (1 - k * l).natAbs := by
    have : 4 ≤ (k * l).natAbs := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul hk hl
    omega
  have hodd : Odd (1 - k * l) := by
    have hc : 0 < (denominatorClosure (rationalTangle [0, k, -l])).numCrossings := by
      have key : ∀ m : List ℤ, 0 < (m.map Int.natAbs).sum →
          0 < (denominatorClosure (rationalTangle m)).numCrossings := fun m hm => by
        show 0 < (rationalTangleAux true m).numCrossings
        rwa [numCrossings_rationalTangleAux]
      exact key _ (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
    have := odd_of_represents_denominatorClosure hrep hc
    rw [DoubleTwist.continuedFractionPair_eq] at this
    exact this
  exact ncard_componentIdeals_of_represents hrep
    (by rwa [DoubleTwist.continuedFractionPair_eq]) (DoubleTwist.hasIrreducibleSide hk hl hkl hodd)

end Canon.CharacterVariety

end
