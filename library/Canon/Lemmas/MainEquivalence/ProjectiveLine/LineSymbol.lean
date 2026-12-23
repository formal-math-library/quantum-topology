import Canon.Lemmas.MainEquivalence.Frame.CharacteristicCriterion

/-!
# Symbols in one more variable
-/

noncomputable section

open MvPolynomial

namespace DifferentialFrame

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The symbols of a base as symbols on the product with the line with coordinate `t`. -/
def lineSymbol : MvPolynomial (Fin n) R →+* MvPolynomial (Fin (n + 1)) (Polynomial R) :=
  eval₂Hom (C.comp Polynomial.C) fun i => X i.castSucc

/-- Restriction of symbols to the covectors that vanish along the line. -/
def lineRestrict : MvPolynomial (Fin (n + 1)) (Polynomial R) →+*
    Polynomial (MvPolynomial (Fin n) R) :=
  eval₂Hom (Polynomial.mapRingHom C) (Fin.lastCases 0 fun i => Polynomial.C (X i))

/-- Polynomials in `t` with coefficients in the symbols of the base. -/
def lineExtend : Polynomial (MvPolynomial (Fin n) R) →+*
    MvPolynomial (Fin (n + 1)) (Polynomial R) :=
  Polynomial.eval₂RingHom (lineSymbol R n) (C Polynomial.X)

variable {R n}

theorem lineRestrict_comp_lineExtend :
    (lineRestrict R n).comp (lineExtend R n) = RingHom.id _ := by
  ext <;> simp [lineRestrict, lineExtend, lineSymbol]

theorem exists_eq_lineExtend (s : MvPolynomial (Fin (n + 1)) (Polynomial R)) :
    ∃ u, s = lineExtend R n (lineRestrict R n s) + u * X (Fin.last n) := by
  induction s using MvPolynomial.induction_on with
  | C f =>
    refine ⟨0, ?_⟩
    rw [zero_mul, add_zero]
    have h : ((lineExtend R n).comp ((lineRestrict R n).comp C)) = C := by
      ext <;> simp [lineRestrict, lineExtend, lineSymbol]
    exact (DFunLike.congr_fun h f).symm
  | add p q hp hq =>
    obtain ⟨u, hp⟩ := hp
    obtain ⟨v, hq⟩ := hq
    refine ⟨u + v, ?_⟩
    rw [map_add, map_add, add_mul]
    conv_lhs => rw [hp, hq]
    ring
  | mul_X p i hp =>
    obtain ⟨u, hp⟩ := hp
    refine Fin.lastCases ⟨p, ?_⟩ (fun i => ⟨u * X i.castSucc, ?_⟩) i
    · simp [lineRestrict]
    · rw [map_mul, map_mul]
      conv_lhs => rw [hp]
      simp [lineRestrict, lineExtend, lineSymbol]
      ring

end DifferentialFrame
