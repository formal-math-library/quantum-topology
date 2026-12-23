import Canon.NumberTheory.FunctionField.EpsilonFactor.Sanity

universe u
open CategoryTheory MonoidalCategory FiniteField
noncomputable section
namespace EpsilonFactorSanity
variable {E K Ω : Type u} [Field E] [Field K] [Fintype K] [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω]

/-- The zero representation has `[0] = 0`.

See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.5, unnumbered.
Catalogue: rt-not-bracket-notation-v-trace-geometric-frobenius. -/
theorem geomFrobeniusTrace_zeroRep :
    Representation.geomFrobeniusTrace (zeroRep (E := E) (K := K) (Ω := Ω)).ρ = 0 := by
  change (Representation.trivial E Gal(Ω/K) (Fin 0 → E)).geomFrobeniusTrace = 0
  rw [geomFrobeniusTrace_trivial, Nat.cast_zero]

/-- `V` placed in parity `p` and cohomological degree `n`, zero elsewhere: a complex of super
`Gal(Ω/K)`-modules with at most one nonzero term.

See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.5, unnumbered.
Catalogue: rt-not-bracket-notation-v-trace-geometric-frobenius. -/
def superSingle (V : FDRep E Gal(Ω/K)) (p : ZMod 2) (n : ℤ) :
    GradedObject (ZMod 2) (CochainComplex (FDRep E Gal(Ω/K)) ℤ) :=
  fun r => if r = p then single V n else single zeroRep n

/-- `V` in every degree with zero differentials: a complex unbounded in both directions when `V` is
nonzero.

See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.5, unnumbered.
Catalogue: rt-not-bracket-notation-v-trace-geometric-frobenius. -/
def constComplex (V : FDRep E Gal(Ω/K)) : CochainComplex (FDRep E Gal(Ω/K)) ℤ where
  X _ := V
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := Limits.zero_comp

/-- The super trace of `V` placed in parity `p` and degree `n` is `(-1)^p (-1)^n [V]`, with
`[V]` the trace of the geometric Frobenius on the one module `V`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.5, unnumbered.
Catalogue: rt-not-bracket-notation-v-trace-geometric-frobenius. -/
theorem superTrace_superSingle (V : FDRep E Gal(Ω/K)) (p : ZMod 2) (n : ℤ) :
    superTrace (superSingle V p n) =
      ((((-1 : ℤˣ) ^ p : ℤˣ) : ℤ) : E) * ((n.negOnePow : ℤ) : E) *
        Representation.geomFrobeniusTrace V.ρ := by
  have h1 (W : FDRep E Gal(Ω/K)) : ∑ᶠ i : ℤ, ((i.negOnePow : ℤ) : E) *
      Representation.geomFrobeniusTrace ((single W n).X i).ρ =
        ((n.negOnePow : ℤ) : E) * Representation.geomFrobeniusTrace W.ρ := by
    rw [finsum_eq_single _ n fun i hi => ?_]
    · rw [single_X_self]
    · rw [single_X_ne W hi, geomFrobeniusTrace_zeroRep, mul_zero]
  have hp : superSingle V p n p = single V n := if_pos rfl
  have hr (r : ZMod 2) (h : r ≠ p) : superSingle V p n r = single zeroRep n := if_neg h
  rw [superTrace, Fintype.sum_eq_single p fun r h => ?_]
  · rw [hp, h1, mul_assoc]
  · rw [hr r h, h1, geomFrobeniusTrace_zeroRep, mul_zero, mul_zero]

/-- On a single `Gal(Ω/K)`-module `V`, placed in even parity and degree `0` (the setting of a
vector space with a Galois action), the super trace is `[V]`,
the trace of the geometric Frobenius on `V`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.5, unnumbered.
Catalogue: rt-not-bracket-notation-v-trace-geometric-frobenius. -/
theorem superTrace_superSingle_zero_zero (V : FDRep E Gal(Ω/K)) :
    superTrace (superSingle V 0 0) = Representation.geomFrobeniusTrace V.ρ := by
  rw [superTrace_superSingle]
  simp

/-- On the line `E(ψ)` as one module, the super trace is `ψ(φ)⁻¹`, `φ` the arithmetic Frobenius
`x ↦ x^q`: `[V]` at a non-trivial input.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.5, unnumbered.
Catalogue: rt-not-bracket-notation-v-trace-geometric-frobenius. -/
theorem superTrace_superSingle_ofCharacter (ψ : Gal(Ω/K) →* Eˣ) :
    superTrace (superSingle (FDRep.ofCharacter ψ) 0 0) =
      ((ψ (frobeniusAlgEquivOfAlgebraic K Ω) : E))⁻¹ := by
  rw [superTrace_superSingle_zero_zero, geomFrobeniusTrace_ofCharacter]

/-- Outside the single-module setting: a module `V` placed in odd parity counts with the sign
`-1`, so `[ΠV] = -[V]`. The notation `[V]` on a vector space has no parity; the sign is the
convention of the super trace.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.5, unnumbered.
Catalogue: rt-not-bracket-notation-v-trace-geometric-frobenius. -/
theorem superTrace_superSingle_one_zero (V : FDRep E Gal(Ω/K)) :
    superTrace (superSingle V 1 0) = -Representation.geomFrobeniusTrace V.ρ := by
  rw [superTrace_superSingle]
  simp

/-- Outside the setting of the source: take `V` with `[V] ≠ 0` in every degree of even parity,
so that the alternating sum `∑ᵢ (-1)ⁱ [V]` does not converge in `Q̄_ℓ` and the source gives no
value. The super trace returns `0`, Mathlib's value of a
`finsum` with infinite support (the equation also holds without `hV`).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.5, unnumbered.
Catalogue: rt-not-bracket-notation-v-trace-geometric-frobenius. -/
theorem superTrace_constComplex (V : FDRep E Gal(Ω/K))
    (hV : Representation.geomFrobeniusTrace V.ρ ≠ 0) :
    superTrace (fun r : ZMod 2 => if r = 0 then constComplex V else constComplex zeroRep) = 0 := by
  have hinf : ∑ᶠ i : ℤ, ((i.negOnePow : ℤ) : E) *
      Representation.geomFrobeniusTrace ((constComplex V).X i).ρ = 0 := by
    apply finsum_of_infinite_support
    have hs : Function.support (fun i : ℤ => ((i.negOnePow : ℤ) : E) *
        Representation.geomFrobeniusTrace ((constComplex V).X i).ρ) = Set.univ := by
      ext i
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      refine mul_ne_zero ?_ hV
      rcases Int.isUnit_iff.mp (Units.isUnit i.negOnePow) with h | h <;> simp [h]
    rw [hs]
    exact Set.infinite_univ
  have hzero : ∑ᶠ i : ℤ, ((i.negOnePow : ℤ) : E) *
      Representation.geomFrobeniusTrace ((constComplex (zeroRep (E := E) (K := K)
        (Ω := Ω))).X i).ρ = 0 := by
    have h0 (i : ℤ) : Representation.geomFrobeniusTrace ((constComplex (zeroRep (E := E)
        (K := K) (Ω := Ω))).X i).ρ = 0 := geomFrobeniusTrace_zeroRep
    simp only [h0, mul_zero, finsum_zero]
  simp only [superTrace]
  rw [Fintype.sum_eq_single 0 fun r h => ?_]
  · rw [if_pos rfl, hinf, mul_zero]
  · rw [if_neg h, hzero, mul_zero]

end EpsilonFactorSanity
end

noncomputable section
namespace EpsilonFactorSanity
open FunctionField
variable {P : Type*} [CommGroup P]

/-- Under a choice of square root: when `θ² = B`, the first factor `χ(θ)⁻¹` is a square root of
`χ(B)⁻¹`, so `ξ^norm(s, χ)² = χ(B)⁻¹ (q^{(s-1/2)(g-1)} ξ(s, χ))²`, the square of the printed
`χ(B)^{-1/2} q^{(s-1/2)(g-1)} ξ(s, χ)`. The Lean definition takes `θ` with no hypothesis
`θ² = B`; the source writes `χ(B)^{-1/2}`, and the module
docstring calls `θ` a spin structure with `θ² = B`. This lemma gives the square of the printed
value when `θ² = B`; otherwise the definition still returns
`χ(θ)⁻¹ q^{(s-1/2)(g-1)} ξ(s, χ)`, whose first factor need not be a square root of `χ(B)⁻¹`,
and the value need not be the printed one (`normalizedCompletedLFunction_sq_ne`).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §E.1.2.
Catalogue: rt-not-normalized-completed-l-function-norm. -/
theorem normalizedCompletedLFunction_sq (q g : ℕ) (θ B : P) (hθ : θ ^ 2 = B)
    (ξ : (P →* ℂˣ) → ℂ → ℂ) (χ : P →* ℂˣ) (s : ℂ) :
    normalizedCompletedLFunction q g θ ξ χ s ^ 2 =
      (χ B : ℂ)⁻¹ * ((q : ℂ) ^ ((s - 1 / 2) * ((g : ℂ) - 1)) * ξ χ s) ^ 2 := by
  subst hθ
  simp only [normalizedCompletedLFunction, map_pow, Units.val_pow_eq_pow_val]
  ring

/-- Outside `θ² = B`: over `P = ℂˣ` with `χ` the identity, `B = -1`, `θ = 1`, `q = 2`, `g = 1`
and `ξ = 1`, the square of `ξ^norm(0, χ)` is `1` and not `χ(B)⁻¹ (q^0 ξ(0, χ))² = -1`.
Here `θ² = 1 ≠ B`, the first factor `χ(θ)⁻¹ = 1` is not a square root of `χ(B)⁻¹ = -1`, and
the value is not the printed one.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §E.1.2.
Catalogue: rt-not-normalized-completed-l-function-norm. -/
theorem normalizedCompletedLFunction_sq_ne :
    normalizedCompletedLFunction 2 1 (1 : ℂˣ) (fun _ _ => 1) (MonoidHom.id ℂˣ) 0 ^ 2 ≠
      ((MonoidHom.id ℂˣ (-1) : ℂˣ) : ℂ)⁻¹ *
        (((2 : ℕ) : ℂ) ^ (((0 : ℂ) - 1 / 2) * (((1 : ℕ) : ℂ) - 1)) * 1) ^ 2 := by
  simp only [normalizedCompletedLFunction, map_one, Units.val_one, inv_one,
    MonoidHom.id_apply, Units.val_neg, Nat.cast_one, sub_self, mul_zero, Complex.cpow_zero,
    mul_one, one_pow]
  norm_num

end EpsilonFactorSanity
end
